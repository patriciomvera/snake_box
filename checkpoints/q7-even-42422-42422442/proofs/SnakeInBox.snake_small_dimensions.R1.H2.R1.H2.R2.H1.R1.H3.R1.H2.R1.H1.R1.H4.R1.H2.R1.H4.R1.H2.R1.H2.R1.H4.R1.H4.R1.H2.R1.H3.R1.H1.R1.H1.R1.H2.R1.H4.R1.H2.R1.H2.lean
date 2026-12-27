import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s28978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 12550660251) (lf 13825064988) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 950367284923760682) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 8707800059272789360708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760533807327459983364) (lf 918841536568459288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637733541) (lf 837756396404949022) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 747685508469276684) (lf 1679437) (lf 1679437)) (lf 13429734148749317144652)) (node (node (lf 87420906365063) (lf 10939662400) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213631667) (lf 13825065024) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 90170691354660) (lf 62128917192783) (lf 62128917192783)) (lf 66528440393833)) (node (node (lf 46732801155093) (lf 837753097467166744) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 954865382027067450) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973385241) (lf 8707664933691781955620) (lf 5973385241) (lf 5973385241)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 105014166282383) (lf 918834384642424860) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512007) (lf 6493893499862860808200) (lf 13490512007) (lf 13490512007)) (lf 16443613413)) (node (node (lf 110511187435657) (lf 13087146012) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130966965346338) (lf 819754099771097140) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912724082829) (lf 7674512145478718750734) (lf 114912724082829) (lf 114912724082829)) (lf 13503521126143666995278)) (node (node (lf 44531361898505) (lf 684626314640162832) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639445) (lf 14227996756) (lf 3825639445) (lf 3825639445)) (node (lf 114912724066449) (lf 855777398426681386) (lf 114912724066449) (lf 114912724066449)) (lf 2023615)) (node (node (lf 7822230218758660702340) (lf 10201071640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 116554675683392) (lf 105015911211163) (lf 105015911211163)) (node (lf 679963) (lf 1071950177184972842) (lf 679963) (lf 679963)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 116553870213148) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1062937482117349384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257831)) (node (node (lf 13624500363) (lf 14228676692) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 112161729740876) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 738678309751390228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577312605488510992432)) (node (node (lf 97316511015049) (lf 98965710602256) (lf 97316511015049) (lf 97316511015049)) (node (lf 134152566636692) (lf 98962489475124) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704738771141) (lf 1071954578587369522) (lf 134704738771141) (lf 134704738771141)) (lf 3211529)) (node (node (lf 12282159251) (lf 954846689523925016) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 936823495659749384) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 8560172052492199690288) (lf 6241755165) (lf 6241755165)) (lf 3309885))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 116556286296092) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 882780298319167496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638241481)) (node (node (lf 112711552868493) (lf 107214598438966) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 112162400469046) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 8707655917696434176020) (lf 131405532717255) (lf 131405532717255)) (lf 13724918087123332661300)) (node (node (lf 7674638256168252833928) (lf 837748701971038224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 900819987475267638) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 1062963872007028816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375385)) (node (node (lf 119307817394325) (lf 954849988058529820) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 116010289201200) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 8707908135768241799218) (lf 942187) (lf 942187)) (lf 3293511)))) (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 1946329101) (lf 983068) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172896167502018) (lf 1071972721200316458) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 8781713156148537688168) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143287027277828) (lf 1597468) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879620745) (lf 86868935311390) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 855771899526365196) (lf 44535388872717) (lf 44535388872717)) (lf 1639371844329701452)) (node (node (lf 113810124955783) (lf 918844288233209928) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929043885775664726162) (lf 983104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1062939682751217700) (lf 62127843418185) (lf 62127843418185)) (lf 13872496543863466164280)) (node (node (lf 83418980840614172431630340) (lf 83569326391320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308769138242387992) (lf 927851479636181056) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 8120901705) (lf 936838887815708708) (lf 8120901705) (lf 8120901705)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 855771900802187406) (lf 100063074762780) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8486430125394151096454) (lf 666607515399782408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443547813)) (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 98967590142004) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301381) (lf 855771899660582926) (lf 121510062301381) (lf 121510062301381)) (lf 131407344877774)) (node (node (lf 44533509398541) (lf 819734300642738192) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 983152) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912791167120) (lf 96767761121328) (lf 114912791167120) (lf 114912791167120)) (lf 3187075)) (node (node (lf 2080579607) (lf 10201333784) (lf 2080579607) (lf 2080579607)) (node (lf 104466155389082) (lf 8053850176) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810643) (lf 7674647272159237783600) (lf 1810643) (lf 1810643)) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 918844280247222300) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 7674584199774221926408) (lf 128107132035271) (lf 128107132035271)) (lf 16577781927)) (node (node (lf 15944059559941) (lf 1335416) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 102266661453876) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 1044923084413141012) (lf 61028331806735) (lf 61028331806735)) (lf 1990771)) (node (node (lf 88520417976457) (lf 109960827043856) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638441930791) (lf 98963563479092) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 127554087092280) (lf 134705007206549) (lf 134705007206549)) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 900803494800850968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1432179870104240182) (lf 116009215311886) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 794719) (lf 8707800048277673082928) (lf 794719) (lf 794719)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 1324087979878400006) (lf 11544018974) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8560262142083443753096) (lf 1071931485487300616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8255283307)) (node (node (lf 7527046280383705464964) (lf 107214866743354) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 63225878470707) (lf 12214730806) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071971074416656582) (lf 7674647256766074994708) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16443547829)) (node (node (lf 10403094675) (lf 927820693310537744) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 100063075106870) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777815) (lf 1071984265401319528) (lf 1777815) (lf 1777815)) (lf 3490073)) (node (node (lf 972865490711134356) (lf 98967589650460) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630403) (lf 116012436684880) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 936853181466918968) (lf 1925349) (lf 1925349)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 918833285130780700) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 134154579509304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693605)) (node (node (lf 13490004103) (lf 13086752796) (lf 13490004103) (lf 13490004103)) (node (lf 96768164659336) (lf 12483657786) (lf 96768164659336) (lf 96768164659336)) (node (lf 59929625468941) (lf 1071944681640542220) (lf 59929625468941) (lf 59929625468941)) (lf 15906676941)) (node (node (lf 927828394321764490) (lf 112163273179212) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639475) (lf 113263388508236) (lf 3825639475) (lf 3825639475)) (node (lf 62128917192777) (lf 792724804620124198) (lf 62128917192777) (lf 62128917192777)) (lf 8255332411)) (node (node (lf 117110136283283) (lf 11543969816) (lf 117110136283283) (lf 117110136283283)) (node (lf 8254906427) (lf 109959216431168) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 7674728330355460833316) (lf 14564368537) (lf 14564368537)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 88521290481808) (lf 918836583665713180) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259986953) (lf 765699906710355976) (lf 57729259986953) (lf 57729259986953)) (lf 7449944167)) (node (node (lf 9597722763) (lf 13087752250) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 100067101769782) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510062301325) (lf 7674611224670521081870) (lf 121510062301325) (lf 121510062301325)) (lf 62129856913489)) (node (node (lf 10035389090457605750796) (lf 918813493921284112) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 99517816152213) (lf 819754094670823476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 1044931881311469616) (lf 1728707) (lf 1728707)) (lf 3260675)) (node (node (lf 2080563207) (lf 810731500105793560) (lf 2080563207) (lf 2080563207)) (node (lf 4362559517) (lf 116556286394452) (lf 4362559517) (lf 4362559517)) (node (lf 1728667) (lf 855780690384846896) (lf 1728667) (lf 1728667)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 1315106069256880132) (lf 109958679560220) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455598217) (lf 7674611221371986198536) (lf 114912455598217) (lf 114912455598217)) (lf 66528037642343)) (node (node (lf 9887797105876965343236) (lf 107214464221236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 113261777895476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100948774286038799349235726) (lf 738671706507608084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243)) (node (node (lf 97317584773257) (lf 9664659472) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123407855638) (lf 837769592691966006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 882809991307231294) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162383)) (node (node (lf 10330428896601853558792) (lf 927825094175735832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 950352989795991572) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 8781695110963702595632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 79169132453904) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 102265185058846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996939) (lf 8560226073697495678984) (lf 5167996939) (lf 5167996939)) (lf 7181262891)) (node (node (lf 1171471) (lf 112163272884288) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 112162668904506) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071970524325265550) (lf 8560226080294565445652) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147495)) (node (node (lf 12013756563) (lf 7527172381168909221904) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 954865381221597242) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 7231916400593078714404) (lf 2023623) (lf 2023623)) (lf 3359007)) (node (node (lf 1269787) (lf 11543511068) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 950356289404665892) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925351) (lf 936856480001851448) (lf 1925351) (lf 1925351)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 98964099989532) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302181895) (lf 6493884492663606050824) (lf 5302181895) (lf 5302181895)) (lf 15906709733)) (node (node (lf 10268778629) (lf 116561319460892) (lf 10268778629) (lf 10268778629)) (node (lf 127555161342088) (lf 14228488276) (lf 127555161342088) (lf 127555161342088)) (node (lf 100344827939109294114947084) (lf 936825693676175372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1067481769849749676)) (node (node (lf 9346855575561) (lf 13087211616) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187605) (lf 13691191372) (lf 3557187605) (lf 3557187605)) (node (lf 101553901283135817486237712) (lf 1071947981517602854) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007261)) (node (node (lf 117110136283269) (lf 94568201519128) (lf 117110136283269) (lf 117110136283269)) (node (lf 8254873643) (lf 112157702848576) (lf 8254873643) (lf 8254873643)) (node (lf 761931) (lf 855775192826708006) (lf 761931) (lf 761931)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 10805772432) (lf 102262098051100) (lf 10805772432) (lf 10805772432)) (node (lf 57729796874249) (lf 855771899257929736) (lf 57729796874249) (lf 57729796874249)) (lf 6912794663)) (node (node (lf 10403045515) (lf 1597504) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 102266124894266) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 936826793187803150) (lf 130305886822541) (lf 130305886822541)) (lf 62129722695729)) (node (node (lf 88520417992845) (lf 79172890492944) (lf 88520417992845) (lf 88520417992845)) (node (lf 99517749035156) (lf 837768494790950964) (lf 99517749035156) (lf 99517749035156)) (node (lf 64327135043605) (lf 97867272749106) (lf 64327135043605) (lf 64327135043605)) (lf 3350935)) (node (node (lf 10671562903) (lf 7822239225953552613400) (lf 10671562903) (lf 10671562903)) (node (lf 173727132631092) (lf 116007603994632) (lf 173727132631092) (lf 173727132631092)) (node (lf 6510321741) (lf 1071953475719856176) (lf 6510321741) (lf 6510321741)) (lf 3178813))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 113256140750876) (lf 11611185285) (lf 11611185285)) (node (lf 128107668971721) (lf 8560081958509419560968) (lf 128107668971721) (lf 128107668971721)) (lf 13282196226605860044900)) (node (node (lf 95117487743115) (lf 900827140072210486) (lf 95117487743115) (lf 95117487743115)) (node (lf 167130062790672) (lf 12080578612) (lf 167130062790672) (lf 167130062790672)) (node (lf 114912858300559) (lf 6567833605142233874452) (lf 114912858300559) (lf 114912858300559)) (lf 66528306045013)) (node (node (lf 7674566190327676371080) (lf 819734301314039824) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015642841239) (lf 927841584031465526) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 1071961175657136190) (lf 729111) (lf 729111)) (lf 3178773)) (node (node (lf 10330573028832560971784) (lf 83570937561112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592305) (lf 1098994317488193556) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 1044932977064607794) (lf 843877) (lf 843877)) (lf 3227973))) (node (node (node (lf 40133852209159) (lf 13087473688) (lf 40133852209159) (lf 40133852209159)) (node (lf 127005875298439) (lf 10603986974) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772278987) (lf 720654015100207116) (lf 15772278987) (lf 15772278987)) (lf 16040943787)) (node (node (lf 43432789811215) (lf 116561319460928) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816485367955) (lf 12483166266) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843434573) (lf 747687708834709540) (lf 62127843434573) (lf 62127843434573)) (lf 16577880247)) (node (node (lf 46731190509587) (lf 79172891181072) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023607) (lf 900822187572265018) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 8781442902787499622436) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 2080595979) (lf 12482723868) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115943859833552900) (lf 950356289807319082) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1062977062656868408) (lf 1990891) (lf 1990891)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 12550627475) (lf 14227767324) (lf 12550627475) (lf 12550627475)) (node (lf 125907571875973) (lf 950373881993625642) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 8707908152260916215888) (lf 1876069) (lf 1876069))) (node (node (lf 9740205138888510980100) (lf 107212585238552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 918821190502973470) (lf 11879637129) (lf 11879637129)) (node (lf 59928551710789) (lf 765699906978791436) (lf 59928551710789) (lf 59928551710789)) (lf 1639371844329750628)) (node (node (lf 113809185431687) (lf 7516741696) (lf 113809185431687) (lf 113809185431687)) (node (lf 133603213598867) (lf 14227767360) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412305) (lf 855774099891798052) (lf 53331750412305) (lf 53331750412305)) (lf 66528306077753)) (node (node (lf 46731190509573) (lf 83567178907672) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023577) (lf 102262098362426) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 8781451909986754379812) (lf 6510288969) (lf 6510288969)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 105014032031887) (lf 927841584031383580) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503843527) (lf 639585917635510280) (lf 15503843527) (lf 15503843527)) (lf 15906676933)) (node (node (lf 13490069641) (lf 13087211548) (lf 13490069641) (lf 13490069641)) (node (lf 1342130965958639626) (lf 837768498280611892) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871749) (lf 738678309348737038) (lf 130305886871749) (lf 130305886871749)) (lf 1648378493627318350)) (node (node (lf 44533509398543) (lf 684626315713904656) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852204085) (lf 14228062292) (lf 7852204085) (lf 7852204085)) (node (lf 114912791199944) (lf 936842191719497770) (lf 114912791199944) (lf 114912791199944)) (lf 1958079)) (node (node (lf 954862087049461892) (lf 109961363914776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816351084699) (lf 116555749425216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 8707800044979138199594) (lf 1007691) (lf 1007691)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 6442975260) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 1071944681372106760) (lf 114912455614661) (lf 114912455614661)) (lf 16577847527)) (node (node (lf 7453250302387237781643) (lf 1335392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 11543707744) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 801728704534691860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510795824)) (node (node (lf 97317584773263) (lf 100065222246416) (lf 97317584773263) (lf 97317584773263)) (node (lf 1499191) (lf 98963563216948) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 104464342564920) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 10671546503) (lf 83569326686232) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 950340894631034892) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 8707746005082144538672) (lf 14832804045) (lf 14832804045)) (lf 3162431))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 7516979228) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 936823494652919816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542600)) (node (node (lf 112711552835717) (lf 107214598504502) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879678096) (lf 113261912113206) (lf 11879678096) (lf 11879678096)) (node (lf 113813078204559) (lf 8781442893991406600212) (lf 113813078204559) (lf 113813078204559)) (lf 16443662549)) (node (node (lf 1204243) (lf 837748703581650960) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 918834385984782390) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 1071971071261786192) (lf 1777875) (lf 1777875)) (lf 3408153)) (node (node (lf 119307817394313) (lf 86867861291036) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 10738098232) (lf 565315) (lf 565315)) (node (lf 942147) (lf 8781695112063214223410) (lf 942147) (lf 942147)) (lf 3424585)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 6241361933) (lf 819754091852234780) (lf 6241361933) (lf 6241361933)) (node (lf 7822338331541218279556) (lf 1098994318964588586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047258149)) (node (node (lf 9731907719) (lf 100066497314844) (lf 9731907719) (lf 9731907719)) (node (lf 15637815461) (lf 954849988864278558) (lf 15637815461) (lf 15637815461)) (node (lf 59929625468997) (lf 936836692819181580) (lf 59929625468997) (lf 59929625468997)) (lf 15906726093)) (node (node (lf 711647915559436422) (lf 954873085252239432) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929061900174174208146) (lf 112163608428616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192781) (lf 1071946882005975076) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466033208)) (node (node (lf 83418980840616371454885892) (lf 83570400133144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 954873077803057216) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1062939679261130788) (lf 5973286937) (lf 5973286937)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771900802154638) (lf 100063611633692) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1646665) (lf 7674512142180183867400) (lf 1646665) (lf 1646665)) (lf 15369543845)) (node (node (lf 1006739467) (lf 13087703092) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 918834391085056054) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 882793497424855054) (lf 130306155323589) (lf 130306155323589)) (lf 62129856946281)) (node (node (lf 44533509398537) (lf 837748699420655632) (lf 44533509398537) (lf 44533509398537)) (node (lf 3557072917) (lf 6863008549512073887796) (lf 3557072917) (lf 3557072917)) (node (lf 114912656949392) (lf 855780696961564720) (lf 114912656949392) (lf 114912656949392)) (lf 3195139)) (node (node (lf 1677910023) (lf 10201464856) (lf 1677910023) (lf 1677910023)) (node (lf 102816283967642) (lf 8053981248) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810635) (lf 8560090987698906873904) (lf 1810635) (lf 1810635)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3195253) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 927851479636181020) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 747672308692598792) (lf 114912455614601) (lf 114912455614601)) (lf 15503777959)) (node (node (lf 42333143965709) (lf 1597560) (lf 42333143965709) (lf 42333143965709)) (node (lf 792728653582860428) (lf 12080119860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 43435743043599) (lf 1062937482922655764) (lf 43435743043599) (lf 43435743043599)) (lf 7852679219)) (node (node (lf 97317584773261) (lf 116557896908816) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638307680295) (lf 837769590544482358) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 129753110380600) (lf 134704470204565) (lf 134704470204565)) (lf 3244301)) (node (node (lf 1253401) (lf 900803496411463704) (lf 1253401) (lf 1253401)) (node (lf 1432179320012849182) (lf 950352989393338382) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 778319) (lf 8781587024572645507120) (lf 778319) (lf 778319)) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 1324114369164140578) (lf 954857689606422558) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1663051) (lf 1098953083654176776) (lf 1663051) (lf 1663051)) (lf 7315742795)) (node (node (lf 918828891648401546) (lf 107214866874426) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92484965266054652776169490) (lf 12214796342) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 936862535504150670) (lf 936830091722686484) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443416757)) (node (node (lf 12013707411) (lf 79171280175120) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 900822184887844922) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 1071986464424575084) (lf 1728711) (lf 1728711)) (lf 3522841)) (node (node (lf 972861642219094152) (lf 100067101294620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 127557510103144) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044939574134423608) (lf 1990885) (lf 1990885)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 954862082686615580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 1044951125986181200) (lf 1630279) (lf 1630279)) (lf 7852564549)) (node (node (lf 84122371432581) (lf 109964249595932) (lf 84122371432581) (lf 84122371432581)) (node (lf 127555161342116) (lf 1409088) (lf 127555161342116) (lf 127555161342116)) (node (lf 100344827939109294114947140) (lf 7674584201973245181964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906676909)) (node (node (lf 927828394321764486) (lf 112163273244748) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339638579237) (lf 116561923440716) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 855775199403425830) (lf 53331750363153) (lf 53331750363153)) (lf 8255266875)) (node (node (lf 99516071190661) (lf 819749700382408728) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840811) (lf 927853678659469376) (lf 3959840811) (lf 3959840811)) (node (lf 14564270233) (lf 8560226089090658467876) (lf 14564270233) (lf 14564270233)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3260781) (lf 2483101701) (lf 2483101701)) (node (lf 88521290481808) (lf 927843783054671900) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874309) (lf 792721504474628104) (lf 57729796874309) (lf 57729796874309)) (lf 7047274567)) (node (node (lf 10403029131) (lf 524323) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 100067101835318) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 792711603501269006) (lf 130306155323533) (lf 130306155323533)) (lf 62129856913457)) (node (node (lf 10035389090457605750792) (lf 927820693310242832) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573477) (lf 819754096281436212) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 1062946279820984368) (lf 1990867) (lf 1990867)) (lf 3285391)) (node (node (lf 3691241495) (lf 7379508360984463310872) (lf 3691241495) (lf 3691241495)) (node (lf 3959857181) (lf 116009215262728) (lf 3959857181) (lf 3959857181)) (node (lf 1663131) (lf 936845484885475376) (lf 1663131) (lf 1663131)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 954875276826345500) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906181) (lf 792708304966385672) (lf 128107668906181) (lf 128107668906181)) (lf 66527500755017)) (node (node (lf 9887797112474236461066) (lf 100059853537315) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1062946280693858444) (lf 116560312827956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929465358) (lf 7010501419716539875348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1108019665060905138)) (node (node (lf 114909770817673) (lf 6715425569931664982032) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104703966975552176150) (lf 837769594302578742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 936853186835775550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 954846690329395224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 950357387842568212) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 8781713125362212110384) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 107212047908880) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 10603724830) (lf 12282290311) (lf 12282290311)) (node (lf 13893214411) (lf 8707800026287440527368) (lf 13893214411) (lf 13893214411)) (lf 16040960235)) (node (node (lf 17043571204107) (lf 116553870213155) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816619602099) (lf 113262180548666) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 8707908119275567382548) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 900799096754339856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 102261024358458) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630359) (lf 7674638258362913259556) (lf 1630359) (lf 1630359)) (lf 3408159)) (node (node (lf 2080612379) (lf 11543642140) (lf 2080612379) (lf 2080612379)) (node (lf 46734412128261) (lf 950357388916310052) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1044949469739221048) (lf 1990887) (lf 1990887)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 837769590141796380) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 630578718380752904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443580645)) (node (node (lf 110511187370117) (lf 6442737692) (lf 110511187370117) (lf 110511187370117)) (node (lf 127555161325704) (lf 1409120) (lf 127555161325704) (lf 127555161325704)) (node (lf 100344827939109294114897932) (lf 1044912086343680012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999)) (node (node (lf 26939175854093) (lf 13087211632) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171315) (lf 116562057658446) (lf 7852171315) (lf 7852171315)) (node (lf 114912858317001) (lf 792727003643379754) (lf 114912858317001) (lf 114912858317001)) (lf 1941725)) (node (node (lf 810731505810817156) (lf 98966247473176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115755) (lf 112158239719488) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 936839987327336486) (lf 1007709) (lf 1007709)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 102262634922012) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 882793497022201864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040927463)) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 102266125025338) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 1044913185855307790) (lf 130306960629901) (lf 130306960629901)) (lf 62129722499121)) (node (node (lf 97316511015053) (lf 711647910256951312) (lf 97316511015053) (lf 97316511015053)) (node (lf 134152566751396) (lf 900818886352961588) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632900) (lf 855781796473192498) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795)) (node (node (lf 10268893319) (lf 819738701508034584) (lf 10268893319) (lf 10268893319)) (node (lf 173726729928732) (lf 74773166489608) (lf 173726729928732) (lf 173726729928732)) (node (lf 6510321693) (lf 7231979457584931782704) (lf 6510321693) (lf 6510321693)) (lf 3195197))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 15369347237) (lf 113257214492700) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013001) (lf 801715504221143048) (lf 119311039013001) (lf 119311039013001)) (lf 13282160193960349040712)) (node (node (lf 112709673787531) (lf 918841538581725238) (lf 112709673787531) (lf 112709673787531)) (node (lf 167133284139057) (lf 102266795671606) (lf 167133284139057) (lf 167133284139057)) (node (lf 131405666967751) (lf 792714902036152340) (lf 131405666967751) (lf 131405666967751)) (lf 66528305913909)) (node (node (lf 7674638247921714299016) (lf 819734303461523472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135802505322675) (lf 954863182198341686) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 936856485370658884) (lf 974919) (lf 974919)) (lf 3195157)) (node (node (lf 88520954929301) (lf 10603446300) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356228145) (lf 116009483894820) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 1062947375842525234) (lf 876645) (lf 876645)) (lf 3260741))) (node (node (node (lf 40133852209157) (lf 819738698689306648) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981061849222) (lf 10604118046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197963) (lf 6493893502061884063756) (lf 13893197963) (lf 13893197963)) (lf 15772246187)) (node (node (lf 9961593097067773902854) (lf 10939531328) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 133603213615283) (lf 12483231802) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412361) (lf 765702107344224292) (lf 53331750412361) (lf 53331750412361)) (lf 2023655)) (node (node (lf 15944596496389) (lf 10200776728) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 918836586081779770) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 801730897383931940) (lf 6510288981) (lf 6510288981)) (lf 3522847)) (node (node (lf 3959676955) (lf 524316) (lf 3959676955) (lf 3959676955)) (node (lf 117111747322053) (lf 950357389318963242) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1071984262045827128) (lf 1925315) (lf 1925315)) (lf 3473749))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 12550627467) (lf 786460) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 8781695128555888640080) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143286557491204) (lf 1335324) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815463) (lf 954849988058808350) (lf 15637815463) (lf 15637815463)) (node (lf 59928551710733) (lf 792721504743063564) (lf 59928551710733) (lf 59928551710733)) (lf 13429734148749317144652)) (node (node (lf 113810124972175) (lf 13087146048) (lf 113810124972175) (lf 113810124972175)) (node (lf 6863008549520194945170) (lf 786496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 882795697656070180) (lf 62127843434513) (lf 62127843434513)) (lf 66528305946681)) (node (node (lf 46732801187861) (lf 918817891967795224) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511056563710617616408) (lf 102262635233338) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8120967257) (lf 9002812838871671652388) (lf 8120967257) (lf 8120967257)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 720663361889681550) (lf 954863182198259740) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13893165191) (lf 7674485120582419595272) (lf 13893165191) (lf 13893165191)) (lf 15906676901)) (node (node (lf 13490135177) (lf 13087522846) (lf 13490135177) (lf 13490135177)) (node (lf 10994736881380117200906) (lf 918833291573428276) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713566560397) (lf 792721504877281294) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823)) (node (node (lf 26939175837705) (lf 711647907975233552) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 917600) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 1062942981286101034) (lf 941365585509941392) (lf 941365585509941392)) (lf 16510730430)) (node (node (lf 954862087250813060) (lf 113259898847256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 104466155454634) (lf 116556286296128) (lf 104466155454634) (lf 104466155454634)) (node (lf 614427) (lf 8781587021274110623786) (lf 614427) (lf 614427)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 7516717084) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 1098966279136378888) (lf 128106595147973) (lf 128106595147973)) (lf 16040911047)) (node (node (lf 1155085) (lf 1597536) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 11543707760) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 87970862792724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488242360368)) (node (node (lf 114909770817679) (lf 102264245534736) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638441930803) (lf 98964100087860) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 107762877497400) (lf 134704738771093) (lf 134704738771093)) (lf 3326217)) (node (node (lf 12282224791) (lf 83570400428056) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 116009215295500) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 8781532981377116962864) (lf 1810645) (lf 1810645)) (lf 3244351))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 8053850140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262138234951729288) (lf 1044909887320424456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227)) (node (node (lf 774698310208405636) (lf 102265520652346) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 801722101290909716) (lf 131405532717199) (lf 131405532717199)) (lf 16443662517)) (node (node (lf 3422724115) (lf 900799095143661584) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 918834387058524214) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777863) (lf 1098992669026058320) (lf 1777863) (lf 1777863)) (lf 3424537)) (node (node (lf 720660063086346376) (lf 86868935032860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 14161281080) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8781713126461723738162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 837768490630152220) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 950373882396278832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852630117)) (node (node (lf 10268778631) (lf 107214597963804) (lf 10268778631) (lf 10268778631)) (node (lf 15637717129) (lf 12081004596) (lf 15637717129) (lf 15637717129)) (node (lf 51132458639373) (lf 1044923083876270092) (lf 51132458639373) (lf 51132458639373)) (lf 15906726061)) (node (node (lf 7600770206283894702214) (lf 109964249923656) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 116561655005256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 1098968479770247204) (lf 53331750395921) (lf 53331750395921)) (lf 13872496543862660726840)) (node (node (lf 99516071190675) (lf 83570937004056) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341811) (lf 109957605818432) (lf 4228341811) (lf 4228341811)) (node (lf 8120901657) (lf 1071946878650089508) (lf 8120901657) (lf 8120901657)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 102258876825628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259987013) (lf 738678308946083848) (lf 57729259987013) (lf 57729259987013)) (lf 9003074085041038983332)) (node (node (lf 2885787659) (lf 12215148598) (lf 2885787659) (lf 2885787659)) (node (lf 129204227498123) (lf 954863188104085558) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912724033677) (lf 936836692953399310) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946257)) (node (node (lf 10035389073414974177288) (lf 79169132396560) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852171301) (lf 819754092523339828) (lf 7852171301) (lf 7852171301)) (node (lf 696403) (lf 882802294725836848) (lf 696403) (lf 696403)) (lf 3219847)) (node (node (lf 3691192343) (lf 10201530392) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 918844281589432392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 8707664940288851722288) (lf 1810587) (lf 1810587)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3228021) (lf 11074117765) (lf 11074117765)) (node (lf 1315079680977813508) (lf 954873077803057180) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 119311039013061) (lf 7674593206973476683784) (lf 119311039013061) (lf 119311039013061)) (lf 9076870068535266164902)) (node (node (lf 9887580933094851559428) (lf 107214463828020) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062946280693907620) (lf 109963242962996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028197523471) (lf 1098966279941685268) (lf 61028197523471) (lf 61028197523471)) (lf 16577896691)) (node (node (lf 114909770817677) (lf 9664462864) (lf 114909770817677) (lf 114909770817677)) (node (lf 93694038668630720082395158) (lf 7527109351664846848054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 130852622024760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260685)) (node (node (lf 31337759301641) (lf 918817894384107544) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911309471) (lf 116009215361044) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 9002947953457562779696) (lf 778271) (lf 778271)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 13086752803) (lf 11208351879) (lf 11208351879)) (node (lf 1324114368157466630) (lf 98966650126366) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302231115) (lf 7674701293364533772296) (lf 5302231115) (lf 5302231115)) (lf 7315742763)) (node (node (lf 918828891447050372) (lf 109955995140131) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319406406334308386) (lf 12482773050) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416656526) (lf 1044916484390191124) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1103514964915290292)) (node (node (lf 10403111059) (lf 79172353916944) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220062870) (lf 918836583665762362) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 7674611236765148987428) (lf 2023635) (lf 2023635)) (lf 3391773)) (node (node (lf 972865490711134344) (lf 109962706092060) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 129756533358700) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1062953972912341048) (lf 1876163) (lf 1876163)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 98962489376796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 5239505895649074839560) (lf 5302198343) (lf 5302198343)) (lf 7852564517)) (node (node (lf 9731907717) (lf 112163272884252) (lf 9731907717) (lf 9731907717)) (node (lf 1044931881714614408) (lf 13423181896) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 100344237589254090412032012) (lf 792710503989641228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307497500845)) (node (node (lf 927828394254614662) (lf 116561319755860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579221) (lf 13690994764) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 936839992696242214) (lf 62127843385361) (lf 62127843385361)) (lf 1702428286762434618)) (node (node (lf 117108257235077) (lf 954857689203769368) (lf 117108257235077) (lf 117108257235077)) (node (lf 8254873651) (lf 954875276826345536) (lf 8254873651) (lf 8254873651)) (node (lf 119311240331416) (lf 8707800041680603316260) (lf 119311240331416) (lf 119311240331416)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 10805821592) (lf 954865381221548060) (lf 10805821592) (lf 10805821592)) (node (lf 44535120437257) (lf 801728703729385480) (lf 44535120437257) (lf 44535120437257)) (lf 7047274535)) (node (node (lf 11476770955) (lf 1335360) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 918836590108311610) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 7674638246268285353998) (lf 130306960629957) (lf 130306960629957)) (lf 62129856716849)) (node (node (lf 10035389090457605734408) (lf 79171279880208) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322573461) (lf 837768491032854580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 1071953479075741744) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 3691175943) (lf 810731503863889944) (lf 3691175943) (lf 3691175943)) (node (lf 4362510365) (lf 950352988990685192) (lf 4362510365) (lf 4362510365)) (node (lf 120960373571738) (lf 1044931877552980016) (lf 120960373571738) (lf 120960373571738)) (lf 3211577))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 112156629106716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502109321) (lf 7231916385199915925512) (lf 119310502109321) (lf 119310502109321)) (lf 66528037642341)) (node (node (lf 9887797112474035109892) (lf 100066497396790) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1450033) (lf 12080382004) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 7674584206371291693076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157)) (node (node (lf 114910844690577) (lf 6862999522521609830416) (lf 114910844690577) (lf 114910844690577)) (node (lf 93696104730989123407757334) (lf 900819985864589366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 1044939577892864062) (lf 729159) (lf 729159)) (lf 3457297)) (node (node (lf 10330573028832560988180) (lf 954846691940007960) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015844192414) (lf 116008409301012) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457348688) (lf 855781789896474674) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 900827137522073616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 109961766567966) (lf 15503646887) (lf 15503646887)) (node (lf 15772262603) (lf 8781587002582412951560) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 43431850270731) (lf 116559171977280) (lf 43431850270731) (lf 43431850270731)) (node (lf 100617462112403) (lf 116560715481146) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523156041) (lf 8781695095570539806740) (lf 44535523156041) (lf 44535523156041)) (lf 7986798647)) (node (node (lf 1220629) (lf 918813495263854608) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 102262098100282) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023575) (lf 8560081973902582349860) (lf 2023575) (lf 2023575)) (lf 3440927)) (node (node (lf 3959660571) (lf 12080021532) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 1044951123033391140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1062963868517138488) (lf 1892547) (lf 1892547)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 100059853537308) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 7674476113383164837896) (lf 13893181639) (lf 13893181639)) (lf 15638241477)) (node (node (lf 13490004101) (lf 10939531292) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 1409136) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8560226075896518934540) (lf 114912724082885) (lf 114912724082885)) (lf 62129856929871)) (node (node (lf 44531361898509) (lf 83572547584016) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 13825212494) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 801734202898137130) (lf 114912858316945) (lf 114912858316945)) (lf 16376496348)) (node (node (lf 954846693886673028) (lf 100065759117336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 113256140750912) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 936842186350592042) (lf 761883) (lf 761883)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 112155286831132) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 936836692550746120) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577798375)) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 102266125090874) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 8560226076996030562318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129454063665)) (node (node (lf 114908697059469) (lf 11543904272) (lf 114908697059469) (lf 114908697059469)) (node (lf 134152566751380) (lf 918833285130879028) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762089264516544363790356) (lf 936846589766008882) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3547567)) (node (node (lf 12282175639) (lf 819738703118647320) (lf 12282175639) (lf 12282175639)) (node (lf 173727132581916) (lf 936823494854443016) (lf 173727132581916) (lf 173727132581916)) (node (lf 6241820749) (lf 7674701315354766327856) (lf 6241820749) (lf 6241820749)) (lf 3244349))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (node (lf 12148056197) (lf 116554675683356) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035209) (lf 7674647250169005228040) (lf 128107132035209) (lf 128107132035209)) (lf 13282196222757368004680)) (node (node (lf 112711552835723) (lf 100066497658934) (lf 112711552835723) (lf 112711552835723)) (node (lf 167133284016144) (lf 12214337590) (lf 167133284016144) (lf 167133284016144)) (node (lf 114912858267791) (lf 7674638249566820237332) (lf 114912858267791) (lf 114912858267791)) (lf 13724918087124272316468)) (node (node (lf 7674638256168252850316) (lf 837748699823554576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 100062001102902) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 1062957274937262148) (lf 581655) (lf 581655)) (lf 3277077)) (node (node (lf 84122774184073) (lf 86865713807388) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543153) (lf 116009618112550) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 1071954575231483954) (lf 876647) (lf 876647)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 819738699561877528) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 10604183582) (lf 11879637157) (lf 11879637157)) (node (lf 15772246155) (lf 639588116658765836) (lf 15772246155) (lf 15772246155)) (lf 1071986469458493610)) (node (node (lf 87420906365067) (lf 13087014976) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602810945683) (lf 13422362688) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843434569) (lf 792723705108496420) (lf 62127843434569) (lf 62127843434569)) (lf 2023607)) (node (node (lf 29139004497941) (lf 810731499300290584) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 918836586618650682) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 7010564478907416199204) (lf 5973385289) (lf 5973385289)) (lf 3178789)) (node (node (lf 10671579283) (lf 13422362652) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 116009885696042) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1071986461069115448) (lf 1925283) (lf 1925283)) (lf 3539285))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 837756402512576650) (lf 917532) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311429) (lf 1062965521945559082) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 8781713142954398154832) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205143287027277830) (lf 548892) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637733513) (lf 86867861569566) (lf 15637733513) (lf 15637733513)) (node (lf 59928820162629) (lf 87970325921804) (lf 59928820162629) (lf 59928820162629)) (lf 1639370194860933196)) (node (node (lf 113810124955787) (lf 13087211584) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 917568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 936838893184614436) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543863466164312)) (node (node (lf 83417800140907063963435012) (lf 954846689523630104) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308769138242404404) (lf 918844280247222336) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510288921) (lf 855774093315080228) (lf 6510288921) (lf 6510288921)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 855771900802187414) (lf 100062001020956) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15503777927) (lf 720657313366704136) (lf 15503777927) (lf 15503777927)) (lf 16443547845)) (node (node (lf 7379382255801213173892) (lf 1597612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 98967590010932) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871693) (lf 87970460139534) (lf 130305886871693) (lf 130305886871693)) (lf 16040911055)) (node (node (lf 44531361882121) (lf 9663905808) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 983136) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912791199888) (lf 801737501433020464) (lf 114912791199888) (lf 114912791199888)) (lf 3162371)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 7516979264) (lf 104466155454618) (lf 104466155454618)) (node (lf 104576584825608356753915930) (lf 801737494453698608) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195187))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 8053587996) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 738665109437841416) (lf 110514274869385) (lf 110514274869385)) (lf 16040911015)) (node (node (lf 42333143932939) (lf 1597552) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 100067638165556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 936836693356052500) (lf 1695823) (lf 1695823)) (lf 13577312604388730732592)) (node (node (lf 114910844559503) (lf 9664200720) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796967) (lf 900818889574252596) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 114359947362360) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 12282159239) (lf 83570937298968) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148511) (lf 950352989259120652) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 8560226095687728234544) (lf 1810637) (lf 1810637)) (lf 3277119))) (node (node (node (lf 11208302727) (lf 3244411) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 8053981212) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 1062924286098341896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976939)) (node (node (lf 918813498284261508) (lf 918841538850160698) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32439284441139) (lf 12214599734) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 7010564470111323176980) (lf 131405532684431) (lf 131405532684431)) (lf 16443547861)) (node (node (lf 10134659219) (lf 918813493921579024) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 954863184077553718) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023641) (lf 1062977066146562152) (lf 2023641) (lf 2023641)) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 1409052) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 116011631378500) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 882809985133166648) (lf 1892581) (lf 1892581)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 98960341893148) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 950363986925699122) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693637)) (node (node (lf 110511187370119) (lf 10939269148) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637815433) (lf 12215222326) (lf 15637815433) (lf 15637815433)) (node (lf 59928551661581) (lf 1062937482385784844) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029)) (node (node (lf 927820697673220230) (lf 954875284275494988) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 13422559304) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 765703206855852070) (lf 62127843418129) (lf 62127843418129)) (lf 13872496542763149099064)) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341803) (lf 109958679560256) (lf 4228341803) (lf 4228341803)) (node (lf 14564368585) (lf 1098968476816965668) (lf 14564368585) (lf 14564368585)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 900822184887795740) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874311) (lf 747685508200841224) (lf 57729796874311) (lf 57729796874311)) (lf 1892455)) (node (node (lf 2885804043) (lf 13087719478) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 100067101638710) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960662733) (lf 7674584203072756809742) (lf 130306960662733) (lf 130306960662733)) (lf 62129856946225)) (node (node (lf 82209907429028706310520840) (lf 900799095143366672) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7852171285) (lf 7527091336166825705524) (lf 7852171285) (lf 7852171285)) (node (lf 1745107) (lf 936845490254381104) (lf 1745107) (lf 1745107)) (lf 3252619)) (node (node (lf 2080563219) (lf 6715425574329711493144) (lf 2080563219) (lf 2080563219)) (node (lf 4362559541) (lf 954873078608461896) (lf 4362559541) (lf 4362559541)) (node (lf 1728715) (lf 8781451916583824146480) (lf 1728715) (lf 1728715)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 1315106070263537698) (lf 109957605818396) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 128107132035269) (lf 765686707202113544) (lf 128107132035269) (lf 128107132035269)) (lf 1908841)) (node (node (lf 81000833945388945089052676) (lf 918841538447507508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 112162266251316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929465414) (lf 6567779561946705330196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515)) (node (node (lf 114910844559501) (lf 9664593936) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 7822257256844736544822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 134151156957240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293453)) (node (node (lf 31337759285257) (lf 918817894920978456) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325111) (lf 950349691261059092) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 8707908134668730171440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 100066161770526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181279307) (lf 7674728314962298044424) (lf 7181279307) (lf 7181279307)) (lf 7449960491)) (node (node (lf 918828891648401540) (lf 109964249595968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031301390908245950482) (lf 109963645616186) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071971074416623758) (lf 1098959680723943444) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023543)) (node (node (lf 12013723795) (lf 79172890787856) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 927843783054721082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 7010555471708161441828) (lf 1728663) (lf 1728663)) (lf 3440925)) (node (node (lf 972865490711117960) (lf 116559775957020) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412161093) (lf 950352990869733412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1071961172301299768) (lf 1876131) (lf 1876131)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 98963563118620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 720652915320127496) (lf 6912860231) (lf 6912860231)) (lf 6778560549)) (node (node (lf 110510650499205) (lf 116559171977244) (lf 110510650499205) (lf 110510650499205)) (node (lf 127554490237064) (lf 13691617356) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827885064449117683724) (lf 7674638245168773726220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906480301)) (node (node (lf 1187857) (lf 13087146080) (lf 1187857) (lf 1187857)) (node (lf 3557187621) (lf 13691125836) (lf 3557187621) (lf 3557187621)) (node (lf 62128917192721) (lf 1062940782262845478) (lf 62128917192721) (lf 62128917192721)) (lf 2007277)) (node (node (lf 117110136316053) (lf 94568201453592) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959775259) (lf 112156629106752) (lf 3959775259) (lf 3959775259)) (node (lf 761939) (lf 8781587017975575740452) (lf 761939) (lf 761939)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 10805821584) (lf 102261024309276) (lf 10805821584) (lf 10805821584)) (node (lf 57729259970569) (lf 87970057486344) (lf 57729259970569) (lf 57729259970569)) (lf 7449927719)) (node (node (lf 13624254603) (lf 548928) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 954865387127341114) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 855761998687174670) (lf 121509793800333) (lf 121509793800333)) (lf 62129722695761)) (node (node (lf 79724190736521) (lf 79172353622032) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 837768493180338228) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1098975076840013872) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 10268893331) (lf 819738699360550936) (lf 10268893331) (lf 10268893331)) (node (lf 1423172670513905692) (lf 74772361183240) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510321749) (lf 1062946276330897456) (lf 6510321749) (lf 6510321749)) (lf 3277113))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 112157702848540) (lf 12148121765) (lf 12148121765)) (node (lf 128106595131529) (lf 7674638242969750470664) (lf 128106595131529) (lf 128106595131529)) (lf 66528037642313)) (node (node (lf 9887797112474236461060) (lf 107214598045750) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 62126769446929) (lf 12080513076) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405666967755) (lf 9002749779680795328532) (lf 131405666967755) (lf 131405666967755)) (lf 66528306159701)) (node (node (lf 6493974569610265067656) (lf 810727102059282448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015642841255) (lf 918834384642506806) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1062953976402378814) (lf 974937) (lf 974937)) (lf 3522833)) (node (node (lf 10330573028832560988168) (lf 83570400690200) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592313) (lf 1044951121959649300) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457315920) (lf 936846584397103154) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205))) (node (node (node (lf 1122313) (lf 107212048302096) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 116558836432926) (lf 15503515783) (lf 15503515783)) (node (lf 13758980235) (lf 9002947931467330224136) (lf 13758980235) (lf 13758980235)) (lf 16040943819)) (node (node (lf 17043571204103) (lf 116553870237760) (lf 17043571204103) (lf 17043571204103)) (node (lf 133602945179827) (lf 12483035194) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412365) (lf 8781713109969049321492) (lf 53331750412365) (lf 53331750412365)) (lf 2023667)) (node (node (lf 15944596496403) (lf 79172891050000) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 102262634971194) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108004269683425430) (lf 8707655926492527198244) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3473695)) (node (node (lf 2080595987) (lf 12214255644) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115941660810297348) (lf 950352991003951142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1071971067906097208) (lf 1892515) (lf 1892515)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 105014166282391) (lf 900819985864507420) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503794375) (lf 720654014831771656) (lf 15503794375) (lf 15503794375)) (lf 15638241445)) (node (node (lf 10268844169) (lf 6442999836) (lf 10268844169) (lf 10268844169)) (node (lf 1342104577679573002) (lf 1409144) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306155323595) (lf 8707800028486463782924) (lf 130306155323595) (lf 130306155323595)) (lf 62129856897103)) (node (node (lf 26939175854089) (lf 7526956208386795044880) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639461) (lf 14227865684) (lf 3825639461) (lf 3825639461)) (node (lf 114912858284177) (lf 93469226237994) (lf 114912858284177) (lf 114912858284177)) (lf 2023663)) (node (node (lf 954862087250813074) (lf 102264782405656) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276699) (lf 113257214492736) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007699) (lf 1062942977796014122) (lf 1007699) (lf 1007699)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 113254932676636) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 1044923083607834632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257863)) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 109962706485320) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 8707800029585975410702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13577312605488510992464)) (node (node (lf 88520417992841) (lf 94567664648208) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098977826827436180) (lf 954862082686713908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 1062947379332612146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178761)) (node (node (lf 10671546515) (lf 837753101628162072) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 950373879711924232) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 7674728336952530599984) (lf 6241820701) (lf 6241820701)) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 15369412773) (lf 116555749425180) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443769540) (lf 855758700152291336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257865)) (node (node (lf 95117487743109) (lf 107214598307894) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155863667154960) (lf 109963377180726) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 131405666967695) (lf 8560081965106489327636) (lf 131405666967695) (lf 131405666967695)) (lf 13724904574675183108148)) (node (node (lf 7674638256168252850312) (lf 7527109330774125920272) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418983) (lf 100063611715638) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 1044949473497514064) (lf 974871) (lf 974871)) (lf 3293461)) (node (node (lf 88520954912905) (lf 918821190502694940) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 116009886548010) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 1098976173398360114) (lf 942183) (lf 942183)) (lf 3342661))) (node (node (node (lf 9739988966106397196292) (lf 900827138058944536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 7822239229252087496734) (lf 11208532105) (lf 11208532105)) (node (lf 8634004080183119200394) (lf 7674485122781442850828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613)) (node (node (lf 113809185431691) (lf 7516717091) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619585683) (lf 13690830912) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523123217) (lf 801730904363253796) (lf 44535523123217) (lf 44535523123217)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 819738698689249304) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 927843785336537146) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 7674647265562168016932) (lf 8120901717) (lf 8120901717)) (lf 3195173)) (node (node (lf 10671579275) (lf 13690830876) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 950363986388828202) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 8560226106682844512324) (lf 1990851) (lf 1990851)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21461878549109b31dc424c32318c515261218e0d02d601445df827907d616d42a481a284f3180401582790c0200ac37f882d838e0db23edc02105520c2a3d5c2430c521b3c132801306111ea630182a1183a19b41648c728f4f0c846314603815a0a7a005cc630c0630ac190800a8ebf1e2c399c8650f29002e13e800a8e5719d415945e38e661eaa234c209015a0edc14f80379cfe1ee2005cc4d047a180c61587a918c61d7c639803718a2002c016804d00aa307463784c5041202b4307848f154a3a1406a8c5d0e8e05941a383930e521e94175400b801631dc01b8c510c52313411e860318561ea4631824304ca0a2c1998c7118ba18d40b28347072620b201bc00b18ee1d7c3148c4d047a180c61587a918c6090c3ed826505160ccc6388c5d02ca0d1c42480a9017602d46128c1d00be00dc234878b0e5a1cac3d3800d0bc60bba424cc2b18ba059431a823d055e0e2c416c2eb0f4e1cb43c5826a8fb731cc0268055183a31bc262848f152d1d7e00587378e2e31da005cc4d105a002c1458c70819f39fc3a3400b98c61c0c3038603185618d4067865d0856212437088510e6e1d7c42787330fb6213439787bd0e9619640058e951d2231ba74ac3e700aa18ac2064e918c0630ac215884918c61c0c36a8bbf07da2c8c2e285528017180c6158481001631bc1f1803f07f1002e3d48c63069231b43018c2b1d22002c6394e918d563a1e3918c74909314dc29c8c6f0e930f9c02a862b081d033e3d48c630e06181c3018c2b104a1cb43a4875b0f7620bc42586e10dba14dc29c85e118de0f9c02a862b08221204005868718e5002e24084b9183a08241de8209006e318c1bb81870016033c08b82e2905b313411e860318561ea4631828b18e2181c3818635109214dc29c8c6f07ce0154315840f0856197441187290f1211a402f882d18491a06333868090930a2c6268c710c6a318c381823d10921ca43c4826a905b20b461e48498c0e21243704e7f90c61e4a416c14305c5180e3d4824300a2180c639862504ca0a2c1878331066e31c462e8c770c0e20b2708c78b10ca1e9a301ce870c0520b636582411cfe318a301c82d183a01443d48c6304860994301861f0c5209f46388c77189a3844628832318ee1c0c74880e51d27052c61e4e918c6a00840588c251cde1e243948849034614dc3704e118f52090c708882d183a02d4159482d905a3a1e631830f06620cdc62e8c7704821b2c3068e7f84fa0a2c6268c71068e1c0c36e88490e521e243d28469000e0bba416c0c500a21ea4631824304ca18ac3148c6f18ee123c33f8323154a13162e384c48f530b1416182b718e63074628866d015a39fc4168c6f0c563a1c13e828b189a318c63886351d2230ac3d481a30c0a0f9c29b854b18ee0c8c38186e110962134396872f104a20c432e86870856120420647a9847e058c0b58c5d07260d1c152879710a60c443d482ea9d23318c60e8e8f84120c844fa4e8b844208c2743c82d18de18ac1628c730586307415b8c511cfe02b4336830f1d0e30ac7448c5d066631dc3068c2b006e0824056866d177e3a2c746c68701aa20d43a7c80b0e9d3a2e1f38481081a10442c785c50aa13a2601b820907ce02b411f839302ca0a943c987290e8e1d6406a818b090214dc2084e87861e19b411f8331066e318c62e8c770726183436582a50f261e5c394872f0f7221243d483b90dba0de41764e8580760f8c1988333185631dc104853901aa0fe4741c74b0fb3214c3ec482d858630741628c73091e183c15b8c510cda3a0c394882d0d0d3a0e6398c1d015a19b411f8e818f260a8a73fc0ad0cda08fc1218013005a0154130805118de30ac1f1860f091e082406a87470e961ca439787930fb20a941fc838b072614e462e8c771cfb1b3c1854e7b906239e642987809cef184401e82549ceb0c8c63b481d8e5e20742f24e738cf20aca738c79310c620b2737c23f00be09b2736c7531cd721ac3b84e698c763892089c61d0cc5044608880190225399e36783330dd93996624832b1855398e02e863504d9398614c82910c3e198a72fc0c10b69397605d86750569396e1ef885910b61f3272cc8450fc9114e22984450aed395e33c86a89cab0e7418685f90569394e72986bd0d7637e2729cdb50d6e36da728ce29045a393e0ff802a88d318d4137446388d215942314e4d87ce152c31384109c9719dc2da4e498b2607aa723c59303d939164078e4390d21fda720c1ff018538fe2df853d0ff308343fc876f90b61dba71ec5bb041a174471dc76d10d2203a71cc47b09e11fbe1218245052d1cee39d87ee9c6f065c0f54e35883a11cc28d84ea9c6710742774e31986e30bc1a38c349c5f19e415a4e2d8ee221ac3b041ef8cf616d20f2c1ef0ad20792715c6310cde1a82714c1bf03fa08b2713c6a5021d389630d86629c471a2c3488600957327c41d88ab89c430b5c28780cb0261387e2e681f31665387634686930c01386e100822685cf0b9c1a84b458b1a0dec3854b33878a386a4e3c5c90af616dc2e949bd937a2ccc5af8373168926f64e389bd06e226d2599c37d06ee2cca70dc1b3042538662dc850d0929385e63a8c730d5e315a70ac5c90a2e161c2eb4e138b0e173a05bc0b3016e16d2708c5fd0bd201441324e0f847e0e3c1504e0d82d60c22705c23b04a1) (ReplayFast.packedGroup 6 0x8ec18f872d06ae1e543be88630f261d44151829f0cde0e2c63a86470d5209ec263805901f6083c1ea47958016312411d8e748e5b002c624823b18da0e3c14f87970f26214c43187810e5a093c60e8611058e31ca1afc16318a2318c0058c491d0a0d7c612831f0bb7017c11d85db04da17642ee824f1da63a022edc23b0f121e2c43188650efa1e5412785db1d013a160058c49047631b41a4831f1db6218c3be8e75849e3acc126861118ee3a14639435f86be30f23dfc06b0aed1d7641c87be8e5305ac19a8e7c8317058c6288c630016312411d8665031630741638c730c220c7c3948c4d049e1df443187890f2609c4636875d18ea3a04612813b187a088473a4e81815e0a8a73ac6a502211d7631b8e9e84e30d24138472998c6002c624818b183a0c7c1638c730c22058c628823b049e19940058c4904761df443187930e520a941c586e08e531e0442987bd18c6002c624831f0be209240578c2500da09ec1ab8c6d07ae3a82370c6650016312411d82a5071e1b84636418b8cca058c6288c630016312411d8039015a0c7c0c58eb08dc30d5c75d435f82863a2a0c5c7290ef9058e63182490016312411d82bb057231cc60e831f0c2200e412a87810f06214c41c88310eba3b841af8c2b04121b84208830d0042004c0148163056a062c2f486650a6e1a1c3eec481091e39d2370c2090016312411d86110072318c18f82550f0620e4427878110a61d2c12485eb0bf217fc36486cf056a31dc00880a90dbe3a0406a441186860ae460e8c2b0412002c624823b057631cc308803918c60c7c12a878110a61d2c3be88630f1209243708011004a02a415687db01aa0d04240848f18de189c208840d0c021504317841f08ce19047738c4c8dc30ae460e8c2b04120aec6398249056a38bc2f485f10cca31d40058c490476184401c8c63063e09543c088530f7a20c45df83bd0d0e21241eb848f18e231b4637835906b6150e229866286bf318c0058c4904760aec63986110572307401c831f04aa3b843c0885310620924771833518ee3b941af43f984920d5c1868e550be6006413d435f82d6002c624823b0c2200e4631831f04aa1e1440587dd0f0620e4427878110a620c43be88630f1209245df819d0a6e0fe437086df18de1c0c36485e10bbe0f9c2a18c71061a1a1c30e8343090210342228ee7189a0d741af85769dcf08ec1354ee580163124308801100a631bc24786870cca0ad2771c16b057631cc15c8c1d1dc2002c624823b0c2200e4631831f04aa1e0c41c884f04920c2c73e85f90d9231dc36f85370342004415a4ee18016312411d86110072318c18f82550f02214c3de838b073a31b41eb83b89dbf02ec1594edd8572307410483ba9db71e243c982709db3199c3434ed78c22382a1fcc3e3091e0fe276ac00f1d2f3a5c0854ed39cfe1df2768c80b0fb93b3e3de83b89d9b21443be44bb894e12ec2da4ecb883e119a764c04b03350a8605a82ae84e30e3c150829f0bba00141384ec78cda1a1a762c63d0c01212635588489d8710840154ec1815a035275fc3e30a720fda75ec6a9041e131c07d4ebb849217c42fc827b00360c32707c66f1c1d3ae63bf873905b53ade1248019004209ec2f9830c9d0b18840058c49005a010401e803918de30ac60e83e70a963a12759c23b0c2a0cb41274e658c6e19bc74f48498cce1a0a3c6c0ab023603320c4c53903111cb6056800b189231b411d872d071e0a7a396c77d0016312401c823b049a1e3462687950e5a1e2c3be800b189200e4636830f0016312411d884918ee382c2ec826b06860d2c62e82490d9e38347324ead8b1e15da3c6c77d0016312401c82451d5a31c4320878d18ba3acc7054eb580a6152c0d14eb38016312430886150c2e31cc63b8c6f0d9e0f9c70e4eb180163124757c23b04991e363be800b189200e411d878d04993ab63be800b189200e4755c60b1c1539360298e4c9d5319bc7434ea78d720b6a413c853104d3a96102820300553a8e036827a9d430e3c1dc4e9f847e1e243c9826d000a0a8a74ec3dd05b51c9e43588548a931c9c006400b8016315c63183dd0a922a4a74dc11b05b1152663182570016315c1ee854915953a6642987bc9d2f088461e484b909621944124e9187ce3a1625c8410896b163c2a844a3896a128c2da47a590c61e923b5c1d70e7b1cf43b54e81890214dc29c8e75882231ba552c06f0aed21361f38410906f01cc2bb47a79072213a39cc8650f411ca63948e808a93152442647378e7220da2a4c54902d61e9c61545498a921cdc1c58aa490a3218c3c44549861e090c11f824118a23174631885104b60c841918c2b18ee05ac73e86cf05520aac1ce83a30a912146631830f04861e9c615805104ca18a473a47378e6e213662e878d8622318a397c72f0f191ea61f4806f09ce19142144737861e090c3d38c2b00a21cdc132862910991e7e33682a08e6f318c3d38c2b061e090c39b8e0d0d9e39d239bc79f06461cda3cfc85118a21ea43ca872d0f161e4c39487d50f3e0d0c3d38c2b18e6096c0058c5706460f7463b82db0d72385c638863b050231347128e6704d209ac21585370a96000400485d907ee31ba552c30f04862a92428c7a7185605ac187824310a22a9673e884c90a3096c1ce83a305520aac42886cf10992a5e3c488630f3d)) (q (ReplayFast.packedGroup 6 0x39d60828e34903f02dc01548158ab610fa3fbc7b70bca20e440f47798b761de23e7c7cb0f9e21ac40b8771102a1fdc1094e658ef206a440c82130ef71f4c3bd47af90b61eba70bc5bb0b0e1de463bc1d518eb2044639c85b0ec931be3e587cf10d6205c3b88815042616742e947b58f6a1dc2636c5870b9207ec427821298a3137c35446d38a661b4a626c3d10e4930ae08284ea984b14bc2a84c1d87f615325e0cd4307ba34aa5dfc0c502ad2ef6297854c90a7205c40a484f9c5a075241fc1a90ea120c634d86c48fef15642e947dd85e60e923e3c2f3074d1ed6435880c8f330714113479583fe03f411247298b0214b43944793902a205c3e7478985e60da23c0c3cd038a386a3bcc5870ba51db620e84668ed3391429f47518b9a0f0c0fd82128e7314b42bd853f0e5b39144e347298a7e07543fb88690ec51c160de81e88dc3205c3bc46dd877e084a344c8690ed919ae3858649902a205c42f45e18ee221ac3e544bb837a1bf41b444a78372386a248c1ff044d09460208250890b170c1fd854e88230e0c2c681d6872302d473942a58c9619242bb418b8bf217f40b8830a82c7217c07dc8170ed103a607d800b01d20a4207dc0fb03161df4431879301d209240058c4904760a9463683571d763adc1c882b5184a058c6284391849a0a6a152c2a518a203a41c8834303161df443187930492002c624823b071e0a7c14d80af049a30921c8c0e918ae0a946288c6307b6062c3be88630f860e3c1e442a598c603a462b83db0722309415280b5183a046c0c583f985420b62152c0fb01d2315c1248e2f056a19d4152439181f603a462b82490176397471782a59c2e3ae40c542a18e721dfa126c6411d45062e631800b18920c7c3ca40fb8716318c0058c49063e03a462b83dd0f2a1e044298ece81d3318c0058c49063e002c62480e9183a00e40c5823b01f60e2c1ce8c51049a02b43be88630f263aa415240fb8f2a1df4431878901f60a8462840fb831603ec124800b189208ec15782b1004202ec2fc830d07f230941a18c4d00be09a2150c18b0f2a1df443187930016312407d823b05c630f40a18c2502c70d7c74340eb817e16d2074c24901f603ac1508c5101d204ec07d82e281df18ec14b40e981d231cc07581630f2a1df44318793031603ec124800b189208ec61280af0bb631341ab86e106be31d4323827b0d52006c039830d09d617ac253869881d303ac0b187950efa218c3c9800b189208ec33680e901520a8a074c0fb01de062c074866d01d6058c3ca877d10c61e4c0058c4904763a02077c66d0016312430880eb02c61e543c088531062120434340eb831603ec631800b189208ec1c5839d18a20c7c3ca877d10c61e4c0758c730cda0a940578c2502760b8a074c0e9184903ae5df818b073e12ec07d80ea81d304ec76a80e881d73a4c075801101dd0e263e388390f310c9e74c878084ab318c005831f1891062e63680fb18c60f5c549416398c6002c6248325064e30ac1058c7681f703ec63182490016312411d8bbf063e058c62882bb057231cc60e8611007209543c0885310621ef40c58c750cce21243438c710902123c63783e70c3a0e441c58485077a082461e8c2b02d6014c0ed87dd0822065c1c4448598c62efc1eb8c6d0e4210440dc835907a9104630e83e708a61024206859100a607aa1c8c00b1892058c62882bb18e618440c58c750476318c18f82b9183a00e412a878110a620c44248c710cce1a1c2478c6f0c3a0f9c24087bd01f609245df8edd077230ac1eb816b00a631b461e87dd081a0e740ed819708a60e26368830a84170924394418b98c6058c628800b189208ec18f82bb18e6184415c8c1d007209543c088530f7a03ec0e582d50cf2082c1c48c7708220e7463683d703150e260058c490476318c18f8611007209543c088530f7a20c43bf88650f6a1a0c3438491090a1a6c631800b18920c7c5e08bbd0e4631b41eb83bd077207d41c885a7100e21a441f86c50e060e22105c16318a219e434d8c630016312411d831f057631cc30882b9183a00e412a87831072213c3c088530f7a20c416a8bc1177a1784334866b0e4631b41eb872d18ee0ef41dc86dd0dbe07d410582090e061c142d38807100a21a4435883f0fea1b1429e848f0d111cb60b18c51057631cc15c8c1d18c6002c624823b063e184401c82550f02214c3de818a88231b3c0b18c5104920ad401087db061a0cd4208418b8d9e318c0058c49063e09241de83b904120e2c61582b5066a1f6a0b1cc630016312418f8163189a1e543be88631cca31d46318163189a1c8c742416398c6002c624831f04760b843ca877d10c61e4c0b18647031631d4612835f8cde3a020b1c0fb0396318c0058c49063e1e543bf88650f6a058c3be88630ea21e4c124827b00b201b4612835f18da02bc0058c4904760a7c151838b0cca19bc1ea8ebd18e90d7e05783bf0e59058e631800b18920c7c1a18357070a0f5c63640fb8492058c628835f189a03ec03682e11cea062c13d4e7586be31340b18c5118c6002c624835718da0c7c1eb838f15960bcc576418b80da318c0058c49063e1e543be88630f2617cc13a864718ea19bc7078c6d0316008474b418b8492002c624823b061a0e2c15280a91d2d03ee612816318a202bc1af8c4d0316318c124800b1892) (ReplayFast.packedGroup 6 0x1c1a7c6cf8102c63c527c5c02103353e2605d8e729f0f157438181d69e471b547914f859c96139423f4f1586f63c527c1c41d09d53e060d6837b03ad3dfe20a84d09efb01242054ee38cae3b8a7bdc4750b69216e0e3885a9ef306a40f982109eef391429d4f758b76174c0f9880d1cd608427b9c53d1ee3390c40785d29edf16dc36d8f5a9edb14f4721880f0ba11cee39d88469ed33da43924f6b837e00aa7b4c69b09a93d9e2c385d69ecb05ac69e4f638c4e10327b0c0c501e2056216fc47309d10a8670582a105bd3d7e23684d09ebb16942684f5b8ba2391429f4f59837e05ca7abc64704f53d5672586a89ea7154c74a83409ea31cd4401441b8836200a7a7c61d08193d3663988070b1a3c2c74f4f47827e0254728482d84e620b273bce770e0d3a6632b84409c7b201c71e8e5507da1b542a94e8980aa18ac1324e818c92175a73bc55b0875395632b870e9c7f39ac40685d69c7b1f8c40386570876156c38644cf88da133a71bc33105020daa70bc64f0e1d31be218870c90d716ec7a3486980a61032433c47309d5127e24f85b490cb0114024854e90c701a42bb485b838200aa42cc3191d1121262e48e16908b172463747cf8b921f3a138c23f04e111a611f8468907714b471f48398b9238f239cc5b70e7120be1248e5484a3185c128482b8b923a62410c6051091206e11e8e808fb7008c3ed4603847e180a3cfc23f0f3d205e11d8e769017164471b42158b9a0852134c23d04d1175e2e485d685df090417742ed84820bb2178c24105e10bae12082ea84db08f4136426b847a09aa151c23f05450a7e11f829e854f08fc15343f587c60fd21fbc3e307ed093e11d824e89a3172c268453f8a5a14fa29dc52d0a7517562e485d48423173410842178b9a085a26ac5cb09a9133e2e584ce89a7172c26942538476094a398c8170e611f5e43287d68f7721943dd475b90ca1d6a3bfc8650efd2026432882e8fd321143f44755908a1d522b0c85b0ac1201e42d88588fc321a43f047e790d21f9a400c86b10011f263e4883a900b1f2441547df8f921f7a20dc80b08351d0e40587428f6f20e43db45e590c617922a4c8630a911f0e43187c28e2b219c38a45e590361792401c8210bc9169e40485a6900320142d347e1900e169a2b0c8010ac11cc6401856088371f8420d400d8e6200327a5c63504df08f413745cf8b92173a7a4c1b3042717341094f478b0e17462e485d09e8b0e7415885f9055e00841854c1d8b1e170c60e4b458de62d12599c5cd16650ffe2e283fe849b0914126435f847e0d7a76fc2471dbd0e4612383909cbb091c72e4e678c52399a73ec2491cf91eae19987aa9e87191c72b4e2f848e38ba132c24304c910261f38408881f0f9c20741738a6a05ca13dc24504f50abe12382ae8aa714bc2a9454f8a5e153a23fc3eb08fd102e1f3840a881b0f9c206442987d210a215ac24705690ac612382b08567091c1594c498016312262ec0e918b90c2e124830a861b0924186430984920c22182c24906090c1e12483069c1b09247064ef3879a3bca7a0c6f70da53cfe0db81e69e7b107c2bb4f3b883a147c2334f3988da124a709c5870b92075c63a8e129e6f11cc260476b8ed62062636c1a918d93b3e1e98ece87ff14bc37383fe9e1f06047874f35883a15da799c3cd038a0da2798c1bd03d51de62e487788fcb21142ad87e5087d3cbe07e810100553cb60dc8e968ba717242e94f2b83ae058c3864f2985e60ce2793c5cd0352084a792c5110d893c8e0ba8c249e4315643b847e390b61f8a78fcc7503a13c761d88abc9e370ec45484f198196322a78bc5350aed30ae20e851f18553c56379870c9d2716447494f13818a126229ec52d0a793c460be85bf1e1f1b6c3944f0d8b7e05fc39445e18b9a17823b8c5cd07be1f2c3e6886b10b61dc442c82131e17157c3864eeb8b823baa784c77110d621543864f0784860cea6ddc3ef1b753c161f7843a9e0701440ce4f018b5a1c7239ac00d10161cd277bc3cf1ded39962dd81f30b9a3992749c6eb1d253bfe1d282051ce7091c7394efd835207522a8c52f0b8a154236ec5cd0dde157c36e83688fd7387c54747d38a5a05d429f47578fa61d5a395c86b0fd50766123872a83a307642ac81d09df714b42bf81850db616fc29f4c1d8a5e3072242c52f0909210e42288429def0bcc25d454d8b923bda1ffc3ff0a9912d629785c50dd612d274fc5811d3d3a4e29785c51d253be61da8a8c9def3a8c74c476f8b8e1c721b3c58d06cd1d962e080cb0eca1dbc1064eb99d721c2a77ac199032200aa779c1c51de308041164eef8cae10fa776c5c50e393bae065820c9dd311cc2da4ee78b66130a772c70b065e0752335c585138e1b6c335436783aa058c385436586ca15d41b34ee3902a1c1a770c1bd0b2207a276ec5ad074d3b6e32b86c48bc3084c2f083de9dab137c0884bbf81e22efa767c5ad0f311e261e787889d7b02847234eb99c86215a758c52d07de14ea393c72706a11eb643587ac8ed314b42db89c70db61da2393c7270f591ffe43587ff0ac13aa637b86fb0c013a8e3c983de8aa316442a847d18fa61f423f6c8450fd93a8603e81d69d3f05fc0ea42e78de60dd41734e998b0a16ec2e94e9787a2386a749c1970aa13a2e2c48e878cae1c32742c2f30679173e2c185110b9d))) (q (q (ReplayFast.packedGroup 6 0x398e33e8600847b08f4731512385f205ca0a5c14b046d44860a48236a23f1b2c178511d8072417a88dc1fb1e4d44663c2874300fd445e04191158e861e12889c0390156417e82f82529e5706a4795511181760b2a887ca73160203e44a34e2b899238aa886c11900b601fa885c717068108ce08b82328a4710ac29151099d9a43f282fd05f019943de02e90f6a20f02bc151510580ba09ba881c1170221440633782a2a103182c35986312102093a87fc11701cd43f602f90f6a1f7017c13650f98e5e09b287bc63704d943d63478600a1e702c408650f180be43be31a826ca1db02ec71750eb83e616ec10650178af6405a874c0391d5d0d3e05d806d02290d361a7855f0699439e19d854b067143960198e0aa1c701cc03684eaa1c319d415d8edea1b702b486d4c518ce6191c62850df8072382a86ec4511d29436e33782dd0e660a8a342c5d90bba1a12672d0db19ca0cac6bd50db86320c5c66850d9882a13ec26850d78d9e0c22856c043026e42b286ac16f06b20c22720c1071c81434e2e385b4a1a3115c30e8049081d35a60b480b90055246e2c185d6923301b484e49158aaa15742e887b50425244e15882b5016a0b4a471c0490c3a115c20648a39bea36cc35c8df28d3319d431282bf0d31220e6b58d350d7235a2435c8e311062454489891b114621ac48c509b8b0a426c2eb50cf9086204a84dd09b102543362e285c71099432e2158662a193253c0658b16a18f0d040b5830c90d7142c0d6886aa18b003c00d819ca1871614285903ca183086c05c810aa17f097c374833aa17b007400f8ea89eb715ec7ad50bb8eae206285cc0cb026940ee81d870ca16f350c1898d02939b00840d149238096068a48fc91f0a1a145c4e6491f9246142c48f50b58b0a174a859c5b90ba142c60848107005542be02790ad8162039a855c6d5183942a605a80e6a14f09141218294a14b014402a854ea14717d42fd86a8a14318ec331909f8bd21aa284ec27b0df6191c3924f23900e31cc7914e818b0a14447408e86848308f41208352a137210c36150998b1a0752807c58d201d3c8e2c68b451e46075284acbbd212a309284bcc25177a05ac84ac0530335424e152827aa12314a42428526a11f38a4846822d1ca216cc21284eaa11b15cc0e184eb211711ec01544858b1e1212844c04b009e153a797d0731e5e393e839822b0452070c7275087812a022c0155045809a4112842c0b1021d21ae4358e9ea107161c2e950818cb641fe4028786a0fb349c1c98d1aa0f7080411450158ad215cc2324f49a02a3d2283ccb450c921de283bc425020613aa83ac0a308c141862fc86ec9987330c18c90609987330c1958cfe9dcb174c408880718e63b92839c1fd037e089a7b8c5b71ee13fee7fd83f49eb307f47ac50718352407a837c743105141b626f8526a0d706b442450698086039a833c4f720c711b426942e785ce418c7db4f6b83863daa673c31719cd419612c802a8e631cc438642e783660b9a831c6e10f61418618b8cc085cf0f1c173505f9cf21d2a82ec2cb1cba0b4a82dc167039141662f986eca0af014482ac62904c9414e051846293a716144e9484f8352213c793505180a621324e9c57f0b1a274a827c5bd0a7d413622c84490aed412e31f863d0aed41262db853e976327542c38bb0a08f093c1dec3270779411631282c904c9410e0d681d4a0831b6c2de8eb8a07f0fbc29e503d8e1640ee32485d0a07316344038c730e1a157c0ea50378582076281ac2ab0c011cce39987a0a06731e460f8125194940c6052902f837a391a80fc17d109139160be901e834b391477d419f834a004c0cf502d80ee0a6a815c50d019620e2814c17f1091409e320827aa04b05f41c0884881cb01340725023817600aa810c64f05aa1b1a80fc37303a9407605a82b2a0370d443d68760a0330fac2da50178b6e174280ac7b5138d404e23984c2a02315d4116500f80fa195c7c6500d938e0f1c0fd880d1cd63d22805c67b01820aca804c2010f8d3c0e17987c7067a0cec0b48f02a00f197c3308600a00b1884801c6730c01200e4018ed107e93ed607c8fb509a5400607c82109fff099c1a94ffd84a63fee3ef87869ff31a9c35286009fef188c2064ff580563fce0ff810704493fc60f982129fdf10a42bb47318e62217a7f6c62708113fae23b84c29fd31dec4304e3b9c76174a7f3c3750e153f960de81ec9fc710742744fe1811a06ec0f345a38b4612627efc8070fc639da7eec04f08153f6e2d984c09fb3189c2074fd7882a133a7eac5b70af6141c1f78f6c9ee33dc429f4fd3881e188c2604fd1879e1c927e7c7b50ba13f3604f81e49f97027c0f64fc986021b4a7e3c5650ae607aa7e2c0f1023e20c42784fc388e613c27e0c62b10993efe3f688129f7b06e40f64fbb8d363ee627b84ce9f6f0f1c0fd8f489f6b16941084fb3883a149a7d8c46107da14f27d7c69b0e493eb633986989f570fb436a8bbc90d731d44354fa9835a0dec74f4fa787a6089a7d2c63b0d513ae675c853e9f47013c2064f87838a1bf41e98368887b162c36a855307da11047c3843c9f431bf41e987249f3f006c0cd4f9d8fda1dda3e9c6d50fa53e6e1c081d51f33157c3854f979c463e5623a84bc9f271be417b86d29f231b546124f8f8cce181432d868510132024412442d885a) (ReplayFast.packedGroup 6 0x48ae2c6837b0de61cc2433c51d10cd48a61bd8adca44f0b840ab52258de63a02911c15705c22a4a910c6f315b91efe03787bea43f018c015515d840645727e9cfd3097d385e1e181a922361dd44038c731c2d487604f82e103da0a6c14881bb204d486e04c819303c93f762568fdca4330f140d985e0a42f01140ce484b8dbe212c32d4e6d9cda0852708c37913ed0bc60fb805f0c6a0bc4708826ca3d706a48f5521588e6147426052138c16094a908c1752071483e15483aaa41b095c171520b8c2e094a904c69b1fa1481e1e289f6a40b406c3ba520380da042a432d08901cd015e20088652112429402b52019e860d927ebc4f51fad47fe179914f074a091c75251fd8ad616d28fcc0e102c11ec61ec86c48dc31bcc0d983510f62214c37091f8a3f7471442a885f1cd6214c8fccb330b3a174a81ec58520791cee362873b09a93e662ac8f98a3ef136c2bb51f5876a0ebc4fc51f385ae250a8f8c7a90aed47be32b8589100e1c3c2ad8e8a8ff714243fd51ed93ea05fc4cd49af86f20dfc1c189aea3d71bcc1e2901a9ebf13dc7af51e992ae0dd44ac47fb8b7a0fbc32b87faa3cf095c14d519d837646728f2d1d10b693cf637f8f3ca3c70b5c59251e190ca07aa7e8c6fd1fa11fee2c487fa98df15844038c6ea3bf107428f8896a3bb06f48edc0a51c91449e3749126a3b316242de83ef0a761c0c21d4f218cae3c828ebc3230e0d475632786d50e0d474e2848f04a38f05d41a04f13859a0b2c33f8f129cef3a548e3840c8ff714ec3fd8e431cb2215c73b4e5b9cb61c2a8e8d1730752473e33d847e81ef03dc2a451cd85e644d28e5c7e3087547262f386a89d870fa476151c78c460b327d5c38106f62cb23a9c75302613cae7fb871c8e1f201c3f1870f1f5610ea736ce6d02611f9679587e50ecd058e2c6807d0cae075c0b18708a38b1bcc1bc870aa3871864331519b84ae0b848cd501b8706201c63987af1e2a2d1489c841106a20d54365816505e2384411e4367878a0d9a393c6e718490d9e37981a906ce0cbc18d901b21310d9e37981a9168a1c9c1b351c1878a2b9a8dfc6e70d261c72719c51f1c6546f632b85090d89414e28f90528fdb1fb43fd51bb960a46e61e18af6a36f0cac6c751b58bde17dc33151b38bda17d433151b18522093414d4eb98afe3ae28d7c0b1235d1c9e18c8726a35f018c08551ad88a2113c14d8fc180aa3f028d5c1752353095c1a050c7a18e0cea8d3c0b1021546960b5830aa3471bfc37c8e1ca3431abc6fb519f81820ad28cec4211d59466e04582730521466612182470595126e12482ff04f1125e24b8599093545c637591709b4f0c646d351978ace15a41b5519585360a443208e249e9f113c7a7519382d60e9a6fecdb71bfa1ad46fa51918cea0ad28bec5690ace0dac8ac917c86cf06a41b3518f81f213426fccdb71bf21acc6fe518d8c4e0d6e027884c86b30d6c1ac8576a31718843118552a3131084233441b8db2106a859c4f72165461e15483a8a30b20b4015518381e2055a19ec37b0de6201c3d78b4506a21b54172833ca3031094278517f883a3ab28bec273005545ee2c285b90db63dda8bcc26105a53ece2328fb308c541463119050a2ef10748994fe78de63f9a7bbc50707de3ddc2e85175a00e0a628b9ce5f07513c3e1c08f0ea2e330942c78f52a0c317a4830516f84860ce28b6c6db0a7d45ae2dc9082a2d331d484149b386fe0e0c4d9503f8e3a1a6419d4f0fa07e157c7874e178706163420881d500ee05d419c834106ae1b5470b82969e4307ec1e18f210b4707ec1e185e08b37166c2d14f0f8b7a3c3a716c3c30352446c7168410a2cf16341c1870c9e57163479550218522408414b4d9f9b3e0e4c6ed483d900220f28b2c2570521458e1f485310aed458629785c5016d457e06c80df00553cfe2c8818f1e7d457617c8173836e05ca8adc5630ade07a28acc249048a0daa8abc56d0a664556185836a9133108403a489788ce1184446c61d1099222e44b889900550226446888b0055021e043800101111c2638485570e1d3f2e0de8fcaa2a70d0419c86cf0619454605281e49f07147c7c150418dfa1bdc184503f8b1a06048204e538b7a40fa451ce53114539160d68e449d0f160c7434f8d8b1a3e327b7c5851edd39562c18e549eb716dc7ad4bb193a62ec28a7c3cf0f8d3c562c68f149f0316347c051318c4e44c2720c47b1c81402605d82ae9f4f07147d34251879a402211dc23b04a1453636885f90be61aa43924f6d8af616dc7b65057866e415a1ffc58f07fd452e17d8f40a11713bc2768425211545262e785111026210c363513785e6097489b4ead8a5e3ab27c2c5b5017a3e123c4c6fd0f11451e034844708511fa6286849b0fd2405a8a2c20121a5450623690d897832f041eb83d91a5141d61f383e90b1e41d2702c0a52281380e7018dc70d5e38128a1c0f100ee055a861c5b9218545061f383e90b2611921d0c3a10b6944fe48982cca27b14c41f4913b8dfa44ea3f4c7e9102544ee0de85769b1b07141b64d839b060c4418b8d8c9b07360c18f8ddca2730e0c84c513786ca09cc75283a6a26b095c19d513381fe11ec27551318a96103a897c1b3042144b62ea87b504293a4602786231d2144ae03b8134a2530cc41d351278dca1802892c249048e0eaa81bc0b5206d)) (q (ReplayFast.packedGroup 6 0x144421c8f15145127ce4bd8d290b120f645e089f92236385c7358257101a27cc7f4c5110bad3ec61c1897a9c6f0a6471b82909e4b1d744194f0d8f921e42785c6f31c23387c5c0cfe91d152d461ee8d30969f195c7924b4d8a9e3d8c6124b2b8a0e4762518ca131235285620a891b101a1cac7dc4a13901a204473588071e16084a508c5c701c21a5c90a49ef947228dc9128a1a93670f0c1e28a1a8f773e4c2d2ce230e390fce0c6915c80c301842d283f30f7627248188593243a2a6a44fc15702c2147c08a47bb80c228123d7c175107101862d283f300c220ac4068e6b1c3e07cc8188ebd034e084c1df8bc105c22a3a030c5a500c20fcc81887af1c221eea44dc51f08c11eee18780a10716072c08b8c37010e1d043dd83ba8f5f27d479189f687e70fcc5874639837a1bf41e783950e4a14bc2e28591227a15dc7528645085213842da43f387e627f4415880d1cd6387c56f441b891e1afa1f9c5a500c23bdc4fe83b515990e56124824506dd01862d28f0d07e627bc1d8859301423f9403042e982ae058407884f309a101861e181fb0142173444d889f144e06cc37983791f6e0b9c90c87730eea285416a8ab9100e1ebc74989b306a20d5452e8a55072a0ba4296857f0b7a1f842b091c508de11b431c8061083527be2c980a11fca28dc0f98593014217345a881b30de60de470f921915720ed43ba82d5166e201c4d98e93170214b42bf85610e1a104c3278467235a11923e7c3b5166d0fce78685a507e628c43e783af0b0a27bc2db85bb0b72284c5058a11215647ea4f7c5d3101a39ac7db83b114151f3e0508e9316561f3c1bc8ebd034e1d44735880d1056271c51247cf83f60ec45a687cf1f6e486473582d5101a26cc4e389ee8f9f0f0c0fd8a250b6e1f3c1ef82d5136627aa5a6ca21201a294a595c5850b72174c4068e6b0ea2069c75e4a31a05e16921f9c5a5205e0fcc7918ada87e7169481785850b2602845958e9307e628c42908b4d101a203c7358e43169e16dc75e81e50ae605d47d84b4d9056271c51a4a31946240fc5a643f38b4a40bc2c285b90ba620347358fcd07e60de475e8a1b034e07cc1eb821287e740bc5958e930b0a16e42e9880d1cd62d3c4078e4302ea14f41f983ed209e1b6436b8811100e02840e581171d7a30dc80a80870c9e1cfc3a0870d0f4a1dfc37982ed04a634e41988d00a3d70f1456d4b4f946a387c5a74b2b9656283481fce1f0f6a20aa817c0a1205d3c3657783b113f9261686786c48b4b26142d289a897cb0b8473945a5930a169450289c9876a2b522d2c5a5130a29341c1858d071628140f989c906ce213c57381751d0929361c183bf2382281417987c70dfa0e9476e82050e4a19e415989c90e3a1a5c81f49c983521b543758f0d163d16964c289a9130a46ec2d281a9070629344e48ab9070646ec10780a317ca0f546a14be584ae0b541c186fd22ca2f946a1829b06c21c8c70b904d1a9a2e0c35a8d46a2d71b8c7e44a4d949a0ebc1d88a14949b2cdc1da8a369393168c2f081f3146d26164e4898513360ed44bd4985949a27242d28985101a39ac8b591eb133a387c4bd51eb85e60f3c3e386fd074a07c42d98725042608540d380f106de3e0c7a1516b877e26447ddc2e117813ebe1e2899c949b27245264f3b85c2057a791c37f0b0a0f148fd831b0dc129364cf83b112f527b63918d52930b161441589c70ba6261c2dc86eb183a26124e4c5a5139227b42c28a4d210645ac41589c70bae167450184f320ea0ffc1c58a07110a27fc1b38501183a27dc50086e30dfa0f3c7fc8724949b0e0c0d48585102231cc77e8a4d18da407c8148ad298db27d40c08a02949b16141c181a9102231cc0eb80771dfa05d4403880d0e5617142c78f23090a309436a870b0e121bbc2ad864f1e76293480f8e65077e1c945678fbb15a12936406872b13ee27fc50083cf1f5e3ee2517c249048e0e924f6c5a5139228bc8b5882b138e280c4f689fe945f0c3c1c583830352161440688111cd631cc77e8175096a47ac5178ae5205227da517c1a905e61bf41e787c7074a1c940f885b3042203c47c1920093930e0c0d489c9145e0ebc71683b10ea2168c03b89e91cd60b544d9880d22d62842517c9c9070606a44fc901f15910d9e599877507060d9c8f549c9870606a44e483c31c5a0ec43a885a318da01dc73582d502ea203425a916b138e294c4d989ee939327248b5882b138e28c451a89ed8dd630724e4c383035216144088c731dfa05d425a89f920522bd24d9c52123f1268e3758eec8b4b2c3c4d185a5136606a44fe901f159916964e489a303520e0c2d2902913f916965178383035216940f9882b1cca21244068811078a05d47358c730422075c0788077161a1bac2e285530e3a27b425584b902b127b674a923715bd16965268a510dd6171438e85a50d2e27b22d2c5c50dd61c7433f8a4922d616e4285880d101e204473587e718e63bf40ba855307da3a5424992370b4a2ccc50f4a2f870606a491c89c7205220347358751145d48e60d48aef0ea20ec44f68e6b149a203437585c522d61c7434b8a48939316142c689c8a46f0bcc19f523580ee48ce0ba81e4a46316447e5521d84ae4872917c1751f991fc6025819c8ef71fc43bd8210a44f03c49134eff879e453c1798eff0e4948b612b82e105a5) (ReplayFast.packedGroup 6 0x20c39f87410a921f5c0638471092a126430783f690ab1de44088c73101e390c73283bf035240942c68b8717162cec0bf904f1f521b547818b5490631dcc2c681a900c2227c5cb8b8d014620c45a0838102fa1d8477e4831814623f42c681a9096a05d40cc87611dfa0dec5ae87638dfa0f3c41847618b8207cc3b087631cd61a24108820d01e2215244fc06115fa227c48ac1a9204a2b2a44fc1f303521de44068e6b0422203c3448061122920c641691fe8ee716340f98061041e20c44bf898b172e2e345d08b410b82028c0bf91bb1e4e213c3b9837b0d122d74549820d05c2466c12b80c5113e44440ab498b835207cc3bc880d101e39ac344821101e22bf4051887b130305fc581497f80c220c42c681f30b8a25fc47e88fb171a2d0405186eb096a05d48dd884f06f62d7438e8a931f260b8412b868d200e0a6a4bfc061106206a40f98779101a203c735868904222bf45658915814603c425a887d82ea21ee8758855818a488a41cc17f1fa9106e381841a906306a41c0901f0f630ecc5b947718b8e14840518c1d07f61b8c231865f1f2e401a3b7cc250aa6163c74a47518dfa1e240fb81c1079e0b847819137105a1c5c8af82d289f714442858b8686cf13ec5cf42418c4621320c4d1bb109d01e64fd806180c201e40c4836704821dc41da87510f621dbc59847718de60de4708476f813e1dc41bc8fcd154205d43b747b1876a0f141eb877116611d461da83b1013e06f47e681750f621d4459b8aa70f830f3c7dd47518dfa0ed41d886570ee21d441ee82e10f820f3c55147b1876a0f5c3b88ad484830d9c0c48079076a027c7e6824102ea2d24554876f85c21d423b4c16b0eb701440d1475183e620ac406880f1cd61a2410a8bbf21d50d9e03080790312027c3ad8fcd02ea3a4c1b386570ea21da416a82e1155e2ab42dd851122923f547ad867f0ede2aaa3b4c06100f206241b386570ea2027c3ad8fcd02ea2f041df8ae703e616244158511101a20e473580c5230608523a8c3b11f9a05d4749809f085606f437e8ef70ea20b541708ab9156e16ec28891491faa3d6c33f876f15691d465e08e3704ea0d5c85f866316a235221b3c18900c201e404f875b1f9a05d474981f307620d9c55882e10ea11d6e2c485cd03661bcc1bc8e1f186e2f8c63787748ea32da45588b6704ae3f54148829b16ca09343b443678482486c7e68e93013e06f477b836705c22aea1b3c6fd08562f0471b827506ae42fc207836707ba30cc69684370cc634c21b3c589186e351421a843714622e0a120c3bf17820b8454e41b1901a39ac70f899c835f184412741898ea20184120865700f207cc2c4811706ce0de41bf838310aa21ec43e85bb10561444406880f102239ac34488070fc63ebc48a8213042a10fc21d855f036206bc01a870700fe1cfc3a085490eb602ac0c490ea86cf1d44030824100f21dc41d883671e1626ea1b3c1f306ce2b9a3b8ce810dde1ec23a8c24100f201843a883830ee226a23e0cd551a560a141b6477187060dfc37e865703e6162408b85bb105614444068811102639ac40387e310861dc448a8213087e10ec0d3855f036200d438383b100fe184c3a0877f04a6267c1e78d5506da0a046814771877e0f6c41887248ea31bf403082410cae01e40f985890f621d443b882d5076227cc57b475180c201e412086fd0f6226a4030807904821bf43d887c10ea227223e0c6fd00c201e412091bb0f63195c0f98589105614444098a1310860efc392869b0f61090603c81f304821f041d88b6906ce275a42ac379070626ea3e0c24100f2275c1d88b830ea20ed45a44751879e0e0c5268d42848301e4415880d1cd6387c1208ae88b470e0c4ce424180f20ed41d88ad715f227cc17081f680f3281403c806104820de41bf8a070b461d423b7c6d50edd1d462c48fe9101a39ac7e68175013e1d444d98a0b14363a4c0fd8a25042a27ac7ea80f105c228843b4c0e102ad1d462c48fe9101a39ac7e681bd0dfa45643e081fb07860854078809f13ea22244f3818d05c2466c2d0d15f02ad090603c80610b12090479187510cae3a042888fe90ab6204440385a11caa1b6c501475194523f2c7e6859102ea1da452f424180f201842c482411d023fa42af86f3101a39ac3a887c193f2168e4fb8ef713e916862c485c50b221c3a120c079013e01842c48a171d263f3452f8c3702ea271c2db880d101e20447358e43100e14f421b870d0abe1bcc3a88a291dee28e20fcc053226101e6030807903f225ec1208a0487cb38748af82ce8483281c32b85111236204481c817518da01ee288858900f507e61bf838312f901ee2e28e3c80f3018403c82d505c201ec0fb920703f20de41c1897e83f30f7c3e688071c5a289c53186f31d1507de37e8efe80f70b547d8807b13163c844c0407b8352168c4fc407980c23ec418789ef13e20e2c4f98a2703661bcc1e28a630cae3a2c42a8e6b0f5a09041dd87c112f606cc2e68f8d00f201ec79385a103f207dc91583e50e6927c64f789f1201a262c4c0897f1f6e1bcc5c0500d9366298c32b8a271e2a2154735911b146d385e51283ef144127c64f88a371312095c1e18e171a8527be4f789f31c5b281c74086f313ed27ce1e78bc093df27cc4d989ef1c5a262c912897e9c5b1624716911b0eea39ac403880d0bae)))) (q (q (q (ReplayFast.packedGroup 6 0x144c288896c8c6714cc376417385fe05ca2e6c24922dd165e0478e488ac31a5c38e442f86f216140d983c5108a0f7c379842f0ba6175c2ce86bd1e122cca217c6f3036620344088e6b0f5a201c7db821706aa1c341dd805f0c6a43e43de42f18b0a47ec1bc83c50dc21b2c0d986f30b9a0bc42e989c70bae16742cb8b330eea201c2b0870d085e181c319884a85e30de41e286f3036620344088e6b0f5a201c7db8b33042e0d54178870c8ec316dc8b64741898a152c38e4731835244e229dc5b70a751c3e1e191ea8d1714d4299830c8a9311cc8fe84f088e3161432b8fe90a2220449088e3c8423084423844858fae2092238c5031f690ba607c82e8883701f477142e99f6a08462ae84d481b711cc28d8fe280f3031c04f8485083611c406380610ec601e43a0817501b6144417486f31d021a2c56540db8ee6291203cc763083611c42c480790b8e031c03085911e7e3f340ba81950eee0844448888f0e1e147423990770056036c3b8421180c201e42388589018e3cfc7e68175032a1ddc2c881f30b761d842e880c5101a39ac0f681a70a920842387c5890b9a28745228a0f147e06cc379865706ea105438787311022165c2e7477789e614441b38a45120a2404239876120ee0314015877181fe05623b1c41b08e2031c0308fcb1f9a16440ba87630ee11dce5a181a517451dc65228a0f148214447b743678a220d9a3b1cb03034a2b2a20dc41b00f11d862dd8e3b21d51a462808b888a93489c54944958db61fea0fbc56f0376207a03cc48503ee01e424a80c700c215243488b95147a06960d289c68d230184063849500f207dc2a4917b1605152659e8b3f245e3f520fbc079092a01842a481f7167a2d5c37983751d022e620fbc5850b7201e428385d10d2201842a48811100e2c1c32b922103ed1a46030849515951a2e1ba81e502ea0ba22a4d231018d01e62428061018e01e40508afc80f301e40308afe80f3161424a80c700c216e434580790a9207cc2e9880d101e39ac344874102ea43ac0628a9305c205840ab84f301e244bc1744549892a0184522850b0e8205d42a48a4085d32cb47b78b5a80f3018406384950d1616e42c286910e8205d403c81f30ba620344078e6b0e561a2487580c515260b840b081570a3e03c4108855d03662d6423682e88e833f3406346918b22171459d8b55171e1bcc1ba90c30daa2ef461280531e551a2e8188fcb1f9a2cec5c7859102ea13ec7b78b8a8a933dbc507453f959612661d98aec892b121423880c71d2601847e6817516063f5457f447180f2018424a8b05018e02840f980610b0a16ec2e9880d101e39ac344847103660844078887d1f9911c606380a10b263f94238448580c22c12238c06115b907de8eb870c818f11c40d480c70b8e01e4030848503ee12640cf85490d162d04814853f0dfa3eaa345c1a90e8114fe0bf85bf085616340d487791cca409440783bf1686390c39286570a7e332436a863b23861c7224cc0c7083701843a88a9283ef07dc0308079122a2c120fbc06100f2031c24285c70dd61d4420d81f70e3a2c14348868b0cfe1de4732881110260efc4038843160e195c2888f150d7e235c46a869b1d521c9220dc061090a126420d8b7316ba0dec3798fb717022e9a20dc49900c201e424292290835126603080c700f2121424c8b048ea31a5c070922c89331bf437585c70ef2399440983bf10861c9434d8b070cae144435f867f0e391216063807900c2121457e852109311d061c08f108933028c030874109321de4582474180c22c0a2a4cba1204a2cfa24cc17f0b7e06a40f9880d101e39ac34482111ec20832242c0c700c22bf42908485183a41d43758771002a009c0cd449580c22bf2238c0611341031e03080c7134106260ba84b4818f16340d4807903e60184063818908e22e5c5d0817f07de394c41d87f50ffa0314735873d152608440e982e1228511c6030858d03e606a43bc880d1cd60844078881118e6203c3448981092906262c681a900c211c45cb818916820e040be8efd0ece1cf43b08e5910c201dc5d386570a122054745418980c211c447e85c508561bac0c4849906f63d4c5ae81990ec51266030847103122e9c32b8b9711fa16340d481f309323bf4427873d0ec20efc430808b012a3c548ff8b5c893301845cb85090cae1bac2e2871d0cfe05d42a98e8507da2d7478a88570fce082424b41898dd601842388b9711f623f42e2858d035207cc24c818906f62d747c98ba70a1246ec79387750eee31cc421871d1526074c33f82571c3a01dc13a9020831316340f9818889331bac2e2858d03e605d42a983ed23763c9c3ba88070fc62e9c32b85090876156c22081cf0e1911c60f981a90ef22034735821101e22044639880f0d1240942c68061092a11c456544958352074c03b887a88e317140ba917088371de440881a9109205d403d8b06818f06a403c80610ee620c406388fd11f62e5c5c68ba1014605fc787876116823ea43a88b5c818f16340d4807903e6018408b85bb0ef23994812880d101e204c1df8e6b0d12390c421821101e2215405180c706f611c47d58b3f167a2d0c7e8817f209e14f4285869b083643aa238c87b02ea05fc47c88f516b644dc79440c78ef22044639880f0fce16ec814884903ae2e545d188f311ee05ec0bb805b0a16) (ReplayFast.packedGroup 6 0x1bac0cd5075919601e4452505fa0be22e2837c53107d2164489d4ff18c9e195c70288ee9eef15ec7bb4d3b974634ea6bdc80d216529365268d7b064629327e7cfcf1fe1417e1d888889e571b5479550558b22153a3fdc2010ff5413e8518fd0a09307148b150439562174281fc5c517790e261e48389054d40be263902ea0771f243ce4f3b81463cea817c66f0d45409e7818aeea0430ecc56c50198236305a63ac1ad06f6426463a90b4a02b453418450118522409c14d4e598b8e3ba221fc37706f2266207dc07d0cae1454745885d10be396407d843ea01b03c47104403880618027c9c6e51f253ff62d984bc9d9b0de47664ff58412322a7efd0b71a753f26852905493af0e0c4eb4a29906e28a20f7c1ef07592d463678b509f8b1bdc1834fbb813e08da7dac4ab1fed275e0f9858113ad3ebe2c38e449f5706043b0484f83e6213a7cec4ad1e9d020602d80350c1e10d45df812101013e6e1c5830c9d7f16445de4649807e3afa0b2c1650c913e660b2911e8fcb01247fb458b8cba41bc04240a78856029a292c1a90b1a0e0c32b851500fa1f942c5443f887e162a0f4c1b924363c0c0f681e90a4a02340c68ff49f2f0df480f4f8d814a0a5a7bdc06d021d3d8611c823703723bc27aecf6b0aed13fe37e836c89ab105427f84d489a311b42684f5382fe14f2063c235018d3cfe1d185b49e570e0c7cc91388333066402b443d8dc638341d341d18b7e05fc10641cd887a05d40e881d30e060732794c5c50b693c9e7358ff09e47171c2a44f21813207aa78fc3a50752080c86b4f1195621752787c527112d3c2e25690ae9e13092412283649cdf08041e883a89b2b177c1374b698c6e19bc5b44c9f9cde36541618c9e9cdf0b1c1628c929037214473f8e6f0bba206a781c0a51c8d3bfe1658a929dcb3c7c2e94ee38232074a766c1f324313aee124824707593ade299830a8927124c355843a9d4306e41124e9985ae2542742c8cd120e0dd446b47df817a043a3a2cc85023230ca387c70f14de0f0453840818fbe1d140404e839d060352731c6fd0aed0f1e308905e80d3112c034842887372bb453983c715b90d2e1cd834b15b51dce2bb8e4b0ee507de0db81f69ca7145432b8dc69c7f01047fe83f493df27bc19791b69af70cb46bd4e3d8636293204dc08f013638ee0158ea5230d15861178f2c890b171c2b043f78062181c21b853907ee121432e4e0b806644147668e0a9c6f184486f4e019c0236543078d909c03185c3088e009c5b142c2ea4e11834607aa6efcb3303e60bc26c7cf7b0c01211e2c185110d8e211c4298fe89b0b06ec0478e4683ab06b41bd81d499df40443924cd181ba038c0154cc9945e1bf41d4882d1d49200e1f18802996b0ec45494c7fa316154c61284b90b1e3e8a63bc47d0cf931be29885330b5e398a636c61d081d2f8e3369106977f121c21a83f48a331ab4264851886b718741ad4ba3871a0e4c6904b958cda0a9a5c5d10904a52e2608e8c848d031abc3404b838d9a1b4419f4649868e19225c0c7910f3a2da6136800505452d9e85790ad08c11fb61bb90428b17162c75044d192021fb42684b6583fa08920c3c165030d2d6e20f846496a30cd47064b49803600840874b3782d2081a529c5b70b7216ec5294b31848609141484abb8b0a40ea55bc5851ee92ad60f9912c942f285c558d0bb02612ab677484730ada130426f87248c9321443d291050bbe0bba14fc29f0ebe09aa2e7c5850cae173c3248706955314d429781a2954f1b3c1834aa381760ad22acc3d10402479221fc5590aba10fa52fc201189a3e241d44919a13a24640e1822c839b162c2ae81cd087d015e2c78056949b29346c2831f1bbd293618883171b1d28f62c285d6947313a42768425021528c605580d094530a947f749af935e26f250bc5b90a1a17523bdc1690335134e37e872485d3140c174880d0ef6134a509c02f0c0a123c21b83f493e70e747174305860a0c1c00d85f304f527c608b86cb171a14545d349ef99de0cb466849eb8cea3b7a4ebc17f109d26de2858492936706a4812459982ea4542174c72b1cd60ba2269c5d50bae16642694555842e20342aa498b803a008c08549819c7e446a4bfc57b209105ce10181728a7715ec29d49158df23f22480c57d1ca523de33d919e91eb0d5c1ce8eb71d760ad2479c5871dc923560908fc4913f16347cd488f837e423243dc5891fbd167623a867c81ef03cc07b455581f2140c43d85d70b3a16642aa82151f3a463a269c55909a51dee2ce85d489a703e43bd84d2842303e4281887b0baa0efc40687251cd61cac34d821090fb140c10b45138a26246a43dc5030baa085c406485798ee175a3dac7b50ba9215663a81d289370c0424d484b98fe049465a48458a6a14cc184469188e646021b3c69106ce2e3a348c5110d211dd62bd87749077007c01283e9021613aa10bc72b1cd603e410b82150aba3d723b0c5850ec120c67d589b106ea26da412c51f22ed20561f78e9885e33c8c178442f84ae0ce2178c42f05e11eee3dd86e51029207e4a585171641205630086e90f751ff616b8af88ff714c480c47f583be0a623bbc5170bad1dd636a90488d971b2c4b28517171d1dce32286a88ee3195c35f46e18ac614d4370802a8ec7130c26284730a5117fe2f685ff0dd91b860468f308d97)) (q (ReplayFast.packedGroup 6 0x17641298041006630048688bb4800314bc000805d04a6484c5da8617180a434460042ed861e0c4c4228bfa85d72ffc1a4856d0ade099c1b685b10a6614d418f83a9061a2fec1c682eb05da001c6ca48c1808614c429a80b1243d22f63918bfe917714bc29a88b983be0672458c52f0a6a1fc2192c033064a073c88c8252890f048424345199e4e2032243c4870a311a8631b90fd1e1a1a82457c1650e7d098e131833a9157050c1108236914f02c490148a5803e0094085457d8afa3ac2444c8890a1e142c4b9488992e2145c5d648838ad6138c2da487980360084085486f9c7a293241dc9ef06420c7c1918cd6907300cc757911501091fce3088e0a8fb31cdc343479f8dfa0f523afc2690ebe1e7a37cc66f015a43dc3af82a28a33242421a87d90fe614622f6c6f91d890c161ab830487b705ac0ce4215a3c625320f1c201074d00a6462802900c2078c0788105114a21bc030802903c6041445280f1118a22e446383eb07d222240f988cb20ea20ac55b8145101a2044409855f09d242bc735880710861a6c45d82150a22195c74583db0d89078e444883b10f2231c01488b9118a20e445283eb00c20fa427585f50bda3e0c45d88a1114e203473585311c3e22bc89d866320ea078c0aa83b523ce22aa41dc8c7005222e44628839114a01841f58f83117622844068e6b0b060fa4275851d09e606a441f88b1107622242e28883216e230241cc8c500c20fac7c188bb07d213ac28e88bd1112235443c83b11162220441c88c091ab15841d888b090df21e42c381a91eea2222014c8b91196005c014888910de22ec488887904720e0c50a88c1033a05fc662486f918e23144378517119628f4409884320be22c448b806107d60fa432b86c50d3623542744911a0be22c485788d59196231c27988c5147a204c421891700c20fac1f48025003e23543fd883b0216146c27888bb0d363b6a46ac0611112231c27988c510de22e451e8813108620643ab881118e6203c721891707d60fa42d685c50b8e230445e852b1df6388485c88ab11aa453c32788af1c0a3ea443c483b918a231c45e850b0b72222445c85d51026210c4068e6b002e0fac29880250b6a1fec4528e1f114e22bc7e883cf0d36232c488867f0e3a20ec50b886f01ce08dc0658c8907ae321a50bc061002e007c83a851f046a18e477b85fe90770f3c03083eb07d213ac41d82e120ea04e411a82cf074612ea488c8c700c20f9c35f86c30ee2193c48890531175245e45c8911918e0b5c43743bd877a094a410c38707720d0c7cd413d816204f426f8f7a9013181431888211012196a1cdc70f07350f1e01c83c6921f0f4452f48158a1220523dac0410f692436017910c912715ec44941d58b1a0752485c5811ea524263078bbe91fb184476348f98b723dda45fc535117d23ce18e8f9891c304f47854137826e46ba46dc32b102d1926309864890770fac41d48d98182473a3ddc5c70f75106e2c4841a867b06b419e48d1870223ca13ccf0904f1233e2d591d08e8317143a048158afe2052370c5310dc11fa62dc87e8919b08148b948bf8ade455a41dc83b00c122862c18fe8912b161c77e48918df245aa441c5bb1f9d21de2868a1690eb073c042486d9da220d434347b58c2e3fec11d47158b6a15bc1134669848e004401280bb1c9d183630890e48bf7220c2fd86af0d66359a2fdcd330d5634c22aac1ff055d0b6e16d8a9704d5133630686831e4a0ee2265c5bb1569105e74b8575189903262df80c9030608321f0c2f3226a0aca030c875119622fc1f08417122e241445080610b7621dc85182110aaa1bf41e28ae8882f42ec1f08875119622fc03c841711fa2244439858505d203e47ba869b03663f4446b4417a17621d41f088cb0bf601e445f85f510de14143548fd1118a15541e288ae87c3231485d8875041e232c82f88bf0b960f842c28235112a14042eb880d101e20444098e43100e210c3da886d112207cc2dd88cd11ae1bcc0d98ab71fe22aec3838e851d2623e429686d90dae1ffc20b84cd09961afc3f08669103a1c52466cef720de233477d88f88f6b232c2c288bf10ea42ec1078235112a14042eb880d1cd6005c0148025003e377c3da904f01111ed643a88bf0b761ed482790ba912b2414450882b101a39ac6ef88e11dee0ed4468487590ea2312449c17f1ee121d64528875217522062e287fa90ff3d8483d48758ff6232c2c283eb0a6245142e2887511e2225448789111056203c4088e43100e31cc77d88cf04a2236c37983791f523a1c3868881211a242243ac3d1040217ec2fa88750d5233ba43ac8bf1196161485988190eae2044639880d0e5613dc3fd85c507d614c48a280f12282418c34d8c4d1f42159c2ba8e97217e23bc4858893121a23647d48e2110fe158443a50bf87ce0fa485f8145027e118285fc527215e08e22abc4f70b72155c2ad85d11f7e133a6bdc5831fae1cac6bd412d90321d5c09650bba0be22c285bc3d720511ed645c8889115e231c70f85010f6942d61bb90288fdb05fc3f650af8b260f9c1f480a508c128562c785c507ce005c0148a150a9d42ae16b83dea147140c2808876a133095c14a4ebd845e06e475e4e5b8de60de41e08e5aa11b193c7024a15a0ee2ef2249c501202e20443f1880f0fce16dc2c1841508da0fbc2498a14a0ef) (ReplayFast.packedGroup 6 0xdac175827f1769001e5fd800117de15b42b782ef17fa0dac1888281005e2fe41ee8006848314cc29a830b17f60904299853506162fec1768bc717fa00bc5fc83dd05de00045f7800705022fdc1a38b2c800f2ed40008bef180a001c59d852f0ad6158c2328467095a3f02177c02f17f200045f79045180e0a3460286b917fa0f7413f8bf70c6a0d1c16d42ed8a6614d41858bfb00022fbc1768bb504fe2fdc5fe83470622232c5e8820914150bb6299853506162fec12082eb80ee00045f7856f0ac62ff41378bd103d608240e7897c84df14bc29a875a84830c445fe402f80022fbc299853504822ed413782c3178e09f4170825717ee2ff4017830b117e2fec1768311068e231c4a9402f84822ed40008bef04fa2fdc02e828b180a09bc12b82c3178e00bc1628c070b6214cc297853507520eac463830906863d2c3c5878f0fae1d0c5098083180210ac3a4426f84822ed40008bef05d6415c5e8803104fa0a2c5fb8bfd180a017431a82ef180210dc43a873f10a209bc1a183470f562fea177c05d00022fbc82b8bd1006214bc3a48e8908560c3c1998875115e2fea175c24100022fbc297856b0b52158c60582eb04fa0a2c5fb8bfd180a181c38182ef1f821d2446a846685df301431a8bb500ba00045f7856b0ac630042328035086e1974411882910a21d0c137808506e60d1c5a3833117f50bae5fe8241176a2f44018800117de14bc0e7827d05162fdc602805d0c6a181c38183f718021d24215858a848300041448bee81a3012412040458c1618d432d40438c760baa003c52f008900065fe800117ee0c7c1778bf907ba001c02187830efe1edc3d080d105b10bae29985310c32400a068cbf905d603445e542eb823e0a1c5da40d197f20f74036864104f60a1c1a18bb5070a04940e581cf11622f1a021c31f05d5001e1778bf907ba0c7c602860b049e1dfc3d080071d4e301a003c043000e2f7a021c52f008200e46008e91178d001e0008bf7064a2ed403382ef17f20c7c602860b049e1e1c40287370f0a1d3c12285310a5e14d40218049000e11441208e910056300c2408bc7015204a40684043864a2ed41778bf9180a0f741258c011dfe010c0a488bb17a20e1c2158433180612cc295438785de2fe418f860b049e1e14768800117ee09142998531210219246048c0b0c8e4012192c2ef049640b2177c32518120bbc1eb88bc85df00045fb832518120a0c5da8647048a14cc298856b0ac60bbc33986010c3218843118c05181630042328703086e2e42177c00117ee0c946048283176a00cc18f824b180e3abc54987830f0a0b443db875d0e860a1460282ef0d6e300c09e8bcb00b60e1c32b88c510710e1e1dc838b0a6614d4410872305d90bbe0008bf705062ed4019831f1d5e1e1c39b861105de177434143458ce61aa2192c69b00022fdc2d7856b05060a14602863105de1ac43558c03180e0d142788324868b15b45ef88ab0e490c965ef856b0ac60554293852909561192177c31f176a00cc9098787100a182c125852f0ade158c32c865b0e0610ac21c84371816300c6008fd91fda07e402784ab17a207ac16881cf132d0bb65ff83d70ada15bc5fd8369071a0d145a5407f80a60672022c42b086e10e46008fdd1805001e024852f1fb23df42078c0b0902188c3818c070d721a1432c4001863e000429782eb0f0a1d0c00386170c2218543058c01180e302c6028e9121a22f1c5da803900ba231c041807f0856073c0fc8bd0800f0004176800711562f7a003c045178e001c1a38bfb04920bb4460826704960a42176c2eb05da30040208bcb171630243918000800f01145e382eb0efa1e944288007176a0174134400784d609a42ef800700be0bbc5e58bfb04922302022c2eb05da300402087830f6e000412580c5064a2424605804506862f7c48683870e063014549828f059501165ef83250496242429a85330bb22fec1848341008a14bc45c49098496000417582ed1802010419285d917f624245e8820917be411c486c3dd17f222ac5e58b8b0e463022484c52f0a6a011419a81a28bb3099c2d8852f0a6a15b42b782e5068e0dac1d585d917a201140ce81df17bd232e0228aa88bb314d40ba820922a6282a192c2eb05da300402087850e861d3c0008267176a0174463808317be2ed421a8c03118e0104125852f05220554455894b17960fbc51842ed8f0e20143c28743000214bc29a82ed178e00e446585d9064a2ed22ecc52f21a2301431a890918061764215865b0cba1adc3818c070e2e302a2ecc5af0a5e16a42ec49098a5e16a4228840b1fb22356255871c864b0174463832500fe2f440e5819c918f046446348cb800201240298bb517a201740e78325121a231e0928bcb17be22ac5fc45d99fa6102a176c787100a1e143a1852f009e176460182ed180a43446368bb5085600cc02e8085118b21d40e588b191622f422ecc04f0a5e3e742568c05231a102c31a8c0b08561c0c32e42ed8a5e3a44603804f0c6a1adc32d865908561c0c7ec8c0a85d70bac29788c48003099c297856d0ade0db417680010f161dfc2ec88c58c2e18446008c071d2243a45e345d980021e2c3bf856d0ade099c1b682ed05d7094c0168033007a2ed45e888bb17bd00062b6856f04ce0db41768bff069214bc17587a50efa00047a5826f180a))) (q (q (ReplayFast.packedGroup 6 0x6c0db8fee90ff14dc43f4a0b8be6282a50bc209225607924aac3b1076a2552347cff9022113a673d88fc818715bc2b981bb00563a94154847701ba16d41d582d101860bec3478695095e044430086a709d11fae3f58a68941717e4354499f8762267a433c10510cd269e1d88af690ff061448847c1835a42d23cac1a9216e39923bbc3b114e11b767f98109005508a65908b23160608a436e8b1f141620ac40c87570fa22034735877715ca1bcc1bc8e1f1d0229dc5868ebd129642ac71083bf01e221fa36ecb030dba1e544a582d7163e1ddc065887701e2282c7798a768f2b1b74581822914161f7c53b4793845e3f2c2b28fcd013e06f43ca921b031a3cbc8be802b06ae040403a46dd960608a410781f30dba252c11b82d7163e1ddc2858585105640ac40c81750eae42e403b81e48dbb282c58f81f310562044403880d0b0a0ed4569809f1cd606f417986dd15320b8412b913523aa0a6a2e0c3d110fd14661e98fa11f26285a1e2c1f30de606b41da8b33078a1462114cb21134e2c8c3e08b0306ee1e4c2e0894b04720b5c80780cb0a1e3b3450582290b3e231c1df80f110fe29da114c94b09022ebc5458201082e3a5c1e882290ad215cc8368b671e3117063e086f316060ddc0d683430f261704505838b163e1de428590251c262aec1788811203601dc32783bf14ee080454c8919149b0b8414c47c1934e2c8c5818a4d0f262c7c3e08ae512960ed456987791026210c28582d71fa21a6c361867f0706167c1df85c1145e3e4c1798edd0e3a1b54374903d0aae00a47fc8b1a8f832c7c3c98a4d0f822b9477980f1020a48243bc880d0e56419c58d47c1949a08d4581807914d61f0453f4a4d94162c0a518cf431e2528660828a178d4e1a941168e1d224e3c02509c9ed1ac5282e1d88af488f311e433e49efa1520b324ecc1bb03d9275635c8d5e93a717dc2fe86a893a3032c43b49cf8b660e9a4d9c2f5210d1e4e58f87778f26280a2cfc5850eed06d62cf87131ea206d420c87fe8f2726cc3c94261832609841a049cd824a34a24d9c3b116051e4e3c98a028fbf08bc3c047938f262bd23ddc3d30dfa20b40dc822d1ca216c404c81931f8e44ea3c9c79316261eec3ef481f81c645e23efc7df139a094453b47df8b762c0c53b8ae5164615843798379103e1f7c81e47bb8f261eec5818ef713a11eee5818ae51c3e39ac406882b16451e4e5018af50f26273c4d38793162608d44d98779101a39ac7e883cf229e28bc3ee81f10cf229dc0d48b23005201e43dd894b0d4e400458d49b3934e274459f8a8513662e924e8c3b515a5273e12889cd95a60ed458149cb8daa12124dcc257052d265625682d28f272c4c501879315ca2c8c83c87df8daa121454c4793930e26e44e085bb0cb227542e98811100e471436a848513291dde3bb879321551766052829a8a330ec490242f1878a06cc1788519105501be037856b0b6a220c3ef45ab8b561c72298c5d90a62260a4d8c5071235265e2c38ee49327421c14a497d8aca159c32643e987d20fac27480608b7b0bec3728b830da515f62de857c8bff162c01080110b8a42542a9858f1fed17b63148281048617fc8308e6710b617b41b5497392fa25cc66d497d9b4e25ce190831119b125c62978f28921b16444864911a3da2b4a486c5c51d1224322a9c5c50aa524367e48bbc921305c410348f38022273246ac2d50256047c42548cb8de6173a463c517156238523c7c1071c711d8e3b18d01065633123b1c31f0642330239ac735065a0c8c68047359a9e0c7c68643139a0e351c1898d3c8bc734ec5d1838f1a39165e6c383171ba908f60dd859682ef1a5c2e38762801b1bcc83c837b1e2a05dc7c0805b001a1cd42f1878f11e608f41a948c58b863faa45fc3b515b11d960bf87651d3d22f64088807101e390c2c1853b086e1c1a45dc3b5159104b60969016917307ac0f281b9046d205691a8814867b31cc19e817503a921b632b85150d8920a6307886d105122c645883b5075e28ea458ca1907622ce221fc6ad0d6a34ca1edc19f07b60cea158c2b320160ac410285b485b70b6c21f8ab2915f3e1411647278b8a1c9a43ac6ef0ab63da236dc6db0e71078e1e881e29053183c01d83f490471aac7c748218176043a3ebc7d7024604ac60f47d79866048465247b79a5e30f40928c8a8f57171c260413b827642122a1c61d0a851e962e18ee88f1710d43da475b8eb62c5c2888b0a8eb7141c28689488d0b171c25f468397c60b7639982dc8cb32ec44e9857b0b022762324c83b234a21ba310c00f1f3d181e4ec89cb13a235ec4e745df84ea0db22ecc18502fa27022c5c0111f1514c60c08a4087ef250416b8ad6870f14d475b43258442051411b42ef87b20ee2176c38b1cb90bae29c8a0285b70e0c21f899284831d3c3d18e9a83431854129402f844208d2003c5a90e3900060008bef000e00bc5fc8bfd07ba095c549400780022fbc29785350eb614d429985b1000e0eac184834307520d5c5fb81a1178e00bc5fc8bfd07ba2f441908209141d06860178bf917fa0f740008bef208a301c0d0828d180a1ae431a82da834300045f7804d005e2fe45fe83dd0a5e14d45da824103422f440e783211361090629785350ade158c70840078a6614d41858241000e2ff45e38bfb00022fbc2b6856f0622) (ReplayFast.packedGroup 6 0x24fe04f8fbc8d3f1a7c19d42638dd2098a487cfbb1e6122c62838f049137027c79844d1882a13d426848978b5216bc261488f8b6208b2435c02900551fb612883b115f11f4e1d888ba8f9f0ed44cd47c187622b6a3c9cf3d1c391e2e242900b22891dd61d887ce8e2b095c89a869f8fa60ce21edc3db0681071e0e3885b1d4a483a203c5810fd901d61da807487cf171c7118407097901d656c807507ce0ec434f46dd837a1bf48ac83d3045e08ac08280610f251a7e77b8afa8d0b1a5487a4659a24e46aa303c6e522950f9e1f385bf164e15ec2e98573901a39ac5758e1f14f90f9e46483e7164e01d40dc856107a23bc407884030af616fc2e988190eae203c72189511652145c7108f11163208243ba848488073a6459443e780ea16fc593857b1e3a174c40c8757037215841e88ef101e239bc487893f201615b48a28ac51c422b02159c22f1f9909963e08afa8293064c79041418d3e179439f407580ea26b453e8795164d01d629b8149056601d40a0920d07a61bf4303407582820acc0a48fa1038a0f4c37e839500ea14dc2aa8369105a0a0c32382f705ea15cc32c82391f4e12442d88e27021e099426f846307ce100c36e465985660b8454f45738292071437e83d306d20bdc7d085550c8e0acc41683950a6e08ac11682390b5a16cc1708573002e19641a2910b1c4630ac0ba8ac315823f5455f46598e3a2b0c4cc86d511250ace0a483d30dfa14dc15981410c0e097a0a0c1411161181e0e2839504ba0da441682f50ae603f40828061005515ce0e28395045a39442d9839180c241246158594856705241e9825f029207141e986fd028201d415980fd020a018445882db872a0da44d9829a856705240e283d30dfa0e5403a85371c5208b40ff829b0146421c2ca904884cb16548f84149872205060a48979029226fc1e88141135e39bc33c826504720b8c15b89b484cb0b8476f8ef1034e29da0a0c3d104020524737891903c60be403a8537028208e417185c11c3619a412b81c3021e0a5c27287150e32485c1a04141829239bc33c83d10402246403a8141056e3b7c77881a705b629da0a0c29702a2050483d414984020f440a4878104723bcc0828fd10aaa3d0c1d4414984020f4403a8149135e24643c58265082e0acc0764265829226bc03a878b0a6e39bc1e8820112323aec33c8293135e0a64023808b04ca15cc154806117823dac7a34265808e15cc8e48264829308041e880751232052420b80ed04720ace09f829882930f440a4825f84722f020a4c0751cde21ac1e88bc103c60bec33c869b07a2080448c8ebb0a6e196414c825d04be095c03b80a30292054c09f840f20160acc7788685004a069c7fc860702fe074c639881114fd21ae03a83d1040224641494573820a3bc483d857302a6219c435888e80eb226c44b889b00ea25e63c089791de501d644d8075135e39bc545828b13692a2e1e88239028603b431d8a8b1cad26d629b819f198a1d8c4da4a8b820a3bc483d857302aa44cc5f2489b80ea226c45849b582fe26d253fc9c7164d226e03a83d104023aec44d8fa10e4a105c07689190ace15c437b86fb047204e40a2813f1cc20a4423083e9200e3a241558e1d059d226e10083d10c76226c3c08ef30472041472b83a8913718ec10083d100ea3aec29b89af12321e2c7378e57020a3bc42b4857310ce21ac53f828d0c3e3f0444d866294ff18ec72b810520f63bc40828291012a054c447478b8a6e067c11c8d29198a06141fb407580ea1e2c7d08391137f105c0768979828608e23c5c0750a6e1e2c44bc39111130a142aa47c187822baa3c5c20107a23aec31d828b051e1f048398e6f20f6386c33c8e5721c2139426f8f890ade04148a2871505721c648a58341033a005c02990070f160f5c6a88d53187232240938435111225e23c5cc37190e351c6808d4b1a8a123c3c547c187a208e40a182e102aa3bc42b98e6f1cae44cc73945558dfa0f4c6c6439187622d4c4df87c1170901d603a88c904720f445e040ed9532313203ac0ed112e15540828e33236601d444b855501da0414719839123861bec53f4391912e155407681051c6646cc1c88a8a912f091412191b501460a422aac0ed0aaa186403088970cea3aa453fcc4d1191225e73788c88aab018444b8555020203f453f825704ba40247b5802b07a20804894912294ff03b453f80ed05a604e420b88c894ff04048048c4d082e0f447e885751e8e40422aac89700c203b41c8807584ae0a0412e828d00e90e46076853707220b4c06f80b50aaa0f44464c3b115f515567b58fa10e4a38a477886f7061a1fc419c439181da0e4467782010aa9225e03080ed1516097c12b828104ba0a3403a853707221c9479785670ae21bec75481451cc2167444b407580ea0e461e88f1c80eb1c942ba857100ea3942076c8c9152e041431d80ed2386186428f8c2b1c6a028c1f58fad02b6037c391908e81db18ec54b810501da2a2c3528723020a38a429b891320f63bcc7788569034e15cc0e1886707220b4c06f915f0292477c8d9439187220b6c53f40ed84be095c12e828d0cc6147c71a882501da056a54cc3d10aea3bc2545ce6f15150eb61e8820107592a5e31d83450c76395c7378a8b04ae39bc78e4a8b859a3c7253fc2d314ef2b0c814899894d7128425885b494bf)) (q (ReplayFast.packedGroup 6 0x85470f8ac6842b0ed40838a6c81030ec410a81b1010206f437e915913923bdc4b08ab911d2098e17085e081030ec457b81b1042a13948e089c91d2601d43038229129a027c040837907ba237c46e8aaf05c21d4412b916516c60a6c3208e1d059a0aac300900704c618745b088f51b75020610a84e5129a06c48e089c90c0e2a6c00fc09f05c2095c8b28b31053640448d88641003e387416682d305561804131861d11ea379c6a18c5f196e37b4040814d1bd1178604f916504ea095c14d8f9323363874169913f22be17a40c691dd0cc514664da86a8842b08544d344e5820e29e21e6c539045108560d889c91dee045c083807514f22b9c0f991c106f206cc10a85e0810b00cc042911514f90bde0c682f51eb107c61d8825115ed0766294852723b62d4424241319fee0b4a083c1b1026207641d8810703e2251436e88ba83e3041c4d98811100e01d40dc894515b608bc379837915f23a2c813410787621f4c08b89b31026210c03a81b903e20f4c37e84bb072a0db417b802915223e8457c87fd0d36191c28b86c51c3a20b412b8657020e2bbc72b859305a242143dd41f195222b6c3fe89b31022201c03a8585238a1b543e9848515e2032c28683790b7606e42a68f11077e03c411681f1235640aa130c6ef0e49076609881b103b2098477b87df153d098677b89b310321d5c2aa8ef9079a3f4477984bb05fe0c04323806d04023aec77b80f11cde1f6c1558f4309ca137c1da802915ae00ac3008e2107ce2b3a0ecc201026206c42b083d1123214640ec8943127a01d44d98811100e1bcc2c283790e1a193c4a78e8b1292095c7c641d98ac2170428c8e6f01763a4c11480f104020f4448c8f2d136620643ab80750b7616140dc826115d20b5c28b8e212086031410487391eda1b541f686852016076455585c709851a162428ae084c326cc408880700ea161437983790e1a193c13082e3153a1fd474591db1529098603a89b31022201c1bc85850de61c3432791c50daa121434282d504c11a1603a89b31022201c1bc85850de61c3432788190eae1a1428b813300ee26e2342cb17219221da28cc5610b8226cc4088807101e390c03a85850a3222fc34282291df62502342c561040206e429785910b8a01bc2bb81e30dde1bdc3858e0d1f2114662b085c101e226cc40c87571022201c03a85850a32471436a83b515ae2a3471086848a33170407883d1040226cc40c875700ea16ec2c28ae905ae145c71083b520862cbc55080c50b8e1a5c2428aad0fba078a130c257052504c6098885d134d041e7d085550c8e0f4c25d82f503721bf41ca85190d4a041c89382610055217610083cd0f8e2722098c9a70362158409847dd9336435a098c0750fba2b9c10a8201036206e403a86f307a2170448c81e301e227245928a9b129a095c74982290afe16fc48e885d0eaa388458a84850daa0cd475c91db04122c3c28a8130923b3a2c3868b0f0c9e3e323eec37915cd06c60d889908f9f0de42cf41c3a09a198a0d8c99f135601d40e18235131e01e40d883cf1fa228bc34d87cf0fba0aac4d48029123a0ba44d286a7224e47320d8c98f00ea070c11a8079124206c44d949219376248416b8962931f263c0e1ce6f03861e047798fd1047204147a18554838739bc1548201224a078c1e8807512321f3c17c89a91366204440381c3133a161437983790e1a00a43278257123f0b844c941c39cde0aa41e882390b82105c74b856f0386043c26f84e5228a247c6a983d71a8d2ace1f68552956300ac12c8f430c760a5254fc3b512812a661798714952f1a3470e900716b51ca62df872900e9275e4eb80748e5305fc1c187290abe3ae2545d035075120263558808919f16cc46748bf917e47a21f4c3e92115121e01a848682cb0c540b24a7f8d6238aa2a6c54d00e929f60198eaa921716fc48549bf809e3e724d9c82b00e924fe0a38ed483d324fc0f441cd8b12073204dca2f013510f6375843c935b0f3c664441b8a2a106a467c5af119d258e7668074904718c441145a386f2168a3a2d0330e8a047c80c49539d86119a432c0b710c91a8613a83648993132435048bf86f20dfc4a9483f9ff231323eccee913351e4e3ec87868f17063c0b944f585e63cca0e3c1c70f250f8630086e7080a3afa132c46d09e901d645f807504523a4c13283e1164e26b43bc880d1cd629f441f8afa8ae71bac8d443e184ca2c9c1f089ad14fa26cc56c43e1935a2c9c1328075045214bc2b983cf1fa2171437589a3119a1f7433983e08ae715cc3bc44038dce1c72132c07504521e2c11c89bf14fe26b4593807504521e2c11c89bf08061de440c87d104ca2bac0e283d3045603c43758b290ef220643ab83b112c6388455e848516f909961a1837704ca0f7a4dfc52f0402170420b8e97038617142da80bd09ca043a3c5c78b137e29fe8108afa937f01d411485c514fe26b43c58b27137e2baa53fc2010a5e3bcc7d081051c961aa453bc6470aa926fe3bc881118e63ebc56c48c99c3a268a3c5c07504522324297820107a23aec2e288810dd6181c2da871d1cde1e2c80585590d2604147fc80ec8b430b842d041ef83de1802342c485159d13d627a8f7e8b87170c2ce86851f9126d67528e4a936706a47cb499b969238a24ccc18b1c9525e627b90671f7e17524a8c37720d5) (ReplayFast.packedGroup 6 0x29a202bc0570106020204ac6ff0bbd020e04180351e35020e10089b3102231cc01a801704a22a3c20382291cde402c4b84081806a2a6a02bcef9006b020c4d9881118e601d402b8017070600d41d88795112a08a40ba85c5096a020457c847115dd00d601a87770103015c0418107239a0202041c017010606a40f98057039600d411a808100ea0e0c03c8095077e46e43e38a2f005225342d685b1164a1494587819904521ca43b286d5090a2c520ccc2f31f26268c0cc858f038d02560418075002e015c2c68383109e275c0ba85730451020e01a8a7880af005c0e58035046a01d41da805700f229b202bc3b5139226cc4088c73101a39ac04086fd002e01d41c1808303e60ec40d487951cca2254564841104520efc0ba8029128222a403e852f0b8a400456688cd00ae2b4442d917e81070ed4536803580ea02040e280170b1a0e0c0e581d904a23e4c0f885bb1366041c40788110fce31cc37e8fa107a612141ca803505aa020c0d5802914320ec40148af115e6095c04a91650a1611b451841ab81021fb40ec408385aa0f4c12f403581023e8434d81d900ea07c4083848507a61bf44d988131086203c72185bb041e0d0c00b83830a9a0ec41098117042a2d3c0ff8229205205fc48581ab132e00d4041873f0f860f2a0ffc69b04a2071429785c5134622bc33f81ff0d821b0c327850b11ce095c17082da842b084c0f889b300ea020400b838307623e8434d81c507a61bf41ca81d9020e1214406872b1f2609445bd88eb14322dfc7dc8fd7082615745bc8ead205208a2109c1f11366020400b83b11f421a6c0ec8107090a204c4218251039608e4767871d0cfe2be4361850b0a2e257a0f8c08103e207660408fa103b2084c3e941d981023e8434d83d303b226cc4088c73100e01d40e28017039608e43c08fa7045603c41da83f715ae255428b909b118e19fc1048f2b1e01076604081d91f421dd4109c1c507a61bf41ca82011de61e041d38e6f020a03f409f810102860bfc155806115621aa20ecc081002e072c11c87810ee9075e71782ce81030ec40404107802e030e36a86eb112608a2040c01700ea0e0c0e580c303b216ec4d9881118e6020456d8ae9020e08a4814879502fe3d340d38a6f132e193c1e8807703ad041e45683830b8a041c2388a6f15be06243984081936620446398807002e01d42c683830396254483c8081003e101c7c081750daa0efc327822900ee154c25a84850b8a268c74a8ff718fe003c84e829505c208e41048c8683b300a4061801700ea163457b8ae711862c941e28a7907a239bc10081e3020e0aa448c82f904523ea439487670e7a1b543aa8861090a095c00f8b150c9e247c4a6900d0b81075e1008e971de2246411c81b182860a62083c8810c0e14bc37585c51346232424286930df620fc2ac40c3802e072c03a83b515aa2b1c56485bb1366254483c83c5101e05d448886d514da1f9c2a9852f0b8a121410083ed0b6a1c7456b8acf08d619fc4db409580ee025404581d71e5e069c7a34081802e26cc4088c7300ea3e0403b858d100e007c32781ad0de620343d683830a9a0d5416a82672131007e37983790e19005e00f8f1b002e06c4061809f05c22cc400f8029010226cc4068e6b03b2387c13187c08187007c78d8107046e007c0d881d9010226cc409884300ea030c1df870f07862f048188aef15f20b545a7869b09a5030e03a80810b0a005c0d885bb1366203c72182571d26041c11b82290d3e007c4068e6b03b207cc40c875710221f8c10981a70aba3c0c1d88aef15f22514288865723a60b5c18085d8803f005c0d880811366203473581071dee1fac04089b3101a39ac0ec8e1f0362005c77b88ad0c0e00a4407868904ae007c04f82e105360a443208e1d05a60b3406282ab0cb243aa00fc01f036201d404085850b7626cc4078e43002e0f944068e6b03b2387c77b8ae9115a00a40f98107046e250c28b83d71a8e030c570852b0b3240aa00fc01704ae06c474980811366203473581d91c3e3bdc57288ad0c0e00a40f988110fc6203c72180750426157410a809f0ea2007c170829b05222b843208b2b1c3a2b7c16682ab200d085604081d903e626cc4068e6b042615740d381b100ea16142dd880f1c86005c1f28e1f1dee2ba47498ae5115a00a440887e3020e08dc8f9894324363c0c2a6887d15be2cac571821515c117662428af087cb1c542178197045107661d8810703b229c2180c6d50416285c39c41d9802e06c404089b31022201c03a8585020e0c041df81d914f629bc37983790e1a3a1c534864f14ea095c05282970536427417082371b09076600b8ef70361030e90d825707e6030c10a81d88603005c0d88081136620643e88811100e203473580750b0a041c53d8ef70fd629bc12b86f306f21c3474383df0c9e29d416a85d8842b121410a8b511d4a0b8e04681e4842b171c2428ee916a2456a00bc7d3076a06c410a81bd079e1bf425d8f09105a0db417f830104ea005c1718029151a457c70e83e505a60aa483242e3802e0ed41708a8c802f08541e78107046e2f040838237042a06c40de83cf0dfa0db413a84bb06020bfc784808105c60a0c13e828503ca07b40ba85910452248c0d18739002e014c36a8e1d0c5a40d416844e58b22243c7704215876a02044d9880d1cd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8458442519f421a6c37e81c5044e005c01a817d0ef20ecc406880f10222ddc3958e43100e31cc1c090251f56227c2ae8b710daa14bc2e28b75122211c45b58c1d0b1e3cd45b684cf16dd07564088c7303a9089e03e807483ab391456e41d38b8e219c2b58ee88313005c29f41078a22195c55d407d928a005c03e8201006a1de44088c7304a20f4448c80c3090a0754114817f123a2524285818904721704487841720d641b4083418980fa251401a820107a2030c24281d5045239bc15582511232181c0e9818883ab181c1e88201224a22040ea41d3835a44943bc881118e6161c00b817f12923ea47ea81d3120e2e4403b9007149906264a2807d006a080489283d10186121473782ab0552078c17c82511232181c00b88d716ae062411481d592e2232446786fb0d4e31320c4c01711ae44940bf8fd505c2421c8ba8b54820f27b41a48d1480fb005c03e8aec81fb095c19f407d81fa25140fa80350ef220446398107047201f40c481d51f5241e40ba82290daa12d42a989a3090a1d6c29583b11fe906263bc880f0fce161c00b896f044e08a437589a3090a19fc5d58b9b0a2e40ac06581751566125a03ec7791022161c00b8b5f12b2089c11486eb0b8a12145748b5700fa40ac0c48b54844f1de44088c73101e1a24449817f0daa3bac2428948820f00d43bc881118e6201c40687ad01fa2514113894704521bac2e28485020e06b40ea86f306f63c547c081750c9e01dc3b7833f05ca0b847ff8294820f251407e81f5006a251c11486eb090a268c2e2852f0b0e005c5ab810715d1089e01a858703ea03f44a28017044e14bc37585c5134612145d58b9b020f142c083825705c20ed2113c01716be06b43bc881118e6161c114889302fe1b540e980772352095c17090c52021041e06287af18fd03f608383d3038a1bf41ca872503ea3e4c4a280350ef2030c4078813090a1a247218843044e08a407e817f121608e41f68ecf1f4e08ac248871d0b6241b434983911c3a3fe431d8645021e15dc03187668723005c4788eeb10e5089e4a2848507a61bf4392869b038a0e547c98017134619fc584822714ee2322113c017120a285427d877111dd03f601a8779101e1a2406183d3038a1bf41ca872503ea3e4c4a2822903a203141138a771c3a3c0407e422787d60e420ebc13f047104c674a813081fb089c116872501fa050c0eb4949802e2d5c7d48b9a928f1de44088c73002e2b747d48b08928b005c549494380523bd212ec25d06812506300893d89a619e433982cc92771b548e341818a6e0602486c017240d20c64d788308b973a4c48643b189720ec2006c00d03a906d62e581b48b8717c42e143e78bce0f9a497c53514bd24ae1c38998924f16e44bc4829891e20a2492c0e3039924864098843169d247e34d8260882b14042bd8657082a10ec29c85ce922324442888b6a923b2ba47d48baa922314042858b6f1cea2db2472cb5d002e289a2d6ca87002e278a20dc5ad1dcd0eb61248247075a23920e6c24720463942063c20f018d01f628a807d100e1f8c63981cd0835243e00b8adc9203179c82c41878062061a47dc017128d23ae0fd8a2c91d3005c4fc48e7802e27d246fca85002e278246ec95d002e24aa46cc93b002e2492463c965002e24ba461c5891ddd22ee45d89c4917f34dc3818d30906320c44de48bb97560e045a148ad83e62a02454cd2b1912049461c489d986e321c08c8ca690fb30dc4e68c8690ef005c4f34865802e3ec210bc505042d218e00b89fe90bb005c503484f986634b421b8d309093005c4ed483f824604a460a481b824e31ea40ac01714111ff61148a408fe7005c4fb47ed802e27f23f5c50b12cd1f760d485871ee91f4e33984df1f491f1e15f89ea8f87005c52847c1832212d23bbc77711391eee5d5801714cd0606488887f030225ea3cac6d31c391dde00b88fa837f06fc5b2477589b22362110c13904411d9e2318594844301b411091a68ecb40ec53f411387f6044a072c0b5057a03923a8c42b0a551cfe31d83288e7b251c00b89268c1b206c3be860c810302045034729926e005c4b6406580ca218a38ac5ad1ff91c3e2d68fda8d8306e41164685960a005c50246818a521a44295466388e6438a32dc0ad0781196630886370bc30d1c70542db85b6281a2efcf6b0459176642d836a8b33098c4ed40d7809a015426140d381a6000c06b4559821a1564552455f8a5212f21d0c4d907422a8a2acc06b0219153673f8b688a4b1434592446d8c221a02208c42b0819042e08b810a830f073c0c342b18ce60aec15843f78cf20fda203c0391d810fde15c901c87cb113c74a43cb8c6a196c4028b80808b011483f8e36878b206c3be823a878300ec74183f4876b03ac16543b18c463e8a194c4df1cad0c7631787f2860327ec4fc83c113ed0b6e4fd82d7124d098e49380f9140103ae33a88f701d60ad212fc8f70b69033e0679100842b066c3bd9192842705ac49141ff971e0fbc5cc41f1902a24020ecc0bd12e1071e18e832906a106ae29788648333005c5804163802e2bf207dc0fb0abe058a083c01715d9020e0b390948103005c5834075802e2b2a02bc0cb12ad00d64d0801780ea005c0e58383006a015c10781a9046a0ed40408795109208a40ba82090b8a2a3408389a318fe321a02bc057006a) (ReplayFast.packedGroup 6 0xa961239034812b02542978591037a3cf20d8c685006a27d204ac2a5036206f42378e930be6025437f827506d6103404683eb09ca18e48d2446f84ea1552235c017006a1ec45a0440d8b223cc47f291a511563bcc11b42a583621bfc2fa85f307d606f42c88e9305c209d404a889b06d646947a289ac8527171438b8697081a3afa0d8c1bd0b2214bc0d885cb04ea412c14941b18a5e16440de86ff0aee109c152904b0bee17d42e2836b0532027c0d8846b031e33440d5446b837a14bc2c886ff0aee109c79e85f70bea0fac2e2854f169a129466881710b69105601a8684836316440de852f054a1bfc1b58095036217cc2f88e93059e0e743ed82b480fb01f46e38dcf0d5a374203ec07d0d6e1ac46e9407d80fa3722201ce030d6a1aec70443f18d661af470342c18582046c0918c98858332e40948c7c83631a5c1f581bd0b22171429781b105821c5c75f8f3d1ced06c638b8697037a16442e2852f0aa23afc79e81b087d717140de8591032a47821f1c205241d0ed674089fc8763339418f83210622333a1d6cc5b062e311a1c8c931006a25d219fc929006a256a181c939006a25da17bc3111b510ace83082b484cb262c452868e84bb15f449d8fd48193273c06483a484a302448c441ff9d4a00ac1d383031515075604689d8839b14bc8378591005644ec04c81951f8d070e1a0816b067505de0bb8a62836b161c2c68a648363014c09841a9895626520c9d169112900960128019002200840a0417794b62794174893682c7140428b8932828328bc71d412d8b0e06a43b5908281cf161c0d488552105032625e9037097d026e4c285d280df2044639880f0d12203473581f302fe06a47bc8ee303a101862e385a4806b00d40308591025a15842e081b90192005c1d68a93040225c42e2852f00de39bc2bb867b0df61bdc0d84061802e08a404d8bab00c206945a14061802e026c096803507e624140dc85610b8203241d680612162064c8ed803500c2005c064812d0ac21704114809b037216ec2bd85d3101e1f9c73783f303862e3c4a281d502ee2e62030c017006a04b42b085c10452026c2dd857b0ba6203439581c301e22e7c0738b8f00c22512073d0d909aa0994235869b173245142b68c4c8137026c00b81c30a2e08a42bd85bb0ba2203c72180e71611026e00b8035025a15842e080f10372070c54983d107e639bc0a0859300c204240ea809b0292073204dc017122e274447840618b26078c73783f30ac20f4403088210136003c2108163090a3c3a0b1c335047905060968017006a15842e081b904522a4c73783f30282058c0da81d582120f4410085c70d2e1fec4928aac828304b400b80350ac2170407881c30a2e15ec2dd85d1152620443f1880d0e560f44584819910ea058c20a85cf139605020e1c035025a158447d41778196005c0bb88f907de38643f4846f099906d601a8017116a00a45818aff036a23e47ea83f30daa05d412e90b0836b005c5818aff159605de0c28fd482832c0457e84d115fd04b600b80c915d9039e00b80e68193005c064833e81cf3bec56540c9802e2c1c07380350192164c21583b10b0a07d41c581b9039616ec00b8e93045204b40ba8193014a20ac39c880d101e204c65a86d50dae1b6439586891c86210c12b913504a2083429e82e507c60fb424280f507223ecc32786610cbe05dc863868b0dee3cd40e1857718ba104c0a0902b024a2e4c36386c50d3a20a20a0c87112ce25a40438fb90d3a05020bbcfb304ae3e4c54b8889044d04b601a80c90372476a07ac5170fd5039e01a8ebd01930ec401a80c9032e08a40ba80e7002e1b2c2dd85850ba2203c3448e4312fe1b5407a8fd5196a121457f40f583ea005c4b28eeb152612145c340e7806a027c36e822f037232d4170825703a903261d8858503ea0e2c01a85bb0b92005c15986cb0ba2203440788110d12390c40385cd1d2608a429680e712da23fc4818b8f120a0324549825723520ce436a897f0a7605e41f681ff07e2171c0bb80c501ba038c1128ae922a61a2c37981fd0e0e22f477485b50ca604b45cf846b01ea1f8438881b4844b0f4c37e82f72309039e1d880351d2608a429685bb0b0a005c15986cb0ba22044403880f1c861f9c406830f03ea0e2c0e585c9076a089436a897f0a76060c1f58a9304ae0ce48a9868b0042004c0fe80e7100211ac38c85b481cf0f8c00b87110e26100c32886570caa23b42f288030efa1204065859b1dae14ac0738c9288070f8c38487070de61bc44698b55070a0fc43fb43eb8b76005c46388cb12b10ed61d880350b9a16ec2c2801705661b2c2e88813108606e41e98fa11f263e1c04a869b044a1ba419983b5169e2bf21dac3d305aa245c4a08a92844b005c11242b3856600d21d8c01716110e562818b9e867f0ecc565425184923c1a113c9ef05a508968d48a9283ab40448d8829b232a0a4413b822523863c0203ec6ab1b9500d600b8227006a1de403e858703a901f603e82390f02089c00b8498836322042e28e1d080618020d3c52f0f4905f64cd901480fb089c03e85bb002e0944418803502fa1de41d9901f20d6265c40881a716962d7c03b8e9704020f4481c89191de2193c0d84251838a0f4c7d0825104023bcc082833f12e219dc04a86a8867f089c00b80350ef2203c721817d0452)) (q (ReplayFast.packedGroup 6 0x1e022f5c5831161166608b8598892f244c166437186fe0dc218ac6b5092d061e18a8186802b17ac00a46958082482a2fec2450eb50a9612382a48a7f092436784a287cf17f429f4015802a0f9a248c0e30ed50b061608c95196604746d941238922048c63c81291949048e0918b88823f1f5c6978cad023e30f2090c12100161c4c34a8c208ed7096416944af9846048c6294121824212ba3b0c5d909891d6e058806d10d51cb626e83aa8e271c4c46a800a86e3005c1b88a2a8e4f291c01a8ba88e27235441f42a58c760a92179c2f3055d1c461bf83750e0f2d7401a8a1c8deb005c1bf837d13191bc637886f51b6e36b418a8ce08deb1bd437f831519c61aac66f46ff9b6a1aac6dc46f59b5e1aac6d546f18de21abc35c8cf51bc60c546fd46f19bf21bc418a8cf30d6633da378cde10d66379236cc1df04711b5e76991008da710dc2198c628d2b048c08e8c188243048434a44af909604ac40d449f895e127a248cd2f1916046c65640db8a1a036c248450d8a1a25ac2878b248a1b1434285896c81b71b4c1ca80db01eb03d45cc43958d960e544b646d3964a2e5c06d86cb8d962e74282896a8d97145c280896888070d9c00b8402890f342c6828ca3185a121c68346c7831e21aa1aac6f50c6a0d5235ec58713011a761e8825e8d2f00cc75743bb941a005c59a43b98776005c1dc469591aa212c08c8c968d272dcc00b8a3689fb183c76344038806296427e8a4e880714442808a4a839b1b1c86785d680fb01f40e686b9080514ee23a90d2885f1cb429d42af885e0aba1f4c3e9055d0f8e1f182ae881b1034157402980520aba0ffc1ff055d1a3e82e82ae8d1b24f415745cd8b9a0aba33dc81f055d089e11382ae835306a41574025804a0aba0a0c141055d03f607e82ae826304c415745c38b860aba2c6c58d055d19de54c82ae8ae715cc157452b8a560aba329d1a9055d194679d82ae8c93327c15744e789ce0aba31cd165055d138e27182ae8c0344d415745f78fb60aba25fc4bf055d17d634682ae85930b2415742c5858a0aba12cc259055d0af615e82ae85870b0c15742c7858e0aba071c0e3055d0afe15f82ae856f0adc15742bb85760aba15cc2b9055d0aae15582ae855b0ab415740dd81ba0aba12bc257055d0b4e16982ae8bcb1a5415745df8d260aba12dc25b055d0b2e16582ae85c30b8415740d981b20aba06fc0df055d0aa615482ae8bb31a5c15740e181c20aba2e9c5d314f600d459245d390ba2912185cfa107a606e411787df20e608ac0828a0b061612ea2a6c8510a991746019911704a50a9633c84a2805300a415241ff805207fa112c029044917360148cd080c300a403045cb805242c20a0c0290281170e01487948b4b00a42ec45a180523d722cdc0290bbd16360148a968afb00a46c7453f8052170a0f7c02903dd14ae01485a087cf00a41f341e9805207a228cc029224d140e0148f6a83ef00a40fb449b8052126a273c02923451396014917c89c700a48af44e18052216a26ec0291d49136e0148e4e89ab00a480344d180523fe2266c0291d5109e60148278899300a472844bf80523872251c0290c011266541801713bd0d9e1b38b8d173a13f45d344978252436a248c6cb13e225aa242c6b5099111fe323834486df1bf4122824907a607141b7447d916a005c4424429a3320aba166c2cd055d101624282ae87e3179c84f43eb8052091c811407580ea27d2167c2cf055d0fa615e83a485a30b44157437386e641c2149c6f31d0d073616a83f1080502f622384550aed00ae37e81bd22b200ac0e683cf07a602f41498b3723b90a4e01581cd07a60a4c11b9030852714bc2c8913b005617148378095017a02fc0e687230172458423f8ebf08861bf40de917f228e114c1e78e9302b60a4c7a0836b05c209f43248a93002e27a2149c35707d102f60e6872307a60f3c37e81bd005645fc1ff859120de02541f585c50a5e44ec4b888f705263b0c8b080bd08fa11fc3008ebf0da6114c8a3844306ae3f9411b815b07d30b842e5829687c32e5c00b8a5486db14042858b10852702542e281bd0b22063c2a7914703d5073637e802b233a06f48bf906f012a0fac2e2852f09a6146437e802b037a45fc26980951d261714354892b097500ae2c8906f07d63a4c2e2852f227606f40e684250c720f84015872309b613842da84bb052605c41b642938a5e17142da8e93031e2cdc8b08e7d234a3afc2f588690b8a13042028293055f21dc549402b839a06f4837852f0b2244ec1f58095084a0f8415785c50852063c01583e908f616d405f847f1d7e3ed42e2906f012a0734297859122760fac2128429031e00ac23d85b5017e1c7423fc6e70dc61c5c63b8600885307340de906f0a5e164489d83eb084a0f8427242af87d614bc2c8913b084a18e404a85c520de139c26e84e3110635a405c8a390aa21c9c5a686e30e2e284430082af0cf90f867d083d30f5239420e6c52f0b221bf40de8a290aaa07321b6ce7d0aa107360e6852f0b2244ec04a842900321bf4497906f0b8a081c4b8836d08fe0f8429785912276025421480190dfa24bc10389710b8a0db423f86e31d7e128c38e436d8dfa16442978095037a28a44978e930bf245520e6c6fd037a45642e2852f0f160f3c1b688cd04e60732237cb77002e28ea206c5c5237d) (ReplayFast.packedGroup 6 0xb441668e6f0295025619583211b1100c62ec82d101c6062c018819d08fa068c7648aa902661014100853b075602545a84133833a176401882d1031606c407181a31d9203840fa802b026507d63f5846b14850676018820f031605d42ec82cd05aa0b4407180dd01c2031420286d50dd61ba4372833503c63e1c2e9819d0b9a04240b182550e4e09d43498ba1148607d42df857f0ff21a7a13ac0351eb6290212ac255002e1a4c52e88e514ca15fc72d4109821213443484255802e1ce4394865b146a161472d419d803a1ddc01a8739111500c620285d905a2062c23e80e3033a00c40d180e1046e037423741f9877e0e941cd40318bb20b44071818b033a11f42e680e1046e03742e3830f0dd21b9419a8d8503f2075404685630aca13940188e69052e191c25184750d4a157a018c5d900b20b44070823701ba095434088a7052e3894317827507160d9c0188cfb1a3e30c46928d1d0cb2343a1b3cd6b1a16350468c8d4d188618442f0403186060c4c6848cff19f200c468043138d2a06bc6ae43038f060b7e3ae83b884eb171c08842558e2a0b7c1d5825483df1ab4633418b82d205ac1d581670a6a006c2ec82d101ba038416685c70a76101472c8a6b0b6a12940f790f306d6062a12ac39b07aa30e46a983671aa1062e11b8255046e0a142318371100609d4354818b06060c4c6918d3d07260eea181c403060601d41bf87ba831735346a48d471a3e062c653437187aa42721b5c23702ce05ac141825586d60e6c1ea8ca91a42340c7ef85db1a2507be00d82d104aa1b640f74255841e059c29a801b021e266c0df83d30472078484985d3031a058c0d8837104a9067683b819c864f0ee419388da9007091413a85188f670e3c1a4875e882b1054180475987a2166a1f9c2b5099a3132023c3f3008d04f6323813d06520b42388c42b03f113e630d853e86fb26ac1be8074870b005c52441cf963a13e458a41879ae60c5c6d44165839e0d1c0b287590f66061c00b838486e30dc438848018b2242240fb411190f204441038ee88d4b1a9423c47fd98ce31842478c1a8a4b143c29247118e221c9a27bc4f70aae40f23b2c6cd0dd9062e3b2835e817f02fc0c5422984521ca432d88df14ba0bc452047698cce3692373d0c109911b2e37186e7094519ae8cb87048b0f0cc43b4446f832a16440ea443d9c5e1c921dac6b70d5637da1cac58710ad0e4612c829486070e543658b24826704cc34241818302280a0f7d085037d05f67ab83d3038a1322099c371002e083c2e98133060624a4379817d1d02231a0bec20f0ba60dc409983030b2607bc00b89290de60ebc33588dd12960f44100843c82670c3c23e8371002e083c2e981b905ae145c0998a2b0b3e28f41df8813075e210c50d820103c639bc0be8845055639645108391143e164c79a86ef099a19ac1ff8a2487233a0448f91bc8267083c2e98133075e0e42099c371002e083c2e98133102a1bcc1da41338b82083c2e98371002e164c0998a08887b171481f843d20a904ce078820107a2145c16b830f002e161451e86f31022206433588070eae078c00f8133140605f4327807712e213643b6439186e2005c23783010b3d07be1b8801712521bcc187847d03720ebc33588dd12960f44100852f0b8a0ffc1fd88af07221c9486186f70df61b540f787fb9c1a15423fbc983006a270a319c52f0c651fc658287eb806a27ea363c6c703ea22b2363c8eb13b906560ca86c68fd3027c834418b83160ad23f0c16912451bd62668724893316b4285849887031bd4523838113051f7e39284d31f891f561b88a4706ea28721b5c6fd06d51f0e01d860f091e3a32394ca61002e2e9232dc229144905de592872902ee005c5cf82e9151118363068ce9065635fa306c319062e335212ac2551b3a366c6c48cb90c1a37d20b1c163002e1b2a2c6c07d010115ae05f8e5e812b1b9c371809509450fd61df84d3073503ae16580eb05a50d9e1b38403086a1f0a137cf93097d098e04a86ec841308245e9832b17e5082618c8317179d039624b808f8cf219cc1664057a21e005c1314047811a21aa01bc0370771001e02380070a5e18ac29982570dd9011e2978007080a3f02003c257000d00c61a3875e800f14cc29780070c521bb2003c00704de011c018852f014a028c07287fd011e1e2c59e887f00ae2f0a072c08f11cd011e2b1856b08ca187c299852f0dda011a047c08f17b20c84608408f86460cbc5ea40478b521c742b182430a661632003d0450a6614bc12d86ed000d00c62d785a9006217642614031848614d42b785cd0062023c724852f0a6a095c4914031857a000416487df0a421204215852f0a6a08e43f8804717da2f9c5e68bb30c1e00c41fa8ed1106a13f2023c23917ce1204121852f0a6a011c146819d17d62f34304803f07ea1f5473f8209059203944608bed00022f8c5e4420997ce12042d785a909862f1415f80010412196a3efc56b0ac61184146845e8fb7270400b89868faf142c28b893083871ebc0e1816b0f6321bc03a47af86821e923d4c76300e91e9641d807484f33e4c13c4795a0e6172c26d46d388721b4c6f841638f2a058c2828a588cd3386c33485028f2b058c49a478b91ce283a243c4871a111dc62708f1710d51dae27b8f388eb70f4483d47138b7238b20ebcef303ae))) (q (q (ReplayFast.packedGroup 6 0xdee219843918a90dc6231837b0361086610c837086f7371c62c84351b8104460888825039d0dc610d821d09910dbe2b7888e82cb31046658d3f1a96345c18c816484ab090c123802681eb1cf407a8525002e0f843eb8254822306c4088850907c10bae23182ea86db01dc0ab436b9e860b3a1b3c7dd01e207cc2dd81750322039c77580770a561cf205ec4cd01790cfe2c981b083ff28bc0ff43358c7e18ec2774037806e1c8482643279ac2358c3578d2e81330f746a34079810201e424c40478132011a18ec5b71ee50c4e6df84371b8d06660cc8a00861711940d841cf86da073a184cb9d002e296217cc6050795048e0ae81230e790bd61ea879f0b49055e0ab87450e79068619681a0800b0f243e2872f04d609a42ee800507110bae21b81b085c702440d842db858a1312156cea31ecd0aa620e81b0852710f41568aa281eb143407a8b9684cb0aac154849a84c71b4c6f9425594ae005c5cc422590c62bfa10bc38b092d001e29780070e9108261048d0d065e3302104c32d06563332050c0a10361075e23181b083a702940d84143902a2c2209fc4731fc606c2074c257053501862d1870706f61fda01bc7f10d0a03a440a8037071606c41d788e710ba195c2888061202e20444098807108604fc7d0869b169e1afc16a867f04ae039209fc6570b12007c3f94061827e005c3ed8143144a1bcc03041439f42074c34d894b0a260b5c490413f8a22195c2c4801707063a04450855b1022201c3f190391caa0bac21d40e9810203a42e28815006e06c41d788e71d26268c33f86850a22162400b81cd07ba11c44bd40e9902a005c0d88657140d00de01b868480c30de474040378412085c2b083d10fe220540d8803700c21e0483d84170b4603c4082869b2142020432b80171d0235542ad86f307b21cec511406180c200de10483d1145e1fc400b81b1006e141c288801514ad018610482170ac21fc440a81e31cde06c448d8811100e01840748ef303ae0bfc082810102860fac8508f43072103a600b85a301020a4c4fb406192362044403880d0e5615841e88a2f03c6162400b8fa10e4a03b42d186ef0dee1bec0788105028a04fc3858e810e1a296c07486d508623d7c0308a56842f1fc440a82090362162400b8217126e195c288891b05b6204440988071086007c3629209067d085e0d887f1102a005c16d85131026210c40888070b12217432b886d003e1a6c7d089f6841323a43f841fb91d22bb209ecc510279074e36e830a802b0f4410081d31cb211cc2e0856d0a6a14cc39285cb09a2137c00a41f587861af20d8c7ed15f9063629f83aa831723dc1674177837a06dc184416391c60f940b0414b837620da099c1b7031a07aa088c4fb0a1614441c240579cae0b4201bc403010100c616584b30599009e2ec82d1059a038406e80e3006200dc02b8405004e052c11c81b9026611f408884d30dfa00ac07c90610d521b8441686e71cb104460d88aa7082a0442099c5c702660ce48a9868b02e21f62099c36f0449009e02b803700621764168813303ea009c17a82ae804f17641688031006e015c20281330dd2038407181f50a6a009c0c580dd0b8e0ce44848a6b1dd214ec26687250d360e6c0bb816313d907d607180dd03ea09142e6827322a507d623e9153033b138427f418ba0e6062c83982450bfa136a0c5c55522a504ce01887a88223044466983191af904461958ce681f3179c2f9826281b7199c3c94057806e00c42ec82d101c2171c2408133061e015c10783d30e460ce48a9868b03fa39642da8a6b169212942e9816301b6328465f8cb1195e13a440b40db9c020b4406282cd01b6365c6b686491b220d7c73884fc81b7093c3be87871cfe1cdc06d8da306be381a06dc8fd0ed21a1a02bc5c70bb200dc09982d101ba038402b87230d4a08dc20286e901b6469c0319203022200741ea8c6f17b62fb45ee8bb306860c7206dc5c71f8615242118207004e146202bc5d9006e04cc16682d101c2015c3638723077e0b5407080c50bb2036c4d180f9031625ac496910f0995062e1df910f1cd903e616a88d913ba16b446f85bf221e3c4202bc2cd05a203144248017077e0b5404080f90e7a0b5402b81fb02c639b207cc8dd1466141407c82170ea504ce01885d9059a0b44099814b0f5104ce01b803102660f4c0d88405154e330a099c20f006e00c42ec82d101c20b34455821d07a61c8c0d88405154e3c8c2e9820902c629ac30640379cde1764168803702960b3201bc133071600c42ec818b033a0c3c0fa8cfb1a16340c01b8e0e83eb0c3c12a419d8bb204cc01885bd080a1ba423e818b033a0ea410082d1061e0e2c070848104ca07d4171825586060952171cca31a060f5c88742559d5e06bc01e8cca83eb33146a58d011a3e13a446d419d89a2167437a418b8bb200c40998339061e0e2c1cf818b033a39620c5c5d9006204cc187838b031606765e68bdb064e2fb20c5c5d90e46171c16880e10062101409985bd0dd20ce423e82f90b9a0e7c187838b01c6037453585b50afa1294213818b0e4216842ac8065090e0c0c189418b8bb20b4409985c700620ce41cf85b5094a16f420286e908fa15f453582cd05f2173417186eb03160674391897c833b0a0c3b3418b826614ec01885bd09aa101409986eb0b2904ce01887a90bb2) (ReplayFast.packedGroup 6 0x81e33081b083fb11640d841dd889206c20ecc4570361075622e81b0839f11340d841c388b606c20e0c58f036106ae21081b082f7107c0d8416d88fa128a0b1cb57002e28820adcb59002e288a079c8b7002e221a064c5f907cd031e76e80c8801b056c00b8add14e606cc006807506e626840a1858510561bcc1ba880d10221eb440385c51fce1c3436a831b0c9e101475f8353008a01f41338296801b005c53988b71166056c56e838b1d2626840a18779102231cc403880d0f5a1f740d985bb18ea031c0bd873d01e600320adc15b081a224400b83cf1fa200ac517869b09a22c2458080c705d21cf20adc01714e503463468496813f027c39e4057868a015a04ac6d50809024604a8d3480fb02447e08e950b1e015431590cd000e090c068807d07ca111404186e30dd6197c14084bf0946044415e815b0aee058c12180551d2a01f404182810cbe3f0437184bf0c56128c3758111057a433404880d107ca11140ad858f000e15dc0b68e4b08f206ac3ef82bd06ca20c40e081cf010107061b28d9b1b3a375c1a58de883573f0474a858f088a001c390857682db058c39083a882c716cc38f867c82b7001c31580b7057a090c251805509c2056c78f90d5075616cc391867c82b7001c05b80550486138441885030aea19947e08e950b1e056c725847902c6156409c814300f2351a0b1c3d5073636c46f78de9196e12146cc415b80aa090c281816d040d04467e080831d2a01f431582430cbe1b8c25f83e501a201548668007008a0b3c090856b0052097c088806b02da21aa088cfc101063a5403e862b0486197c3758055219a1b8c06884bf059e00a4003825f008a0a0422280910b1e15dc37e88311f823a542c780550486056c0b181110469020e03e80550c56433412182570e3a17d42668082826331246cd8d9d1bee1be464c408380aa3a543158fc1219a02442c780070106114a059c6bb0d5a36e203ec2430c563f0402a90cd1d2a163c0688091000e011409886eb0e2e02cc76586cb03820dec2c780b712a609443b6807d1c9607f40d58235022a194203ec07d06fa22ea0e0c385059d02ce02280d102620a6438b8fc10dd6090c3158055219a3a542c78091000e110c0ea80b3038620c4139857709c207040e280b7046a02f2059c7170c8e1b2c33c8e4b1d5a0b3c059816d00e221aa0e1c7170385075638b86eb0e3e1bf441881c3810205966fc86ff0d5e1ae46fd415b8e7a08e40d5887c826318ac02a90cd02621c7412185f5099904c602280551f823a5431590cd01221dbc38e81310b1e090c76585c30662425a090c1210283056c39e41319f823a542218ead00aa18ac866858f0122095c04140d1858a02447e08e9500aa18ac86680d11c9a1c72068c2e1051609f412b82b705860b14121876f01ea08e406890911916351c7478cc681a31b8c35284d101a21b2a05ccd4902ca20246a640919f823a542c78045012202e417088b88173011402a80071f823a5431590cd012202e42c7824303d608f40db886b0ad6200416741118432086c44c40d1883e1bec32640c1875e27ea05ec2cf07d6055a05cc7170edd029637d8576812302440ed8e4d00aa18ac8668e95000e090c052871d0bea133422940a581223f0472680550c56433474a8007014a0b1438e40a58e3a17d43fa82430056076c2c784cd233a424a048cfc11d2a163c0ea8090812b310c0928c908123090c7e081951c9a015431590cd008a024438e82c502ae02e40ec40919f823a540228e470486015431590cd1001022e04a8091063e3352022c0450092022c0528f6281230254675408b808a11f404585f50bbe03443f2852f0aa2077405e408b808a02947768f7c808b01241608111008a2134313819f0f4901961048074808b1714297811108fa019416088e30092022c39e8227050604c4215845108aa111c1ff809102821c7426e81ab1c9a1b8c2da82d1018200a4435804507760202022c1c305fe05bc41885771bea37cc64c8d891b36190c1da804483871cf41d88f590f16239c1188f191679050603280490582022c11385c5026211440488455050605040d582d082831714297847d028221ac717825f03fa05c41fa823105ea03d46a941418b8a14bc2b5413180ca01247b1871c811711f4160804901460b840458f630262070c271411185820124088884d0dd20f6a088c9a300cb03443f2858f07121bac3e0844708a214bc02485df219a17d416088e308fa439c0a1806509ce0d647568279038a044405182311aca357c3818d46822303d4088808080cb028c2c785df0bea050c23e87c10356019425f830d08fa1f0425a852f0122250c0a0856b05960a0c39184cd0c9901962c784b50a5e1b44756806520b603d411c80611a8d0e263f280490bbe433406882c10e2e163c84b87b08583238c02482430c56001c7e08e9521ba433422383890722095c160883109ce3ab427087170bfd020e041876e85831cf416282c9058202041e48df31b661c5c359876f1bee1dec7c243c98e7a0eee28782248723028c74a43899d2a028c74a8fc105120e242c780490c5643340d543899d2a012431590cd21ba3f04003824311c61c741bd86eb10620b3c2c7856b09c23cf436583858cf216321bdc8a30101049e61987b7024e32121b8c5af000e12f2189c46303620dc41bd831318ad)) (q (ReplayFast.packedGroup 6 0x2b411f825904ae0174140887d185e0f7400280910c6e19bc88087970e5e09b41358009068638c40548c3b016a1b24367881d0c26311205ac3071c1a0e2c613832108d102a62558f4e800b1c8c454838f0692001202fcc41059e30cc02e815700be1cfc213809080bf0b3c12c825700ea017c14c4099987e30cc60b805d057e30c40ab842901021acc04884df0e4622a41c781fb0c061e5c397802521de016443590730219017e0ab80bb085201b443e810f02160c443ca88f518690176019842b024e04ac0b0404581460582019c0331ab60174683823b0efa214473f80451a5e017c04c8a1280bf00cc02f8d23016a047c14180a8816b017c6918285015334541388d468133017468380331ab6017c11d877d1a46153468a82850506047a022c05d00be0b541668099008a0b2c05480b4824720f435f40a98066356c5f485d90e2e1c6c6b280b721fe012c6638c7f0799011602e8d070066356c1fc823a8067017402f80a900660b3425c82ca8067017c02e80451a0e348c1478285187a351c68a8033063e3abc3be88511cfe0562054c05d00be02a416680451a0e238c61e80330246358430882530efa39fc4288d23050a351c68a815984e2153450940a9808a238c61e812300be01746838d2301520b1c64582850d2e34543c186f90eba358c1dc838f13d902a602288e3187a048c30e805f00ba341c1658697009e3a443c184110a6e1d743d382090e2e0ee46b284350c2a1b7c12486c9097d011602f805d1a0e357c30580a9059a0b2c74886230972013c2088123049e1e0c3d38045214e09a2054c05d1a0e357c305805f1a46056464580ad007202a409182530efa1e0c73f875d07720e3c4f691011ac509a60e0853700ba341c6af860b0bea1c5c20e8d6502f61b7c36484a282b3017c02e8027058e35840408d5f0d56358c09189ed00be01746838d23071e000a091c05d1a0e0cb41958d651c9a331a001c3b90f7a1ee473c8e7f2426000c5ca40a980be009c02ec0a9051202a41628d6100be348c61e8d470246357c13e80811a2a1aac02e8d630f6627b2091c28b0151047e6af8c3d05d6356a054c0a908720b246b08c3d04b2095c02f8d231a8e047c1408d1500ba01d41918321062235946638d3d04162d441c583430ebd047e6a38439023e0a642fe807506420c447b28cc68153096412b824300be348c13f828d1a2a357c6a3863500ea0c8c19083111aca331c69e816b04162d441c58343053e02a4057886b00c632b202fc05f01020a840ac82bb1a0e048c347838b191609a43c1875d064d09a601c82691d5d056604082a11a0e017c6458d611c6e0204150805f05a60bbc61e8c8b02b232b46b0877d0f0621443ae834721da358c3558d5f050a43dc68a43479a0e0e2c193c26907710566078811902b10bbe04082a100be0b4c6b08d0719160a3c1418e371abe351c68a877d0f061aac18f88510eba358c14390f119590a8602f82b7057e34bc21c8d61051a10da05ac09913f5017e02f82b9057a40dc6838d61016a00b476b82690f061d740409037050e0c9a05ac2ef068e0ae469790371ac20af4683861100be02d485690ff187a00cc04c82a085df0ae469790371ac20af4683861100be0c9c876838b0e4627b41c88137187a43943c1875d04d20bba1a3c2b91a5e40dc6b082bd1a0e017c2408269035e1e0c3c3875d0e6e11b46b18287a1da0e2c1dc405f8572017c15e8d0704d30c7c6a3405f816a32b4697811f057a40dc6838d61035e1df43bf88510f420a1c68a805f21fa09a46b18d47068e0d2469e89f31aa50a1e1438d47086e3a7221cc7b702c110de35d89d485f319b417c44359a460e4c69e4327864e10fc69a86bb1ad510c67e881fa8857305c6198161025230f2213c6af0101049e0938160884702d487f411f823e057a210c5e3074a07ea20fc2a9047a0d6220ec365008a06c220ac6fd0ee1103e27083f2881707141e98fa109be08aa204c473022d100e0708760880305ec2bb43ff855208f427743fd84ca03a21fdc0e107090fd6313837487e706ac2bb43eb812a1ce21f3c1c10582153a1edc1b1111a0d6208bc2a909d5029e08b80a68797045c3a8437d822e0df21e4c1170a4d043608b810c821f045c0874237822e08da11cc117047105860b0873c82b3056439e415d82ba1cf20afc15f0e790946128873c847b08f439e4097812e1cf2051c0a30e790286050873c81c3038439e42e18a3a1cf20a2c1450e7905360a6873c82ab055439e413982721cf20a3c1470e79053e0a7873c82a3054439e415382a61cf2132c2e10e790406080873c8207040c39e4105820a1cf206cc0d90e79037e06f873c845f08bc39e409381261cf207fc0ff0e79098e1ce826481eb098c0eb407980f203d21ddc24707e509162dc84f682fb09140be42f98d720be2084c01d021108061008758863b15ec18e43b5882a0e6a1d4c5b90ed50e46123866880df160403743898bb21d02006c03500190dc62d48370817f0e8c05f43858bb21eaa1bec42b0a510dee215840886eb10ac20743738856102a0d8c46703610d9622f81b086b311840d84353880206c21a5c51b03610bd622781b085d311440d842c187f606c213cc3fd0361094629081b0847b147c0d84097812e06c2118c44b0361089e22181b08147028c0d8409d813a06c2104c65f0361) (ReplayFast.packedGroup 6 0x7f40e1833f04a2019c01385d9001a02043c5819f04720e0421087230bf609f405c403581020d2c128802700ce13cc2e385d908fa00d41f183a5075616cc10180d7034621ac17187210e46026201ac00d0696094401384f303f600d40ba8051080a1b5431486ed120218cc36680a90aee01a43c5819f03da08dc1d78275148502a60b381a2806b1014013825908fa4184013862904a213343768081069613cc01a8289141602660068725077e1e2c0a1809906fe02962cf8684813300345218a41147e16dc7b782110a6227740dc81ea806b0034128808100ce13cc2e385d908fa0b3c3c58143001a25cc16b8a4314823dbc29881f70069019e054834b080a1b3c2e385d900ce158c2b381c1039e1bb47338027014a130c2d9825f07e20262052c4050152019c0e08e67004e158c05f8a6a80cf101405480a5004e03a407680e714d621141c380e30d9e17dc23e82ff0b9a06ac1ce819d04c6019c30d830a81db03a420286cf014a009c2fb80a90b8e1764261847501da05bc07b90d706ba027414b820909f103b62ec85c701d2130c2d780a5004e1014054834b04a203b42b888f701e716cc2d780f281db003436785f70aee1bf418390d716a2006c38f810f0f1603b411b876281ef11f40b784e121ad03a620280a90d9e0b0431386ec814b02a420285c70bb203a405284c30582399a052c0e9000e101431480a90d9e171c23e849d08ea11dc251817b1cce0294852854f09c22d42003c5c70bb216bc00384c281d3101405484a101ce25c473340e781c6037423e85b102e2435c2e686fd081d02a620285c70bb211f405485b302e239f486b820507460e7c01380d709ba09cc0ce40a9815212744b884050c4e1b3c37640a98152101427985c701d2153c5a8802b01cd03a605484050d9e171c2ec80e9033e082c5a882130b0e05dc37e84c3004e16bc23980f3873a1dcc39240e9801a1e2c04084050bb2050c83089011cce195c27c80e91cb229ac1be80ef84ca0b4a074cbd706562fd2054c4050d9e13cc05486ed0b22039e006878b0702050c36a80810cae032e384885f10a600344bd8f670d09030e26f837c815310142b385630bce17a43148027015205c41d18e7c8153171c72c825f0d5202661ce8724812b429484482d0809b013487f409383a6095c31c813305a609cc2e6409183a603a2037c2b90586009a023c25705a500d60e981ea802f06ec1f9400d806a005c58287f114e626840238b03001a07ec749802b00ea2b741738b08808f005c0378aff160a16ec01a89a1138e20443f1809100ee011c19f8b09012a020428885cf0ab6230a023c017160a1fc4539806f15fe024429b8035134217641f581750186011c56e8705046e054c0a880a10126100c04c82d2808f07cc0548075138e2034735847d1f6e3d240fd83bf004a011a061c017160a1fc4539806f15fe0fac0bc818302ea02a404889c7101a39ac2bd8035134222cc079912101c21c1456e81b31f6e3dd41dc80f70f7102a60c283ea8123005c3f88091046e2c140378aff006a268491983ea8123005c3f88b05138e2044403880d0af614b40378aff0b9200d44d08a73012215a419f8b09034a01d404a842f07da030c56e80e10151030e0d986f3085a1ffa054c3eb02ea1e240f285d90b8e100c26181550315024600b8b050fe200d44d0806f15fe0fac0ba8185012201d204cc62b06e901be00b8b0500de021e285808080df005c5828035134201bc00b87f114e607cc58285bb0baa203c3448e43006a268423e857b010e026403a82570d3e0974172833f03a631740488175041a3bac062826507fa08f414882d30596082447a914d097d026677d8142810f01dc00b8b050af616ec3f885d5101e390c3448a7303e600d44d08b09034a01d412b825d067e02440ba820d1dd614f41fe8087091e193c3a180810f460b640e6409184ae079479881eb046e06ec132901080df2c0c0068e93031100d63428779101e1a240e58035046a005c23e8a731cca0efc0378b03001a06241cd86fd105a15cc0618367080a2bfa037c1f30ef2203c344817f00de074413280c50b761f7407380f106d9020e1a2847f01dd017e6d083931bb901760bd81b0800b02a4048809900be001402e8083057e032c0928c83190243dc31b87910bb21f2481783c881070204054809100be001402e8157059e17ec086825b17c23214699866701061c6408890cb06fa17c431e83a10e49044617a81108107101404183cb022320a4696410d824a1abc64740c187660302065cd1b1a221be464240a980ba055c26f80a90bb20f2205dc4ab00f902a602e815709be017c16790ed04b2440c3918390813301740ab809909be31441b540998132176402f8281000a024402e8099010202a469881570f8e095c12c86250176043469686091a3619bc64280ad0c6221f406581111a4e0c4403a40cb97822bfc06589fa822334c4182838b054e1e5c38b8827117e1972086c4ab022102ee42780b589561042054c1250d66323204cc05f050217ec040405f82ae0b2c05d829100da1a3c085878120210016002829102ae001416580bb05a630cc02e8c5100da0244347810b0f02093461f80098d660202002cc33182e01740ab825900be0afc61880ad000a30fc04c8c2f18a2024443e86b322021ccc74e4005982e30cc02f82bf1862)))) (q (q (q (ReplayFast.packedGroup 6 0x50c3c58081012a240416083890cae14546c9832b19e10256006800700de1d842ec83850b56189c23a802f0f16020429f80950a2a1c443064095801a1764003806f070a16ac23a847d0d96171c79b86a90ec2189c29f802708ee00bc3c583b11d6a067c1dd816703a60cfc11b81ec81170034017878b0102001c2e385d908fa0254037828b0ec20e14387861d0b5e11d42d5808b04120b0413c853f0afa0ec436680a90a85022e28a8711011502560068081005e029c3c580070bb202cc04e82090c76145417b8094813b00343c580a5010200bc05380b312e6001c2ec83710922171c23e8405013a41840d188f302d217b477487d50d520252059c0a5005e0204003847d016614541048405013a399a059c00d014a020401780a70f16001c23e8db307021f541918dcd1cce03e404e40a5801a17642488081005e029c3c580070b8e0b4c05280dd0a2a1c7460681871ae6186c36780f70656432c376904b0a8a3372053c00d017d029600685c70bb21c7430d86330daa1244327802f0f16001c23e8209013a418437684970a7e1b34052854301520ec2052c00d0286020425e8715018e11cc7aa83bf014a3f443ea40a58e1221843e890ab00d102762e385d90d96044c7ca40959bfa02cc8d08db2805f001c2ec80e1010200bc132800d0f160b4c146809f0702228a017c47d000e100c2ec83fb0b56189c23a84cd08ee171c0708f3704ca0b3c169814102c223dc02a80950a82029c733802f139d025647b85af0f7e04540f1850301e5023663181191971019e11c803280bb074c02e4035801a1e2c0cf80b8800f00340408143000e1e2c20286d5006a019c27985c70bb2120404a82b904ca02f4046834b0192032c073869b013a0efc052837f13f502960528068813b00341a581430f16101436a803500ce13cc2e384d30e4a1f542b385750ada1c242b5885f10c2214c3e8809d01d207b411b8a3d03c6290c18090aa81d3188411c810f1139027601a85c70bb20ba404e81d30986085447b40e7801a0b5404081430d8a360c42087231cae201c35087d50e11032e006878b0c9e208c6c183f11e8619e43918633052e15ac04e81d3042a0ad2064c0c91b020c446c540c9863e0c5c6ed40bd801a001c3c580670761025600380670b8e1764169849101c203742508094817308e46614095801a1e2c23e83b1155216d43f0877b08de08dc01581e3043a0c043ea8596811b171c2ec837d0e22404a003c00d09e6101436a878b006a0af40468251012a02040a18657000e019c2e3856b01721c243ea84bb00560f3c15940b9811a0944279814310be214c2c485d70d09025600680810286195c1c080ca811b101404a85d9006a0af42e3808d098611d42398feb04b2001c31482b700ce11f41be81c303a608c417184cd01ce15dc435816707cd02562ec8035057a171c04684c308ea11cc2d98feb04b2001c2028629056e11f40028095067e02640b686cd002e043c0ab82370d3a166a04ac035057a0324046c00d04b200d415e8007080a18a415b878b00ce13cc2ec847d093a02e407483750a82003412c82bd000e0adc36a80bd01da003413f8259057a001c04680fb0cd61f5404a40fb8b8e08dc10c85b4817b00340a185890bb2001479880bd0faa08dc8a281fb01f61c24084c657010103ee006885f10a6175c1d78a4281d3073c160822705d2001405e823703721d942bb40bd9fc2079c0db80bc8173127401a82bd000e10142e38eb502d216d2053c33f0b220dd2002c239000900d601a840480d300344fd4035801a009c01a862900d209641ba80e9014e019c3c580b9033e03b611c8381012903a605380c98b8e176406440b9804e18a403489010dda1b3431980b905860034013825908fa171c0fb878b014e01a401a80670bb20204865837d14d647dc3f086f081cf00343c58081033e25cc05fc2d713f502e62ec85c7004e00d403480bf0c5209641ba80a701720b0c064c4c308e60df205cc00d00d200d42b485670ac6019c2ec82cf14d61e2c0a187e10102195c05c800d0faa1bc43918368817f18a448090ca80d3003403484050f16019c00685910a8a0e040538239012b34e418c8cc480d3101400685c70a5e00d4013806708fa18a4034878b012a0374256854f032a06ec05f80c901af412c86540bf88fa0654013852f04ee1b2c05f814a81930034013806908fa019c01a85c70f16025406e82c3095a153c0ca808d053102fe38f80c8812b029c01385d9059e0a24145800d0286020432b80270c5217642e38095017e06ec0dc81bd0e5a07e41ea87d51bd502fe37185c70bb207ac0f6854b031e08dc7f5886b02120df2034c00d004e17642e380a7006a019c3c58143070201a42a784ad059e0a2c0408657017333b418c8dd8814f17640708265059d01a600685d90b8e02543bd878b0702162c3108143006a009c03480810cae029c16781a70516043c65d8c650232326a053c00d0f160e0401a802700ce0b0c1d581fb02861b54040800d047241f407d82d7130501a601385d905120b3c0708621014d00d60338251006a0704160903f0dc6009c31485c707ce176404a852f00d20704160903f004e171c1f3852f0bb211f40e9818f01321b2c06484750e3e130c00b85cc813305ec104830a80d311f411c819b0ef610840b3853b0e4210042514035806a) (ReplayFast.packedGroup 6 0x2ec08d80ad18c2308c30484df01860f2424080cc8037314c0208c648013002462780af014a319c15f829b0036306c0048c4f014a319c15f8c47015e314c040802d18d21ad4631871718d6185419680f31846051461b40a5815e314c0528080815f02bc6318155186d02be0048c4f0576319c15b80810d5a1adc634808d18c9029635786b918d200b4632401b8012313c15c9037057a314c633829b011a109c634400980120994629802d18ca0a6c00d82c90083319c01ec6b9010100ee1c5838f0726317c1828c5a80370a741328009005a0a6c167801b18d600f40208c29065e00ea020c051066205ac2c3819b0b22176403e903e807b006c635800904ca00b462d831b00770ff403a401b853a0994004802d0536090c5dc862907fa096414c864700360b3c339816d0a7e1b3462d839303f60eac396820300ea01cc03883190aee30a42a281a280370994004802d0536319462982c918ce1ae401e868318450026634800918c600ec04086ad0d62319c63282c5003500ee0048c6318d2314c01d8315183500ee629829d007603e401ec139186d00ee634800918c61ad416e400998d200f40758c53053a306c16580ad22021e6c3a780b3014a00ec2408c6107ca0024632403d98d20a740a3814f0102308c07c8c1b015e1e6c3a780b3014a00e401d8481188e318416283e518ce1aac632401b807a02a400d8c1b015a033c059403d988e010401e803918c230a460d89bf01c2318c1ad8e4d0a8e0404634801b0153314c35a808080370b1c0f78080801b311c627863b017202a427c801b18d61854016808118c6003428a850f1c7e318405581a1007a00e46148c1b0a8e12dc1ad40ab8f0a1e1c3a787370196306c16388fd18cd02a66278c5b072607ec39183a4811b311c6338611005a18ec1fb8679183600e405c82530f061d7404682871845023601683f7183600e4633861104a61e143a780f10156031c08e808d015202f624087fd07960bd205ccc47065a0eb427c8c6a8037006c6118c47005a18ec62780b905a2186433982851896176c623832d023d02e60168285137e312c1e28c60803700b431d893f050a137c39f85551cde0d145058c4f05a207ec09d839300360c3462d402d817200b405e80eb829a30da05ec081014e314a05cc02d18a6318c04086bb18ce0b2462380b90902038425c85150f6a318205ccc5318c6020435d80eb18cd00b66298c1b0172319c167802d022a318a016c63b0652308c3918c5f07b202f4120802c817b046c2408241014902e605c80bd184502e605c867318a6306c31d811b01f60b8435440fb98a6306c07d811b014a1d1c73f874b0e5e39e4055810d189e0b2c15185dd050243ec62540fb8172020433f8c5318361a6c24080bd184600b43a58e7901f6043634c8c470072068438b8c6a81f7314c60d8481005a1d1c73f80ab09e6193c5db8bbb189e0b2c30183e505460e5c1cc8c610ce2123409140bd8fa602e2016c0fb017a31840168f4e8173314c60d8c63025202e4052848101d71c5c38d80ea8173314c60d8c6302520504339872318be0f6430c863b0e961d1c3a68e791cfe1d740868c470d1e00e41c581a10172047e635853f0759043662f82bf189e0e3c30140eb8c7611f430c8673094613cc0808c1b18d603ac15f807d189e318405684890c26432c06640eb9772311c075832d0c0e01d2080cc63001a047c629863b18d611f408a8c670c3219cc81b82c90946038406f80d9189e311c086832d00ea0d0419d82fb05fa07ec59b886b071e040462f821d02bd047e629812918360494164811e824b314c6358c470c2a0cb404082d7017d047e63381158d760202006cc6318d61c740408bb90562313c16382c51836311c05680390c2a0cb40d0800d0f0a143c3a780ca821b2ee4725863b18c631ac23e8c53021a020435d8c670c32128c7c284af02820b2481b8c47189e0cb403a82fb03f6044e1c781118e46317a086cc6b18b60c6c300807481f700ec05e40f99846313c1af8c6881ef076c11940238046043a006c00d223903ce006911281db003470b40e9801a1f0a073c00d03010356006859881a700340da40cd801a0f02065c00d080d032600683bc818f00341e34089801a022205fc00d208d02f6006878c817300341db40b3801a0332054c00d01a9029600680d2813b00344fb4095801a25ea045c00d1311017e0068a02802b00344ed4007800e176423e8081028600bc053808b00be16347298405013a025401382d301ca395c06e8409002a04dc0858663052902762ec80070116017c2c686450102050c01780a71ca6171c48082c107ce15141b240958bb2001c045805f0b1a020401780a70b8e101431480950a2e1c8c6de809d0d9e282c6d48f37071a0fa40fd409d88fa1764003808b00be10140408143005e029c72985c7094602743764095800e02040a1802f0116029c02f8e530b8e176423e80950d9602761608f94812b00342ec80070116017c2c6878b0b8e418473386a91e6e1c8c15e8a43074a47d202fc00d011600bc0a1878b0102001c2e385d908fa01bc3b083851e6e1c3c23a84770b56189c04a824b00aa0adc13e8289013a24043768e670d52063436685a503f61f5402f8d9f0d5a04c204ec76105820e2432b85151be60c846784095801a1764003806f070a16ac3b0808b005e)) (q (ReplayFast.packedGroup 6 0x384132804680cb020414c834f1e863e84418816480c3095c03a4045846a011202dc6850a020662029c01905b5012e19f80a106b100fe01f84c48083109408184ea807f0064169403b846e00ca002c41703f5000e01d80190082000c3428069000a08dc0dc82e9039e07ac11b81b9044e073c1f68175063a017c29781970a96063c2bb8075208221ba002c68505d2073c7f28005006b02040a187cf013900161df83b5094e0152001c06900a600ec17482f50032010411c80350716000c6a18c391aaa340c18f830314f9000e01a83cf00a600ec17482f500320a5c13380410472001401f82d509e6016c68083df0096000c3e588e500ea1eb418b834c80b702541bb809c800708e40018d491a02352c1ef804b0c0a29f43e587cd011623943c387ad035a0cf440283550cb900d60298041010207ec02d803507aa0ebc03a814300c242ac2cf87cd01160cf4472403580760ba417a8019052e010411381cf06c20d5c1b185770a6a14bc01a807f055d016e029803b05d20bd400c8297008208e400280811a8630e46ab8d551a061aac6ac813d1952016c04283830285014e01d8019008208e4002806900a601940fd83c30029019601d82e905ea006414b8041000a01a411c83bf00a6015413987ef044e073c7e8813d004a105402783d711390156486801480a70efc11381cf00aa0ed470d907b0ade2384168839100a609e43d787630eea01d419c87191e7d01561df8799038a16c4731404b855a0252002c7170076073c174804109560154032835308fa14bc036804b044e0064038807d0f2a07a400282bb1c821c842d040718a5e08e40dc880b0aee01d437e886f0da21fea032c7170956414400c87ae809700ec2558041003208dc02590510e2e0192025c23705ea089c17481cf009612ac11b852f1c9a01f40cb81910c4617d43f7829721ce13342bb807106ba072203ec73500e901b601d82f505d20064163829a80ab12ac1e4804180760bd4174801904ca0a6a01dc019008201540a6815505a600ec02980110352188c1bd82cb028a46442e287170aa2309411a856907a23bc2031c06306e501561e584f307da02040a184050cae0152020c04100da1044206837280db018c020c1430102195c27983ed0082101402ac6d510f6204448d86848083013c00c83cb01de148c024804f00aa010431182bb0cea0dec0ab852f0b8a137c1d087170b8a30942b3872480ab015400c807d009e01b4168407d80760b34168814f095a43fa036c2cb09560f2c13240658ca6019202ac019002200ec02a80110796018e01c840480971d8c2b980748083012c020405581b203ba025c0530952151c1b940418e22014c01d871c807f00640d4802c8077188c05a40398c4e0fd420886eb000d00b616982cd009e108a013c063021d006e11a80328033095c003807c801b145c282830880130cfc11a4003800631ac623832d0c2a006c0048081001a319c00c8c690cce1aac3568c6518c6009c62782b9183600e412987870e6e02f4343402781020034633801918d21ab463186ab18ca000c6358c47065a006c16a8009176e2eec14e82d1018a26fc63086950efa1e0c0558e7f0eba122c241835f077204bc1cc83970eaa169a00cc111000631ac0068c47065a185475980bf0f061d741dc838b071e0f0c627808d1c5e43b414b8019002205f400a400d80360aec0018c6b188e0cb430a82c7183600e4129877d1cfe009c07c8673001200346328c23189e0d7c04080ab0a1e318c2408787100a19fc16a91070bba0f2c32e909b0d09009e004808100360aec6278c47000631ac1968615058e306c01c82530156143c631802718d2137c041402780360aec62782c7183602b40018c6b188e0cb430a80390dae094a001c7170036319c00182c3056e18a460d8c4f015a19b40748c6100fa01540038333066e316c42c8c288007319c0168c651772311c01d8c4f05a2009c38c80b701021aac63481130012000c19590ff009630a201dcc6717721c642b58247005a319404086ab0d6e31a46318679056a0a5c7a1864709ae146479f83ad00e900b600d800917721c5c38c8c670076311c308804118c600fc630802d0efa1e1c73f873700da0ae404687fd1db231a2036c04118c600ec0048bb9189e0b4401380b707960f240fe86a5001a31a407c8e0f09b2317c2da872104461efc085404198ce00ec04080090a1e145c3568c69011a009c1f0403f8c3626fc17a82d10796432c388856b000e12742f883391e7e0ad201dc28b003500b611d8c468037314c00d802d18d200ec2138c6680771c5c01f8c53003600b401d8c630102002416b8619177211f463585f50bb213341e5872503fa077417a857718c2184c0208c47059221f410f80f680830cb405f403f8bb230a4629801b005a31a401d8c630102002416b83cb07920bd42638c61007e311c34c82c9189e306c33780ad00824404625879d0c6e1f2435140418502006a01fc03f0656185c064403b803600b40548c688037006c0528c530012318c61b8129183612bc632804118ce1634057829b009e02c415e862b189e0be4625864700da08840ff8257007607ea057c04f0536095c12d8007082102966318c6518c210cc0eb404185360024629801b18c604a41648c1a8037319462980090536006c04082bf0d66313c1648c691836) (ReplayFast.packedGroup 6 0x1e002823902860cfc0848685006200ec05283bf002500060a18005046e1a14018803b147a204c421800106f2001c327801d0d363e8404e40298172097432d4007800a08e411b81b900020dfc03a814904ae0de43428031147a204c42188110fc6001c01d8029006a00b40d8880b0212018c6098dff227602da016c031147a20643ab88110fc6161401d807703a604d4084802d0882123c7d080b8806b104c01a8077015e074a01ac29700e6192c7d0827a8053052434d80a703a606c40eb880b05520fc401c40018d0a00c451e88131086001c0028239046e06e401d80a5077e004c327810900ba074c0d881d70ae20aa40d580190e4a1a6c017867f0002015c4e9813b009e1322009ca3d1026210c40888070b0a007448f870c800f001411c86850062030c063800305520cfc0e9830b0286193c2c28a3d1022201c00f809d0006001411c80c7067e030c15481d30616001c1428555046d001e06380c30552001411b800304720cfc0e9830b0c9e00ec34280310372050c51e88131086007434d878f1022201c2c280b10cfe081c04c8013006a01d41d7837f00521c2400386d5004d00d612b8149017e0b4a003c685007600c432781430b0a28f44088807003e02e42dc88131086007434d80a515760efc13040058d0a00c401980c7000a0cfc00381d31f79001e34280310066031c002833f03a63f9402a8034800b050c0028685006200cc01d8585147a001c40c86fd0fa2003c2dc886501260efc392869b0136193c04a80150d0a00c451e881118e6031c06182a9000607d4398812d02ea01dc038830b0382039a003c055000d001634280310066030c002840b008e050c003c0070149019e17280fd00e9001603382390186021426f8004805b211c0404001800200b2063c001079503160008522818700041e440bf800243fa05ec001083902ee00083da817300040b14079800201e202dc05b010102de00080ec816b00043f440b38e260202058c1cd010102be4618080815b000452940ab83e2020204dc09b010102a60838080814f2d3c04040a58b3e0202049d0ab010102462498080811b2284040408b88e2020203dc495010101be03d808080b347bc0404053a1360202026ce810101012672a8080807f1954040403b85ae020201cc001109900de28480808063145c040402f8d86020200ec6c50101004e00082cd009a0b3a008c0a10089003e0008224801b030403a40078b4648a44d040018002001c12a85c70bb20074037805309821d84168847508ee16ac31385190dca0034152863d0022082401c8711002601c419c882f0e49003604085d90002171c00e806f098216ac23b8f370ec200bc0a1800d0a2a00e432b800f009232746388119021e32f2006c5d90002171c00e806f098216ac12a800708ea14640bd876104f211dc2d78f37005e003437d80310075007604080010bb2001c187802f014e00dc00e85f104ae085c1dc87bd1cf2082428a8dc9035e35ca00ec5d90b8e1c742ec8081000200bc053803f006e001c18785c704aa007428c90cb04ae11d409f84bd03b2003401d80671ae6315c7d081cb10720164808403f84aa00fc00340378bb2095400380010b1a00dc01fc4050a32095c04740378bb200042c68081005e029c35380371ca6050a01bc6450c8600042ec803f010200bc05380dd000e19ec12a800d00763034018c067067e1682000c001005e029c04040018002001c25980dd04ae12c4037871d028600743728031061e0954001802f0902020401b837d0cae1344045808d1af235d46bb86672196183c34385f11066004416f408d8c2e08ec3c187870eba1cdc0468dcf0772432c2f88216811b1a1c33280110771022e6e18d711b8a06bc30880da806f001c12b800100de12cc258871d003a1b94018830f04aa038c001802f0902022c0ea820903fa00a404681cb0c7207dc049827b03da011c02c8237006e20e43da8c54806f2fc401b8d6e811b00042598003005e120411c8cfd1a6634b43088e3e81170204000800704ae01bc0a1830f000600bc2408091047234c467e8d2d0caa38fa042c75b03f5020e1c580d080ff08040fd407d87160392038c2f303f501b61d381fa805300a40fd406b89ea07ea023c38b0769010e33b81fa804f24540fd40259cde07ea011c17303f5008679681fa802f3bcc0fd401187160ad2000c001000600442f280170c5a00763748006802f186c202401184b6000600185d9112e106c72c802f06fa171c2618feb000e000412b82d111ee004474b875b00d6043a008c003005e120488180d519461ed46554001800200440178239046e000c1be833f037209542ec80070b8e101420d84c30d8216bc23a87210aee05ec28c4011800200bc11b80110e4608747914011805e08e411b80030d82176420d4001805e08dc192821b0002137c392856d1cb10006192802f047208dc001837d00020094737810f002e0aac85e4001805e08e41be833f003a0c9411b81b90006000437e8293002e17640084017805e007400b8724803b00740114001805e08e41be823704360c940dc80010e4a1bd42b6853a80030ed40fd833f00061c7c50590ed002e00841868011093e00041c98c0e802300840088003059e0b44462828904ae384200bc33f005e043c01381ab002e0c2c2d485af0086130a017c02f0bb2))) (q (q (ReplayFast.packedGroup 5 0x203c4088e430fc6017c02c80390096078436a865300e901ce0a18005000208f4342809f00e600ac02f803102ea3cc2039c055013901a6156806880db07d4034400f848a003a031c3a9001d01762f5800e80b302ac007401f803e01a202bc927001d0156178806880a3155c007404f8122003a025c07b001d01168e2806880833ee4007403991f2003a01bc4cf001d00ce8b3806880633f5400740278b72003a00ec38300d100661ec8068801300dc007400180d200040044011801e1a1402f80e71fa9002600780690032009c1f7814302120074004822f006e09940088dc70d0a0f7404a805f0b8a022a008c00900320044132804f0bd217bc30c861f05a6085c06c80df00fd009e00c8143003a0024117800f00d2162408480370d0a02542dc89b1070602a4408855b2395008e2e285911d2601d40a1800f00d200dc1bf8058803b003c01c80198012004408b847b0b660ffc132801d0282025c00c401d8012004408b847b0b660ffc06f80198e4611f42cd400980120052008c009020a0052004c0090017001413240098022002c154820f0286006405e8031001201e400d4019800a028c0a180df0552083c10382090032006c019833f0096007409c90cd0a5e0ffc23e871f100215da00cc00f000a037c154820f010e01e43bb82350272012c00e83ff219a14bc400871f0a85002e00780370066003c002801101b2083c01b801b016a037c09c8023004e096c00c800b009e0172013cb310536009c30d804e804f3c043d785ab008213b4435808f0e4605ac10b806c804702d416485df009e0a6a008c00f000a083c214802305a60b2c02a82ed002200dc38b801b013e0a6c14891b10c82009c25f4011800a083c011805505a610a41548011008a00c410484bf05960b4c176871700a10156169815d028208d40ef87170f5d014601391b0809f0cd486540238032003c002820f009e0014107823500460aa4025402380a2083c11a8005013e083c11a8429000a048407f8103001e01a4107825904ae21ac03a81b703d616440a1807b04520ebc0114051801e10a4002820f00a2015402b8037046a077c0ed81e10016048407f810310d614d412d80d700bb01a418983dd01e9015e02a8005041e0024051841e80ab003c002820f009f058401980370021011e0819180807702cc0074039806e00ca01ac00f016620343958087124e133c078841306de15da018c33f03a600b60d88003061500a60628032803b0cfc05d400784de0d5c041400580d200060028239046e1a14018803b000215e419f85910bae050c08480ad101e204404d8e43100e1a6c00f800706fe01d412b8fa10051) (ReplayFast.packedGroup 4 0x1c9434d80368017001c0ba86d502861bcc0d6801d06a2071c03340038012001c000800b0036000c0a1801d0d0a00ec40888070fc6003402681090092156c81c86d500ba05d42a9805e801b001c0048027003a00ac0cc801500da064c21881750d3601c400780e70daa154a005c685000e00240a1801d00762044403800b0212012481c86d502ea01bc32980108017002c7d0869b038a0f4c37e8001028600ac003803b1022201c40787e7101a1cac00e8199006a0104007805103821574019805f072a00f429c80628017001c0048fa10d361bf4132800101a6050c342802700a6026c33f864f021200ac051800b00fa0304030400b80d6005c0328024800313cc000805a8013072c003c095000e002400a8005045e0082004c043001a1a140dc8005045e00240828ff31d4206fc11585b30016023440888070b0600140a1809f0212007c0ab80df0e46001402384f1011215947f24009801200141178028801b010c2d6808d1022008c46f8031007205d436a86530019010e00a800501420cfc1178fbc805708f4000400780960254342805b000a009c01d880f1c86050c04f858500aa066423e809d0056017c027833f04ca3cc40ba8f5b1eda1b6c36a83ed00ea180404c82570c72001c021404b812a0014000823d00e616440a18685011a)) (q (ReplayFast.packedGroup 2 0x3e2b385710059002600380090002007403483bf00260424051803f0c9e00ec4098843101a1cac013804100ae00bc209855d083203c433f802d1c2623442e88f010ad201d41168257046a33f2006c00702861a14000801d00d20efc0098109005600ec4088807101a1cac0138003207a2d14377855b02b6) (q (ReplayFast.packedGroup 1 0x1c01d880d0f5a009c000814318ea00640054001800e09940008143003a1a1403483bf0026193c084802b0146003436a8701001e1c9434d80090331) (ReplayFast.packedGroup 0 0x28685000e000c0a180d300762044403809d008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28978 : (runProg 6 (evenMask 217) (s28978,get4 s28978 0) p28978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h78 h84 h87 h92 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s28978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z660 109),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,Z6422,Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z7819,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z163,Z4092,Z163,Z163⟩,⟨(R u84 Z1019 84),(R Z5258 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1943,(R Z6918 u16 16),Z1943,Z1943⟩,(R Z2755 u62 62)⟩,⟨⟨Z331,(R (R Z4574 u96 96) u120 120),Z331,Z331⟩,⟨Z1293,(R (R (R Z5544 u23 23) u87 87) u96 96),Z1293,Z1293⟩,⟨Z2057,(R (R Z7297 u16 16) u92 92),Z2057,Z2057⟩,Z3054⟩,⟨⟨Z475,(R Z4910 u78 78),Z475,Z475⟩,⟨Z1429,(R Z5738 u112 112),Z1429,Z1429⟩,⟨(R u43 Z2246 43),Z7440,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R Z5130 u78 78),Z758,Z758⟩,⟨(R u107 Z1819 107),Z6736,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2553 113)⟩,⟨⟨Z185,(R (R Z4176 u78 78) u120 120),Z185,Z185⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5431 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1973,Z7047,Z1973,Z1973⟩,(R Z2810 u23 23)⟩,⟨⟨Z360,(R Z4746 u112 112),Z360,Z360⟩,⟨(R u30 Z1319 30),(R (R (R Z5573 u23 23) u87 87) u120 120),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2088,(R Z7324 u16 16),Z2088,Z2088⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z509,(R (R (R Z4969 u23 23) u87 87) u96 96),Z509,Z509⟩,⟨Z1506,(R (R Z5774 u96 96) u112 112),Z1506,Z1506⟩,⟨(R u45 Z2308 45),(R Z7594 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5151 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z6775 u16 16),Z1863,Z1863⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4400 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R (R Z5485 u22 22) u124 124),Z1131,Z1131⟩,⟨Z1993,(R Z7173 u16 16),Z1993,Z1993⟩,(R Z2862 u64 64)⟩,⟨⟨Z385,(R (R Z4813 u23 23) u87 87),Z385,Z385⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5612 u96 96) u112 112),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2195,(R Z7350 u16 16),Z2195,Z2195⟩,Z3352⟩,⟨⟨(R u107 Z554 107),(R Z5015 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z6007,Z1573,Z1573⟩,⟨(R u45 Z2338 45),Z7668,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,(R (R Z5180 u78 78) u124 124),Z926,Z926⟩,⟨Z1885,(R Z6841 u92 92),Z1885,Z1885⟩,(R u84 Z2670 84)⟩,⟨⟨Z289,(R Z4500 u120 120),Z289,Z289⟩,⟨(R u84 Z1239 84),(R (R Z5524 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2034,Z7234,Z2034,Z2034⟩,(R Z2972 u62 62)⟩,⟨⟨Z405,(R Z4854 u112 112),Z405,Z405⟩,⟨Z1403,(R Z5675 u112 112),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R Z7384 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3432⟩,⟨⟨Z604,(R Z5067 u78 78),Z604,Z604⟩,⟨Z1678,(R Z6246 u16 16),Z1678,Z1678⟩,⟨(R u49 Z2499 49),Z7723,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z688 30),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1778,Z6438,Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z7843,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z167 u20 20),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1027 84),(R (R Z5273 u96 96) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1956,(R Z6924 u16 16),Z1956,Z1956⟩,(R (R Z2760 u22 22) u62 62)⟩,⟨⟨Z344,Z4592,Z344,Z344⟩,⟨Z1304,(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),Z1304,Z1304⟩,⟨Z2061,(R Z7303 u16 16),Z2061,Z2061⟩,(R Z3074 u64 64)⟩,⟨⟨Z483,(R (R Z4916 u78 78) u112 112),Z483,Z483⟩,⟨(R Z1439 u20 20),(R Z5754 u96 96),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u43 Z2250 43),(R Z7447 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z774 u111 111),(R (R Z5134 u78 78) u120 120),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1833,(R Z6754 u92 92),Z1833,Z1833⟩,(R u113 Z2557 113)⟩,⟨⟨Z194,(R (R Z4370 u23 23) u87 87),Z194,Z194⟩,⟨Z1076,(R (R Z5439 u22 22) u120 120),Z1076,Z1076⟩,⟨Z1980,(R Z7060 u16 16),Z1980,Z1980⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z369,(R Z4756 u78 78),Z369,Z369⟩,⟨Z1323,(R (R (R (R Z5581 u23 23) u87 87) u120 120) u124 124),Z1323,Z1323⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z7333 u16 16) u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3318⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4974 u23 23) u87 87) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1516 u94 94) u125 125),(R (R (R Z5780 u96 96) u112 112) u124 124),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u109 Z2314 109),Z7637,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z6787,Z1869,Z1869⟩,(R u113 Z2616 113)⟩,⟨⟨Z258,(R (R (R Z4410 u23 23) u87 87) u124 124),Z258,Z258⟩,⟨Z1140,(R (R Z5510 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2006,(R Z7183 u16 16),Z2006,Z2006⟩,Z2893⟩,⟨⟨Z390,(R (R Z4817 u23 23) u87 87),Z390,Z390⟩,⟨Z1365,(R (R Z5643 u112 112) u120 120),Z1365,Z1365⟩,⟨Z2200,(R (R Z7357 u16 16) u92 92),Z2200,Z2200⟩,Z3373⟩,⟨⟨Z559,(R Z5024 u112 112),Z559,Z559⟩,⟨(R (R Z1594 u23 23) u63 63),(R Z6106 u16 16),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7674,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5208 u22 22) u23 23) u87 87),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1889,(R Z6845 u92 92),Z1889,Z1889⟩,(R u49 Z2686 49)⟩,⟨⟨Z296,(R Z4536 u112 112),Z296,Z296⟩,⟨Z1267,(R (R (R Z5528 u23 23) u87 87) u120 120),Z1267,Z1267⟩,⟨(R Z2043 u111 111),Z7242,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u65 Z437 65),(R Z4861 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1409 u92 92),(R (R Z5698 u112 112) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2230 107),(R Z7389 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3437⟩,⟨⟨(R Z614 u92 92),(R (R Z5089 u22 22) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6270 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7742 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z5119 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z6562 u92 92),Z1782,Z1782⟩,(R u49 Z2529 49)⟩,⟨⟨(R u84 Z177 84),(R (R Z4152 u78 78) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (R Z5420 u22 22) u23 23) u87 87),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1963,(R Z6929 u16 16),Z1963,Z1963⟩,(R u126 Z2777 126)⟩,⟨⟨(R Z350 u87 87),(R Z4636 u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1308 30),(R (R Z5559 u23 23) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2066,(R Z7308 u16 16),Z2066,Z2066⟩,(R u45 Z3124 45)⟩,⟨⟨Z495,(R (R (R Z4952 u22 22) u23 23) u87 87),Z495,Z495⟩,⟨(R u30 Z1470 30),(R (R Z5758 u96 96) u124 124),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2272 107),Z7468,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5140 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1847,(R Z6766 u16 16),Z1847,Z1847⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4380 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),(R (R Z5450 u22 22) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1984,Z7101,Z1984,Z1984⟩,Z2846⟩,⟨⟨(R Z377 u16 16),(R Z4760 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1341,(R Z5593 u112 112),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3323⟩,⟨⟨(R u43 Z530 43),(R Z4981 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1522 30),(R (R Z5854 u112 112) u124 124),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2324 109),(R Z7644 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R Z5161 u78 78) u120 120),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1876,Z6812,Z1876,Z1876⟩,Z2633⟩,⟨⟨(R Z270 u22 22),(R Z4456 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1146 u94 94),(R (R Z5514 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2018,(R Z7192 u92 92),Z2018,Z2018⟩,(R u113 Z2934 113)⟩,⟨⟨Z396,(R (R (R Z4823 u23 23) u87 87) u124 124),Z396,Z396⟩,⟨Z1383,(R Z5658 u112 112),Z1383,Z1383⟩,⟨Z2204,(R Z7370 u16 16),Z2204,Z2204⟩,Z3382⟩,⟨⟨(R Z586 u16 16),(R Z5039 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u127 Z1614 127),Z6182,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2457 u16 16),Z7679,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4009 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z962 u23 23),(R (R Z5224 u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1899 45),Z6869,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2700 49)⟩,⟨⟨Z300,(R Z4560 u96 96),Z300,Z300⟩,⟨Z1279,(R (R Z5534 u23 23) u87 87),Z1279,Z1279⟩,⟨(R Z2048 u111 111),Z7278,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z449 65),Z4868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z5711 u96 96),Z1414,Z1414⟩,⟨(R u107 Z2238 107),Z7427,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3460⟩,⟨⟨Z618,(R (R (R Z5097 u22 22) u78 78) u112 112),Z618,Z618⟩,⟨Z1745,Z6302,Z1745,Z1745⟩,⟨(R u113 Z2511 113),(R Z7748 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,(R (R Z5124 u78 78) u124 124),Z751,Z751⟩,⟨(R u43 Z1802 43),Z6719,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u84 Z181 84),(R Z4168 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R (R Z5425 u22 22) u23 23) u87 87),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1967,(R Z6995 u92 92),Z1967,Z1967⟩,(R Z2783 u120 120)⟩,⟨⟨Z354,(R (R Z4700 u112 112) u124 124),Z354,Z354⟩,⟨(R u30 Z1313 30),(R (R (R Z5563 u23 23) u87 87) u124 124),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2072,(R Z7317 u16 16),Z2072,Z2072⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z505,(R (R Z4963 u22 22) u124 124),Z505,Z505⟩,⟨(R u30 Z1475 30),(R (R Z5764 u96 96) u120 120),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2299 45),(R Z7523 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5144 u78 78) u120 120),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1856,(R Z6771 u16 16),Z1856,Z1856⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4384 u23 23) u87 87) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R (R Z5459 u22 22) u112 112),Z1124,Z1124⟩,⟨Z1988,(R Z7131 u92 92),Z1988,Z1988⟩,Z2853⟩,⟨⟨Z381,(R (R Z4765 u78 78) u124 124),Z381,Z381⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5605 u124 124),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2175,(R (R Z7343 u16 16) u92 92),Z2175,Z2175⟩,Z3328⟩,⟨⟨(R u107 Z545 107),Z4996,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z5990 u92 92),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u45 Z2331 45),(R Z7649 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3598⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u84 Z921 84),(R (R Z5173 u78 78) u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1880,Z6824,Z1880,Z1880⟩,(R Z2650 u20 20)⟩,⟨⟨Z276,Z4480,Z276,Z276⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z5518 u23 23) u87 87) u124 124),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2026,Z7227,Z2026,Z2026⟩,Z2960⟩,⟨⟨Z401,(R Z4839 u96 96),Z401,Z401⟩,⟨Z1398,(R Z5665 u96 96),Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z7374 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3412⟩,⟨⟨(R Z591 u16 16),(R (R Z5048 u112 112) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1627 30),Z6226,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2490 49),(R Z7692 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3635⟩⟩,⟨⟨⟨Z150,(R (R Z4068 u23 23) u87 87),Z150,Z150⟩,⟨Z982,(R (R (R Z5230 u23 23) u87 87) u112 112),Z982,Z982⟩,⟨(R u109 Z1930 109),(R Z6885 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z309,(R Z4568 u96 96),Z309,Z309⟩,⟨Z1286,(R (R (R Z5538 u23 23) u87 87) u120 120),Z1286,Z1286⟩,⟨Z2052,(R Z7293 u16 16),Z2052,Z2052⟩,(R u107 Z3041 107)⟩,⟨⟨Z466,(R (R Z4898 u120 120) u124 124),Z466,Z466⟩,⟨Z1420,(R Z5721 u120 120),Z1420,Z1420⟩,⟨Z2242,Z7431,Z2242,Z2242⟩,Z3465⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1756,Z6402,Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7759 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z663 109),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1773,Z6426,Z1773,Z1773⟩,⟨Z2522,Z7833,Z2522,Z2522⟩⟩,⟨⟨(R Z164 u20 20),(R Z4112 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1021 84),(R Z5269 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1949,(R Z6919 u16 16),Z1949,Z1949⟩,(R (R Z2756 u22 22) u62 62)⟩,⟨⟨Z333,(R (R Z4575 u96 96) u120 120),Z333,Z333⟩,⟨Z1299,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1299,Z1299⟩,⟨Z2058,(R Z7299 u16 16),Z2058,Z2058⟩,Z3067⟩,⟨⟨Z477,(R (R Z4911 u78 78) u96 96),Z477,Z477⟩,⟨Z1432,(R (R Z5743 u112 112) u120 120),Z1432,Z1432⟩,⟨(R u43 Z2247 43),Z7441,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z764,(R Z5131 u78 78),Z764,Z764⟩,⟨(R u107 Z1827 107),(R Z6738 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z4180 u78 78) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5432 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1975,(R Z7053 u16 16),Z1975,Z1975⟩,(R (R Z2813 u23 23) u63 63)⟩,⟨⟨Z363,(R Z4747 u120 120),Z363,Z363⟩,⟨(R u30 Z1320 30),(R (R (R Z5574 u23 23) u87 87) u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7326 u16 16),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z510 u78 78),(R (R Z4970 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1509,(R (R Z5775 u96 96) u120 120),Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z7619,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R Z6776 u16 16),Z1864,Z1864⟩,(R u113 Z2612 113)⟩,⟨⟨Z244,(R (R (R Z4402 u23 23) u87 87) u112 112),Z244,Z244⟩,⟨Z1133,(R (R (R Z5500 u22 22) u112 112) u124 124),Z1133,Z1133⟩,⟨Z1994,(R Z7177 u16 16),Z1994,Z1994⟩,(R Z2864 u64 64)⟩,⟨⟨Z387,(R (R Z4814 u23 23) u87 87),Z387,Z387⟩,⟨Z1360,(R (R Z5613 u96 96) u120 120),Z1360,Z1360⟩,⟨Z2196,(R (R Z7354 u16 16) u92 92),Z2196,Z2196⟩,Z3357⟩,⟨⟨(R u107 Z556 107),(R (R Z5016 u96 96) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z6034,Z1575,Z1575⟩,⟨(R u109 Z2360 109),Z7669,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R (R Z5183 u78 78) u112 112) u120 120),Z927,Z927⟩,⟨Z1886,(R Z6842 u92 92),Z1886,Z1886⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z292,(R Z4504 u124 124),Z292,Z292⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z5525 u23 23) u87 87),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2035,Z7235,Z2035,Z2035⟩,(R u126 Z2978 126)⟩,⟨⟨Z406,(R Z4856 u124 124),Z406,Z406⟩,⟨Z1404,(R Z5682 u112 112),Z1404,Z1404⟩,⟨(R u107 Z2226 107),(R Z7385 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3433⟩,⟨⟨Z609,(R (R Z5068 u78 78) u112 112),Z609,Z609⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6253 u16 16) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2502 49),Z7724,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z691 30),(R Z5115 u78 78),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1779,Z6442,Z1779,Z1779⟩,(R u49 Z2526 49)⟩,⟨⟨(R u84 Z173 84),(R Z4142 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1028 84),(R Z5298 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1960,(R Z6926 u16 16),Z1960,Z1960⟩,(R u126 Z2768 126)⟩,⟨⟨(R Z347 u87 87),Z4600,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1305,(R (R Z5551 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2063,(R Z7304 u16 16),Z2063,Z2063⟩,(R Z3075 u64 64)⟩,⟨⟨Z484,(R (R Z4917 u78 78) u120 120),Z484,Z484⟩,⟨Z1466,(R Z5755 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R Z7449 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z775 u111 111),(R (R Z5135 u78 78) u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1837,Z6758,Z1837,Z1837⟩,(R u113 Z2558 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4372 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,(R Z5446 u22 22),Z1077,Z1077⟩,⟨Z1981,(R Z7061 u16 16),Z1981,Z1981⟩,Z2841⟩,⟨⟨Z372,(R Z4757 u78 78),Z372,Z372⟩,⟨(R u30 Z1324 30),Z5587,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7335 u16 16),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3319⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4975 u23 23) u87 87) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1517 u94 94) u125 125),(R (R (R Z5783 u96 96) u120 120) u124 124),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u109 Z2315 109),Z7638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R Z5158 u78 78),Z883,Z883⟩,⟨Z1870,(R Z6796 u92 92),Z1870,Z1870⟩,(R u113 Z2617 113)⟩,⟨⟨Z262,(R (R (R Z4412 u23 23) u87 87) u124 124),Z262,Z262⟩,⟨(R Z1142 u94 94),(R (R (R Z5511 u23 23) u87 87) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2009,(R Z7184 u16 16),Z2009,Z2009⟩,(R u49 Z2902 49)⟩,⟨⟨Z393,(R (R Z4820 u23 23) u87 87),Z393,Z393⟩,⟨Z1371,(R Z5653 u96 96),Z1371,Z1371⟩,⟨Z2201,(R (R Z7358 u16 16) u92 92),Z2201,Z2201⟩,Z3375⟩,⟨⟨Z565,(R Z5026 u124 124),Z565,Z565⟩,⟨(R (R Z1598 u23 23) u63 63),Z6118,(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7675,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5216 u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1890,(R Z6846 u92 92),Z1890,Z1890⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z297 u78 78),(R Z4540 u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1275,(R (R (R Z5529 u23 23) u87 87) u124 124),Z1275,Z1275⟩,⟨(R Z2044 u111 111),(R Z7251 u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u126 Z2991 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z4863 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),(R Z5708 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),(R Z7392 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3439⟩,⟨⟨(R Z615 u92 92),(R (R Z5090 u22 22) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6274 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7743 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R Z5121 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z6654,Z1784,Z1784⟩,(R u49 Z2530 49)⟩,⟨⟨Z178,(R Z4156 u78 78),Z178,Z178⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R (R Z5421 u22 22) u23 23) u87 87) u96 96),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1964,Z6940,Z1964,Z1964⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z351 u87 87),(R Z4640 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1309,(R (R Z5560 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2067,(R Z7312 u16 16),Z2067,Z2067⟩,(R u45 Z3125 45)⟩,⟨⟨Z499,(R Z4954 u22 22),Z499,Z499⟩,⟨(R u30 Z1471 30),(R Z5761 u96 96),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2277 107),Z7474,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z5141 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1849,(R Z6767 u16 16),Z1849,Z1849⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4381 u23 23) u87 87) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),(R (R Z5451 u22 22) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1985,(R Z7108 u92 92),Z1985,Z1985⟩,Z2847⟩,⟨⟨(R Z378 u16 16),(R Z4761 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1342,(R Z5595 u124 124),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3324⟩,⟨⟨(R u43 Z531 43),Z4982,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1525 30),(R Z5966 u16 16),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2326 109),(R Z7646 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z907 u20 20),(R Z5166 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1877,(R Z6819 u92 92),Z1877,Z1877⟩,Z2636⟩,⟨⟨(R Z271 u22 22),(R Z4473 u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1147 u94 94),(R (R Z5515 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2020,Z7194,Z2020,Z2020⟩,(R Z2942 u125 125)⟩,⟨⟨Z397,Z4826,Z397,Z397⟩,⟨Z1384,(R Z5660 u124 124),Z1384,Z1384⟩,⟨Z2206,(R Z7371 u16 16),Z2206,Z2206⟩,Z3392⟩,⟨⟨(R Z587 u16 16),(R Z5042 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u127 Z1617 127),Z6190,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7682,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z970 84),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u109 Z1918 109),Z6870,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z302,(R Z4565 u96 96),Z302,Z302⟩,⟨Z1281,(R (R Z5535 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2049,Z7283,Z2049,Z2049⟩,(R u43 Z3009 43)⟩,⟨⟨Z455,(R Z4871 u112 112),Z455,Z455⟩,⟨Z1416,(R (R Z5712 u96 96) u112 112),Z1416,Z1416⟩,⟨(R u107 Z2239 107),Z7428,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3462⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5098 u22 22) u78 78) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1749,Z6306,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z7754 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z5127 u78 78),Z752,Z752⟩,⟨Z1807,(R Z6721 u92 92),Z1807,Z1807⟩,(R u113 Z2550 113)⟩,⟨⟨Z182,(R (R Z4169 u78 78) u112 112),Z182,Z182⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R (R Z5426 u22 22) u23 23) u87 87) u112 112),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1969,(R Z6996 u92 92),Z1969,Z1969⟩,Z2787⟩,⟨⟨Z356,(R (R Z4712 u120 120) u124 124),Z356,Z356⟩,⟨(R u30 Z1314 30),(R (R Z5566 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2076,(R Z7320 u16 16),Z2076,Z2076⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R Z506 u78 78),(R (R Z4966 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1477,(R (R Z5765 u96 96) u124 124),Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z7525 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5145 u78 78) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z6772 u16 16),Z1858,Z1858⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4388 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R (R Z5460 u22 22) u120 120),Z1125,Z1125⟩,⟨Z1989,(R Z7132 u92 92),Z1989,Z1989⟩,Z2856⟩,⟨⟨Z382,(R Z4774 u96 96),Z382,Z382⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5608 u96 96),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2176,(R Z7345 u16 16),Z2176,Z2176⟩,Z3337⟩,⟨⟨(R u107 Z547 107),(R Z4997 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R Z5991 u92 92),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u45 Z2333 45),Z7660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z922 84),(R (R Z5174 u78 78) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1881,(R Z6829 u92 92),Z1881,Z1881⟩,(R Z2651 u20 20)⟩,⟨⟨Z277,Z4484,Z277,Z277⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5521 u23 23) u87 87),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2028,(R Z7228 u92 92),Z2028,Z2028⟩,Z2962⟩,⟨⟨Z402,(R Z4844 u112 112),Z402,Z402⟩,⟨Z1399,(R Z5666 u96 96),Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R Z7377 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3413⟩,⟨⟨Z592,(R (R (R Z5059 u23 23) u78 78) u87 87),Z592,Z592⟩,⟨Z1630,(R Z6234 u16 16),Z1630,Z1630⟩,⟨(R u49 Z2491 49),(R Z7693 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3637⟩⟩,⟨⟨⟨Z156,Z4073,Z156,Z156⟩,⟨(R Z988 u87 87),(R (R (R Z5231 u23 23) u87 87) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1931 109),Z6889,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z326 u23 23),(R (R Z4570 u96 96) u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1287,(R (R (R Z5539 u23 23) u87 87) u124 124),Z1287,Z1287⟩,⟨Z2054,(R Z7294 u16 16),Z2054,Z2054⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z470,(R (R (R Z4907 u23 23) u78 78) u87 87),Z470,Z470⟩,⟨Z1423,(R Z5728 u120 120),Z1423,Z1423⟩,⟨(R u43 Z2243 43),(R Z7434 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3467⟩,⟨⟨(R u45 Z634 45),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1768,Z6406,Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z7760 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z664 109),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z7834,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z165 u20 20),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1022 84),(R Z5271 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1953,(R Z6920 u16 16),Z1953,Z1953⟩,(R Z2757 u22 22)⟩,⟨⟨Z335,(R (R Z4576 u96 96) u120 120),Z335,Z335⟩,⟨Z1301,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112),Z1301,Z1301⟩,⟨Z2059,(R Z7300 u16 16),Z2059,Z2059⟩,Z3068⟩,⟨⟨Z478,(R Z4913 u78 78),Z478,Z478⟩,⟨(R Z1434 u20 20),(R (R Z5744 u112 112) u124 124),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2248 43),Z7442,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z772 u111 111),(R Z5132 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u107 Z1828 107),Z6742,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z4200 u23 23) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1067 u22 22),(R Z5435 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1976,(R Z7056 u16 16),Z1976,Z1976⟩,(R u127 Z2827 127)⟩,⟨⟨Z365,(R Z4751 u78 78),Z365,Z365⟩,⟨Z1321,(R (R (R (R Z5577 u23 23) u87 87) u112 112) u120 120),Z1321,Z1321⟩,⟨(R Z2098 u120 120),(R Z7328 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R Z511 u78 78),(R (R Z4972 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z5776 u96 96) u124 124),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u45 Z2310 45),Z7620,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z6777 u16 16),Z1866,Z1866⟩,(R u113 Z2613 113)⟩,⟨⟨Z247,(R (R (R Z4404 u23 23) u87 87) u112 112),Z247,Z247⟩,⟨Z1134,(R (R (R Z5503 u22 22) u120 120) u124 124),Z1134,Z1134⟩,⟨Z1995,(R (R Z7178 u16 16) u92 92),Z1995,Z1995⟩,(R Z2865 u64 64)⟩,⟨⟨Z388,(R (R Z4815 u23 23) u87 87),Z388,Z388⟩,⟨Z1361,(R (R Z5614 u96 96) u124 124),Z1361,Z1361⟩,⟨Z2197,(R (R Z7355 u16 16) u92 92),Z2197,Z2197⟩,Z3359⟩,⟨⟨(R u107 Z557 107),(R (R Z5017 u96 96) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,(R Z6038 u16 16),Z1578,Z1578⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7670,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R (R (R Z5184 u78 78) u112 112) u124 124),Z934,Z934⟩,⟨Z1887,(R Z6843 u92 92),Z1887,Z1887⟩,Z2681⟩,⟨⟨(R Z294 u78 78),(R Z4514 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R (R Z5526 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2038,(R Z7238 u92 92),Z2038,Z2038⟩,(R u126 Z2979 126)⟩,⟨⟨(R u1 Z414 1),(R Z4859 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R Z5683 u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2228 107),(R Z7386 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3434⟩,⟨⟨(R Z612 u92 92),(R (R Z5069 u78 78) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6254 u16 16) u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z7727,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R Z5116 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1780,Z6470,Z1780,Z1780⟩,(R u49 Z2527 49)⟩,⟨⟨(R u84 Z175 84),(R Z4144 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1031 84),(R (R (R Z5418 u22 22) u23 23) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1961,(R Z6927 u16 16),Z1961,Z1961⟩,(R u126 Z2769 126)⟩,⟨⟨Z348,(R Z4608 u120 120),Z348,Z348⟩,⟨Z1306,(R (R Z5553 u23 23) u87 87),Z1306,Z1306⟩,⟨Z2064,(R Z7305 u16 16),Z2064,Z2064⟩,(R Z3077 u64 64)⟩,⟨⟨Z488,(R (R Z4918 u78 78) u124 124),Z488,Z488⟩,⟨(R u30 Z1467 30),(R (R Z5756 u96 96) u112 112),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2252 43),(R Z7450 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R Z776 u111 111),(R (R Z5138 u78 78) u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1840,(R Z6764 u16 16),Z1840,Z1840⟩,Z2574⟩,⟨⟨(R u1 Z200 1),(R (R Z4374 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1078,(R Z5448 u22 22),Z1078,Z1078⟩,⟨Z1982,(R Z7062 u16 16),Z1982,Z1982⟩,Z2843⟩,⟨⟨(R Z375 u16 16),(R (R Z4758 u78 78) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1325 30),(R Z5588 u96 96),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7336 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3320⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4976 u23 23) u87 87) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1518 u125 125),(R Z5791 u112 112),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u109 Z2317 109),Z7639,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z5159 u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1874,Z6800,Z1874,Z1874⟩,Z2626⟩,⟨⟨(R Z268 u22 22),(R Z4432 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1143 u94 94),(R (R Z5512 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2015,(R Z7186 u16 16),Z2015,Z2015⟩,(R u113 Z2921 113)⟩,⟨⟨Z394,(R (R (R Z4821 u23 23) u87 87) u112 112),Z394,Z394⟩,⟨Z1381,Z5655,Z1381,Z1381⟩,⟨Z2202,(R (R Z7359 u16 16) u92 92),Z2202,Z2202⟩,Z3376⟩,⟨⟨Z573,(R Z5032 u120 120),Z573,Z573⟩,⟨Z1610,(R Z6170 u16 16),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7676,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3934 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5222 u23 23) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u45 Z1892 45),Z6857,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z298 u78 78),(R Z4553 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1276,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1276,Z1276⟩,⟨(R Z2046 u111 111),(R Z7252 u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z443 65),(R (R Z4864 u96 96) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1411 u92 92),(R Z5709 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),Z7417,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3452⟩,⟨⟨(R Z616 u92 92),(R (R Z5093 u22 22) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1731,(R Z6278 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z7744 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z5122 u78 78) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z6713,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u84 Z179 84),(R Z4160 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1038 84),(R (R (R Z5422 u22 22) u23 23) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1965,(R Z6972 u92 92),Z1965,Z1965⟩,Z2779⟩,⟨⟨(R Z352 u87 87),(R Z4684 u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1310,(R (R (R Z5561 u23 23) u87 87) u112 112),Z1310,Z1310⟩,⟨Z2068,(R Z7314 u16 16),Z2068,Z2068⟩,(R (R Z3127 u62 62) u63 63)⟩,⟨⟨Z500,(R Z4960 u22 22),Z500,Z500⟩,⟨(R u30 Z1473 30),(R Z5762 u96 96),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7475,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5142 u78 78),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1850,(R Z6768 u16 16),Z1850,Z1850⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u87 87),(R Z5456 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1986,Z7112,Z1986,Z1986⟩,Z2850⟩,⟨⟨(R Z379 u16 16),(R (R Z4763 u78 78) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1343,(R Z5598 u96 96),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7340 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3325⟩,⟨⟨(R u43 Z532 43),(R Z4988 u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 Z1531 30),Z5978,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7647 u92 92),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z908 u22 22),(R (R Z5167 u78 78) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1878,Z6822,Z1878,Z1878⟩,Z2639⟩,⟨⟨(R Z272 u22 22),(R Z4474 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1201,(R (R (R Z5516 u23 23) u87 87) u112 112),Z1201,Z1201⟩,⟨Z2021,Z7196,Z2021,Z2021⟩,Z2946⟩,⟨⟨Z399,Z4827,Z399,Z399⟩,⟨Z1385,(R Z5663 u96 96),Z1385,Z1385⟩,⟨(R u43 Z2212 43),(R Z7372 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395⟩,⟨⟨(R Z588 u16 16),(R Z5044 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6194 u92 92),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7689 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,⟨(R u84 Z971 84),(R (R Z5226 u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1924 109),Z6871,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z304,(R Z4566 u96 96),Z304,Z304⟩,⟨Z1283,(R (R Z5536 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2050,Z7284,Z2050,Z2050⟩,(R u43 Z3019 43)⟩,⟨⟨Z459,(R Z4878 u112 112),Z459,Z459⟩,⟨Z1417,(R (R Z5713 u96 96) u120 120),Z1417,Z1417⟩,⟨(R u107 Z2240 107),Z7429,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3463⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1754,Z6330,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z7755 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,(R (R Z5128 u78 78) u96 96),Z753,Z753⟩,⟨(R u107 Z1815 107),Z6725,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4170 u78 78) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1042,(R (R (R (R Z5427 u22 22) u23 23) u87 87) u120 120),Z1042,Z1042⟩,⟨Z1970,Z7022,Z1970,Z1970⟩,Z2790⟩,⟨⟨Z357,(R (R Z4737 u23 23) u87 87),Z357,Z357⟩,⟨Z1317,(R (R (R Z5567 u23 23) u87 87) u112 112),Z1317,Z1317⟩,⟨Z2079,(R Z7321 u16 16),Z2079,Z2079⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R Z507 u78 78),(R (R Z4967 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1503,(R (R Z5769 u96 96) u112 112),Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R Z7591 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5149 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z6773 u16 16),Z1859,Z1859⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4392 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R (R Z5461 u22 22) u124 124),Z1127,Z1127⟩,⟨Z1990,Z7158,Z1990,Z1990⟩,Z2859⟩,⟨⟨Z383,(R (R (R Z4799 u22 22) u23 23) u87 87),Z383,Z383⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5609 u96 96),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2177,(R Z7347 u16 16),Z2177,Z2177⟩,Z3339⟩,⟨⟨(R u107 Z548 107),(R Z4999 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),Z6005,(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R u45 Z2334 45),Z7661,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z923 84),(R (R Z5178 u78 78) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1882,Z6833,Z1882,Z1882⟩,(R Z2652 u20 20)⟩,⟨⟨Z283,(R Z4494 u112 112),Z283,Z283⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z5522 u23 23) u87 87) u96 96),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2029,Z7232,Z2029,Z2029⟩,(R Z2968 u62 62)⟩,⟨⟨Z403,(R Z4849 u96 96),Z403,Z403⟩,⟨Z1400,(R (R Z5667 u96 96) u112 112),Z1400,Z1400⟩,⟨(R u43 Z2223 43),(R Z7379 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3417⟩,⟨⟨Z593,(R (R Z5063 u78 78) u96 96),Z593,Z593⟩,⟨(R u30 Z1636 30),(R Z6238 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2495 49),(R Z7694 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3639⟩⟩,⟨⟨⟨Z159,Z4075,Z159,Z159⟩,⟨(R u84 Z1016 84),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z1936 109),(R Z6891 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2731 u125 125)⟩,⟨⟨Z328,(R (R Z4572 u96 96) u112 112),Z328,Z328⟩,⟨Z1290,(R (R (R Z5542 u23 23) u87 87) u96 96),Z1290,Z1290⟩,⟨Z2055,(R Z7295 u16 16),Z2055,Z2055⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z471,(R Z4908 u78 78),Z471,Z471⟩,⟨Z1425,(R Z5729 u124 124),Z1425,Z1425⟩,⟨(R u43 Z2244 43),Z7436,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3488⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R Z6410 u92 92),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R Z7763 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z665 u78 78),(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1776,Z6434,Z1776,Z1776⟩,⟨(R u49 Z2524 49),Z7837,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z166 u20 20),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z5272 u96 96) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1955,(R (R Z6922 u16 16) u92 92),Z1955,Z1955⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨Z341,(R (R Z4580 u96 96) u124 124),Z341,Z341⟩,⟨Z1302,(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),Z1302,Z1302⟩,⟨Z2060,(R Z7301 u16 16),Z2060,Z2060⟩,(R Z3073 u64 64)⟩,⟨⟨Z480,(R Z4915 u78 78),Z480,Z480⟩,⟨(R Z1435 u20 20),(R Z5753 u96 96),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u43 Z2249 43),(R Z7445 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z773 u111 111),(R (R Z5133 u78 78) u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u107 Z1830 107),(R Z6748 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z189,(R (R (R Z4316 u22 22) u23 23) u87 87),Z189,Z189⟩,⟨(R Z1068 u23 23),(R (R Z5438 u22 22) u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1979,(R (R Z7058 u16 16) u92 92),Z1979,Z1979⟩,(R u127 Z2830 127)⟩,⟨⟨Z366,(R (R (R Z4754 u23 23) u78 78) u87 87),Z366,Z366⟩,⟨Z1322,(R (R (R (R Z5578 u23 23) u87 87) u112 112) u124 124),Z1322,Z1322⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z7332 u16 16),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3317⟩,⟨⟨Z512,(R (R Z4973 u23 23) u87 87),Z512,Z512⟩,⟨(R (R Z1515 u94 94) u125 125),(R (R (R Z5779 u96 96) u112 112) u120 120),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u45 Z2312 45),(R Z7633 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5154 u78 78) u96 96) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R Z6783 u92 92),Z1867,Z1867⟩,(R u113 Z2614 113)⟩,⟨⟨Z256,(R (R (R Z4408 u23 23) u87 87) u120 120),Z256,Z256⟩,⟨Z1137,(R (R Z5509 u23 23) u87 87),Z1137,Z1137⟩,⟨Z1996,(R Z7182 u16 16),Z1996,Z1996⟩,(R Z2866 u64 64)⟩,⟨⟨Z389,(R (R (R Z4816 u23 23) u87 87) u96 96),Z389,Z389⟩,⟨Z1362,(R Z5622 u124 124),Z1362,Z1362⟩,⟨Z2199,(R (R Z7356 u16 16) u92 92),Z2199,Z2199⟩,Z3372⟩,⟨⟨(R u107 Z558 107),(R (R Z5018 u96 96) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1584,Z6050,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7673,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3869,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R (R Z5187 u78 78) u120 120) u124 124),Z936,Z936⟩,⟨Z1888,(R Z6844 u92 92),Z1888,Z1888⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z295 u78 78),Z4524,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1255,(R (R (R Z5527 u23 23) u87 87) u112 112),Z1255,Z1255⟩,⟨Z2041,Z7240,Z2041,Z2041⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z434 65),(R Z4860 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1408 u92 92),(R Z5694 u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2229 107),(R Z7388 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3436⟩,⟨⟨Z613,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6266 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7741 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,(R (R Z5117 u78 78) u96 96),Z724,Z724⟩,⟨Z1781,Z6502,Z1781,Z1781⟩,(R u49 Z2528 49)⟩,⟨⟨Z176,(R (R Z4150 u78 78) u96 96),Z176,Z176⟩,⟨(R u84 Z1034 84),(R (R (R Z5419 u22 22) u23 23) u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1962,(R Z6928 u16 16),Z1962,Z1962⟩,Z2770⟩,⟨⟨(R Z349 u87 87),Z4628,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1307,(R (R (R Z5554 u23 23) u87 87) u112 112),Z1307,Z1307⟩,⟨Z2065,(R Z7307 u16 16),Z2065,Z2065⟩,(R Z3078 u64 64)⟩,⟨⟨Z489,(R (R Z4923 u23 23) u87 87),Z489,Z489⟩,⟨(R u30 Z1468 30),(R (R Z5757 u96 96) u120 120),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2270 107),(R Z7451 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,(R Z5139 u78 78),Z808,Z808⟩,⟨Z1843,(R Z6765 u16 16),Z1843,Z1843⟩,Z2575⟩,⟨⟨(R u1 Z206 1),(R (R Z4376 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),(R (R Z5449 u22 22) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1983,Z7076,Z1983,Z1983⟩,Z2844⟩,⟨⟨Z376,(R Z4759 u78 78),Z376,Z376⟩,⟨(R u30 Z1326 30),Z5590,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3322⟩,⟨⟨(R u43 Z525 43),Z4979,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1520 30),(R Z5802 u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2322 109),Z7640,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R Z5160 u78 78) u112 112),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1875,(R Z6808 u92 92),Z1875,Z1875⟩,Z2628⟩,⟨⟨Z269,Z4440,Z269,Z269⟩,⟨(R Z1145 u94 94),(R (R Z5513 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2017,Z7191,Z2017,Z2017⟩,(R u113 Z2928 113)⟩,⟨⟨Z395,(R (R (R Z4822 u23 23) u87 87) u120 120),Z395,Z395⟩,⟨Z1382,Z5657,Z1382,Z1382⟩,⟨Z2203,(R (R Z7360 u16 16) u92 92),Z2203,Z2203⟩,Z3378⟩,⟨⟨Z579,(R Z5033 u124 124),Z579,Z579⟩,⟨(R u127 Z1611 127),Z6174,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R Z2456 u64 64),Z7678,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3996 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u20 20),(R (R Z5223 u23 23) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1898 45),Z6863,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z299 u78 78),(R Z4556 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1278,(R (R Z5533 u23 23) u87 87),Z1278,Z1278⟩,⟨(R Z2047 u111 111),(R Z7255 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2999⟩,⟨⟨(R u65 Z446 65),(R (R Z4865 u96 96) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5710 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z7426,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3454⟩,⟨⟨(R Z617 u92 92),(R (R Z5096 u22 22) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1742,Z6298,Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z7745 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R (R Z5123 u78 78) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),(R Z6715 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2532 49)⟩,⟨⟨Z180,(R Z4166 u78 78),Z180,Z180⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (R Z5423 u22 22) u23 23) u87 87),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1966,Z6976,Z1966,Z1966⟩,(R u126 Z2780 126)⟩,⟨⟨Z353,(R (R Z4696 u112 112) u120 120),Z353,Z353⟩,⟨(R u30 Z1312 30),(R (R (R Z5562 u23 23) u87 87) u120 120),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2069,(R Z7316 u16 16),Z2069,Z2069⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z501,(R (R Z4962 u22 22) u120 120),Z501,Z501⟩,⟨(R u30 Z1474 30),(R (R Z5763 u96 96) u112 112),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2298 45),Z7476,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5143 u78 78) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1853,(R (R Z6769 u16 16) u92 92),Z1853,Z1853⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4383 u23 23) u87 87) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,(R Z5458 u22 22),Z1122,Z1122⟩,⟨Z1987,(R Z7129 u92 92),Z1987,Z1987⟩,Z2852⟩,⟨⟨Z380,(R (R Z4764 u78 78) u120 120),Z380,Z380⟩,⟨Z1353,(R Z5603 u112 112),Z1353,Z1353⟩,⟨Z2155,(R Z7341 u16 16),Z2155,Z2155⟩,Z3326⟩,⟨⟨(R u107 Z542 107),(R Z4992 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5989 u92 92),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u45 Z2330 45),(R Z7648 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3585⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R u84 Z920 84),(R (R Z5168 u78 78) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1879,Z6823,Z1879,Z1879⟩,Z2645⟩,⟨⟨(R Z273 u22 22),(R Z4476 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1221,(R (R (R Z5517 u23 23) u87 87) u120 120),Z1221,Z1221⟩,⟨Z2025,Z7200,Z2025,Z2025⟩,Z2949⟩,⟨⟨Z400,(R Z4828 u96 96),Z400,Z400⟩,⟨Z1397,(R Z5664 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7373 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3399⟩,⟨⟨(R Z590 u16 16),(R (R Z5047 u112 112) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1626 30),Z6214,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7691 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R Z4036 u120 120),Z141,Z141⟩,⟨(R u84 Z972 84),(R (R Z5229 u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z1925 109),Z6872,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z305,(R Z4567 u96 96),Z305,Z305⟩,⟨Z1284,(R (R (R Z5537 u23 23) u87 87) u112 112),Z1284,Z1284⟩,⟨Z2051,Z7287,Z2051,Z2051⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z460,(R (R Z4895 u112 112) u124 124),Z460,Z460⟩,⟨Z1419,(R (R Z5714 u96 96) u124 124),Z1419,Z1419⟩,⟨(R (R u107 Z2241 107) u111 111),Z7430,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3464⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z7756 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z756,(R Z5129 u78 78),Z756,Z756⟩,⟨(R u107 Z1818 107),(R Z6732 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u84 Z184 84),(R (R Z4171 u78 78) u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R (R Z5428 u22 22) u23 23) u87 87) u124 124),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1972,Z7023,Z1972,Z1972⟩,Z2793⟩,⟨⟨Z359,Z4743,Z359,Z359⟩,⟨(R u30 Z1318 30),(R (R (R Z5572 u23 23) u87 87) u112 112),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2082,(R (R Z7322 u16 16) u92 92),Z2082,Z2082⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z508 u78 78),(R (R Z4968 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1504,(R (R Z5770 u96 96) u120 120),Z1504,Z1504⟩,⟨(R u45 Z2307 45),(R Z7593 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5150 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z6774 u16 16),Z1862,Z1862⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4396 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R (R Z5478 u22 22) u124 124),Z1128,Z1128⟩,⟨Z1991,Z7159,Z1991,Z1991⟩,(R Z2861 u64 64)⟩,⟨⟨Z384,(R (R Z4810 u22 22) u124 124),Z384,Z384⟩,⟨(R Z1358 u94 94),(R Z5611 u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2178,(R Z7349 u16 16),Z2178,Z2178⟩,Z3351⟩,⟨⟨(R u107 Z551 107),(R Z5009 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z6006,Z1572,Z1572⟩,⟨(R u45 Z2336 45),Z7667,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z924 84),(R (R Z5179 u78 78) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1884,(R Z6840 u92 92),Z1884,Z1884⟩,(R u84 Z2664 84)⟩,⟨⟨Z285,(R Z4496 u112 112),Z285,Z285⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R Z5523 u23 23) u87 87),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2032,Z7233,Z2032,Z2032⟩,(R Z2971 u62 62)⟩,⟨⟨Z404,Z4851,Z404,Z404⟩,⟨Z1401,(R (R Z5669 u96 96) u124 124),Z1401,Z1401⟩,⟨(R u43 Z2224 43),(R Z7383 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3418⟩,⟨⟨Z602,(R Z5065 u78 78),Z602,Z602⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6242 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7695 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3641⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4088,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1018 84),Z5252,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1939,Z6895,Z1939,Z1939⟩,Z2734⟩,⟨⟨Z330,(R (R Z4573 u96 96) u120 120),Z330,Z330⟩,⟨Z1292,(R (R (R Z5543 u23 23) u87 87) u96 96),Z1292,Z1292⟩,⟨Z2056,(R Z7296 u16 16),Z2056,Z2056⟩,(R u107 Z3045 107)⟩,⟨⟨Z472,(R Z4909 u78 78),Z472,Z472⟩,⟨Z1426,(R Z5734 u120 120),Z1426,Z1426⟩,⟨(R u43 Z2245 43),Z7438,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3489⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z6418,Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z7818,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28978 ok28978)
