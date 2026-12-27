import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 7010591508201761865778) (lf 57349)) (node (lf 10847144904496058220550) (lf 7084306412609045069848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575609) (lf 950352991003951142) (lf 12953575609) (lf 12953575609)) (node (lf 8302034753247350751392) (lf 1153049057485979662) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110512261111943) (lf 3473749) (lf 1153055657642852412) (lf 110512261111943)) (node (lf 11611234469) (lf 139648580960286) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 6936615357632695353352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960214593576) (lf 801730904363253796) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12013756563) (lf 1080971123556745246) (lf 12013756563) (lf 12013756563)) (node (lf 7852236851) (lf 112162668904506) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595533) (lf 8707800026287440527368) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 140753058922600) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 10201727000) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 122604673400840) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 1062942977795899404) (lf 5973385241) (lf 5973385241)) (node (lf 15638143161) (lf 1153051257985663012) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1153055656971763762) (lf 1597579)) (node (lf 31338833158153) (lf 8265042148516679974936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 140751649718314) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 7231862348601457147924) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3309929) (lf 1153052360450097232) (lf 2885804043)) (node (lf 1368207) (lf 116559507521576) (lf 1368207) (lf 1368207)) (node (lf 44535388872717) (lf 6125057697579801018376) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1044926383753330726) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 1144014371850010678) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 8855355995265201438784) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 87970862497804) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347177) (lf 6789167521225479897124) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960982613777399822) (lf 927833891879370792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 116009617113100) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 1071957873766367244) (lf 761883) (lf 761883)) (node (lf 14093884496544902529118) (lf 9002839861568947552294) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 8707800052675719594040) (lf 11074084997)) (node (lf 128105521160357) (lf 7822176178857304195102) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670170696942895236) (lf 1098994319904112696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 6789203541226405904404) (lf 7852564549) (lf 7852564549))) (node (node (lf 1216014781350232070) (lf 3449251) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1384593) (lf 102266795671606) (lf 1384593) (lf 1384593)) (node (lf 1062970472298815684) (lf 8781397851398063046664) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057873101) (lf 1062947379332612146) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 8855355999663247949896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 103364830920716) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679253) (lf 7010591500505180471332) (lf 7852679253) (lf 7852679253))) (node (node (lf 106113677910169) (lf 1008908580776837178) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956063) (lf 950350790772703252) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 1098992666072973324) (lf 2056395) (lf 2056395)) (node (lf 17249067201) (lf 1153055656166457382) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 8560172059089269456956) (lf 11208417415)) (node (lf 12550758539) (lf 8855301933377975222302) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877828) (lf 140752455336016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 9002857866071852417044) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892837519) (lf 1179715) (lf 13892837519) (lf 13892837519)) (node (lf 92487031319406406267060242) (lf 7379562422871689527354) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125265038) (lf 8781478916191355863048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538450182222) (lf 140750106132540) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7969714099905612644488) (lf 16107462768) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288719513) (lf 8855446073854818779212) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 1044925280483049484) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 8560145024297365651492) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 13422952520) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 116011631378500) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 6789140487533087719438) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 8560136020396645777450) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 1153022671622438962) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 7084369463003828371480) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 140751649685542) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 801728704534691860) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3440993) (lf 1153035866567475262) (lf 92919001391241)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 6936642379230459625480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 882795697656070180) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46730922074131) (lf 1144021518340046878) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094107685) (lf 116560715481146) (lf 4094107685) (lf 4094107685)) (node (lf 132506252353743) (lf 8781695088973470040072) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 140753461575790) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684845205) (lf 837756401773658142) (lf 12684845205) (lf 12684845205)) (node (lf 138001394393267) (lf 950357387037261832) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 828760191729549324) (lf 15101272277) (lf 15101272277)) (node (lf 1108019664322756792) (lf 6936741474914936373286) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8707709980683172020280) (lf 1089541)) (node (lf 11342766245) (lf 112160387203096) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 950363986925699122) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 9002749779680795328532) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3309933) (lf 1153055660595642472) (lf 13624500363)) (node (lf 1958031) (lf 102266124582956) (lf 1958031) (lf 1958031)) (node (lf 100344237589254090412032012) (lf 7231862342004387381256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 828755800662409258) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 13087752250) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 8855365002464456196160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906933904) (lf 801722100888010764) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 8707628904894762926116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87421577519247) (lf 11275468840) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362575917) (lf 116010825220108) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 882808885621522444) (lf 1827037) (lf 1827037)) (node (lf 141304358985967) (lf 8707709970787567370278) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 9003056044246666379320) (lf 13221798021)) (node (lf 15637749897) (lf 94568603549726) (lf 15637749897) (lf 15637749897)) (node (lf 13893181639) (lf 1062972120223285308) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 8707664924895688933396) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 1974417) (lf 105565330604086) (lf 1974417) (lf 1974417)) (node (lf 100948774286038799349235726) (lf 7231889363602151653384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 855785095008075832) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 101715094462613) (lf 13691543628) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8855365006862502707272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 129753110380556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 8781478931584518651940) (lf 2023543) (lf 2023543))) (node (node (lf 10805780625) (lf 900825488254632000) (lf 10805780625) (lf 10805780625)) (node (lf 69823216672799) (lf 950367283447365652) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 1071986461069115404) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 9002812842170206535722) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 22541666164743) (lf 3424585) (lf 1153029269363392572) (lf 22541666164743)) (node (lf 1417261) (lf 8265042151815214858270) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 140753864646772) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 8707745989688981749780) (lf 15638257831) (lf 15638257831))) (node (node (lf 10805715087) (lf 1008913529116033048) (lf 10805715087) (lf 10805715087)) (node (lf 133603213598867) (lf 8265006138411358617658) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412365) (lf 7674692286165279014920) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 1071961175657136190) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822190145161560200) (lf 1144046259834699888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 8855392031758801862734) (lf 12416639129) (lf 12416639129)) (node (lf 2023635) (lf 140748494503948) (lf 2023635) (lf 2023635)) (node (lf 17249001705) (lf 8560172045895129923620) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351717) (lf 13691387980) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 130856044986478) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 8707610878401625505806) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 1153024870108856362) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1153024870645727282) (lf 1335429)) (node (lf 8486322021408760414342) (lf 100065759117336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559289) (lf 950362886877184042) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 1062937482922655764) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 1153052359242137662) (lf 7379382255801213173892)) (node (lf 15906349229) (lf 8855301938875533361192) (lf 15906349229) (lf 15906349229)) (node (lf 13893214411) (lf 765699906710355976) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 1071946882005975076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408787) (lf 11543085091) (lf 14295408787) (lf 14295408787)) (node (lf 7852204069) (lf 9372026955618059157562) (lf 7852204069) (lf 7852204069)) (node (lf 114912724066449) (lf 1153052355618258952) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657386792527921232) (lf 6936723459416915230756) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 103364831690900) (lf 1008893187614048286) (lf 103364831690900) (lf 103364831690900)) (node (lf 102816351084699) (lf 1004417075240370184) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1062947375842476044) (lf 15101272265) (lf 15101272265)) (node (lf 8523833403) (lf 1153014974235623462) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 7674701319752812838968) (lf 4630585349)) (node (lf 12416524455) (lf 113259898847256) (lf 12416524455) (lf 12416524455)) (node (lf 112713432342661) (lf 1098994319501459506) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1153012774004375572) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3244399) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040419471) (lf 8855355984270085161004) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323589) (lf 8781388844198808289288) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 1044928582776586282) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 918839888039215168) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 1062930883167813644) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 6789203550022498926628) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843104910) (lf 837769595913191478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559213) (lf 127557509644300) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 1071960072789655564) (lf 1810587) (lf 1810587)) (node (lf 140204578824383) (lf 8707718977986822127654) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 1153051259327840312) (lf 2617319431)) (node (lf 10994520700901422022666) (lf 9371765731446508404766) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893165191) (lf 1062965523287736382) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 7010591491709087449108) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174653585) (lf 112162400469046) (lf 16174653585) (lf 16174653585)) (node (lf 114912858300559) (lf 6789203534629336137736) (lf 114912858300559) (lf 114912858300559)) (node (lf 1067481769849749676) (lf 1098979474886524984) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520954912905) (lf 1008922877850550356) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825655849) (lf 8855446071655795523656) (lf 3825655849) (lf 3825655849)) (node (lf 974937) (lf 747687700647411724) (lf 974937) (lf 974937)) (node (lf 2023667) (lf 7231970443788607258660) (lf 2023667) (lf 2023667))) (node (node (lf 15100813457) (lf 1080969473349779520) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117051) (lf 140752454844436) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 140753863868428) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 7231952432688632627242) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152082650513412) (lf 3359055) (lf 1153035866433257532) (lf 9740205152082650513412)) (node (lf 33538124898317) (lf 112160789856286) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 801715503818178568) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1153035863748902932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 1144003925751349272) (lf 14026940553) (lf 14026940553)) (node (lf 1089973376418857106) (lf 7527172404258653405242) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192783) (lf 9002857859474782650376) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 1062957274937262148) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959676955) (lf 837753103238774808) (lf 3959676955) (lf 3959676955)) (node (lf 864792845495894168) (lf 139651802185806) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826967) (lf 1098969576328445964) (lf 1826967) (lf 1826967)) (node (lf 17248985305) (lf 8707800041680603316260) (lf 17248985305) (lf 17248985305))) (node (node (lf 774711505958748292) (lf 14228258900) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356260921) (lf 1004396186398179364) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 1153019370671587342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 8560226092389193351210) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 9002947954557074407474) (lf 1335431)) (node (lf 57727112241189) (lf 8265006119719660945432) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 1062965521945559082) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 6567779561946705330196) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 1153051260133146692) (lf 7379454317793767399556)) (node (lf 1564843) (lf 8855355982071061905448) (lf 1564843) (lf 1564843)) (node (lf 13893197963) (lf 936836692550746120) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 828753601639153702) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295408773) (lf 837769597188259894) (lf 14295408773) (lf 14295408773)) (node (lf 7852236821) (lf 8265042170506912530496) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353737) (lf 765690004797243404) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 8707610890496253411364) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120958896783508) (lf 837761899331797032) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029082) (lf 116008409006092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 882806686598234124) (lf 14564270233) (lf 14564270233)) (node (lf 16846315707) (lf 6936804525309719674918) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 8560172056890246201400) (lf 2483200005)) (node (lf 12416524453) (lf 123155503644696) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289221) (lf 1004407182856798264) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 7231889370199221420052) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 1581229) (lf 123156845821996) (lf 1581229) (lf 1581229)) (node (lf 990906280989769924) (lf 7010510420318724866056) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722466349) (lf 828760198708920370) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 91270202834956) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 8707664933691781955620) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805829777) (lf 1144014370574942262) (lf 10805829777) (lf 10805829777)) (node (lf 35738356244511) (lf 17181597708) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 140750239547404) (lf 1826971) (lf 1826971)) (node (lf 9445881518900173848766) (lf 8781695105466144456742) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 8707718990081450033212) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 9371783745845017919518) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874309) (lf 1062965523690389572) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9002839851673342902292) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706443) (lf 105564056191040) (lf 13892706443) (lf 13892706443)) (node (lf 16174817425) (lf 123157516910646) (lf 16174817425) (lf 16174817425)) (node (lf 131405532684431) (lf 6936804508817045258248) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 936852087324147772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119309428007061) (lf 15033720928) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543145) (lf 8265069198701746569292) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 846766893925957644) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 8781496945983028166692) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 927851484065415240) (lf 303139) (lf 303139)) (node (lf 12819325111) (lf 116010423418930) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 828750301896310798) (lf 1810645) (lf 1810645)) (node (lf 3260675) (lf 1153022671085568042) (lf 3260675) (lf 3260675)))) (node (node (node (lf 84122371432583) (lf 3211601) (lf 8781713131959281877052) (lf 84122371432583)) (node (lf 59927477723173) (lf 116558836432926) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 936823494652559368) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 9003083046053221351444) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3422724115) (lf 837759151492251678) (lf 3422724115) (lf 3422724115)) (node (lf 3825623061) (lf 8855337977568157040698) (lf 3825623061) (lf 3825623061)) (node (lf 62128917192777) (lf 8707718961494147710984) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 1071971071261786192) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532059) (lf 927825095786348568) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 131956428636256) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 846770192460890124) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443449529) (lf 8781695104366632828964) (lf 16443449529) (lf 16443449529))) (node (node (lf 1026915284114751620) (lf 16107307120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028280) (lf 1062972118612672548) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709622460577) (lf 8707709957593427836942) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326221) (lf 9003074050948594499626) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 7674674294856513683506) (lf 90117)) (node (lf 88859811120682653817520134) (lf 7822176175558769311768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575585) (lf 950362886608748582) (lf 12953575585) (lf 12953575585)) (node (lf 9445746397716005191840) (lf 1153051256509267982) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 84122371432581) (lf 3318163) (lf 8560226103384309628990) (lf 84122371432581)) (node (lf 12684992683) (lf 94569274638376) (lf 12684992683) (lf 12684992683)) (node (lf 7969930299079227113608) (lf 7674485120582419595272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145191) (lf 828752502127525924) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 8265069188806141919290) (lf 3422855189) (lf 3422855189)) (node (lf 114912858316945) (lf 8781587002582412951560) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 1071986464424575084) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627467) (lf 1143997877900525592) (lf 12550627467) (lf 12550627467)) (node (lf 138001528627387) (lf 950340894362599432) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288969) (lf 1071950177184858124) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760913527000) (lf 9003083054849314373668) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1335443) (lf 3211559) (lf 7010609525898806263864) (lf 1335443)) (node (lf 57728185999397) (lf 8855337958876459368472) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 140752455024682) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 7674584206371291693076) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3342697) (lf 1153055658985029712) (lf 11476787339)) (node (lf 1958055) (lf 123156577386536) (lf 1958055) (lf 1958055)) (node (lf 59928820162573) (lf 6789140484234552836104) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1062940782262845478) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 864793393975787578) (lf 3691241495) (lf 3691241495)) (node (lf 31339772796967) (lf 112163071557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 8265082710607389065360) (lf 738671705165299724) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177961) (lf 6936741473815424745508) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551960982613777367054) (lf 954855489643642920) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575931) (lf 116009885581324) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 1098979471933243404) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 1153022670817132582) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 9002947957855609290808) (lf 13221568645)) (node (lf 128104447385737) (lf 8264898036627138740254) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 140752455139384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 6936777493816350752788) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1974441) (lf 9371783759039157452854) (lf 1974441) (lf 1974441)) (node (lf 1695823) (lf 1153012773199069192) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 1098976176351641650) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028832560988168) (lf 13423108168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 107762877497356) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 7674674287159932289060) (lf 16443662549) (lf 16443662549))) (node (node (lf 123705863954585) (lf 1080966174814896186) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576148511) (lf 950352989795991572) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 140751447654412) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 6789203553321033809962) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8707746011679214305340) (lf 13356032135)) (node (lf 15772115115) (lf 105563719991326) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 1062977069569114216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1153024868632461332) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 1597584) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816619585683) (lf 7527136375461634375738) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 9002839845076273135624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 936853186835775550) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822190145161576596) (lf 16107044931) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526455) (lf 123158993305676) (lf 12953526455) (lf 12953526455)) (node (lf 2023641) (lf 1062939679260966924) (lf 2023641) (lf 2023641)) (node (lf 17249001717) (lf 8707718976887310499876) (lf 17249001717) (lf 17249001717))) (node (node (lf 1368227) (lf 927853683088670796) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 116012436684880) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 6936714440123032567822) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 8707709972986590625834) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 7010609522600271380530) (lf 1106053)) (node (lf 12282290311) (lf 7379517368183718068248) (lf 12282290311) (lf 12282290311)) (node (lf 12953559201) (lf 140752454991910) (lf 12953559201) (lf 12953559201)) (node (lf 876645) (lf 828750302298963988) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3473761) (lf 8707908142365311565886) (lf 110511187435657)) (node (lf 130304812884139) (lf 7379535391378320605224) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443753096) (lf 7674512142180183867400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145189) (lf 936838893184614436) (lf 16175145189) (lf 16175145189))) (node (node (lf 1677893637) (lf 864783498371137576) (lf 1677893637) (lf 1677893637)) (node (lf 4094107669) (lf 8855446063959214129210) (lf 4094107669) (lf 4094107669)) (node (lf 123709085573265) (lf 1153049057083326472) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 140753864228980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894357) (lf 900806796556959774) (lf 12684894357) (lf 12684894357)) (node (lf 103916399583387) (lf 950360685572194312) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 846774590507466764) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760108089528) (lf 7231889380094826070054) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8781496956978144444472) (lf 872488965)) (node (lf 101716168335525) (lf 9371864807339775852568) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 950367285460631602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1153011674492731412) (lf 1990851) (lf 1990851))) (node (node (lf 909820593553129611) (lf 3342701) (lf 1153052362329145452) (lf 909820593553129611)) (node (lf 12819194023) (lf 105564659515436) (lf 12819194023) (lf 12819194023)) (node (lf 114912724082885) (lf 7674584199774221926408) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 846770199171924010) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 1144016570873266234) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 113262583201856) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609772716176) (lf 828743699054886924) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952553) (lf 8781415881189735350308) (lf 17248952553) (lf 17248952553))) (node (node (lf 105014031999119) (lf 1144006673993547816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423172670715281452) (lf 116011093688332) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810643) (lf 936852081955274764) (lf 1810643) (lf 1810643)) (node (lf 141304358985919) (lf 8781496947082539794470) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 882795696851320965) (lf 3506491) (lf 1153049060304551992) (lf 882795696851320965)) (node (lf 128105521160329) (lf 6863008537417445982238) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 1098994320172548156) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 9002812830075578630164) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953428137) (lf 9371810780636921724982) (lf 12953428137) (lf 12953428137)) (node (lf 100949364644900102929465358) (lf 7674611221371986198536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 936849888300892216) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88520954929289) (lf 13691805772) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 113263120072776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 130852622024716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800691) (lf 9002839860469435924516) (lf 8523800691) (lf 8523800691))) (node (node (lf 12953329817) (lf 918839886764146752) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405495) (lf 1044951121959649300) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 1099008059235991564) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758318907584) (lf 1153019372550635562) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 8560226102284798001212) (lf 40134926082057)) (node (lf 33538124898341) (lf 8855337962174994251806) (lf 33538124898341) (lf 33538124898341)) (node (lf 110514274869385) (lf 140753864745076) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1153029266679037972) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940559) (lf 1080971123154092056) (lf 14026940559) (lf 14026940559)) (node (lf 837769598262853778) (lf 8855301948771138011194) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434573) (lf 8560136001704948105224) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1098982773421408318) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 116562057658446) (lf 12953526441) (lf 12953526441)) (node (lf 1728663) (lf 801731996492808204) (lf 1728663) (lf 1728663)) (node (lf 17249001657) (lf 9002893903664964468772) (lf 17249001657) (lf 17249001657))) (node (node (lf 3020234789) (lf 1008919575893114958) (lf 3020234789) (lf 3020234789)) (node (lf 17114325151) (lf 17181597856) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 6789167509130851991566) (lf 1826975) (lf 1826975)) (node (lf 3227913) (lf 8707718980185845383210) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 8707718984583891894322) (lf 1597573)) (node (lf 1384489) (lf 7084387477402337886232) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 950367284923760682) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892581) (lf 1098966279941685268) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 1153055657777070142) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 105564391079976) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 828750301493657608) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 1098968479770247204) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268876933) (lf 11544059948) (lf 10268876933) (lf 10268876933)) (node (lf 7852204053) (lf 139650460008506) (lf 7852204053) (lf 7852204053)) (node (lf 132506252353741) (lf 1153055654153191432) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 7010510435711887654948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120957017735316) (lf 1080950781652107294) (lf 120957017735316) (lf 120957017735316)) (node (lf 138001260109995) (lf 1062965519663857672) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843417) (lf 1098976173398310924) (lf 1843417) (lf 1843417)) (node (lf 17114816755) (lf 6789203551122010554406) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 8560145035292481929272) (lf 1409392645)) (node (lf 11342766217) (lf 8855392002071987912728) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 140751649783858) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 6567806583544469602324) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006484530044938) (lf 3342703) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12819161231) (lf 112161729380396) (lf 12819161231) (lf 12819161231)) (node (lf 130306960662733) (lf 1153011673687425032) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 1062942981286101034) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 1080969474624847936) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 9371954901322555981888) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 1098959680723648524) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 6936777502612443775012) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843072142) (lf 900819990696493110) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105565801365676) (lf 129756532932620) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827027) (lf 1098981670956531724) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 1153029267886997542) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 9003083065844430651448) (lf 2617368583)) (node (lf 10994736881380184383522) (lf 7084387480700872769566) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503777927) (lf 1098994320306765886) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 7674674278363839266836) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 12953395345) (lf 9371864823832450269238) (lf 12953395345) (lf 12953395345)) (node (lf 131405666967751) (lf 7674647250169005228040) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994217999302828) (lf 140749837697080) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 101715631349909) (lf 1080980471888609364) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825655833) (lf 123158724870216) (lf 3825655833) (lf 3825655833)) (node (lf 729111) (lf 765702099425329164) (lf 729111) (lf 729111)) (node (lf 2089207) (lf 7674692301558441803812) (lf 2089207) (lf 2089207))) (node (node (lf 15101075617) (lf 12886081600) (lf 15101075617) (lf 15101075617)) (node (lf 106115691372703) (lf 116009483894820) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 6789068429939049660430) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 8560118005998136262698) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 8707908141265799938108) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 8265069173412979130398) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 828737101985054728) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1153049057888632852) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 1144021517937393688) (lf 14027071633) (lf 14027071633)) (node (lf 8929061901273685835922) (lf 7600959380553625829434) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 1153024867827154952) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 140750643003460) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302683) (lf 864774701003046936) (lf 1302683) (lf 1302683)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 140748628738060) (lf 2023623) (lf 2023623)) (node (lf 17248985273) (lf 9002947946860493013028) (lf 17248985273) (lf 17248985273))) (node (node (lf 1026915284316102818) (lf 1080987065535823968) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047702584) (lf 950357388916310052) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 6936804512115580141582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195149) (lf 8707800044979138199594) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1153035865762168882) (lf 1597575)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 1062972119015325738) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 6789140490831622602772) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3178857) (lf 1153052359644790852) (lf 1138699)) (node (lf 1400975) (lf 112161460944936) (lf 1400975) (lf 1400975)) (node (lf 8634004080183119200394) (lf 1044923083607834632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 846768000148668454) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 864791194952532022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852040213) (lf 8855337980866691924032) (lf 7852040213) (lf 7852040213)) (node (lf 123709085524113) (lf 828740400519954444) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194345) (lf 8781397866791225835556) (lf 16175194345) (lf 16175194345))) (node (node (lf 120958896832660) (lf 864783497096069160) (lf 120958896832660) (lf 120958896832660)) (node (lf 9224227824150619963546) (lf 14161281036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777817) (lf 936849882931986444) (lf 1777817) (lf 1777817)) (node (lf 16846250171) (lf 7674674288259443916838) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 11342749833) (lf 131951596797976) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172896167502018) (lf 950367285863284792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 8707628896098669903892) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 1417361) (lf 131952938975276) (lf 1417361) (lf 1417361)) (node (lf 1062963875027697860) (lf 7674593206973476683784) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 59930162339885) (lf 846774597218435122) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 31337759285257) (lf 1144019869408149568) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642841255) (lf 7600977402648716738632) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 93469226123276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 9002812838871671652388) (lf 16846315699) (lf 16846315699))) (node (node (lf 12953329823) (lf 864793392700719162) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956091) (lf 17181696012) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1098986069003108364) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 1153049059096592422) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 9002866895261339729980) (lf 13355786375)) (node (lf 12550774955) (lf 7379562407478526738462) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 1098994320709419076) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1153022669609173012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480967) (lf 123158389719136) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475229286544) (lf 9371954895824997842998) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 8781650092566125297862) (lf 7674674271766769500168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1044938478381236284) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715631349897) (lf 15033172035) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 8855365009061525962828) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 855774093314916364) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 9002857874867945439268) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 954873081829687368) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 116010826072120) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 846764700405825550) (lf 1810637) (lf 1810637)) (node (lf 3285391) (lf 7010609518202224869418) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 9003074060844199149628) (lf 110510650499207)) (node (lf 59926403915789) (lf 123155906297886) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 1098953083653816328) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 1153055654958497812) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 10134659219) (lf 10134659219)) (node (lf 7852204083) (lf 109963645616186) (lf 7852204083) (lf 7852204083)) (node (lf 12396716465226540220488) (lf 7674728314962298044424) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040911055) (lf 1098992669026058320) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 954846693550620696) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115755) (lf 139653010145376) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 855777391849848844) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 1153049058962374692) (lf 17248887001) (lf 17248887001))) (node (node (lf 1368103) (lf 17046831230) (lf 1368103) (lf 1368103)) (node (lf 175926223011896) (lf 1098994318561935396) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345441441) (lf 1153024868229808142) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162383) (lf 1153051258388316202) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 8707691962986127622194) (lf 90119)) (node (lf 10847144912192639614982) (lf 92369177608216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17248559295) (lf 950367284655325222) (lf 17248559295) (lf 17248559295)) (node (lf 9445746397716005126304) (lf 738678309751390228) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110511187370117) (lf 3375457) (lf 8707800055974254477374) (lf 110511187370117)) (node (lf 15906218155) (lf 6863008542915004121128) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 1152999579059339272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 846766900637040676) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 7852154917) (lf 8855364999165921312826) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573321) (lf 9002947931467330224136) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 1099008062188847212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805797013) (lf 756691608480841758) (lf 10805797013) (lf 10805797013)) (node (lf 103916399648939) (lf 116009215262728) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 1098971775351734284) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760913526968) (lf 1153055656032239652) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7674692312553558081592) (lf 1597587)) (node (lf 57727112224777) (lf 109961363914776) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 950360688390766642) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 8707601874500905631764) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3178861) (lf 1153051262549065832) (lf 13624270987)) (node (lf 1564815) (lf 139649252048936) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 6936714436824497684488) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 140748629737510) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 1080971125435793466) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930791) (lf 9371864829330008408128) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855378520966094717072) (lf 747678904554258444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17248952557) (lf 7674611236765148987428) (lf 17248952557) (lf 17248952557))) (node (node (lf 88521357582479) (lf 1008898685172187176) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 122606955347980) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 140749836845068) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 7231970444888118886438) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 1153035866164822072) (lf 11074183301)) (node (lf 12416524425) (lf 92369580261406) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 950367286131720252) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7010564470111323176980) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 1581201) (lf 7527136373262611120182) (lf 1581201) (lf 1581201)) (node (lf 61028331806735) (lf 6789167505832317108232) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 140749435043890) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560971784) (lf 13423370312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925142) (lf 7822347338732888768584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 114359947362316) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 8560118002699601379364) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910161) (lf 12483428410) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216705591) (lf 950360686377500692) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 1062977062656868364) (lf 2056347) (lf 2056347)) (node (lf 17248952545) (lf 6936777505910978658346) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 8781532987974186729532) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 9371810767442782191646) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485861384) (lf 1099008065611399276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 7674701299961603538964) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956873) (lf 139648916652158) (lf 9731956873) (lf 9731956873)) (node (lf 133603213631667) (lf 7600923351756606799930) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 1153022668803866632) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1044939577892864062) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822186296669536392) (lf 16107724912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 131955086458956) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777815) (lf 1071946878649925644) (lf 1777815) (lf 1777815)) (node (lf 16577896681) (lf 1153025969217847332) (lf 16577896681) (lf 16577896681))) (node (node (lf 1400995) (lf 1008918476381487180) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 127557510103144) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 8707601871202370748430) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 8781496949281563050026) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 8707709977384637136946) (lf 1138821)) (node (lf 15503646887) (lf 7527091320773662916632) (lf 15503646887) (lf 15503646887)) (node (lf 17248559293) (lf 950357389318963242) (lf 17248559293) (lf 17248559293)) (node (lf 876647) (lf 846764700808478740) (lf 876647) (lf 876647))) (node (node (lf 110512261243017) (lf 3490145) (lf 1153049060707205182) (lf 110512261243017)) (node (lf 12684992677) (lf 102265856147496) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 8707529810309797806088) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1044925284241702948) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704458261) (lf 918841537642201128) (lf 5704458261) (lf 5704458261)) (node (lf 7852236857) (lf 123157785346106) (lf 7852236857) (lf 7852236857)) (node (lf 123709085556937) (lf 9003074032256896827400) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171728) (lf 6272640672762163413028) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14832607393) (lf 918821195066474526) (lf 14832607393) (lf 14832607393)) (node (lf 138001394393259) (lf 950363984107126792) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777877) (lf 882803388063301644) (lf 1777877) (lf 1777877)) (node (lf 1153055660596461752) (lf 7674611237864660615206) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 9002857885863061717048) (lf 1409359877)) (node (lf 92919941079177) (lf 7822347312344609701912) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 1044951123972915250) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 6789149498030877360148) (lf 1990819) (lf 1990819))) (node (node (lf 1206988890263601156) (lf 3162479) (lf 1153055660864077932) (lf 1206988890263601156)) (node (lf 16040419495) (lf 8855337969871575646252) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323595) (lf 8560027915313891016712) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 882798996190953514) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 116561118134336) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 846758097832804364) (lf 696403) (lf 696403)) (node (lf 16175145169) (lf 9002776810074652622884) (lf 16175145169) (lf 16175145169))) (node (node (lf 8191075032088930599054) (lf 918828891647868972) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559227) (lf 116011630624780) (lf 12953559227) (lf 12953559227)) (node (lf 1810635) (lf 1044938474622779404) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 1153024869840420902) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3309885) (lf 8781713129760258621496) (lf 1105927)) (node (lf 8560118005452542083208) (lf 7084369466302363254814) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 140751649865788) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1153019371074240532) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 11611218065) (lf 7527172402059630149686) (lf 11611218065) (lf 11611218065)) (node (lf 100949364644900102929432590) (lf 8560054936911655288840) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 1044936279357980728) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715631349911) (lf 13825761358) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515577) (lf 8855392028460266979400) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 134151156957196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 1153022670682914852) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813465) (lf 927847086018904128) (lf 15100813465) (lf 15100813465)) (node (lf 12953575611) (lf 1062965520469164052) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 140753326931980) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 6936804527508742930474) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098481635332) (lf 3391821) (lf 8707800054874742849596) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 109961766567966) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 666607512983797768) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 8707800032884510294036) (lf 16040911047) (lf 16040911047))) (node (node (lf 10805715081) (lf 10939990040) (lf 10805715081) (lf 10805715081)) (node (lf 1089973376620322978) (lf 105565599039546) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412361) (lf 8707709954294892953608) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 140750240350270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080595987) (lf 17047249022) (lf 2080595987) (lf 2080595987)) (node (lf 12953526425) (lf 8855446074954330406990) (lf 12953526425) (lf 12953526425)) (node (lf 1827015) (lf 828753594659684364) (lf 1827015) (lf 1827015)) (node (lf 16577798329) (lf 1153029267752779812) (lf 16577798329) (lf 16577798329))) (node (node (lf 6778363941) (lf 1080977169931173966) (lf 6778363941) (lf 6778363941)) (node (lf 9371810785588751548574) (lf 17181696160) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843297) (lf 6936741461720796839950) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 7674728333653995716650) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1153025970157371442) (lf 1138823)) (node (lf 31338833174565) (lf 102264782405656) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559265) (lf 950373881993625642) (lf 17248559265) (lf 17248559265)) (node (lf 1925349) (lf 140748226986004) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3228003) (lf 1153035866970128452) (lf 7379454317793297612932)) (node (lf 1062952877763674276) (lf 7822320299542938452008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 846764700003172360) (lf 13758980235) (lf 13758980235)) (node (lf 16175145129) (lf 140748495519780) (lf 16175145129) (lf 16175145129))) (node (node (lf 14295441557) (lf 11543273516) (lf 14295441557) (lf 14295441557)) (node (lf 4093943829) (lf 7600959383852160712768) (lf 4093943829) (lf 4093943829)) (node (lf 123709085556881) (lf 87970459795468) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 7674593222366639472676) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282853200020) (lf 10604380190) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7010609527555859234970) (lf 140751649439752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272217) (lf 140749434142732) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 8560090982201348735014) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 8707718987882426777656) (lf 2483134469)) (node (lf 15637749927) (lf 116558433779736) (lf 15637749927) (lf 15637749927)) (node (lf 117111478853765) (lf 140752455090226) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 6789167512429386874900) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176328683662) (lf 113261241024556) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306960629957) (lf 6567788562548890320904) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1098971778305130538) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 1080971125838446656) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091735) (lf 131954281152576) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 140747420631052) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 7010564478907416199204) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140077751713934) (lf 1008906381753581622) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 129757338238988) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 140750105313292) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 8560226090190170095654) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 1153052358839484472) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 8855274911780210950174) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486430125394151096454) (lf 140752455188542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 8707691946493453205524) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 102265521307706) (lf 10671480971) (lf 10671480971)) (node (lf 16174817449) (lf 113261912113206) (lf 16174817449) (lf 16174817449)) (node (lf 131405666967695) (lf 8560090965708674318344) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 855787294031331388) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (node (lf 778263) (lf 801730896981164044) (lf 778263) (lf 778263)) (node (lf 2023655) (lf 8560136017098110894116) (lf 2023655) (lf 2023655))) (node (node (lf 123705863905425) (lf 1144019868133081152) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575583) (lf 116009618112550) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 1153002877996924942) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 8707691958588081111082) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170950) (lf 3490127) (lf 8781695117560772362300) (lf 9740205152083657170950)) (node (lf 59926403964941) (lf 8855364983772758523934) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 846751500762972168) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 9003074038853966594068) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936836693155233928) (lf 819744752982736926) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094107699) (lf 7822320309438543102010) (lf 4094107699) (lf 4094107699)) (node (lf 62127843418185) (lf 7674701293364533772296) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 1044949473497514064) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269907) (lf 900803498022076440) (lf 1269907) (lf 1269907)) (node (lf 34638710399027) (lf 131955623329876) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 801734195516096524) (lf 1630359) (lf 1630359)) (node (lf 16443580633) (lf 1153035864822644772) (lf 16443580633) (lf 16443580633))) (node (node (lf 8412490009117514285188) (lf 15033565280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 950360687451242532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 8707691943194918322190) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 1153035865225297962) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 9003074055346641010738) (lf 1204363)) (node (lf 57728185999399) (lf 7527172385566955733016) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 1071972721200316458) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6936714443421567451156) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3211625) (lf 8781713142954398154832) (lf 1006739467)) (node (lf 1958059) (lf 7822347321140702724136) (lf 1958059) (lf 1958059)) (node (lf 1679437) (lf 1062937482117349384) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 855775199403425830) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 11363716799950966112292) (lf 109964048269376) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132505178546321) (lf 846754799297871884) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952559) (lf 1153012775078117412) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302559) (lf 900812294115098664) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 116009482878988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 1044936275599491084) (lf 761931) (lf 761931)) (node (lf 1144052310303654074) (lf 8560118003799113007142) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 1153029269094957112) (lf 4630814725)) (node (lf 15637749925) (lf 139648178307096) (lf 15637749925) (lf 15637749925)) (node (lf 7822338331541218279556) (lf 1044951124375568440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 9002776801278559600660) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789794823) (lf 3506545) (lf 43432789794823) (lf 43432789794823)) (node (lf 1974445) (lf 139649520484396) (lf 1974445) (lf 1974445)) (node (lf 1062970472298815690) (lf 8560036922513145774088) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110016382146554406048989228) (lf 855781796473192498) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330428896601853558792) (lf 918844288233209928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015642841239) (lf 7822338331533634011208) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 97867272699916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1153019372147982372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100813471) (lf 900822189719748666) (lf 15100813471) (lf 15100813471)) (node (lf 35738356211743) (lf 116009215361044) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 140750642249740) (lf 2056403) (lf 2056403)) (node (lf 17249067249) (lf 8781713119864653971494) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1153025970828460092) (lf 10134610055)) (node (lf 11611234443) (lf 7527136360068471586846) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 140751649931332) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 7010609506107596963860) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 1179683) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 8560117987306438590472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 1062952876890751036) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 119309428007049) (lf 15033983072) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 113263388508236) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 882795691481792524) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 1153024869706203172) (lf 17114783975) (lf 17114783975))) (node (node (lf 352291) (lf 1008916277358231624) (lf 352291) (lf 352291)) (node (lf 140200551866551) (lf 116011228725310) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 1062937482520002574) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 7231970447087142141994) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001325703) (lf 3375445) (lf 1153051259596275772) (lf 92919001325703)) (node (lf 59927477723149) (lf 131951999451166) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 140746615259144) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 747687708834709540) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 4094058533) (lf 7600977394952135344186) (lf 4094058533) (lf 4094058533)) (node (lf 114912858317001) (lf 1153029265873731592) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 140751448309840) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579275) (lf 1008889889079164952) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 139654083887216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 936842186350477324) (lf 6510288981) (lf 6510288981)) (node (lf 17248886969) (lf 8781713118765142343716) (lf 17248886969) (lf 17248886969))) (node (node (lf 10846928731713944436742) (lf 86871619387416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575613) (lf 140751649669156) (lf 12953575613) (lf 12953575613)) (node (lf 141302345375905) (lf 1153029266276384782) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211535) (lf 1153055656434892842) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548883) (lf 3408153) (lf 9002839868166017318962) (lf 548883)) (node (lf 12282306727) (lf 94568200896536) (lf 12282306727) (lf 12282306727)) (node (lf 12953559225) (lf 1062965521677123622) (lf 12953559225) (lf 12953559225)) (node (lf 9445746397715736690848) (lf 765699907515662356) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110512261111941) (lf 3408225) (lf 8781587032269226901566) (lf 110512261111941)) (node (lf 103915460059301) (lf 7084369471799921393704) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 6124985639985762959368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 855774099891798052) (lf 15638257833) (lf 15638257833))) (node (node (lf 1677893651) (lf 1144003926154002462) (lf 1677893651) (lf 1677893651)) (node (lf 7852154901) (lf 113262180548666) (lf 7852154901) (lf 7852154901)) (node (lf 114912858284177) (lf 1153035862943596552) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 140753327358060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684894363) (lf 819742003264143390) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648923) (lf 950352988990685192) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 140748897206284) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913395896) (lf 6789167522324991524902) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8560136028093227171896) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7822338305145354944536) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 950362887414054962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 8781388850795878055956) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3244397) (lf 1153052362060709992) (lf 11476885643)) (node (lf 1958079) (lf 100067101294636) (lf 1958079) (lf 1958079)) (node (lf 100344827939109294114947140) (lf 7010501413119470108680) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 801734202898137130) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 12483584058) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 8265069192104676802624) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966672) (lf 765693303332175884) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177937) (lf 8560054952304818077732) (lf 16175177937) (lf 16175177937))) (node (node (lf 105014166282391) (lf 1080956279210246184) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094124077) (lf 116010422517772) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 855787287454646284) (lf 1007643) (lf 1007643)) (node (lf 14093884494345342271550) (lf 8560136018197622521894) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8707908139066776682552) (lf 13221666949)) (node (lf 15637881001) (lf 9371702681051725103134) (lf 15637881001) (lf 15637881001)) (node (lf 5302198343) (lf 1062965523153518652) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 7674647256766074994708) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956875) (lf 3416479) (lf 9731956875) (lf 9731956875)) (node (lf 1974465) (lf 8265006136212335362102) (lf 1974465) (lf 1974465)) (node (lf 100949364644900102929465414) (lf 6936741458422261956616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 846777895753318456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84122774184073) (lf 1080976073842098252) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 8265069196502723313736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 127554087092236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416615636) (lf 8707691955289546227748) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 123705863954577) (lf 1144016569598197818) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705567) (lf 950363984912433172) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 140753058463756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248952513) (lf 8707664936990316838954) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3342661) (lf 9002893916859104002108) (lf 1122313)) (node (lf 8633913990596238000266) (lf 7600959365160463040542) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 140753327775852) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153025968144105492) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 878288798956634136) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945163411) (lf 7822284280641524072506) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 7231970428395444469768) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735783) (lf 1062953976402378814) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7969822190145161576584) (lf 1144046257687216240) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 139651667968076) (lf 12416639145) (lf 12416639145)) (node (lf 1728711) (lf 1098968476816801804) (lf 1728711) (lf 1728711)) (node (lf 16577896633) (lf 7674728330355460833316) (lf 16577896633) (lf 16577896633))) (node (node (lf 1466531) (lf 1080976070419546188) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 129756533358700) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 1153011674090078222) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 9002857878166480322602) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 9002857882564526833714) (lf 1204357)) (node (lf 127005875298439) (lf 8264961083723387158552) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526433) (lf 950360687853895722) (lf 12953526433) (lf 12953526433)) (node (lf 876611) (lf 936836693356052500) (lf 876611) (lf 876611))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 1153051259730493502) (lf 6198790635083801870468)) (node (lf 15906218149) (lf 8265006128515753967656) (lf 15906218149) (lf 15906218149)) (node (lf 5302231115) (lf 1153002877594271752) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 1062939682751217700) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268876947) (lf 1080971124227833896) (lf 10268876947) (lf 10268876947)) (node (lf 3825508373) (lf 131953878499386) (lf 3825508373) (lf 3825508373)) (node (lf 132505178579145) (lf 1153051256106614792) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138960) (lf 6789149506826970382372) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14832607381) (lf 927828394321231902) (lf 14832607381) (lf 14832607381)) (node (lf 105015911276715) (lf 950373879711924232) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 1044932977064558604) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 8781415882289246978086) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 1153024871048380472) (lf 2483101701)) (node (lf 128104447402149) (lf 8855364980474223640600) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 1062965522482430002) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 8560036929110215540756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1207006482449645572) (lf 3211631) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040583339) (lf 109962706092076) (lf 16040583339) (lf 16040583339)) (node (lf 130305886871749) (lf 8707601867903835865096) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 936842191719497770) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 900827140743299136) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 8855446067257749012544) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 882786895388639244) (lf 1745107) (lf 1745107)) (node (lf 17248952529) (lf 1153014974101405732) (lf 17248952529) (lf 17248952529))) (node (node (lf 8191210140627843104918) (lf 11543904300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107373) (lf 116012436029452) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 1062952873400696844) (lf 2056413) (lf 2056413)) (node (lf 141304358887615) (lf 8560145025396877279270) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 9003074058645175894072) (lf 1006706695)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 140752455172156) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 6936804515414115024916) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 3441023) (lf 10671497359) (lf 10671497359)) (node (lf 16174653609) (lf 109963377180726) (lf 16174653609) (lf 16174653609)) (node (lf 131405666967755) (lf 1153014972222357512) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994218401956012) (lf 1062950677867495480) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 116561655005256) (lf 4362543159) (lf 4362543159)) (node (lf 729159) (lf 17181179916) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 7010609514903689986084) (lf 8523800631) (lf 8523800631))) (node (node (lf 12953329809) (lf 1008911879311720512) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405471) (lf 140751649538068) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 1099009158747635724) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 7010591503803715354666) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 3457357) (lf 8781587031169715273788) (lf 9740205143286557491204)) (node (lf 59926403964965) (lf 8265060166213724373022) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 87970057125896) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9002947938064399990804) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 9371810782835944980538) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434569) (lf 8781496930589865377800) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 936856485370658884) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080595979) (lf 711652313672171544) (lf 2080595979) (lf 2080595979)) (node (lf 12416524441) (lf 123159127523406) (lf 12416524441) (lf 12416524441)) (node (lf 2023647) (lf 846767993437601804) (lf 2023647) (lf 2023647)) (node (lf 17248985321) (lf 8560226089090658467876) (lf 17248985321) (lf 17248985321))) (node (node (lf 88255274378863047984037892) (lf 13825605710) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 950352990869733412) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 6789203537927871021070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 8560172049193664806954) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8707746006181656166450) (lf 1204359)) (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545760) (lf 1044951123436044330) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 6272631656766815633428) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 9003074065242245660740) (lf 7379454317793767399558)) (node (lf 1400999) (lf 8855337967672552390696) (lf 1400999) (lf 1400999)) (node (lf 15772278987) (lf 855771899257929736) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 765703206855852070) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108257235077) (lf 13087637548) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852236837) (lf 7822320312737077985344) (lf 7852236837) (lf 7852236837)) (node (lf 132505178579089) (lf 738668406630367244) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363561) (lf 8560036937906308562980) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 120958896832666) (lf 1144001176435408926) (lf 120958896832666) (lf 120958896832666)) (node (lf 9224227824150620029098) (lf 140752454746120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777865) (lf 846777889042399244) (lf 1777865) (lf 1777865)) (node (lf 17114816699) (lf 1153019372282200102) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 1153025970560024632) (lf 4630618117)) (node (lf 128104447402121) (lf 9371900836136794882072) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 950362887816708152) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 6936741465019331723284) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006484530044932) (lf 3408241) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1417385) (lf 116559775957036) (lf 1417385) (lf 1417385)) (node (lf 8707854109071898132676) (lf 6936723444023752441864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 140748898172970) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 9372026958916594040896) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 90170691190796) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 7674647265562168016932) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805829785) (lf 12214992950) (lf 10805829785) (lf 10805829785)) (node (lf 35738356244535) (lf 134154579509260) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 1062953972912341004) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 8707800042780114944038) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 1153055657374416952) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 102265185058846) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 950373883738456132) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 8781478922788425629716) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 107214867136570) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174620817) (lf 116560447045686) (lf 16174620817) (lf 16174620817)) (node (lf 131405532717199) (lf 8707664918298619166728) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 882808891795603516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119307280490633) (lf 15033172003) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 139651399532616) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 828752495148040204) (lf 974919) (lf 974919)) (node (lf 2023607) (lf 8707709969688055742500) (lf 2023607) (lf 2023607))) (node (node (lf 8265006124671624741008) (lf 918844284810657864) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114341567) (lf 116009886548010) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 738678309348737038) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 9002839863767970807850) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083657170948) (lf 3539279) (lf 1153049060572987452) (lf 9740205152083657170948)) (node (lf 33538124849165) (lf 113260301500446) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906181) (lf 882780298318807048) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 1153051256911921172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 878301993499017246) (lf 1204243) (lf 1204243)) (node (lf 3825623077) (lf 8265042167208377647162) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192781) (lf 8560145008904202862600) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 1062963872007028816) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 918817896531591192) (lf 1269899) (lf 1269899)) (node (lf 34638710399019) (lf 139652204838996) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 828755793682972684) (lf 2023575) (lf 2023575)) (node (lf 16443580601) (lf 8707908128071660404772) (lf 16443580601) (lf 16443580601))) (node (node (lf 1026913085091496068) (lf 1144037460319125600) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 175926223028284) (lf 950362886474530852) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1153022669206519822) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 1153049059365027882) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1153051258925187122) (lf 1335435)) (node (lf 57727112241161) (lf 7600959361861928157208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1098994318964588586) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 7010501419716539875348) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3228009) (lf 1153051260938453072) (lf 2885787659)) (node (lf 1564839) (lf 8855392010868080934952) (lf 1564839) (lf 1564839)) (node (lf 59928820162629) (lf 140748226887688) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 936839992696242214) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 13087719478) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966112276) (lf 8265060184905422045248) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132506252353681) (lf 1062927584632881164) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 6567806592340562624548) (lf 16175194321) (lf 16175194321))) (node (node (lf 10551960982613777399830) (lf 918826692624613416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 122606552645644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 1062950674377408524) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 8707691956389057855526) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 101716168319113) (lf 6715371534432717832222) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 1062965522885083192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1153014973027663892) (lf 7315693605) (lf 7315693605))) (node (node (lf 1215988393071165446) (lf 3252619) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1581225) (lf 7084387493895012302902) (lf 1581225) (lf 1581225)) (node (lf 1062970472097464516) (lf 8707610875103090622472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429720636300764741676) (lf 936846589766008882) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573011789929414664) (lf 954873083104755784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100617327796375) (lf 8265060189303468556360) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 101165807632396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 6936804524210208047140) (lf 2007157) (lf 2007157))) (node (node (lf 88521357598865) (lf 927843787484020794) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823350956087) (lf 950349691261059092) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 1062963868517138444) (lf 1728667) (lf 1728667)) (node (lf 17249067233) (lf 1153051258119880742) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 7674728343549600366652) (lf 13355835527)) (node (lf 102815948431499) (lf 7822284265248361283614) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 1062965524495695952) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8707709960891962720276) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 1335440) (lf 13892706439) (lf 13892706439)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297806) (lf 8707691939896383438856) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 1098981673909780540) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6789122479188201341064) (lf 16107044899) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953443865) (lf 116561923440716) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 936838887815544844) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 7674701308757696561188) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 1080973871396290632) (lf 417827) (lf 417827)) (node (lf 12819325087) (lf 122608298491966) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 140748226936846) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 7674692304856976687146) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 1153052359107919932) (lf 110511187370119)) (node (lf 11068532865973856010252) (lf 9372026940224896368670) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906121) (lf 6789041405042750504968) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960348811304) (lf 765702107344224292) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013723795) (lf 1080953531370700830) (lf 12013723795) (lf 12013723795)) (node (lf 4094058517) (lf 8855355991966666555450) (lf 4094058517) (lf 4094058517)) (node (lf 123709085573325) (lf 8560226073697495678984) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 1062977066146562152) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12550660251) (lf 1080947483117223960) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559987) (lf 116007603634184) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 1044928579017981964) (lf 5973385289) (lf 5973385289)) (node (lf 17248755897) (lf 9003074047650059616292) (lf 17248755897) (lf 17248755897))) (node (node (lf 10847144912192706764834) (lf 6715371531134182948888) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197744829) (lf 140752454975524) (lf 141300197744829) (lf 141300197744829)) (node (lf 9445746397716005191888) (lf 1153035863346249742) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244303) (lf 6936804531906789441586) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p32579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34048bb8d0506220c6c66d8c8b065a0844858806100c61ce43c08578a2ef33ec10987370e4645da8bcc77719b545de32384190d32115c21485370e8d45d620c81f11956205c01a90af0426229442f869f0f9e129489f8701084e341422b91738c921a628b3c1e303e232ac8b3829522e634143bb8cdb061e322c07e83af222545ce325866903c607c46558b8f17220c4418d8cdb19160cb410890b1057a018439c917188ee1a628b3c1f11956459c682916f862e45b61488ce8a2d71c4c34c51678c9607c48b38caaa2d307c465586310c8619146828cfb22cf1cdc3a387770a8a336c1878c8aa2cb457467f81f119560bdc1828cdb22c71ddc682515d914a205c0f88cab006a18e485782130446336c3c68291080e34048ae87030546340a8aec69f03c607c46558b8f17221af43e7849d19f64574669832d06e2166c8af8d050636322c68390b102921dac30f857922c3018c108515f865a078c39b876705de005c07f82110cde15e28aec1f119560c0c1828c8b1a0a437e02390de8f1b078c0f88cab19d243d417e831719a63414196873721611e163c285630f19227e45f889ea2b71a8c36541818306060401347f3918a1fca8acc82f0fae43ea8abc6a11a051f363e680088fa31f4400451558e6e34128a9c6530d9510ae20c86410a7210aa859c1e12165203625a84af0b8d1f960a187e5101945462e084bc83ef078432681f6a29f07840fb514d80be15e2221c41b0885452e33186988f9f1a7c0ee87cea29320ac461885ea28f195c0f9c1e103e51f3e04f84a50f9d440e0f09102915703f488947cf8d7a22943e7882b04a91f863f088aaa28b230c41051438eee33fa87ec09f094a43f412b514183c2012432c81f6a27f18ec25286be904b127405a44c1898220823ebc7d71049226630887e1113144f60a98c9889b3107402f84d90cda1152883d1071995444634f8252a2031b2487fc6a50d4e171a34dc18f0b8d083e3178027041e18bc0138761026a0d220fcc1e10cae1cdc0fc800f05dd13063e7889b0cf107c60f090ff2222336c2608c8b05f2440418981f119a6332c6828213045208f439b81dd0cae32ec67f81f90cbe003c88982ef18f20dcc19081ff0d3644ee4118893918a20b20f8d0ff221a33ec0f081f3112607c234dc09f04b21a6c350869f1a06340438a86ca90731c9436547db8fb620e289cc179073144de0f081f8a26b1c946835133a22e1fc2898c41b0092196421f512f8836012432c8440a25b076c0ff512b8f9e20840ff512983c219340f95117918620aa260c04521fe444466d81e103f207c430b864d0cae08a4682830d19d20bec66980fd21620bc43ab837f0f1215941a444bb898216b425d50ff83c20a3c14682811a0233a463c8ccb222e43fc67d8659056e07da893d0db0331449635f9123816a4486454911f91061fda88ec58b223717642a551198fea218e45f8862a1ff31e401b828f1a02129431e8419051a33a41408ccb222e027c34f81dd04d2078415b81f70c2e195c68286bf114a229c3e787d71056218c12b842b06e60de429c8cd321fe322a88bc09f0d3e077413481e1001e00a4024804519f6322c20c863d094a02d43f887f50f9e1f5c415886304ae10ac1b983790a72334c68291138e6e0bc2888c23903c2443467d911103e6224e0228c8b18f200a4007841903c2185c318864d0ca6195c67f8d011a0a129429c842b10be218c3e787d71042224c3fa91131996445604f82750169444e14e829b052e340c6418cbb0d3a197402981db0c220814399832105de334a888c239221f07840f8510d83c2012432c81f4a217229c884c8bf1035441635980a904cd44068808c8b220a336c11c81f303e2185432b800d1a0a099c183831919a6441e1c28ce8a20b0c2c17c831319d2334c68283852207195c39b82f1001e07e2880c04503e207e411c86170cae336c682830d05f633a4669838521ff03f417848958fae225430850fd8d7a20ac46188a48da717442c486008d9f1b3c30a86d2a1f707740298200a1f3232c40750f5995633a418a8c8a93b3276487a84f509ce27b24ecd0f513be13ac4ec50f783ce05d40bc82f0a1eb278c4f384ef13ad43ce028865f040143c605485c68bf702942e345f98bca17ec2fc87b30b82136a877c5e50b22146c30050ed8196439a875c5e50a5e16242bc50e98bca164c3e28602a1cf05cc0d650d58bce4352786c1db03b20774786447788ee11a42bc50e58d561bfa871c79b0f3218ba870d0c3036a122e0be8026890b122c2b08484a1bf106c2a28655088543760f0865903f11aae35686ab0b8d436e0ba8177004d43662cc816690eb221c340c8c710fd19fe34086090cfd1f8e3f188748aab156c2aa87a2a1af179c224849109fa137286ac44909c1434e3cb87b6a1a3179428685d30bfd433e2f4875f0f2e1eec158839aa19b1e5c39d82f0a197203c4658804a1930da42cd8166a18f1e8c43cc813111e234a0b4c6b30b8d057e0b4856502bd0e2e1c580a704cd0e5e43088c510f10e561cb85c50729431632e86a10dbd430e096817b036943060bf81aea17f15cc2b1808d090d0c7e16f83a3063d42f60db90b6a1771c1c3829072a17317742be85cb0be542de0b981aea16b048c0cf50b3808a07e2858c0fd05dd42be0ec81ee98ef42bc01a802f18ed42be6ae802b1951) (ReplayFast.packedGroup 6 0x479e0919192a3cb21441fb51e38c8e1b2a8f0c48d097d477e09991d0a3bb14bc2a351db911e22328ecc1d10c05475e351871319e9475607e82eaa197432c0a051d3823e464a8e8c1b9216d02662f483eb0dde1ee204bc097001602628e7c797076545fe345917ea2d7198c323916aa39b154c2f9513d86d20f9c89e51cb8e861d148e4c6f50df218ba8e3c1790331471616f900a8dc71b8c373862ea387166c0b151c186a60ca28c6c5e1231946fe465888487a717ac1e98133035d46362f988851196203c464918ca37b020c86d517b8b3645ea876c13121d905f60be80c5035921fe2c0852d10fd46ee85c91b987ea46de44691b5911e21628d9c5970d261e2a8c8c5e50b2646428d8c885235f232c46451ad8bc21d3c1df87a2a35704540ca51a98bc21d3c1e487a2a34f098c31751a587b604cc860519183a646428d1c5850be546863d1919f9192232c8cec85107e9466e089810f004d46662f285d50c05465e0828192a32b112424451938bc60ee40b8819ea32317543e48602a31f14b42be853f10ea42e243fc53f0282201e43f88c7100d46360cf855b0f45462e1f087b4a3131e5c3a985e90f820f443da5185824e058a8c1c6630f6545fe3a985e90d0618bc3ca86e30f6545ee0958162a2d314bc3a286ab0c5d458e1a783f4a2c3223c409515d87ea455640791439196214289ec12b0ebe0d1289ac12721811b4e2f286d2a25716343c341ef807a07ba883c58b0bb2152287ac5d7085a1522682c0711043208446187e69a071e5c3af87b49a03078c337916099f71894314810105e1202e447880a99eb191c3664cbb9976320e6418ce8997707fc66981f105fa32aa641c1ff19a607c46558303230931e632786d09037029c2e341ff83fe336c0f88cab061233a464c81f119560c3c40d4b9183ce03f41788b8f8c4a1b2a455c57702c920b620683b29057166c3a987889037062c64547f783ce22aa3c6c6a10c111afe02e85788bf315842b185f88c13028412a43918b2e1a5c3c442538bb2065a0ffc7f703e243d43fb8ce904a60cb465d832b19ea0c840f88cab03b207fc1c88269050a332c63c878d118618221c8c1ff0fee33a489581f119562e3c5c886bf19f60e44665826b17222e3c89587f703fe1afc67d83911996094c1968cbb065633d4674832103e232ac0ec878d1186205c8ae881a872319441c883930d522034368481b8fee45a235fc7f719d2094c1968cbb065633d419081f11956076401e86bf199609ac8b4881711861e36410882b22f51afe129832d19761fdc89583211a0a07c4655803d19d2076414e829b1a06320c3308053040a208446188170f1907fe3fb8ce904a60cb465d832b19ea44ac1718331065e0c840f381f119560764680863f04f220b440b881b118622fc410882b114e45ec63c8ccb03fe33ec252829d1a061a7435f41ff8642106c883826103fd441e67481f1195615148c141ff83e232ac0ec8047004e01340ff82050c96197c67f482d83e232ac41687f719d207c465582790f1b1e3418b916319fd1fde8958373070a332c88381f11956076463c8035226a094441888830fee02b2883d12b1a0b45fc63c4253a25607c465582531a02341413c826f220d34161298d0103e232ac8a191871a0a190c895837303b231e401a915519d20e142038ccb0d3e027c12b882f063622fc645881b03de084c89e8370a2ab450c8aa5181a22e205a129d12b230205e4129518783ce1cdc1775181a28645f60f3873b05dd094e8a1912b03e232ac5c78b9104a612744068cfb18f200f489a917f22f921964418864a2ff07c4655826d04ee441a8bec37303e232ac0ec80b50fe2230c415915519d20e141288ccaa26b027c04e8ccb0536320a129d12b06e644d41348291050a0e6c6658c7922fa094a8aac1e703e232ac18b915505dd45f60f88cab006a20bc45f881b22d31e348b45157a28a205a129c1f119560764153915704a51e360f88cab0c7207643c6515f83ce185c177478d83de1e348bf5135a286079c17786170c4a44d43665143a25607c4655914322fa33a41c29180a28707c407e90f503e232ac07e8c8b007244ac174810106e607645c78b9122860e141c48ccb063634148b68d01222220bc45f881b03de084c3bb877919fe457c8bfc219197545b6148864f0e8e1de42ec85490b8e203435386d0a2cb08c4108512ba2fe07c465581d922da0c841968cbb22ba459467f86390cbe08640f7912b102d4616645818b1931460e18b8d0483ff07c465581d9171e2e44220847719fe197c10c81fea303332c1368c78a2ff09a48be8ce9080e0eca8bec1f1195609dc63c517b86ee094c128860d000a08128bcc69f0d7d45de2268026a2eb027c05a516f883214e4214516d83ce07c465582ed05d61cdc07e8d050636322a8a1c1f11956190c68281f1195618e48a1515d83e232ac416c03518f11f4e04e80ac8c13027c0f88cab19ea0764304825504a21a7c1bb916d1a0118268ae8cbb105a1f4c411881703e232ac01a8cf50c12340431f90af042a086466d916999fe45963be8d068c1307c465581d922ca34148b490af0c1218e40ff8cff064a45e28b4c1f11956085410c914319b5459e2c58578a2cb07c48b78caaa2bb217c40b824f03e232ac01a8b8f1722078c8ae8cff0cd245946699169215e084c8b38cfb22ea)) (q (ReplayFast.packedGroup 6 0x16343b7847923b9231e2168547097612e432784930d95177e2ef91e088cb166c23248c58e8645a2461c1c9239922fe31e90fc8bbb17748f8480f8bba203a45dc5eb21c114762cc851c91671ef48bf48ad8b96463a3e7c2750f9d228e1ec90ce863f0d3c18f4897863249aa0f7c64503dd20b62f291d88c13076c30447a3852220b22fbc1e322c9178e10f90f28a7f077488841a18bc606820fec1db03f90b862ee85f683bf077c170420183b60802102c1db040909560ee825484a30774128425783ba095a12cc1dd04b1109e20c842688531064214442588321092264c5df099114b6296853e8a7714b429d45f58bba17d22f0c5e10f45068e2f181a28f4b17843d247a18bc21e82266c5df0999131e2ef84c68997177c26547d5917e1f523f5c8bf0fd51f4646287d090c323144304819918a2062437c8bb10dd21b6463886c9077231c41d4835918e20d2423c8cb108d213e42788b29107213c4514867909e219a400c88310011fb644187ec8f9b230c3e647fb918622b23efc8c30ff5184644b861080131f7c00447d98fb200223eac7d500114a3632f820383b6080a2f7c5dd0bdd4a2e091819f8bc6067a2f8c5dd0be1495e39b80ff065e0bba2a3c58b0bae151a928c173036e049c0d747a78bc21e9a8c1c5e9230548062f29200a3ab166c928517b8b32495a889c36922f5441e0f391d4a1db14bc883442b807610aa3c6c1dd0f19439e2f590eca1a717ac87350cd83ce444a669c5e921a532ae0f390cc8877106c21d44418836110239ec5330e790e2e0f2838a820714d408141f583c207d2108c1e3042118162f286048c07179430146018bca18022ffc5e50bfd1536297854c8a9314bc2a4449b883e126a21ec41b087910fe20d843e89bb179c26e46078bca181a22ac41d08a9099e0f2826689bf179c26f44db8bce136a270c5e709c1138e2f384e28f7717a43dd47b38bd21eca3dbc5e90f6d07c60f88caa83ff07fc66942f183ce0bc2179c1e705e50bbe0f382ee85d7079c17542ed83ce0bb2858c1e72161432609590c8836717ac0d950b78bd642da0d6c5eb035906be2f581ae836317ac0d847b58bd21ed23dcc5e90f71499e2c89266a45b0f6c91643d383760f4a8dac759236944160f29104a1a3164486850c38bd6430a944c027233604940b052158baa17940e89214a50f165c3498788a50b04cc1f281b58bd606d2941c3b523a317ac8e85281823e04340a0527f889615e293ec5db032549ee0dc8192a4f311242838488a4ef005c08d5275892212f2939c0cf02fe0f7c2f581b90361477e2f483e923bd49c60778096a3071d748c1526f8bb204640c9526d8bce11242bc446582c6057c2bb80670f1219cc232526b86260c6c79f40cb8bd21d4c065417d8bd605f2934c4710af1499e2f285d30a1a1802289c5e50a2549963268698a4c71d4c3de918b8bd2032e3cb918a818b031406580268be717742f9451d8a3a022c0b092618aea122292fc5e3023e067a460d1f9028521a64608868a4bb47ec09e525b8b0e050a404c809118221541fa52598aa2468292bc127037e022c0b048c99196178446487a2906f22fc41b52558f2217841e2874f0f4546368c692538aa6154486352518eae0da43c551e18e16131c35b91e08a7b14b429e524fa4860fea913c5e3244d49362238462a4970d541fc52498f16199c2bc52478ea61e1a3eec00911061f728d1c5e3234542d608f81409a07178c1e490b4998317a46814cb19a1232c410c8cc090e3232c4384145807e023a09ec1450aa604f289ac5e5038644d2922c783236a45fa921c141248347e442a45478a5e151a87ac52f21e948fe448885b07f548f621784ba917322ec45c523b8aca15dc3c352398eaa1a0c3c152378af21e0c3498454a46b20fc442523390a20fe28f9c5e323e548c63818707210948be1dc811f22ab0fd48aa9192a18f178486351a18bc24682916c5eb026605fc0da43438922171a1a0c3410aee0d0a863d0c7033d48ae08a812b0b1e058a914c5af0b620e628d2c5eb2349340e1ee8d02a44f067c8aa83f8a44b022c86c5223a1b6064a910c08300f2009a420c17110814476297911c90830ca41be88411093231c424483f919620fa8d5c5d92355487e37a921d8eb21d74317511b8a5e446a90dc5a7235148662f285190b2217fa42ec2fd1d05216e42e885aa42f2344439c8bb10e5485628f8604a18317ac1f190c0911f17940de888ea34f438c8d352138bb6065a1e9c17307a517be2c184f90bdd484606890d6a41f0d6c1fa520d8a66171a8d3c3d907320e6c17291a6a41719a434c52098e561f2a903c5350a5e046a8e6c03f00f2436c0cb488f82660f9485b488d8eae1e1a289c5d30a2617fa407c85110b2232c447880f111a47340cf51a3a346047c448819f102b217440a520587b20d12901cec71dbe0c4474252018ba6145430051ff862e3cf2421c8c1108547f60a091fb911247e64608808a3ef1d543a8862ea3eb164c8f3c5d523d521e63c891e710f246a28f9d15d033d47c642888591196223c407888d033e16842f9519f877e467c8d65143a286232285ec5eb024e0f7c85e513587be44d28dfd1bf101d47be3ca87930c5d46d629987930e79204e40991b507ed47b62f4879707c61eea2a5c52f0bae152a8f5c52f0a95151e2168546a3d3176c28184910971) (ReplayFast.packedGroup 6 0x158c2838480a7d74fac7978d8704ee3fa29f5d3e904e209ac6b453e9a7ba3d729f3d3e71ea609b46d553e784e209ac6af53e59fbe35f413b8f24a7b3353c13b8e949e533ca49ec8d7904de35629ecc27527b13ca66d78f5704da3f8a6c0cd8104e209dc7944d819b0209ac6b14fdb84ea41b26bdcfdb1af63fac1388db69af709cc13e8d7a9fb741647ed82751b4d4f8e0a8808ea7c300e401e80351a5d07060e081aea6d715f49b553df89fe17fa9eecdb504da3fa29edcd3b04d634da9ecc27b1e4538b61838e2ca7af0c1473d4f1f85ee3a526bac23b221d35566ba8d5504de09b46c84d559e7209d46aa4d759f8e3c7c13d8d74a7ab4f549eb8f3b062638629ebc311061e392a9ead0071c820c6c79853d38ca607ca9e8c5d10b12180a4bbc97f09ee25da9e7c7b70f721d748f740dd8b9a13dc2f840d781ba035c01353cd808a01242a453cb8bb247729add35b0be54e462ec9390a79305e40cb45a38b46131a9e3c5af0b620e6a26ac44909aa122245dc52921ea149a098d0c3026206d445d85c308a21372098c575026213749e2c499004d43d62c590f4a7871a9c24d419b8bb204640cd448b82e6065a062d3b10189094e86d8252818b03140d9d3b1036606c4098848a819b48743dc40c7818e033401353c18bb24efe0b98192832306442d8819aa77b47bc90fc7b5243e1eda9ddc5850be54ee60b9927ca76f19ec40fc883103d4e7e0e2939ea76b05fc0d853b38aca15d4243534fa69e4a2a440c5cb11014ce699c8426a52f05ec94b53b1825a42da0cac17303294ebe50882df14294eb633d93ab80e24ea63f688a0a74f135429353a584b60e529d1c5c10f6d4aae09892aaa39b13d4247844723994e8606781b08c0b174c302539f87aa033c0d946058a2a18129cec06709054e6e0ba93998936171a9cbc17505d54e561eb87b8a72705d40ca539182f20eb40ca50cb8246432c945538fa146406c1828f74a71b44243fa40fb81f604da93bc00b24ed4e2e02293898cae44da9bdc00d003a046a9b9c11f2196497a23dc59f0be511b623d846d0af1199633386650af114b62e5852c944315f42c0857f14411bee37d84dea3ff4dcc9bd91ff20214dee18083051eb94dce7c2937321014dd69ba937aa6f31d3c464c8c90be14dd69ba830126f14e1e0908140a6f73b7c9bd8ec2a70b03f408d5383884614f29c0c73921614dfe39b90b0a6fb0284128537b85fa3a4a9bcc3171d014dd69ba8ebaa6ef14243025375860a3a129b9c2fd204120b62ea882ca6e3096c1cd536fa3f20502405c80b02814db61de8123267f17741fa50ed82f24cfa21ac435023243b2464c8c911094dae8df9350a6d3165c3498480a6cf0b943a35365801a0242446c363111921be2bf886ea6c7038427151538d52454a9b0c10d26bf0d4c0a0535da1724d6e90d8884a6b342c40cc5357883e171a9aac6ef0f714d4e3778cd2a3671f1c8d953518b9617c29a7d1bf21714d361eb86fd0f714d2e33191eea6931ed43dc9343268f1e2c3ca87930cc619243174845908a210c8b08d03919e340a8c6c171078e1e448c653458d4618ba9a1c7c1248d4d062ed8198a67f1e5c1cc533d8d2e1e2a99dc26307354ce6433881ea66f1a543c253358dee1bcc31753338ca210fa998c77302bd4cbe22a8578a53b048c94e532d8f7e491a995c495097d4ca68ed85f2a64f04a404953258f2e1eea991c12b02cd4c8622484daa63f04a40b0531d86de2a0a98dc1c90116057a39ec7510e794c662b1857702c14c5e2bb8162a62b170c25e5313888e4a42988c59b0d2a0dbc3c552b18b9615f4279842325614c3e023844091032204296530d8bb647a4248930b8882194425e5309836a4c1e06a80db004d4c161ee87baa6070dbc044815ea603049c0be90e723354bfe3a987b2a5fb0b9439e52fb8d1e18ba97cc59b06de059297bc65908854bd677a8e9f04323a2a979c57702cd4bc6439888aa5df049c0b352ed89d24a42975c3c302e24a2a944c12925114ba62248526a5cf1a8c36652e591361fec36e52e38ae6138a970c3e9035d4b7e43988d10f4d4b762ea81968a3314642ea85910c014b6e0b992d982660f940d752d7808e064a96ac7570f1510ce2c5874508664772969c0b903694a760b8929ca5a30fac967c7970f6921fe086887ea59b19cc24352cb892618ba964c3e525294b1e2d187a0a58b169c2f052c384c20e6a90dd0f9235e340e90d8d02a1c3162487052c182fe06d295fc03f0121135e35584d709354af622484dca577125425c52b98c9e1b2a95bc4930b8d181e2c987c50c0d433e09a90cea56b164c90052b38b261f142ff487590ea14ea911c5db244546c68d885f291031a0444385f290df108c29e84a710de2202958c53d0d02221c2f852af8fc622f2956c5d524454aae0968026a553161417052a78b2e1a5c947d28f090d4a9632a843ea547124426d52a18b264a7e2ea8600a53b1e441e190c6a537123c26452998c7242ba94bc12d020518463ee8610a52b081c1a450dd80924372949d0f9110a0b82948c48f098d4a3e2b98788a4d7011c21f51f1819e48b2403c8070a7947861038340a3b312b42e351cd8dae131a8c7d11f016d45fe3ab8788a2d300fc0218548a2cb04d4888c05b0af143f621b91dca1e7193c32887830ae61202870c5d10bfd433e09780269197))) (q (q (ReplayFast.packedGroup 6 0x53662e693baa9af47ec9dd54d58ac61594a334ac382f20ebc0cb4a599172215a525c3bd07722b0a4f5ca4b13d62962a69c5910a0a4652818cec90bfa40c2a68c3a3245d46a61e091f30b4e4682865c1210282432c40285a7235e46a2a67c1710772489aa66c2f106954dc60888119004d404e35c8b0e9fd70f843cb8fc782f20ebc9b8437586ea3fac809837920b10dd6a668fe306ea3f1aa66c37b06ee4032a65c2670c2a44daa64c41d0a6215e29cdc01d0a6a4e6aa63c6b90e195316151829f0f75530e66e858f254a52ba944c565251153066e883051b2952fe14c829706914c5e2b19316a97b04a403254bb8b5e17140c954b982ee126405554b783ce078c1a34a518ad214cc178834693d70ee452848cd8912120c3258442909313dc27589ea80ef2334424837c80eb01d40008076a7eb3374a5793f5254952d6095808906ca059a47bc3e70ebe04ac1b2929491eb23d447b8026a9670ee41de89b0a96304a403f8160a95f045488d54ad87be4ed295ec507257952ae2c885050c0152a636b84eb0e19529e28586010ac2159426e85c303594e0e2e7938294a30edc1dd8a50a21709ec88554a183924fca980c1b9260143ce32390f2a8e31aa4a38545b81e2516aa1cc3bf28712d2659d8b48a80b13c4a0253e3807e4f8aa0ac31328294ffe2b093fea91717a4a5054198caa50629efc5d327bd070609381c09aeb01046ba52bb8bb64aea996c59326594b8609992e083df07640f750ef8baa43baa34c58928d1468e0e691a2a1cf06e487345a38dae168c3d2484b86fa212c4249161119a522a9e2c4e109be11449e254a58eba1d648f786e30f6d459e2979166a94713b422384c689af171c05284d6a1df07448775185836e4612a50c531083a166c3a98578a74306e40b993a0838b05cc0e249518b0a16044a8549da93a528418683171e8d5286814907b06223d5aa4fc91712961ae44b2549da09e3dfc184907aa9370624794549981121a62a47c6270c32523c365841b083e176c28b84b8a79716349e5548f8bb6523aa4bc5db097d33762ec8cdc9e3716242e891dc9a13107c20e850b01a61372658cd091962087c1128f1aa92b174c30154938a2a12e2a48c79d0b8d4d0e1b6859b2685523e20d841f097d52368068f5705ee40a29f3c51109713ee69ea8e5905ee38a27bcc23b03e934266848fb9042e3de29f2d3e727c9522e0b89489878e521e2f094858ab6067aa41c1e91e5209e46c054778ebe51da66ec58f19b9520620d841d011616642415369883610749b4547f8b1a51f62ec8548a8f716342a454798b3614c420e875728ef04ac2bc547586da470a9b5d36b033d51ce0998348a8e30a14366546f85be3aeaa36ce09060a3812165d1370596453aa35c7bd25fd500ea0186c90d4a1ecaa34c5d10a91519e10383d9069150662a28440a5f71a1c97d53478b261efc3a9932d0f724d1c3da51a38baa5062375c59f0b4e468a372c6eb0dca18ba91fc207068d1ad60f381e50739178e35a862e83b7076c2f14c1b8bba0fe25fcc1e504ce189c0134bf183ae2fb25dad23f21712e965f88ba504de2ed25f8c26d04f6306a5cfcb9f17e209d45fc4c23984609b45dd5465a2ae07f2a31c17124bd512e326944aa8c3062c0b2544b848601040fa4237846e512aa2fc7ed1039517630e86cca8b7092439682daa8b317a42f287250f95515e39182da94bf44cc3c64a5b94be108c52d54558772271aa29d43514c951461e38abea89f20bc3308053289b1f5c10247cf8c7a1f3aa25c66900b20842a24c69f04a9213688f884ca88f1a7435e50c5898a4312a22c03f01254a763a7929ca887115c2904a4b87820efc1dd8a4aa8834e34056543f8bd217943e5543d84ba02aaa1dc5cb231950e61e483c514a550de0289424a86b0f0c57754098d3e5022a19c0a104a950c60288202a85f205c8a2912ca85b1a8412a542b80a65092a14c059004d509e02981fca84b198410046c38d8618baa11c5f505c216742a784c8a6a315f49a851bfa37e068aa10c201283f19eca0ec8831051506e02a80e2a303460412a54198b2a180aa0bc59b0f155056185830f1eb502562cb859b0129504e01b8427223202baa08c02f215d442e31f940f22161af29dbc65d0c724edca07c035215d503623a9130a817219c3f75409813e0952720d4091c820c54798540985fe0bf470d41c587aa07120eac59503aa48020e2c1c52741400e070922c96b750247298f430606400a5a4cb49168213b45ad5409a812391c1878f36a8130bdc17c8e229e73502418782f91e7150267a383032009501e07f833d05dd2cee27b8b3aa80b13ac2778b3e967713c427c8b3a969313a42798b48a8071a8c36450459c2a3a541878ed2a08339c47ba830f208939b67368f71061e4102374c6e9089e136a25bc5d7092214043628437096d500623c864b00861102947c597251d4ffe2ba847102c14ff6323864f0f054fee2c184ed0be14fe62c182e0a7ef1b5c8e6874f25bd4fd62c78083022e05829f9c11527e317640c951b9a37217ca7cec58309f223227cac68f0f113d16021864b08f210fa78bc28927a5337608a8548997b32f47a28f17043632b265eccdd042a088465e4cdd99ba085c7ce4cd59172222a64dcc9b1d42085c7464cb599aa089410c8cb499ab3e5410b8cd4a7df00fc04a53ed8ae6) (ReplayFast.packedGroup 6 0x54ec230560d8c9e1d1ab05c9e109f227e2b04c2bb1555581e0ce85ed03ae0eb40bc9340ac0b0b240ce85ed058e075ab01c5350a660bbab00c6fd2ba957fe2f4879726ae12f425c86511f6948f6288923c8dd353b4374858506ae0ef4ada52478f7a1d4c92387830d2a0dc2afec73f115953b62c2835726d9201640291f921f22224afe50d7a1ae0aa49904b298736171c14d829d0ace138a58dc49129d92c5658a8b2916352c5627c8b14a2c3476c8b095fda776168492f50c78b0a047c1e4874f26b61bac2d090c6abf71d3c863454b8b1a152aafcc693090957de85c8b2cabeb4ae425f55f3823e068aaf8c4f10db557be04695ec8db746dc17046118aea0d2205dc0bb0db61842af6c59927660592af5c49501554d5e2989356abd343d451255e7a1722ddaaf2d0b913e1578e36a86d72baa28c2ae9d0db0b8d55c617084e5127224dc59a95712ba5576eaed89c8abc312fc25d84910a51577e7978f8104ea35a21b2c12b06ca48faaeec3a715d9576e27c89d0abb30d94a3355d78caa12faaeac0d30a06124426f55d3ab762c72aadc1792ab514ee2e5853aaaeb1244aba84e2aba31774ada83f50dd304141d081988a0324dc58e84b709da2caa25bc52f0bce124428086e9096d0d0e2f38342ab1b43d45ab4aa1857e2a82a73c0d929cd55162b98064913b218444e5321892213f4990520d89221bdc7da44b7896e55127dac62f21c64832171c5db2b19040e1718102965313e45944cff99fe3dbc10b8fb4ab9f0f9ca628348962b13c458a55cd8b86064aae5c44f0af14b7e36b92df252157260f58f4cab8f04540af52f38ac64bca961c1812586009a594c4ed1651110e3288442ab8b05e435a5435a8a250d456555c1a1de5702ae1c26f1d551536887914102321532982c75f2609570628a92130b864c2aa0cc047283156fe1d283f6ab7b43e48c9811d2af156ee27c82e0ab730ea48cf55b7910a4fe2adad373216a1684a6b55b3909e20a2ad8c12b07d956be2a492a523d556b622393f9110a21c497655aba6522162ad4c045221d4c36281930cab4f327c74a82171d490326aab80c921ad5696a9e95a3a36e42e2ad0c1e703c60d2aacfc2a92a61292e1e08a4a8e1f3354387559d83ce07941ca559b808a4472accc2ad073d565e1f08cd296d3194432791dc969b12f4582c6510d952be630e86ca95e72bcc27c84ed16092bce57984f115f12d165a284f909da2da25a2cb4d09e22d12ac9c1792b255656354838aab270eb490955918b86065aac7c6290d95563621684b8ab170aec1d946bf80be1afaac4c7250d9d561e2cc85110911561689d8258ab07047c0918a10aa6f2beca9b8b00a6174c2c25c55818a2a1b4aabfc619004d55ae3cb956aaafb1234a514813887245a49e6804a8ddb204c0cf45f98bf21bb428485ad0b5e136c2b987b2a627139c989557ba39254c2abcc2070ebe0f9c1a45577885a337298fd4a10b1e045466e817702ea10e40139221263d55d62b385c6aae710b42c5807ba2ee01ec2415571885a43d495d9526aadf13fc300556d82ce058c1a4820b2889549e21a952726e155ae377953092f325d42778978aad31bf4a9855679fd6281a3f1c7e310b14a6e274929aaacb3374a6181150086057aab1cfeb05b551461e49450a1e343c42e355618bb204540cc555f8ec249faaaed16902c9556e1d78198aab31d7c1ee9324aaa3194421d54b18b32072408a84352962337420d9550aaaf112428388ccaaab0f647e35553a2ee121aaa8d0db2941553e1f6954da02a399c1818f64aa971f5c3fa45058b2214142ff55498742048c8d455478ebe0f9c9bb50f18f2e43c41cd86b38d66126aaa2d0e30b8d550e2829320aa8317540e88ac2aa7f1ae44d7535387c24d4a8bbc41d22ed54f61d483faaa77111c59555398fe61fa2a9bc423161154d60e88190aa6721541fc55318ebe0f9c3dd53558ebe0f9c9aa53778f864d522fcc7c30dda14249bb85f90bfd1b8e37187c30f6554be0239332aa5b1d7c1f387b895b70f041de8adaaa57076c0288d04aa5316bca94483d8a0e4352405c80b107954a62e28198aa4f433c2265525a05a0c547a54e419c823cfc7ff83031c9d52463158627083e524224cc41f0932466a8b2c1770b7e04aca5b94c922ca466aa91c12b0691548614286cea52b4a54087820706920d043ad82f0a52b04ac98b9294aa3f2ffc5e8830318694bde02492f6aa3b01148a7551b8d721c42422c84507920ca2a77c04529dd546630a86170f39545e07e82f0a3cf16248f392a528d111362269166aa2b44142e355138d52099aa88c2fd1e95543e0f382e3041d0ec61d886ceaa1b1964859550b82f21e5c1cd5509808a046aa83c7350f39541602a808eaa073b3c708813b1939540614786cea9ff0d041a4812f05e153f61058348a9f71bf42934f399e72395471282f71c9153e63af87b8a9ef157c2e354f58c9e19442a654f38c2e189436454f1889a1222a77c653226d432e1e490caa9bb097c1cd511d8cae453a681d11d29b920464088d02a9db114427154eb8bb2171aa74c5e70892459aa73c0df004d5296a529354a9cb1cfc43a517ba60245ea974c48725d21212a71c059012521d6279842310ea17c2a70c6fd0f761704a6fc4df09c6112429550f18bd21e5c878839aa9bb44c42a654db89e6277aa57c58f295d)) (q (ReplayFast.packedGroup 6 0x17d2280d263096f01ec0e581c9096e27ec2f687cb0b36274c5508b450a013e561a783f8968b0454abb86e9136e26bc9b789e0910315f4185830d11010b8e90d82e2954304ac3ab836923aa1e1c324920502562a8225bc07b0b363e540e581c9096e2d14095875706d247543c3868b240b4d9c9024f9580f6072c0e484b71f2a27eaa51d4010086110432a87889f2b01ec0e48b452bca01ec0e48b4506d21d5c2cd888711221a0442d94a3078227c42be85cb1f2a0da43ab812b0dd226bc1d483f506b2519c4d454a380f6072c0e489d2896f12dc4fd8501a5e22214af244b782f2176c66e81152aee106c37494a30a0227bc46f84b6a9472ce45ab8abd15be4dbe1a783a90b064db2280c50125e222149b7859f136e26bc1a795b8a6df4fec4f052f1a43626da280cac9163a140490d95b6a1db0d641fd4f95820a220429e873f08421ca63c487290e4212ea5a2c3690eae04ac2cd8aa199ba0454abb843902ca231e1ec94670692082c04946e982f20ebc9a046b5869e46a2357c6850a07112c24042cb86b60d4c564407b8a060b2c03d86e907ba28d485c889110b61e5c982819d0bda46240eb86b50bb605e42f49357118e062c876839b01fa0b94357811b055a011401f956711da0d341ac8a0525f60932463c5db2ab6281ca9e835905822812374c2cb00f6140c35a9583146a28442be83bd069e584235ad1891435140e03d96070bb605e416587970bd24d5c08f85851542073c37483dd260a140c082818b0d6a43b41cd80fd05ca1abc08d803f008e47a4463835b028247e444490b905c213945a284bb090a191c331862e918f073c0bc87970bb617a49ab88c68a071e5c98285850bb605e42f493572ab6140c4638f9521720b845ba84f116d53e561ad8585111222448fc885b216a0434a9e8ab6918f1d7c2c28797126e2cb4afb810d1102222439f91f925fa42d4abd834d06ba2a4ca6a8f948dd3161408f817925e20414463835b0dd205048fc888921722b5a463c11f118d4bc608f81792ab6231c1ad86e915ae569455348c78b0a2cb4afb8ac9021a22241a9936e80f7581c2ed817905961e5c2f493570a5e171c246849509261244463807b0ebe0f7466093050daa543c0c586b52a4e28ec5188a252946160c97895ba80f70b2c4639189033a17b40eb8a1b0b1a57a4508958300f60ef41a785832c231774ab3d53d2acd57a60bc85db033257a41d08a1123fb160c8dbc34f26d9231e16587970bb605e42f4852f0b8e124c24a960726ae47f41ad86e9118e0ed48db875f19824c14a87818b02321ad4876839b219e0b9415683490b1a1dcc8ee8579086e19b4317550f82f2176c2a5947b0e8a1d0c3b984392a1d46de1ad85850f2e05e48db818b21da0e6c8588759053a1eeab07c58d0af146de2ed955b21ea2a9c5678add2a7a46dcadd51fd9542073c2c2811f05961e5c2ed81790bd214bc2e38491092a581c9ab960f020a062c08c81110d6a009cb0890cf0ebe0f74982844d07360ab458a834905c20d348fe5611820a161459a8b2b159213c41a991fd05c1583e3cb85db02f217a429785c70922123487a8b3516562c743a995bb110a21c4a5195998daa2d361f093248a07176c28191e909221bcc5a6550faa1e56641a05607a4c60b2aaf1c6ef28d555c61ad83faa90b1a543c54aa1859617b40ce918903ad0b2e2f6819d05960fbc0eb9571147a2a84165819d0bda0fbc0eb95710782581c51d8a352bc642e444287a7a1f246bc3d287a70b4e5212b03c2cb033a17b41f781d72ae21634b0385832bd201ee088811911da23bc5128511085a4aec03d9370ac0f0b2c0ce85ed07de075cab883c12ba20fdc1d482bb140d2a86165819d0bda0fbc55056058e6e579e32b8746aba30f0442888590bba46bc8ed855588f61552ac6c34f233d55c60bc85db023e16141ad88c707820b24ab88105028247e442a82bb2a7a2af2ab8c5db2ab62af45be953d10b2476cadd958d2bcd231e2c2811f2ba10b2e16588c714352a8616481d6918f0b2c0e7898088c31d543c542e3910a17d2165d60508c20b2c0e7818b020a16142f68b390f96431c56482e3165a57dc44388890d0247e429690b5061a0bec18890111eba03f4a8442e38eae073c0c581050b0a05e42ed82e3111247e485a82bb118d0b8e59a82e12ae256ec27285b505c62c72463c58d0a5e24e449b834d06ba1e1c3c58a930e864e2c97d96070f364ada165c9fb08c25814463819d0bda075c0c581050b0a579444388890d0247e485a834d06ba583c550852d0e7e0c3418887851eba193402282caac1f06742f6841503ad231e0ce85ed03ae0ae4863819d0bda075c0828585023e176cb07814123f2222417084e5118e582ab07c18b02f2176c2f684152c22583c2e0879b2be9583e35a960eac23163444689b6ac1f0d342c6852f0a8a1d143a1938b2c0e4d5c2e38493257218bcaf087550d0a1e2a8fdd1fb027d57d62a295f4ac0f313c1848bfe88c31184b0381cf16711186b028585023e05e42ed85ed218e581c0e7955b03322cd43e58ac90eae118459695f7021a221c444868123f214b485a873f05f60c441a6835d0f0a1e1c7268e2b152608bc2b2953b86fe0d22230c7570b0a43d42c6947b0a962c742108439271213e4add888910d247e4230834d06ce050c0358a9288c31e2c82086730a06) (q (ReplayFast.packedGroup 6 0x138c2ba81b48aff1d5c1b4859b26091196211857f0b9e17c49588889020a21a4232525da4ba17cab4bd1050d52206c13356958d3e4a4404f9180ad1317a43cb96890b8d5a4e1d18a56ad231a7c4ed568f806a5a3634f809f016a5a2e8998254ad130f843cb85692c064c9414e839ead0f079c0f2839ead0b14cc17852e182e64b82b41c24902bd55b6095956cad030164a22567f892a466ab3ec1130325446688c80b4acf71174a0954778bd251dab3cc129222159de1f590b695f3184c57c567588de016c22a5673820a59c62c39386a0eb1634220506fa0de42ec835870320d941be83790750e1241e2a92d02f1eba08547d648978442086c78846078c0e225ca92566f862e3cc2b36c301200d59aeb3582fb06223ccab35cf3f060a3ffab34c23d22515376013818129b9599e03c808b029e4cbab32c59b06de4cf2b31c71928d55986016863508ba14e4214965f913a19f2b2cc1552cb15976017943122ae42ba7adc2391eb5596e1468d74acb300fc12280e52a09595e1c282f0a52318fc13d940e8f4321c48d792910aae1e82b2ac5d503a21802b29c3630eae0d12ab7c12b0689105e2e9956e879f0f3c0dd8416a69313dc2fa484b8f2205c41e3884a8f831f049a440778f220f1416f807724a94ca62a89328aca30eec1fa564f8ea659363df918aac974adc3175649837a4692b23c5932c8b17540de8602a8d722cc3c9946aac870dbc1c85641898e1c32b1fc7bf234558f61d19154ac770fac928529f8b2a4a7aae8c8512ba2203c8d792c58aa24b12b1cc3db24a1529e09994a6ac370f94b0d5637825201fc86c519f86ae467a8a1d14324a958d683e8f5d2c6709bc7f45253a4a62d14442563186b6161436d83f4a5170f043d391e4a2bb0d3c8ae928aac5f1b1431755afa2d256ba8acc6470f09276e8ac860893471d4c3dc45e38a6214cc2dd85bd0bc50c6618c8e0d1dbe0c4c76343198632382c1868e1286330c2c18c8ed092f725ec4d1806b13b558b63258440a8671a7ca19562b893e116c21356298e0a131427d56278aca0cdc030562586060c1c7494bdf97be2f742bc5457ac263a52807c61d0d313d6e14681f284af1a7c12b40619a02084403085789e77138c2924f298522515a725c015001a024a6c0cf3b1b023ca418b82fd1c953cee8078f3b1eb60c1c7994f3b85fe0c6479d500f9c3238741808e289e53360472183051cc1360618d83150606403a6a9cf291b0209f41398d52ac471c14a235621aa0a015492880e2a8bf00c4a2f8070ac3f02843c690918182200441850878402001412a4ee9a10e3ba42fe9090ac3b04cc26695738b8a06d29c3c357270d4aee288843521ea10b495d81112ae64dc2ae0c3c927ed5606ac095c0ab6f1a04adb561b82660384b0cc17303694bf628592fca64f058c993815ea7eb163ca5881c9263e4fd2b0bc3e524a14e4608a81cb272121163a78844ac2b585418783032011585672d82f71c99584e70a83031d895846974852aac0f581cb088e2b05fe3cf2b08c31505fa3932b03cf5d1cc60c0c80855fb99e6117483452df89d64b7aafbc2eb220e03fc0b0510b894a442aaf4c6d70995517ea2f81eeabcb45048a7864d090d574e31b845d00ea502ea058426a25b094489d912caaff0784abf914eab731cdc17655b7a32e48e29cfc127273d4c7e0e4931eab4b013cac9c02b00e1560e31b81db2aeb109c4308822aa2309140ad808e8aa71e5c2f490f088c7154c2ac8462a05b1ac41335007a05a3cec8078309200d40b6a888f5b05ee40b2a88c2f52a21559e0af8167022615ac2b881292ba54d5e2f5817326ad549eb018c32a8cf1d5c1b39466899721c48d784caaa1f072c1b0922aa997164c2ea85fea8c7166c3c353e1a8f61d1a8c7c287070a518c178801d2995386e02081f69abb1af48c788a8917b4f8445e8d230076357245ec033006e388245ace1b060e3d2a0d8c1730361167639a95190e8d131e45a88bd10e2476c2fa82e10b3a153c2634e7b9cf6415c1878f84a9a314bc963c5330e8d13363af87ba899713342658557258d4bf606892fd038e16b42d884dd0aea06b2a53c1bd216d52263cb87b2a8c7003c0068385050e099c9cec62505e139660158633094a393e22e84268c0f393c72c83171c35147e28f8606a707164c3df8602834305c41dc81a0a6df037c58d536782561d5c9b3534d8f821d4c9a6536786d252da9acd1ef2af51a16346868523dd494e0b8879124a60b82982d1d50f0e192490250fd8e8a163487e5293a526518a525c35b29a127ae52589eaa5fb071ca5350f38b2e43ca296c57d0a5914ee2be853aa5c7073cac9475b8eb64bf291cc57f270548de91c9236a41b43dc9ac42538336094a45fc1dd117d2c1658284b88b174b8c3dc413f885a10d487a858b257604140889177273a04fa902c7370e8d2d160b891af21f21e44a444aa187821b5c3d345018bd2483225bc1232bf501ee03d81cb039205e42ed84b70a021d4c4e98b450dfa1e5c1a1852f13e2172c9828aa1024626da5a2c9f90ea605e43cb89ef09e22d349028891168a216c4db812b07ba0da41a482ad07360e841fd88f706b226a2902d0b927f227c4abb89e0968b0ef45a24aa18f2e17a499283b5154146fe1ac8a8295430d0c2b39575254602e42728aa09f2b1bf45a64b459122216c7ca4aa1a37e) (ReplayFast.packedGroup 6 0x10f29dfc1b7277d15368a3854ca38b0edc8e2567f8b0259fa420c2df1081482e08293868e27191c38986caa1f70dfc176509180a643ec05f8801104d384631b84590e0e3ab421348378d461c5495c400783ba09644178837112a001c0ef4d438d461c543664677a41619dc708489d8142131484882588cef19dc44e82751922350ab62c65d0cf65b1444d48038e0a198426280c10dbe213c4014677a41619dc70856d183ba028402787cc8cef19dc44e82751a8e5b0613496689c23227413a8d3698df1fec36f4677ad82227413a920b0cee117469b965b18dd352e98b94169a430c4c7494677913a5b04b6896db0c7a09d435b82691c22443cb2d8d4d008a31bc6908e0710be21948a288a103b634e41518d4b0e06197433b56db913a09d49058d369d5b219475656d5802e0bc2a0fc21f283d5b4644e827524165b440188d3704ea08ec63756d1ada2197c44e82752dba482cb68865f0cba5b6ab68d6d5113a09d4b6896dd845234e2b68d20b2da25b546eb82a11cf95b4610996d1113a09d490590fb1a7208a469b56db9cfa0a8c74856d18c7a208cb688828adab084ca0f889d04ea482c637823b1a6d507e32f845d006218f4ac181db0d72507ab60c6b72d7145be134910e9d5b228433b4e07807645ba648c26921b922769058e7f04d2227486e8eac913b1adc9058e7f2daa381c11c8c910842384475a96c1113a34ea703d20b1cfe09a470396691d61381e9058e7f04d256a4b6a8c91241639fc134910d1d5a381c69d8e5910be4514887800f228e07cc75a86172d820c1c75382ef06420cb474b96d980a2197c10f8202ad835b0470356d784d2010488756d5a41639fcb69c2691ae9588602b814f011d540e1529620a843086432f80532841130632f80530981482e137827b1a7508d611a920aa8630e241d94e1184d2451c9c59389042600a402480412daa5b4cb34822904725b5c7598e111de25af477f95031d46077404f84190cbe014403987e7228a1f34a1880f9064207e476056d784ea381c7568eb11d523a5c22e8e590276014443387ef00e55b5610982691a4235246a18c6f2cd208a411c863d1a8e34e469f845d0cbe014409d80730fd21fbcb68c8611106109c35c867aad735ae46a08d3b04e63522b65ce7f1d1e09cc74255c3ad9609e4ae156cb9d6609ac76e4cf58e4633d2b2fc65f098117de13485f72d9609b4b2f45f78bee09a4b688d752da7327413a8c90ada317dc13486531ef2562464f4f7980823de2b65ce7f04d209d4b6556cfaa2e43dc0c956cd80864ccab61c6250c9e0ecc3a385d902f243fa2fbc2690bee5b0c13a826d2d973a3cac48e94ad9300ac2508e4ead8717dc1348e7f2cbf09ec75995891d6d3aae3c187570ea20bba681c407048e3ca2513ca271cfe09dc7554a2784e209b474245f784d217dcb5c94ef032217de2fb8d0325ee09a444e8a270ca63d6cb2f95892cd21e12b2fc6530da218943a34a2784ea4bdc015806704d23bc451386571eb659a48a395031dfe5af410982290c6e3a8c32f8051275719f49d48072944f09d470892f71de25b0c782489d84d222722fbcd0325ee09a42fb889da16618c432993aa8bef17dc68192f71d5a00ac1348e07144e2274b618eb4944f4bdc7568eb3144e18f4b349147042608a4b2f45f7ad92340c97b8ead005609a411c8f5b221e184c318864d0ca6195c9d5800b1d623acc75a8e0708ba1294ac183071d2e3a9c19685f6ad935ae4b63c26929de0642a0ed41d0cf95b168a281daad8714e44f84a2780ce057c7598e071d6a3aa4756813b094a14e451353ab84d259a40158045221e084c114965f04ea3bfcb5e8ea30cbe01449d5867cacbf3acc7588ead1d2e396422e865f2cbd5b061898ea89a07340c32b82690b1a44dc2ec93ccad7f08e43c256bd9dfe11747784d0384d2176468190b30cb24f2ab5dceb104e23b6ab5cd6b91d6609c476e56b984fa09d475556b78942275a44ec653228e1b3c36882130e0218943a386950a6e3ac431b845d0852227433f4541a1664e243a393e10a824f32b5ac08928d55ab60e493010321576609595d8acff0ee40b896ac8f4f0f043d354c3a98610f294fc1cd253d4cf62cb875706ce4cf2919c3c10f4e48ca989c55102854afe95f8192a4734c4c91c562da55615e2911c5db004e58b4995451780f2020c0e485db0a2e488cb3f930aad671d5c2cd91d522e61e1aa35c59b06de059a922c75324894e8e2cd87530f7a51ac3c1438382e617ac298935707065242989c87d10e24c4a967c7bf0ea64b3a2c5d3a30b155ac634b969cad5f199434c47c187ae0db42cd87c0aca3049c84d82a524a1568ead183a32ca15ab61ad810d26e55aae0e896a88d5b1ab424d56a9819e52b2b53c5d503a24e0aa99d1f92a655a961da93a0a32f0fd48d088550ab615448fc919702815a8e2cb878aad43184c33187470f0549b62cb926ca5134a240b3569fa63e52c4a61569d8b2e1222561c5db15855a6e2ed9591097d421e0f381e30681393e31b8e4e8c1b198435090868c13451488b90fb0c1a1822853c56d0ac215d42b38665049211c434c4f15848e1a6267fd0a71e2a087c67f50a783d2089467f509b836e434a260c4c10401344668890a708ba426a665cfed08ba332a63bc03118ed5a6632386c8a60b51ac39845f187d603843dd85c10b8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c4ae83a323752ae62c987bf2c890c7e18f89548f570d7c1fd431f863e0dcc012862b0ea6163455c82f30bd2106c1f7841f0a6205cc9e585d90b8e1dcc3d582cb123e202e16f83b720010c7e2f487530b1a532408e8ab91e9604142c6841b07de59149e5873f0596257448f831f0b0a202a7a5c41b28f9386e1ad95a297b705e41f64b91a7aa3ee417c83031e952af61218e1a9577570cb654ab98bd604cca644ab78b7a16dc2bc4ab59aae35dc1378d9e95670ee45884aaf851a451a554c6190c4e1b22553c84f1065200e34e880294b343fc8f14a498c6a11747034a07a1b2166493049af8b261efc3c1491785023de2489c23f22391b8635086e0918704849af488dad76351a43bc0370169210e88e87828aab16141fa885110aa21648d791f923b615540a0453ba4aa233c42183c50e9e14ea40aca590e19169632f912c85a754cc0a141c5ab8a4b0a0d1c75706ce147a064c7570d2a0d9c3c54069838a068c55580c9140e1694541835f00d22a9c40a88771492047ca6782d3155121de2d281a3155603245038069154e2a0c1af881523be26ba2d2c5a51552068c5558069154e032450383672592292c52445a583462aac0648a0700d22a9c1ad881506ce4b241698a4885c305e403d921283470b144d7406985c2169455c81a314920324503835300d10b860d18a490192281c2d28ab9218e2af41e183bd1552462455541a3834607162d28ab88347068c55581c5135d068e0648a0706a6068c55e874f077e0b8444688771575223627b84f109f226bc5598ab524222aba0d1c1a3076a4e844d741a38192281c43b8abb07de05cc0d18aa907660e8cb1884f7135e2acc43ec1b92425068e0648a0706a6068a3e1c3eb274117e63e185f88a77048416f91c08a2f1d4c99240c9819226ba232c1b727810d862ec8198820f176408a93be8193041c555853b154e145c064873f0a762a9c095810715560d842d28ab9039221f4443868108ca14b243ec5a521722ae2064c107155614ec55381c902560d840648465820a470a064c87d156e041c555846501922abc2d28ab925624b8c559487d820e2aac9c88465820e2aac29d8aa708ca145ea878ab688cb041c555853b154e0d842d28ab901922abc0e48517156613cc23245178a6e041c555853b154e03240e489171226176c09583610b3643248898757111a01e40418517021e230c3c483ff2446594c3238b908a77169455c80c9155e2f6c52481071556072448b891306da455c55b85cb23322acc9718aa9078614ec9a18abd0e9e1e447ce82d9157514ee0838aab0b4a2ae40e480c9155e0db4489891722ae2adc8cc8ab30b961cfc8d9887d110a14ec9fd842123d22ad28d9c1071556169455c81c901922abc1b68913122e455c55b919915664b8c55491af24aa1f0455e51998b96160c27994e508c9455e98f95648193041c555836d0b4a2ae40e481071556166404591bf154e455c082891329622adc2e5857d23322f6c524891725e64a240648ab523662aec2789351110e1a04296873f26864d6c55e51bf86c24c8a8abc08b020e2aac0e49156a333022c0838aab0392044c8abc36d02bd2f6e083939f1555041e43b8abb0b4a2ae4083817929422adc2e5857d07de0724b548a492172224442d8bdb157a1f2c1e0935b1dda0f645534bdb8b36169455c879707c21d4c3dd86f90dfa2ad42789157154e0da4b7a90c917b63b2cb3a9476a2af0ef41a7924b263a3b2248ac75f2b9d041e1f7810715720ecc48a41078392041a48ac913122e2454b568a48922b2aa448b89130772455c553812b27ea0e8c55b91bb122a46fa8abcaa902e20ee41f7891712264d3c55b81c92d3e0ecc0cd49158b360724a5a49118f7a4d5243bc2c9135d0b86090858505c258c44428889107e47e419482ff270d205655e881514924b6c0dc89ae902b169455c83c100d1169608381d1135d147e2c987c5290912a65a291e4833f455ca1b4107935e5bb42c9851f24022aec55991910baa595455593830a162af455a81070dae473422393f725be21dc4398aa70ab6205446887a50b4e1e4455491a5033e2922083c10707762aa2083c3b5259e2af408387c915560f041df8a492c922a9a083c3b5259e2af4254964714920f0408344a98b264662169c11f0b0a245c4898753169a1bbc37e8abb156a13c4170888923f2050408696f923962ada0d1c7532c9a2ae44d781a305a606e452442d380d22ae20d1d6a900d22922083c1d3155501a62c295b5021a2adc2ec8107020a51ec21080691506068c55582d3135d068e2c2811f183501a62c2811f100a050cada802d020a2454488806b00d22abc87a8ab30b9a5364442888721f221b40cf81a30b4a05bc3e887d50ffa1fd405684a909d20302b7cc105021a2adcb7bc58d22355bd6b7a812b06b6281ab7ad467237d5bce093909aade3049c06781acaddb5bb455756ef85520a9c0d856eda1de26ba8abd15728214b26099875725914a061ad9280a79b4f349c4416982d20e7ab75c7f7068d3a8675082231cf91a0e3aa86830f15217675c885d1d8d5ba6324934a8eb31d641764e4f8062393ab73c01b004a04dca6456e58b1a1e2ab71c7530b2e1a143c556e1912e32da9a5c75313464d2c3da47c18ea61f0292dc06b24b55b7e2df819687af0f9c1eb8370adbb00fc08d56db808e) (ReplayFast.packedGroup 6 0x159c2b4910d182614e4501821b044e300460b864d054219a415194c50bc630742718a3714661b5c51653c198422fbc6ba8c2117de08ec9ea959b183e4f04607828d061a30429eacc2117de16fc2d593d5278230845f785690aba3de4a2593d78cae1e229e0cc2117de35d46108bef278216fc2d593d5851a06629e0c0410a5e14d40aa811a8887010c22153a78c72086432f867a8bc71c8c38d85e2a6bf197433e45318cc614c2610cc2106362f0c18b935f18214e7e297853526d30554b6e521188ba4842610cc21183d4d162df85ab033130869b48c0f0ee63082298c5330a62191c9a2536986120c3c9b48c10a6f314cc29a837f05e14c2e2dd852f0b564c2a9b4cbc326bf062c5eb530ba61610f227dc55d29ed0e5e213839709f54d5e2ed84bca69f1fcc05752bb893e4aea9a1c661285656cc36f533980a6131498ed42b104e200406052e38e5e14aa62bc4a518ad4b4e32794d0a5a3128c62c52cf8a5e53aa966cfc12152087c68950078c0e0dfc45a4e299c5236f484a84a32131398622d96b69c5338a484f84a11b9938a624f84a51b85181e3038e29282a38741888e6091df23bcb35900691df59b44774e298c0e5054184830d1c51449e00a801f0042449a964c1fd227614fa961c6a1286e44ec12a480380a6200a95dd1bf08b6218c43d962890070274401526186ce0bb2929c45d0851493638f93a6a46f0f04ae852238aee589a908c0312b05479601895d2a3830ee49294d33807a34ca143c287125d0f3e1d683cea37f18f4b1551b3839259f28ccc0ed2a21242648492baa2a7174c8cc48758b9a21d2528c53514a122fe13a88be85130a248a949af8ea626ba389c6a30e2543f61489588a1f70cac87d4c7780ce31da703c6411c0d342668480ce92270104489428b85165652359c0a90d651b662eb90fc81771b6405d46f3819e48da280c6f30a01083e843820ea2cb16e48b2519983a256024bfc5852b6925e64bc897e908b048c4224a518ad62942437c5cf10dd22fe34f88bea327160cadd51898b0a42d28abc3c128a144ce0dc8190a25b1d543349416a21f184c30f87550d0e5b943a3509d841a0d227dec773295d1d6e3cc875a9aa704ec0394d338c8a4ce40f74d29800a000ca3290ae98732b0c9c69290958700d425180b082030e1c08090cc95530c0c1838f849027175c40949778a4a5254294496d8bd6171c2b581ae92d34f5c715494f89d227b24a5c6250c2a1d1a49ac97712f924be0f9910f0c2a0034133492d9a5634cc17d8d2892533e04492ce77121f0c0c80f49058c7e504246bcf091bbe131477e46219e123bf43828f068be31bf42f844c78bae57d2077c5312921033e07780cf098e188449687bf0b2620b446b4621898e24144b644c781de131c4b285930f8a20b447144c791c6189c3cf86210e021bfc4a786d701de164c0678d5303a213244949541098d2416b2780ef81de25722d1c4470b45131ea4f8f02838f164c0e340ef819e24a447192731586252c06789291586238c84d896501de253c3a98b4d0daa13a426394c711d73fac03440ef929e241406780ef124a25a447582c5126923ae27485cd078217d4ae8888524362b7449788eb1f7a0b04487492f87b21d5ca3c83692bb230e41ac890e81df189c31086ff129e2414162909d155213a42e685f5110a03bc550896c81df13a4ad6841b083a24bc2cb80ef0d72582284ec94f0dae25b2077d09d098e3c0c38580ef2599426e16488e29f7b0d7c1fc4fb98b2e121a561c8e3019e2b0c49445a3877e168a78dc67524992b0e20d841f0bb62b0c07984b89dd3175ca3d4de98ea61ef49684ac39586523a55cc3b7157115561dd85549aa7175420d841f0c4e1864a4986c897233e046e6826d1ff525560999618927351a49c58f1a923f0fa4b0e48758afa21d2067c0cf11c522d65c893d505f60c1445a49098836107c2ed93e69203520c6a948f39f7a3edc2628de891df401c477966f2cd523be803830d2cd523a620f85310d37062434d48e78e8e1e122abc4f113bd033e06782c512710c7e15387b483830f540e041c7838e4802067c31f11de033c2ab85e528f2247a067c557019e239c18f88e92c7e4a744b648e98642164c2f296e70ea64a7447948dba26651222abc55712b9033e2ab831f11d22404093909b019e236a480c373120123a61b988e91203164c2f585310baa05ccb2287bf292123d61aa83f291cf253c2ab88fd063e239c46489010036008400980250bca51e447a83b707de0dcc3138621253e58fc27289090dfe0fb436b8ee891931f148d145579192155c482494587763d2a2abc9450aae25b4a45811d232643e444290b9083633744aa45578772253c92984f10aae25924a8c3592375251618f88ee91930c7c4a288c911dd25162f5831f06e6189c315896d11de1e74a3c891f24aa234c8ed89450b924d5a4a2c94f27f625142fa84e509e2155ca4089f89193049ca454557929e13b427293691289144e2c987c50a2513260e89200863f253c18f83730c4e18ac5258fb90f220eec482879d02e64d5c2e485d50bb2176c4a8895d12aa252c85c84e9091e22149bc88c910e2247c2ab83e5099204cc9694fb9863e25b27cec36725913d2e3c886d70f492ae60b8934e863f0c7c5258904863f0c7c48f91df11c502663a987bd01310c7e1db83571572)) (q (ReplayFast.packedGroup 6 0x2802728ce511e820c0c8004be58b0a497255acbe51faa2ad41368f46a0af16c41ce50098b1e0554ad7415d82ba599a61ccc3920123cf418890209c2b3c2c18d8e14987330e47a6830520ad36466e583071b214a56028865f2759440e2d685b101553f5e22e8b3e913b107420f84db019d1bc6350889c8dcb1bc406786e49f93187c3b094cc9c7b04ac94a4e339c6638d47eb83071f8538ce7198e3d05f23f22719c31305f638ca79ac3131b493b7e9e691dc86833b7c117834122063aea76fc7570f0a1e2c88185652ca53aee3ab923b06913a86b0a92e51c5539ee3ab834897e70bec5f94e459cf6391418883131c55391672d831b1e99387e70f8f351c89387e17b82f91c3d08be117912890df123c4374e0d82f20e6a3aec6f90eba2d32704c7532d45217642e8ea11d31217642e8ecd042a3a3242ec219043a3a0a186d18d0b9627c2180c301061a480c3fb948a861b520c180c30110ba3aec7048309061a3a04acd8ec290bb0bdc17d82f505f23b7c742959b1c190c067638eb910ba0bfc1808e0b2b363b42704ceb91d760c2c704517d8c3618b43a3513b872a45f41cd4d29a6fa44eca1345a59a521692a45d48b1d8e3a141878e0ca917522c74183151c15522e184830b1c09480e901948b062e0c34741548b9da20c24749499f934e13dc4cf54859d163b2c17b8ebea907520c18c90cd001e4472a41c0452a2e185c8a74e5da0463d3ca418311061e416c3fb8e5ca907408c7a782f720151ed63a987b4819b184c30e80cca903020c0af47b18b821ec427152798b2618022ccc59924f1511e17695b90e72518a937c17324dd4c2e09381b702c1481e3cb839ea17f365479e826d1f95202e1a7880a98730bdc17d8f8487170e2ca8a4be984f630e2348c691217d2f9655a827504f63c825f1c18b216d2f560b883b9101e0fd25cac73721f52e1e09983e526112e162b486ab23ed0dae1b592fb0f0923363819446904318f401b84268907194c1478f7909622e12058c57901625202036c06d104250da058c48301d215e42d580eb01ca16ec29788cd093a12f414d8073170a02c4023930b08ae1224903813902ce0a84072877d172a027c0158b8717874d3c3f44b87978601d2058c52f01d603942dd85ab097a02c45c2c28f225e443411e848881630a8405845318c72089485740b181d203945c28b8701d216ac07585bb097a0a6c039809f093a2fa4298930b08ae2f5402880e917a6520c10b80b08a632e1c14d8073013e1274008853117aa01445f18bd329062f9410b845f016302c4a9c959297d31274a418b87013e02c43f89117285a2fa2466c579119a120aa41cbd304da0a6c03948cd81d216fc2d580eb01ca4b5c29788cd26155176028821700e12fde136827117ed120e07480eb0af2120c5f14be18c26517259fc21f2829120e2bc82c9290203ac2dd85ab0972039424180e90c022e145f0845b09422d0459f80d3167552060748b9aa8a309b45e95415805654aa9fdc6771a923acc1368e8ea7cf193411e8698a7ab165c24153bd9fe636fc1368f708dff033c9de86fe8527194c14990b2a7831e4c3ca91c901994eae7b282f720294ca682e901106f63fa2972cf4d05f23cf2607d59b181d30266048cb6a5a3163496887450f052fbe1a98bee983f159460f923aa5a3192c32491dca44355e45024fffa6ce247279ac30f1e69354e007809298af18cc34e92e50cf130863a98593265a307e324878a981330247d34c1da442058260cc62f041a53fa60bd1cb0ee653e260ac74523e9304e09381c3035d30461dc83bd1581303e8a0865727c1303602281f6960b2c143674c09844a3c42600c5352d092fbe16f8ffe97af1e441dd83f523424ca442c4b3d967a315c62f4bc398122ff410b8b94977f056c04b4ba3979a319429c8c58970f00d40198bbe967b1284968460f8c1e095251bc053017d28ce2ae85690f1128b643387f9016d280e08689f09137046c2f1c18b02cd080e0a8819683f309040fb407398422fbc299853500e60a3460881f90472303c10182f105ea3032101d3c1170e30845f781f904523004028823d182e01cc1098ba300560a3c60c828d0b7e16f4299852f0a6a0e741778321251a208c41388610fda39640388c1308ae44ba0fccc2117de01cc14685bf0b7a14cc29a81f904060bc4177832b0735080e6108bef00e60a346088c0d18422fbc17f83011786566c60f41f998422fbc039828d1822303c0fc830d183d07e66108bef00e60a342df85ab2b360662039cc2117de01cc8a393c1170e30845f7807327162f0c0168213045208e411e8c01181e305c028865f0bc6304c22e8d530fce45141018321064607e460645e3984243745f74073a78230845f78c1f0bc6280c1098229047208f46008c0f182e18d4a868c170cbe2e1c0288c130062117433e889b114245143f6820306a601ca501cc212b522fba2f1cc2117de16fc2d585e3181e280c60b864d1eb60662501cbc318422fbc2f18c0f047244346098539278215ac2ae8a0302c214bc0e489f09407159c2ae93c10ce6121c5c38c1308ba16ec29785ab12f62f5c0798ba3182a12e42508b3c8bc74f045c38bc3005a30845f7852f0ad615741a6813b02ca178c1098229047a300460b80510cbe18d4b308c13225e115c9d545e3a7822e1c09d8c2117de07842de85bb0a5e) (q (ReplayFast.packedGroup 6 0x468c0d1809719e61b744b747c78a3e551c45746dd931601ac4c2451f8a3e589ca1a8a648a3f22bc2ea9219242a468c380879f0dde41fc4d189950dba578c3c9875312e61f1c28f9261202226ec16f8ac88f8f025c3e38cf2915f0b244fa46dd876a0a9414c829f07ee37ec7f48fad10a2014c05086a10cc243e436e88b1115e1f5c449820525d60962b6fc2c703a55b764ee806b134950d61f6943520b959060b8964094cb29941f68a4d2872417267dc2a31f59295667d85c683a7074c8d189f503923b820e9ca5503a63b82b5dc6cf2a1a41f20e9c1d3039e27d252acee114aa5aec0e88a7a94ab3b84b6e96bb14aa074451c8b0d077248bc82e835707ce2b62b6ed6bb2d5a2cc2b5dc9d32d7626525c7c9d90a4a41c252acb8f14aa5b2e0e88ee0ad8b41f4aa89068ad5b164c4164a55ad5a29524c4c3bb13115aee4c096b794962712a2ac09719e6513e3e3897294ab295483e86cf04d2513c82e90e3ad6e5b2c1e0945494ab438c52a905d0532513c559cfe904ea36d252aca552d8a2acc59b50e3ad76438ab65d6b316715aeeb3386b92d762d9a871d44f20ba2654b598b3921c628f252aca6114fe0eec52a56c587820f1c57556bb960212a453856b794ae298c1dd8a80ad670f1c1e08aeca89f0fb414c82a7054a0a7c1908fe920fe37ec7d6944f0f195136029944d105d5a4632f82192d215ab65c796a383a63b825c7cb8f13ea073c770569585465492a86cb792a1a2d8ab43c1d71dc12e3e53d8b3116f612a45864a5d8c2e2e3a358c6b10f39296e52d8a5cad0b19dc76e55af9b2e3cfc1368fcc9d0b3b74ad78e84acfb365c79f827b205159d65b495b2a25b44b4b59566fa102461c808509d8ec24272b36ca3b0d7228a2b35cf5705ee4032b33cb350d722c8a7f2cf591b6209b47f2486f8d7221bab30c5b5097d57061838313065112de1e484b6a42f473490b8f4a93932c0457d95c1160d1f1e4cd806b1391104e209905c81931f1c0644e99957a33ca265c6d7099528366498e99042e3a0a505ca0b08462832841d08d210617f4772565d817252b2922c7bd2489594e10b965c82af05540ab53c5913a4f12a41c7572905233631988ccac9f09bcb4a52bb80624aea893c00d224d494e31b925297d302745f44ac384f62b0a926c0eb2499431638390c4aaf316acb6f52238ad6488a372c41d0dc949be3cb9578a37f06e49374531805e14c2410c4a51041307e2bb8c1e98431efc61040bd806246fa05dc0bd01752ca62f38b28a2db4b4c8b6484187862102a81c0e52a054c1610f96c4a48b227498251658f7a49120abc15722c92b0e04e8ac28a83195c2a0509181424242a10c639284159368718a80ac9713149a14183830612547da4939a1ba24e20bfd2ab02fd33fe67f8cbaac3b1d6cb0e56478ebe17c2ae5d297183952562f387612b95307609381bf02fa3072372c6190c561b929e0c41d083e525290fd3c1243d59061dc86eca1c7292c5894169a1c605a43174eeb892a50f275eceeb1d0e0c1475e562f86b22a92b15c34f149d4fe608f93f8ac4f0fb44f5905cac3b47245a656158f7a2bdaa7fd4ff00d143463a985f08a07164c868850d085a151c3a1876f0a065822984d19f136905fe0bf83df2d0e4c22b04c52f0db2175cafad0e32c954ade3aa91f721c64adaae9c4f9144957461ad9243a3420fd42ad85512485573e0df96f0a20314bc5b49100ab8b137406755c38d725902addc26f20f956d61db88088d5f144435755b3a1fe1b2a91cc6d72471031e06780c689530f04254434587020e141a2536387b21b1a372c6e5083e4d8c06755af84f63502394c3690e5156b62dd84be8e531d5c2cd8729299919fe9588b5680eb19fc9d48074aadf1d5cab749b1877e0eec4d855ab825201e40b3551b8cea546aa48c35729214b2e36184bb097a10bc96555958eae57622e9c5d3052a12fc25e850d225d562614d8fe8a287450c47a51738f0e45cc3c555838c8e08d2363c75702560da42bf83448d871b1c3615581a1860bbaa39c75f07d251caab9c7b90f6e15dcab9557987c605fc1cf55419f422a0aa99c15b1dc14cbe00b8125265d384632e8e10aa570d3c5084a0f869e283a8e4c6fd019e4722a3cd1ef25fd261ea598986a2bb0414afe4b0b94ae0edc5274b03877a457257bc5e923aa4d9ca3c83e72dd25332579caf316162bcc57b8af309de2c0a511c4ed144554562cb8782841308248f74f1b89ee1c32404c35710124e1a460c11f235121ae42a855b11811f9678d806b0fca21aaa88c12902cd543635c8068a9ff1ae45ba54038ea64ff4a0154f7a9be149aa75c5c10b860e62a72c7850ea21d1aa66c3690eae518aa64c043097d52fe2d785c10971526604594988827104c76a46c18d8258ba9ebc64d27ad525627180ce899713c426554938ea61eeaa48c3bf0b0a0fd48cf859f2b55523e0db8ee0a90704ac1b494be8b33022c2cc53f986b647ca6e2cdc527f23d5413e8d60a7f309e413d8dac9b8b37147bb827720e53d2e1e38f4a9e37161c0358f1a8d671acc2e341c38b2a070c0938160a79b0bbc6c053ad83ce07846c052e584323e6292ec4f327f140066968e5f04ea38da7d0ccf31eba089483b4f939b6a41f413a8fe89c5b00fc07a4ce384ea337a543ce2d1f252806671821f1f4127fe500835b069e27fa500ca8706a6) (ReplayFast.packedGroup 6 0x95e13486ce846b36d40e9810900de41dc67980c309ca2d2422f823509ee128442789df20d217648988651266649ac0cc85a50336170c54b80e909be0b34973423588be00ac5a080af0e0e1fd483f910910c65b2483491310ca23d7497382690a61042604f809d12e101be679802b018617b43239471046a3fa47d6809f00a201bc838852b0a4203ac2618dfb01821ff43f987d304d209b45f093e71eb901be32394711fd2030c03784f709e612844ef906922623d742d2826d152e0b34556406f99e6191c11a8fad00a251c47f4809f03ba00ac06180af0fea1fc443187eb143201bc83491312aa24ccc7ae85a5033609b430480e91bf501be679841908b610943e6842700e201bc08486410b4a398c840828f2715074e6798db5018641f453281d3136a41c20e9d07d0946074c83b870908be2d020e9c0c31692139483e825703a609a413d82751eba3fa49f3829b220a1bea0e9c4a3005602dc3fa910910c602f483491310c963d7411a863f03a6503a12bd07d0946030c1b98257168613e422d8ab120d209ec8988f5c84af41f4251802b04d2095c05b82810fea3d7488488630c7e503c05e821720d23eb4325823494cb17b42959071094628664f384f913ad283e0768ee09383128c250907d2d9a41a24dac0f31dc125c6ac48dfa917f3d7413d9540915f128c252907110ef11d483446e585423eb22d2ccf31eba3e8410b8647046a3eb212bcfe920fa09a404f829504ae44c44189069223e129443b453f856237ea0d1c325284d037e192928c8187030cb6580c30346037c29f85a50e4e532a2d2c2bd2346175490c809719e61c040bc837320fa22bc45f8fad05420a8c14b8dfb20fe3fa4050869d04b220cc3f085a5221a1b922d2c7011eba3e8431f826f0e5a169435e9071093e41a245fc2171eba56a40cc48af95062acc380829705360a747d68dfb20fe198434e942b268620a4262888320e21cb483b86330cf114fe29f96a305b514fe12d8fe904d2468c2ea817906e6313462782b90a7e0a3c87f8db5032e06647ae809f04a220bc88488af19e6025c9f1859100b217fc7d6847d08ea41dc834821903dd22be1b9825b1fd209a46da809f04a220bc884828f1eba14c4b4c90768a7f3fa413491a320fa14fc41788312212218c88f88af08ae0a546da8821228241a2457c269012e33cc4578f5d120a3e8410b82211f5a40bc3bb8371065a47fa457c269226236d4834809f0056129405a40df8586037a372d069117e36d206fc0c303460afc06f82b715561b3cb33907c8dbb0c6c73140df842617541b986dd01be2e3c99e8c4f189a05e43728b8f20ba0adc367907d04261a5c83b88af20fe0a7487283950c3e4832457c7030cba2b741df8c568dcb1e5c87840dfab3a0adc367907d293e05e406f82070dca519c75d910f183e469a372c32104722704268cf5d092f09ec6da40df856e1b3c83e82130baa164ca6580df0462091c11c82451f5a41dc7ae8cf30c66076c028965f10461c0c40c907f0a620a74b1940dfab3a417415b86cf20fa527c0bc902f01be37ec26882a105522ca47d6907f0f321e6c19292fb15ba1c0c83b40dfa05e56740bc80b901be2ca43cc879b25f61e2c2b984e3053a48341ca40df8986567410985c1092e133ca75839b20fe0a5c34e8fad26861c0c83b823d25f63d7417480de8dbb0a94153829f053237ec83f8fad1fd21a84a1580a12b091696325926b0331030e06189710dba030c0d18179115e58e41ed8133245a567437282c315d20af4ace832106e6313462782a105363eb47f487570d26165c3c190772abe451c8d38f5d0c62193c10c95bb0b4922be36e80c303460b1c4e783df20ba4d4c4fb83bf13691b7606181a3115e46940dc90030db927061228239048e08c46798f5d20ee3eb431c898b8cbe594a457c1a3018649ccb5d86dd02f20f7c070825b218644ea061c8af018525be1ad8a0e91fb1604940484f89461284b6247c787ea1e9c42846e18e9e46a235ac1230e9e1ad206fc31105ee59ba061c0c305765aea061c1a32d76096c7f586dd02f20ae4b4386e120ba56749e380c301b2037c150884f0f8e04ac1b48e7a909f23f48cd819881875aec3708fc70b82096c0bc905d05723fa47f586dd098609a41b98dfb29be02849be82a310623eb4400805301861f1cab086c68f8f2b6c59983c9158d1b86b5d82b904b63fa436e84c304d205e41b982a5054e0a7c6fd907f29be3eb4050937d0cc21a842e08053143220bc41989db073a030c3eb884f05ba08143708351108906ee1f586ef2ae5068e0d1898b0375147e31b93048377068c4b881a30a3e299416381bb07ca41744e789c1077627da0ddca6503462d1c4b78ee103761f1a5a3d48f03452ba64be80972dba33ca532c1a30132147a50cc6a10ffe1ff43eb8893284a095410989bb84d20b6a28fc1a30a3e262e0de8ee0930750145a384f516b1147e28f86dd12e2068a28fc1a30a3e25c60dc8ee0916313d44f2451fa1a2147c07096f32c3622c44b7c97d138227dc3c8930891630384b79961b0f8f2ba45638a190a762cca36ec9f30a4e41c442489e48a3f06ec77041d3842e3eb20d1c1d32dbe22bc2ea91a3242a486428f87c70dba22c40d1809719e625bc52589bd00d626624b7c9710952260a458c5d5243248548d181a328a91b762ea9219242a)))) (q (q (ReplayFast.packedGroup 6 0x445c8a28f5d103e3fa43c68dfb05423eb410c860c90cb00d48ba481f80de127446688a722123d7414b8fad04324a446da419fa0fa067c74c8db500de1274015881f047a0a04894419fa0fa01bc24e8f5d1b6a00d40cf881fad1a3fa236ec8db0169067e7ae806f20fe41f40cf8cf31b6a00d4124849d052e3eb414d8dfb013a200c05a90710fea03c423e9109012e4a44a92877702aa1b74840419f9eba18fc83f802f1b6a067c7d682a1052e37ec7f48a5f0fa5067e10b819e8fdf0004100471384d21c4a398d42b0e3f552c05740e780aa039a221c47d08851c660aa93ee8dcb00ac04e8bc32b4914fe01794410a6110a604b809300b23eb410e842888871c6438f4429aa6640ba19cc3390af108d6396847d0469030e4a789e680df10a483480c30ca214fc372842920d214fc7a2907700de11d483880c30ca2115c6da8f5d088609a41368d431fd241fc14d87071bf60a5ca108fac888710a4834853f1e8a41dc06184430bb2010c20d86391b6a00d408480ad0fea44248578223043240bc7d681e300b2436c8cc81968a7f10a4834853f01860a3c86e453f885241a4061806f1b6a33cc32884570a7e3d74679826904da350c7f4907f0d520a6ca388cf51bf61c0483b8fa10c721974ad293a90cf514fe6da81091eba00ac05687f50fe244243f591170a6241dc29f8dfb054251747d6453f8e4651c47f48f5d1b6a56943c682170a7d030e214906900de115c6da907d018611d47a288af0e6208ec8a04741813e1a7c73186bd0066448a398d07720fa41c43848db51eba1fbc7d687410e611fbe10c93a7103e4a423a0c27b006a18cc5f487cd043214fe67d907e818741f4037842920d236d429f8c91085241a46da806f0a7e33cc22b80c30bda1d04838847320ee18cc3f78dfb249a41fc38193051f5a08a48a047ef885241a432c80491b6a00ac03784570fa61fd43f595a50426453a3a0c42920d236d4037853f0cb20124679802b08ae128c05b87f50fd6453c10982292b2601447d6453f9eba09ec679802b08ae030c2f6853f20e211cc83b8fa10a62207488f87d31bf6493483f8703276d14fe7ae827b0c7e33cc0158c4d189e128c3e680b720fe1fd488490af04263e8410b96950cc63eb4911876d08ed10a621487ef0a7e41f437dc6530dcb0a3c7bc453f88521fbc03784571b6a22bc29f907108fa41dcb69882110ca22a431e80c30bda26b4466809d20fe49346fd453f8a7e09a413a944b1fd241dc14d8dfb013a1bea29fc82110ca22a431e89ad2c46027c04e907f0a7e3fa2214cdb500de1fbc45f907d1eba0424214826904da3fa43548cf520ee1bec83887272a4110a66da806f0fde22fc83e81091eba191422b80c30bda26b4250907101e21c9c237847d0a4e41dca908fe9136a41fc32e84290e82086437247418d4246040f74429a0fe1a8432281d91b6a00dc20c8dfb09c61e342d685c3105e06644318895020a10a43a088ac936b49341518dfb1f5a0864304881703dd26b601b9119084d22fe7ae803708ae22bc410827b14591fbe03788bf0fde26b43939500935b0a3c4da47ef917e33cc6da803700de115c83e863d094a2084432886711421fe43f789ad04d209d47f482971f5a59a483b821f0cbe569433d8dfb0e060ac483f49b5884259a424249ad8fa602d46fd809f2b1122fe6798db5006e01bc22b8f5d0c8a22fc83e810912e241c439389ad04da3fa4a3882970c8e3eb483b8fa1282926b608480c30bda26b483b8531102e207488b911f0fa637ec926829b20fe50b47f449ad8212313462780ad0fea4424a088213042e08847d6902f0cd2488c3b6846c92e31284a0948bf9eba33cc01b84a5104209ec6998867042e1fe47d687d30e630a846fd40e781ce024a38fc66304864992291c04f0181074e50c84f729b501be6da806f03a6148c3918727021241dc83896cd0df641a2291c1d30e0201bc6da80c30bda41f4398907101e21cb438f852320ee41fc34e89711eba22fc834804329864a9404b8245266d25c611d8041012e024c02d805509c616b42e1819702a2066245fcdb52216088c109902f012e213e0ad815503211cc683e84e51382213c16880e51bf6027445f90770e620a8c7d686fb20d244c47ae821917d11bee22c86fa917f1c6c7a2944b20fe41a47ae80370c7a09ec3e6484f938241f4427907713ae116483491310086530c7ae809704f60b3c4d6484f93821c6c7a2907f20d200dc31e87cd04d209eca258f5c8f9b02dc890962283a701bc6da80c30bda08d48388b491382074c83e8a19021203b407281912a0200fc7ae933320d21914a09845920ee0924323916b214e138211ac0f10a55074e0378db50186128c5078a1880df36d403781d320fa0b2411a46fb8942169631b9412846b33cc39390710e4641dc22f89d7094241a48988fa1058626720e9c70119e6030c2f681d320e21cb438f907720fe08d4261852305a20b5c0758dfb013a10948349131117d109631984a52cf508d634e90770cba33cc11a906922623d747d0827b120a31bc40b42358cba18cc22e8ead1cb1074e25181d30592275a0e9c4a30e0200ac22f845b20ee41a438d913120fe3d7434e827b0c7e3572037ccf31b6a030c2f681d300de41dc11a90710a5603cc07581911bf6013c212952f20d11096a808cf308ba33cc7ae85a528be) (ReplayFast.packedGroup 6 0x15443a5874f0e9a490c29790f90f4e20ec8fc8143020a042caf991f5182a013c39f876f0ee656cc3ec87dd00121f6c45081df063a07b40f588990cf21a748234d438f8a1efc51e8cfb075e28ec03485931a8628a4b36898121de59542858a251462473495794a899f728f42c98a3b142a33ec0de8d5d145235d44688873130243bc97e8a25239a28c26bad25525b628426aec5931a8713244c04cfb93fa260487784c92caa2894514850b242e28c2674c105249d338e4ca89f1023e04349274cd9823e5902662c3c106b604349fc85a72485313e44789b696db31cc6718cc4967719dc64e47cd89461f32378c04f0de1272e27b89ca8673276c59d4337866e0ce2061c0c313e52d866f6826d1bc52d466278c74969300c492944e796922d445b084e716d9331e3a9951498df03fc1754b3ba0d633a422e905e93072cec4c14c57812e54142cb80430901313e663826d194931367f0826d1ea93026020914e97ef16343a1878297b705cc5ed4be9883a107cae24843802a4d9234ac04110851a4e34a869301252f862b5816497870044011811a833f067c3384b8f80e62fdc5d54b598c9e45625a3cf551b5a09b47f04b41944e3502268c03f09a12cce23e9270965345244104843812a210a553caa721892c6e2bb954495d33f7c7ed8daa95b703a476e4ac781e63b72559c05722212ab6020911c8eeb200c6f947658eca1dd45564ab18eda1e04b108aada4d210a254bc0512b252a0e23a8e4a94cb16bc8a8431f8ea60c7c97f4a5f8b624c52516c529163614aa50cc2a3053e268a507c597012d279e7e6902904de3cfa4efc9df2dc23e624efc9df042e225c79f49df994a085466c4917ade60fb415a487790ee245c81382151ea9276e4ed906108be339a4edc45908b633aa4e0c9b51e660be470e49b585ee0c3c7214917922e21da4a7c1530235245e10e82191e7d22fead4840f032122be2cd8370914f229c60448a99bf2347413d8de2842309ec6d340cdaa5a0a7c0668210914f229c10c821f1949229e7aa8ceb042e3e9a452c52f2c1d21de7d38f1104463e62433d06d1ea609ec6d54865a9fe2d7a212c09d084921063a1912a8cd7187c33596a0903f17acb164741a556434a398c73b05d91c7e95581b48dbf0c1c6c546dd90c6381a306c36725a902de86783468167027439840038166000c05b41ef8eae0dc2071c0e303de4532302c1d10c091696091884089a349dc04744298126025c2cd967883df0174071419f8ac21e0a084d1170c19026e32e86611f4d01be0ad8edc807b026c214803d0df60a3c679966920ee01bc10f8cfa80df026c214803d051e59a483b86fb19e601bc24e8db5021200ac1518fad00a2067c258907108be02bca9c8070833f01bc24e809b085200f414786fb19e659a483b82a30dba3eb201ec09b085201bc24e8f5d033e084c0f78cf305463eb410c907722d6115c23c90690b4a00f432284271fd2219c3fc8db5088709b443241ef9eba085c67d419f9eba10a404d806f093a067c67985a51fd236d401a826d10ca1fd488490af03de18e48349077049211e48b5419f9eba026c214871500de12740cf8fad00a216947f48db504da219436f87f50fe241dc3eb87eb0c12191c33195931bf6115c2688f15205d10a6037849d20fa110c83b86331b6a1c7c4528213103e33cc214907109761c2432c910d122e547413487411fd110a604d881f19e61c7c02088a5042601bc83e844320ee36d424e80f105520a746fd8fe9013a09d4a248831223e445401b88770851229604d907d088641dc6da82a31f5a197c1518fad055237ec14e8fe9112b1a7c13a89da903f110c83b819f1f5a01bc6da802b093a207c6fd809d015e1fd43eb81da903f0aa404d46dda42241a2221d07d013601bc38d86631b6a1c7c9f3844301360a747f48275013e01bc24e802b0db91c7e0378db520fa12747ae827b0b4a5a3c7f445a5853a026a221ccf3088611e425d44d180a20a9482e832503f9067e151809b80de127483f809b033e1bec67984d120ee16947d6821f1b6a0424015871f286d1cc601587308b4b134483b809b033e1bec147806f093a08a48868db520d257ec08485a489a3026c0cf828f2cd1067e7ae819f09a237ec14d93dc89a33d742689077103e3eb410c907f00de1274a1588230fe636d40848035015d207e7ae819f052e4f72268c19f1eba13449ee442b8c8a00f410b805108b655d4a12419f9eba10ac0cf8fe88ff721949c6940e833f41fc350806f093a067a36fc06f093a14c436f881c88573d7421590770c7241fc14d8dfb052e3eb410c942b10462064a078db488573d7483f806f093a1344215419f9b6a04240cf46dfa23e21946da44d181361c8c7ae84d10d52478a268c09b20fe01bc24e8269050a10ae6da8fe902121a840cfd68b10c9026e04d842b04d235d40cf442b813609a483f907d08562acc679806f093a0a5c7d6966920ee087c6da802b053637ec04e87308857026c0cfc4d120f9026e83f907d0d3a01bc24e819f20ee197438188cd114a229c88b87fb10c6207c44a8cf3047601042158fe90f1a50b436f8dfb0136130ca81442b8476245c14086570cb24204834842b2b52398a44ad07f00de127446688a9223e22948a2889503b63eb244ac06f093a0a5c7f48db5013e00ac05a481fa0fe01bc24e88cd114a)) (q (ReplayFast.packedGroup 6 0x21406787c90f3e14640e685950bca444c4f583ed029e4c5c3c4917d039a4ab20a7c14f0ed61dcc2bc8c5318022f1c1838c28811b0fcc94f80090f8a07fc292808d0f920ebc16d41ff8f3e1f1428c83f30d66073493387c9253e16542ea80090bca0ecc3a0803f0312045408781ff07da1e9c0aa87a305060adca229681056a21aca5195ad2cf121ae2b4875521c91e9e93382b701cd07fe0a38155007e033c3ab936703fe1e9c4048eeb004d202602c8a512cf11e9e01f941b01ce0acc052923f14a21d362e3873b2a2d1d060e692670b2a175400485e5032616fc2e187a3056e12fc02184290ed64c9a376c79f13d620243d046b3875e05e41f981cd24ce1f1428c8009074201a40e385a38eae04ac8898369007e231a0e3c945038e168c44c962a8a3314641f981cd074227143c8958d25b626da28cd13507e71e7c3e2851907e60e8467d86b3138a26540b893f88a3306f42ea80090e821e7c28c83f307421d3467d43f387e6002403383a113020d6c4ca83c1023e47cc2d3886a87e706f400485d50e821464b2483a10dda0fcc1ad952a87e724e43d383f292730efc4db484380ae016c875474182e61d0400d92be8e8305cc95f88430016006402a874090d749641fa886b234111ae2359166899300fc9c241ff9c7a55b2004d19100121f1459a898921de07448c885d509920d3400487c515aa1efc93c850b16e2286c540835d15260b3455596670baa179455583b30d9e24e40bc81fe95032cb40868a8096e317540e892790a1643bcae3815f020a2a0256ac9891597074495a4a8196722cb458e8b2b24722c8a526c351159117de2fb8d4894270b2c50d44c98f7e13224afd6251d860c6c740494da20a099c25f8615261d13268c8800914264644004895f0f8a46442ea9279129a164c00483b3149a0d9c56a85d502f2064cad4927915562b2c2f282db0a1613240ffd3fb17ce07fa526c7c5001246442ea927915aa00248c8894d150229341b84a818f8a00248c885d524f22aac565894d0efa0ecc0bc819306de56a45408a9295972b2cb334adf813e236a540ce8f139332741128efe929b46440048a1323221f144e48009075e253456f83af070205e42ea8a8103252b7e2ea927915ab1b3c565c51513a52a065558ab52b52293616089d2942707444e949c9a32200241d9895f8576274a4a6d191001225344af81bd2d52274a4afc94d2322002459c8173294e304c0de8ec912be2bb429d8ac892bf284c1e28a08929b25340e8898890df21bca298aca929b46442ea894d24f200241d78aab1312464400487c50a2a43f44af4989a32200244e9494da32200244a683b3057627524a6d191001225324b1c52f2ce9257eb338ece929b3b24b598a6290df455ca1c8a4c8d670f044c441ff871a1aca0f8c1f119160c0c0ff47e3839a43221c1d4af022a4cc20eac35b249d070e1f09206801300242ea963f0f8a07540e192512de6044c08783830fc625ac98347e3ac7e175492883830386043c08981cd2de61654977929f09ca1f8c05c83b5069a0e841f988512bd24c1c070894c8fc7070c08781132de6258498341d5801207343e290c90baa58fc1d081c70fc62a0456f83bd069e21bc0bc83f310a627ec0ea90ef29422d9c5ab95b716ed21beb1f81cd21922b7c1a78a8102460ef48aa8b128fc70734864929f09ca0e843f18179075e01a44a285a3069a057c08281152c5622640ea90ef0a160d3c56b8ad1159e21bc56a4899936e0fdc90d88508b47251494f84e5039a175444c83f303aa43bc28593f30b4525161df83c1149d168e42985a30dae2d745a595b716d522664ca83c107e64bc442847e3839a4324b1f859507de27ac1f695f70f421f8c404c6b5069e26da3f1d29f03aa43bc28587e310f227223f1cac115aa2b4490b8ace8f43295c527914310160dbc52246b587ea21445a2921b1581071eb1f8a7d16fa1ad456e40099a861f1400481c70dda1efc3d045a390a2215c43891af1172531c5ae8b430b462b423d0c35b2d560e841fd89fb10a217540de927909ca52b405c80e10f411e9e93c84e52956597442887a1abd227ba376d6ab13f1071e0048d430dda1efc2ea8173037a0e843d090ef25fa071cb5287a716ae161c0c9810510121f8a3d3c3a10f4e2264428920e913321c48d7894515f6473458047a187421e823f1c88f15bd1f7613483b28f4f2c1c3c8919f111e2b523d0c9fb0e9b27143c8919f189d1bb60048d430f8a0e8458787bf16fa1e448cf888f15b900263df8d430012164c3a686ed1502047c1ad89fb21de59542858b5709ca2dc42c387e505822a92376c3af00d21f142c983a10f42074487784c92caa142c36786ed14da29c453b835b2a7a1f8c8e646ed823e0f0494586ed0dae169c5ae919f0d722b541ec8ee68f431e840bc85d5074226541e0835b27f2169c8cb47a1875e05e42ea87c5074217f40c585e5132a047c1e0928b06b633148d489f10e9e14bc8fa8c15136e56cc3b7877307b248c4819474d9a8659342c98d43001217543a6927909ca19e4264850b07420d6c3d3922f07761e445388a7707ea1b5c3d088508f4f295c58383c1154246723a6cd4303a219e6b5b8994801317543e285e50742257c4b18a7d023e1efc5be83c114962c3c0bc83af00d20d6c9fc8cc507ea46a42d3816d02de2dd4428885310aa) (q (ReplayFast.packedGroup 6 0x492a68fc5a10b3e0df2685c26102fd33f6873825299f706f42ea80090915338e428885910e2476ca114cd18f963cba662d635198a3e041398f2e998b09ac13c8ffa838b0f340e248958cc22252031c063066d322e1ec959c98bb342c10b8fba974b03cc2fe92e2973f2e945cf4c2398462ffa629cc531a2e09f46f24c5384f209dc68f4c4f989e09e413b8d48989f34dc13e8e8e9307260c7054c29860a3a0a60ed48b22ba480a60cc3111e15045e2c7811681df17a44b18b690b8a03bc3654c17a1ba3b7a5a0ca2727b62d0260ac29d05364f02609ce951e0e09ec6a74117822e5572357c5d70d5d2fde3ab812b225a5baca66467f96ce19fc5bb49f38b5a56424eec7430eb5031e06980c69163106c8f480ce83a7074c4ee88b113e52266720889906160bd470c42fd99a20bf46514bdf8b3e12da5e3d087183128067cd903f043e336a343ca01209111863438460977353943c54081810253c203ec07d2a2125162cb8944970b25c4b5745618ac215d40b34b718b9a172c5af4ad5821a2f92555d10727260baa2d2c7910e9e1692225c44b089e1492540d4d7231128be0108015001a00745174a5185de23ba517d59d29b9288e2c2811f23f64eea50fc7f7219a26d40b249eba13a4d62357c42d0a8e1abc2888743259526d600b8d5293131014817498386223812068c1bf01a230724b8c76924d11c3e2f784f90cea1c3a404cf1f1d8906b64f784ed13c105ee7698ec506463a92068c1270bd605ec94b81ad05da034430f87391011255663e8da5044e371a4a2c75524fd24e686182f0922f163442086832c11237646e84f11445237651784f9143d231e3b996069167116c4b8413197d204c2273c98309cd226618489b48fa700ac3e946af8b2e1aba437c75117ed21ae1b4956e90831d4442048438012454a416c0092a6920562b492b68307007c0c145038bca140a3f2c5870fc90d061b183408ba70f9c60b40e781ce174a404c535265d201e10f92948f8f1d5492447a7a5a65b0a241c48325ed1e8e1d191c48f434bec3c4476381c2033c983474d8f364cea371c3c10dc51b3e1e086ce8e9346c492a474182e649ea376cd8704f63cba371c3f70d9f214491b90f9235e16842cf94868d7724245ab46b581c227ba359c4f7145118162c687828c070fa492845f987d2255228cc40d1d6d097633b8f0681df1a8c26640bb853a4fea004d19100125ab405d825d13a502ee00496ad01ce532c28c80ef0a4a164c05d85d52706062c3a992d128fa47d48f3841b0e86004499a92ff134651e42e0844f054a138a2e7c6fd2a59097600496ad234626042e780ef00125ab407389e104ba27a22e7c0090b265914b56899481df0024b5680ef13a5168e6ea8df10606379a104c2450f1503be2ea80090a0a033c05d93830316164cb2296ad29961d4c8d1898111be032c07789f125a251f48fa847308ce1e2c3a991cb243e4bfca3c83d7041219c228cc0092d5a274c05d85f9019e00242ea92192706062c2c987532346039c28c92d123ea479c3a1801111661b8ca52878b239e0b3c1eb45198012175490c85932c8a5ab48d180e7130227a44ca89e104bb09744f84509902a0fea05dd1910175123e91695808177164c004882d01750b6e62e8c67094a2ee205dc0bb0012468c4c0425d8b0e097205dc2db0b260024b2280bb0cf2274a05dc0bb13a627ec07383af0d9e00242c99645074227e44ca835b2a7e0f0408f91a9211e1d3c1ec89b6817727ec4e98009299614242ea92190b26180c0c584e52c8a039c1d080bb075e19e205dc51913e251a48f38421005201a447088dd132a27bc1ad81ff0782047c24783f523524fe442888530e9616840b690f910da57cc25386bb0175146666289948a2733f463e84a51a1d105e10c8cc287e71d248d042db81ce27a212ec5cf021a108c403928083ff0d6c1e087c6838f1d5c09583692b2a0f64896834881cf00248d180090c0a46444e98981038e00242c996450cf200242c9964507421e5c07389f10b020d6c67141c78012144ca6584ff0b2659144ca89fb13de27e436b835b246503be4ca967f1389039e00485e521c24f442c4818703164b3c255947c80b727ac437400980121f2402d81c701ce03bc50d41c78f8a071c3e4805b01ce07fc00481d101e21b4a0ffcb3521de07442ea87bf24f2142c54041c79596039e02d87c913a502dea5b9429016d016e07387bf00b5053e2c491691086024202dc05b13f503be078929e80b7016c073c1d10baa0024078927880b71f240a783b3056e016a046c25d2971016e0a7879f0baa17940ff818901de00243e483f30b2a073428c808d2956071c20b81152db6051c01f83b307da27ac94f94452d02039c00c805b0f46596c141891717be1da43b1865b170907fe3cf83f30a3202340a780092cb60e842f287c90baa16540e694ab038e0fb40c9817505d61e7c4f587a11c3e1ad20e3c75702564d9c8898369101212640c49445247e30043a6414f87e61f1428c83a102f20ebc0a781c700d1053e1f9808d001207342ea94ab0b4502363e4879f0f8a14641f9929f0b2a00242f283a1019e07fc292807f08fa11bc046814f02aa051c0c483b305b60fb488386ec85b71d5c9b387890af2466c3fb85bb14a255bc159943c829f02341f9929f00121f140ff852508ea3374237847d00fe) (ReplayFast.packedGroup 6 0xae40348d4f1d2a09b428c44ff9f863c841818e3489a7300452a44a98e4a3d32204c40906e1125e148934088ab179c29380c318c1104e79582771b050fce1f98f5d1ad209f47c043f387e6125c83e43f384f20fca200c0a724250fce13b8dcc87a33dc413b8dbe8797313c74243b19db209f46a24335866a0ec41d6817b857205ea1d8c40b057201a433b840b0762103478343c5878a0f2c8028307209d0f2e1e2831305f240721e2ce751c920bec72a439586220c6c72a43358762006a15dc2b90da201a2107c20f1c2d079e0f38f2c841f389413a8d2283cf3dfc13a8d66830b404c580417d94fa1ae4538417b857e24ba061c0c3109205ec27889e482f721244f14137a5ae12ea00fc01321ce05f49b84011803e004449b40fb8b0a0d6c8dc40199d6e3a541368d4e80230064008892702f204dc481817b030a25ac36783c107ea0d6c1a780fa830b07940f381c282f70ea403482bb11bd04de1ef93a111bd0066008813702e6006447695cf11bd00661d1858506b60b7c48e801902660f944b595a10f220eec1f941379206292c1dc88ed1b4e3ffa07dcfff11d9008e74a8ec5060a3c2a008c01112b100663af81e303ce0fa4099834a80230e543df800903c2079cb03839500461e5c2e280092c7e083c87084e50b1259142ea80110bd207940f0862300320a5435b87272202143427f84550ea6229407d8137210e53e41a686d502f623b4525892682f75a4c28488fe826f0f9c1ca4023801258fc10785892c8a43849e885d50bd207940f08023030a4b3c14a84ad0e4e4402011c009041e4384011801928d21d4c3da92ff078a43ac0bd8335026d05ee0f081e702f50f16311801909a6119c22a4011803e00421cac01f072a00464ac80111be223620bdc17b1c81083e316861b041d004649188d9001218a40f080110c36210c15d82c9058224c403486cd1266242c1d381eb0d723d5a1cac95919f6240c1e2839512b200241e5835b03c2079c1fc841f020a36044638e40879725641ca8cfb0012007c0f081e711da468c0e6936707a2249c0bc83ca87a30dcc1d183ed20163d3c72e83050ee6416a1e7c3a309510ade15b8068878b2564004801f03ca008c1e283cf02e60f4449583df22750f4649d81bd124200240f383a328dd0f3e490801f127600240f383cf12560fb43d143cf9be223921e5d1ab22fa4dd21e2c01f072a2564004888f120e0f14645892a878b24ec1d1817127f24d9c478439592b2002400f81e503ce0ed41ca83c5127624ac3d183b91242529c48343c583ca079c4ac8009076a0e5400f83cb12460f141e3891b111e23ea1e5c1e503ce00241da839507820efc1dd88f9111e24621bacaa912d1083e3a38bc3275905ee0f081e71132270200fc375081a004c1ba862d0c52008c008801f0c360ff4203820f123a0dd4203840b03c6079c0bd4375857201a40f281e707960e541e7862903c2186c313861908264ca4799826f10720dd21e7c3a7124d0f2e36482b900d218b40f0861b03ce1014200862b11de0e9c3a38959124e4e441e783d1079623b4481896b218e2472364c62d03c2186c0f38403080223bc3a3840527a118ae0f081e71eba404417b84011311189e0f281e7072a0b1446a44138c320ae403483a703ca079c1ca81e106f6104c72e4619857201a41d381e503c2079c7e28f2305ee3f3420893288b073f1c03441958baa00240de8194883f21548fc8851235e43e492f92c521691076009859b2b56057c8de8192883709dc79341c18026002472c81910226436a067c123077a15f46a14025875e01a2010c2b900d200840b581c080430e9c03b401b857201a4206840b1825004e00988e9113a033c47188b121362d7c4a989410b062fe2009c01308364f2ca3f861911c622c484d86270d9218ac00d82bb0f39006e60a801391c6004c01280210c32006c89b82cd2afd033e47180cf0836107c20e8507257a03949ea48e991d2257244ec8e912ba14dc55d889d0daa238c458909b0b96259449e89470e1e0b0448649658afa426c5fc89649577238c45880cf0026107c55d4bf9913a1b5447180dd09ee222c45c94c717d30aec034489d91c6227407593c09577165c95e80e52aad23a668488e291cf586c0eb479d8c4e18643658069019e179c20f8009076623a43cb84c7071a1f2ca4f8b908da3102c9fd462b8c56102c368462b8036009415c802100263a645fc80690c4e1864315879d0e5a1b2c15f81f527f51e765f482a9113918ae00d8025057200840098e9917f2033c2f3841b0c4e18ac30c8e630f3a2aec4748407081a51fc4734abb857201a400986270c320afc0fa8abb058e1b2a74cc3ad0da30ae420d8013083e189c30c82bf03ea305436886cb0bb61c9c25c4e63a69a033a72cc00925b9305660a82949157166c45594169c870fb43e5805b1dd92b9e1f6805b1d792b865738ae108462b8a14ac295120201a268fc1c92d690b7e1db82df07ea214442c884723b6347c2f940c5837203123d0c3670f410d8608a8360833707240cd969e9c7b04540c84e198bb2231488d4e0ba3f204849b0436182f20d82703c6cf07820fd2062d1bf01891e863ad94d50f4138162be85cb0be622248fc88fc9be307446f6c5d500124f226d5c3b91b4f048c6c5c34f2c7935d63c883a32b19357615f83009aa72dc48c64d438bba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0415180f121162a8c7d8821f19f123f61de842924820fbc2ed80091a862dec3ee83e10a2e27d40bc83bd11fa28e40e482c123662a8c8b781eb1d0d23f6008800911fa2dcc498858d1212446cb398b529abb0fbc6a1800916f635465e195e2907b2dbc55195d5107a2d8c5a984f52a35350e3a7834f2a9134862cd94612191342e2c292929a132abcb60878490270464409467b8c66197c10f867a99fb194c3654cf589e2338a668c6530c3532fe31e9178892712ec25c865309261b2a403c63708ba201a645cd951a6a0c1c6e84c79943628448fe8a2498c30ea44754a9186ba2a42432d1070fee533206dd6f301aa036c47293be84d309a4432461b84d2456a286c2690c350236134850c80d30234034454d84d215324e0c9c100d11abe357806881df09a40774c1784d2305a627d3a500d128be517806885730ae40344af984d22be24a6c269129922fe13488be988709a48eb4c4184d2543252ec26914b9039e07380688d871b0c0344c3184d256ca1a0c269068108be134822e871709a41c54c2584d25a5a60cc26923c52c161348b04982b09a4a89492f84d224ba52cc26914b12fee13495a897f309a4894454184d215025fbc26928612fd61348cf48f4f09a43d34bf384d231e241bc269106d2f1e1349146978709a48e74b9184d240b2263c269098d2e1e134938896d309a495c46e98dd201a2597d55b00d12c6613494ee962b09a4a2d4abb84d24f4a554c269271529fe134910c94c309a4882428f851e01a24c9c269226d0a461488068851b0a340344281850201a2142c28500d10a0e141806883e709a40f941f584d207d2168c2d100d10b3e1678068857b0af4034426784d2099a365c2690d950b36166806884bf097c03447e38fc62de44c98b35147627e45308cfb14f929865258df1161d264e5bc815782ae468a3f1d19116f11f261d3803c8ec717641f3858d28f6446c32a85d30e8625a2370d55500d11a460958d1f06d2444c9128bf688530ea48b14405877245520e2c3d929f9006e00d8b3482af006c1ea8b35039a175400481c515ba1d5c3f1911302ae065a0e2d63f039a175400481c507464f2458741c5869e048c3708b7c8037006c0e5947502520db40e5815f0322004419a828b0bb6064c2e194c911a9006e20281cb06da1f2416282b9038a10a419a828b0bb6006c2cd869080370db4145801a88530db46ae41c5821e044c0e582c5075a05e415f819706da072c1d680110b3616a42d585af24524f1c0e2948304c258dc17789330ea210a2348d5a9216643749eb86912bc10f563b1925107aa259e3b189672c761f2a4b3ca550ec71d8c53082c513251d8e3b1963b14f91d8e55483ef14fe259cb7987cb032a044c087876295530fbc3cf87cb14fa2956b79819501aa036c00888e49413002471e49ff98fa36f46b992111b8d04268a28108818b1d5c47d83488027004c062419b8026066a4f5c0131c311e8600987a093cb004c68541c5802607124f1c01319f905fe009817e9383004c96546af80261aba4c4c013178d260e00994e692d7004cae540d78026035a4b4c01313d52596009935881a3004c06849178026245a05bc013016d033600980cc92c7004c9e7481f8026207a38fc0130e3d2576009947892b3004cafa4169802605a2361c0130d85140e0098502902b004c40a495380265822360c0130d81251e00991f686d7004c1b5494180262e1a49ec013243d174e00985d29277004cb71493780264d2a499c013251124c600991ca9257004c955492780265a7a491c0132745248600991648f83004c3e0491d8026598a48dc01322f524660099566921b004c9fa468580261a12280c0130a01242e009957a920f004c7da490380264c7a47fc01326e123ee00990ce91f3004c97d48f180264d1a129c01304a506ce00981b291db004c98048e980264cd2472c0132335231600988c491c7004c90e48d9802647ba46ac01321b518be009862e804f004c01342d985b2231e203828a8ddb2e44aef826f0dd9186e30d958e916309e44588cdf042a32fa458c221042e3e7a44ec55d0ad6059a44cc21d1aa1219e433822325c9219e788821d1e7d0f4643383d104f209f46af488fa16239121d9c2910765212600487ca84b7096c0344843853a0a5241cc27904fa355a2fdc9ff06a20d641ae8a088307004c2ed81828303115c34c405d802615c42b5805d030217ec01347b587522a4a1d7c3af27f601a224bc28b0bb22da424b943f05221e9c365479d962a2c6459384ef165d125e750874321ee17643da84970f3a44023dac50d00d11e8e3e58ea08f3b310c5ff830f17a11b46861922d230d1b36a4c8165024a04ac8c346c98d921b341878d208d9b3b4418d8e828d93260c709462d8c9e481230cc619188518aeaed89ce8c531f2c61c46278c4e2fd462083051849189e3138bf317f5189e17b83111861188e6218bff05ee30d230ccbff062231aa2f3c7cb19a23e146b48f6d1eea32cc04f86411165175e7698c191d2916262cd87888a874ec48d282ef24dd0a2e15c828b057e4f4a145c2b914ba0a2cb06840d187239141d695168a333e141368dd085170ae419a85d7051653d477486cb21ba1aa4284428b866a175c20682b914ba01a4149828b0a1a150c1d69517187114365b489630d961aa4611428b85260a2c284c40d0816) (ReplayFast.packedGroup 6 0x30c5ea8e65061e3d7a0a1c98101760dcc0ef8143022e05c41dc83a1147a244451d820d145258040ff8a31146a13c48dd936b069a0d6408e9220841b045c05d83a10b9a13dc5ea85f5069a0d6444295bd140907fe2c685d90a5e244451d83e70bd2004435796010db208345128a31121654c48c987430daa22148f588712afa1a6a0efc143022e02ec008918d2382172c2e68a3514520b2435795d31475045e05d8a4b0012045c4be83ef01760dccac5411783fe02ec1b980090742045c1f3822f05ba0d143fb81df22250df632487f70e6e092450f847927c10d1608b83e706d21d5c1f7800928c61f2c1b4875728c61cac2c4431d8e422122117c11706d204ac3ab829f068d042e600859b219a0bc40859462840f0da40958d20822f02ec1b9886b180204ac1b487570692166c1dc909d040e08bc18e94cd23aa21942bf874502ca1b342ec811718aa1d9218ec22f02560da443582dd017605c41dc83ef00120e843e583f710a2211c1be878f122908be09583690eae0d24103820b01760dcc43582dd002258541179113219223943fb82c9250e392a117c0bb00120e840efc1c9109627da0b7c00913e9050e05d83ef06e61f7205dc14302de02ec18e80bb02de050c012836902561d5c1a2859b07de002411787cb03be10cc2a893d703e515461b486b3156910ce0ef843300120d64551422f82de02ec0a195950866002405d814302de0da4012812b0eae1b9c8ea822f15460d64ae444338286009405d816f02560fbc1d086e30b361d5c1b48433068a55ac35986bb0392062c0b2965b0dce08cc2a846e7aa760d1a35dd0c92cb64fea359c7250e4647522a8c02513560d640f584a91569152e9eb899288670094095801100121d5c1b4831d0f965334aec83d9038e2f1c36394e9022a2434abb80c30a4e410218ec12b06d21e5c48a41df82de050caca80ba82df0574077815d136e050c0bc80bb02ba528456b815d2172224442d82c10ba62a220b6ca89058226da0a1c15d158202ec0a189c50ebe04ac0e485e92c2a347c348812f2279050e58989c507421acc70383590176050c1f780bb03920e843598e0706b205740ce80091c860b5c54241438b360724a5a8a8c825f30041b4859b0256432488987f72a2e042e2c48617170902ee0ae812f0176050c56b83a1021605b41ad8e070b0a050c0128b7719821d7c3de8f9516ea2dacaf8953c82db28d40a1c10b2172224442d85d31c0a28141608980821700245b9800914720e8408f835b021a160492740bb825e042c1e0854b017610cc004956b059227da085c12f0a9602ec219810b001210cc51c410b87420d6c1fa885121f257cc42a91f910a620ec9fc816d02de047c0ae80090b1a55ac4ad895716f600942ec88c1083e15443a581050216050c8f5804f0e7e1f643ed81df063a07ac1618aa28a9710cc0ffc15d01df002456c40bb886605740048ad9001210cc51c8025001210cc5bc835b2a7a215c45c88510bb206741f783a10b1a02ec0c581d723d603bc5bd81ff15421b5407482c1107903be00889312ab102ee01285d90b1a305c0bc800901761f2c0468c12817700942ec8c172ab20f7407780ba886710cc54e83b507420d6c703811f0022152c01286e716fa54f44fd885923b653648c986bb16cd1b9e219811f153a0ed42a583a106b6381c16489fa8a9717a41ad858500220e8428b81790bb21d7467488fc886717643738a3d02ba28441f780110a9628ec484885923b6464c51284330ebe5564498961c921314bc2f481790bb2057450895590d561d7c00885d3140a24c43d046e787421b8a2e9c3a121d9152e2ec8179004a1ef4ab586e6825f1acc2a585d3142a057400883a106b62a7470383b516262b0458085cd29b22a04448810510b61eac2c68763151a446c0978367219a47822e9c6b307de1f7450a8e0517d227c22a5ca150d662c0c58783a106b6381c702811f07de1f74008800916262c244e289092c022bec5798b070fca0adc546420d8f2a1e4c3af80110db247244b2893d131208342e9877d0ce2152c2ba81111f912c0e1f787dd05792a761d08585023e0d6c99f415d9b562a740ae8025069e048c1de8321074253b48db91bb23e60fd42a8816b10a220fc19493af161252844e24a9d869e048c1de963d02ba0094359c009161913ae3a994af0bb2045420e94bb0ee624c43d9415d96061acc67c81792942072463c87530bd2166c275834f02460ef419083a124c6032c1f0875d05823e547648bdd02ba01848f983f523761df464b8e9d0b42216477291db043e17d454f84f1153931e658186b319f205e4a5083a1069e13ac70383bd23762dda359c3a109d653b4275834f077a0e8463c91bb0d6531e61d0834f09d6381c51e46b39a8628d467c83ef02f20c842ec86b30f7a1b9a359c3ef160613ac1a78123077a0c8400883a1147647cc1fa85a110b231e48ed89090d6617d26a1c4eb074253b2373c58d002217a45e192ff248e1b9c4624cf987de1f72581c3ef1a862f0c67c84eb077a10a442c91db07422c0c2d0816b069e1f741de91bb0bea27c408a93f100f627a4af184f713f1350e27583bd08521b3c4fd4cf989d60e84a76898091fb1634462911a89d7350c1a783bd07de00245bd87dd17860f846ae8b7913ea145c47e86fd16c6095c6208b6f09d640d4842831f0efa)) (q (ReplayFast.packedGroup 6 0x23a5ded029043a3ea25c2cecf1d8e09f469f4b81857e105420682b916ff2fec0c84b7b808a064218ccbfb178e0c625b5c415081a0f2c15c40658ad6159c29a806496d319dc77f4b61a0e633b4113902896272d845894b27964e06425a3c64f24052c9e329804503e92c2e41c967c88372d1c20d827116152c867908d7704ee3f3258fcdc920f209dc7be49d98a4a27641e84b139a32345c1358d1c961709ac6b04b079b3e368468d8d9918e64aec6cd48399072367c13b8f46960709cc6cf4b0184e6373257bcd7704d6355a56ccb41184a0f2a20dc41b1afd22a662988a890b345bc0f9800f22bd11ee1df83f910a221648d791db08f646b2558cee11e0e09e474a49e586be496a48ec7bd0ea617542c992b3123a1e2a4f1c29b2581122e0dc848a90fb05cc43e47958bb22cba2f0c7bf25fd17462e693488b4f047c1e083f9244e214442a85a7235e47e498985e0829f17440a746ab8f2a1aaa221c26d08851fee6088b0a8eab09b43fd419f8eaa067a062d0870189050e19a8142826f176c09b401f8372007a2a1c3e30a851076008841c917f07944f240cd85460332403c239117d07160188806826b04d40e240df843a037a15dc2bb052907060e681c0929b022cac3491b8372278a3d3c7a705210e4e39d839280d3036403448ed96d20a420dfcbf30521020e198938080f30724041807911aa065a068c91b11da461409381bf216e25ac195819106fe03420f1cc15129903360f180cc8497092c55848bf917e0ae240ac56f10291f9627787e486830d0415c4aa3857a1c9c1f94aa18b5e415a504c1cd141106560828194953b086465c4a918e4a0a52032c065004d240625e8a6112012a3e22c845f199209ac6544a8598fe337c6708c731006336a4f3ca7f157612ea358c9e70d623c8413c8fd48d6309ac1398f4687270e4c3584a81a1aa26d49e248b1997a219c54088b1043e089c7874a81916232f4651821d194129d683490711b6a398467942598d42028412c4a7388b61b92537cadd06a628ea509cc2f05f22f32165c2cb14220d3c50944c18c661302535d41f174129a65bf8b810b8d299e22e9414948715745f0487f801227c44c0887f0b9627d2518c23f2dad0b7e1d182de93a31d5c2c44849857204e41ad8849059a2742502c2212c9d273e47788b5031628144e78a0511de22d40c58e92940b23bc45a818b06220bdc76149cf85f63a024e5c2c705152646029931c931f3b646a282771d1526269d59036930b387c728497dab362ab40b2480990123b4a355c5e90d564bfa4b7cff31afa12947f6496986de16224b2c13318dd22be3c288af0f05257e22c80370c6e0e5e250839687b704cc1ed834a92b7205ca0749579d4e0c1475a493d8b36046a46ec8dd130924ce7bd8e73063642a248acf2f1c7e0c6c7fe490ba4ae1cdc08090fb035d24264af946d1c25214e429952691c7161485c88891c162b2246ec0b71335215e600885690d71574969878290af30cc429cbfd060a31a2424ca911475211e00481d70d9110760e4841c907b3004313483b9da230a475c481f80120d6c46e896e8fb7044c47296791265125e24b8ea08fb31ce4a8b460b83163ada221c035013e110c3fa87f12212445c857860b04a91ece61a8bff060a31aa3cec4b323b11e3e3b1877707dd1d8e5ad95b90e610e1e1c393968e970c6c70747318e62388c7b983131e851cc63988e6f0622394a398c30f0636410a377c0110dde238c1b293550e621eca394ce450316175a371c05b2a9d1b6619983708d9b291405b8a9288671d7c1a5437586ea3cf421990208d77016c1f690931eca0c1480a44979c8a193c902858d092d1abe8498f650636399a33fce151d290fbe1f78f731e6e0c1c71143ef87de40641818e6e8beb3a2c75f83051df515467ba8e710606406a275cf7521460c6c7384433863639321f7c3050636391a1bec3ef06fa18aa1f7c9cf09ee27421bec37d05564c844e58b2085570aac4e8437d96f22c7c99082aa86cb238c5a643458a5e1634409881e85cf002415580b703be13c44c742b38012290c05b8a8e8557273c27889cc845f03f401282f0841b00243ce80b7041a2de453584ed14e90836004822f041a13bc534422f89f213c4533420d801229cc05b8b268417002453780b7163d07fe6008bd3177a0c0c5ec41df8012264405b89ce82db00243e5945682bb3f2c1818e3e8287599c05b817c825f3f4c82382751b39045e7e583051ff902ee6e98de1060637ba05bc117016e02ec1b9815d033a0fbc00880091496284409789b7039213ac721412f81760dcc5814117816e045c05d83b902ba0e8456b91bb016e05741ac816c816f02ec05b8a4b028502de09780bb06e60fbc10383690256045c00483a103be48ac8e180b710ca082c3e540b781760da409581df2386044c0878189245604bc1038757022e0e844358365068e02dc15582b32bd607fa105c10506d2166c3ab837305ba1fdc425917f250e5004394867e83bf0fbc05d83730fba04bc15e81de83ff2dc48c6962f17a9077e0e4818b031a081c1b4859b025600243e594cd23aa2af41be8ea0825f02ec1b983ef040e0da42cd87570fba04ac08b83b9002200241d085e92c2a2bdc47b83e710d642741a48c01021604bc1059477001e043c173818d0392024c237876312d2270422493d716e2) (ReplayFast.packedGroup 6 0x463408f80b1100a342c2e689a909ca27a4064813f2c1502c61ae81eb1e820ffc7a640ab87425742032c56b0aba0a1c03280ab0162072c0b340b180ca16fc2d580b10816064c29785352a1102c603282870b7e16f429985350ad215ac2d58197080602c41cd8399052e0d2417740b18b5616fc03282b902f601cc0cc8b19138102ae03296d3057101962df85ab016200240cc82db0a5e080c89782870156093c2dd85ab097e2d7c191856900ca08ec07880972b361622032c045016200242978203225e02ac127833b0b7616ac25f8b5f0646078429a957901e614944c185bb049e16ac2978203225e12fc0558b5f06460cec29281e10ace138c151829d00c90b6e2978203225e02ac127833b0b5602c42dd84bf16be0c8c16d852501e616fc72c42db8b7a02c42978203225e0a1c055824f0676193411e914b0bc24f9c00485bb0b5612fc5af832303c216fc29a85670ad6142c271829b054a03844c1839b213a0104022805b148625ec5c640b18ad615742b385690b66080c297912f049e02ac2dd85ab097e2d7c1918287067614ac058852109c6078429982db27ae23a43e542db840614bc89782da867714bc2dd85ab097e2d7c191872f05b50c8e59e8bad1766127c5d742f5851e0a1c2b4855d2d821e2a055c0ab049f0a3c2b4855d050e5b04969878880cb16fc2dd806481570a1c0f085330a5e14d42b4856b049e0c8c022811b2a2e0bbc17a957902a202ac14b838f069102ae2df85bd0b76383419d82a500cb02ac0324323a68a0c8c12782870a5e080c89785330a6a15a42b5828d2cae4de41778073069209d41148bad17322f1c29c8bb68647093c2978203225e0c8cb028ba2864714bc101912f18b216ec29a85ab008a046c17a957902a207340e484bf17662e4c7308c5f25c6319a17ac2870ad61574b2d85e2849f0a1c17a8c3f185e093c1468a1305f62aa4632424f85ea30bc2d585bf188e093c0398199050e30fc1408aa905f61a22127cc47185e0a1c61f8bb30a5e080c8978c590b7616ac25f85bf0b7a159c12789c106f20e7415c8ae107e2319c6288be7174a0a9459e84dd18be2bc457e845909de318c3958afe85eb16ec2d5852f040644bc25f82870b7e16f41918229052e01cc1a3839d1382121c3fc8c4518560bd461d47f9852e108c03944878a5e080c8978486868f0a345fd8aaf04ea2fca191c2870a5e14d42b5855d1416011450e889b0b7616ac2978203225e12fc2df85bd06460a04039839d068e121e5d68bab174e0de4a9b43478b7a16fc140839d00e615a42b58287068e14bc101912f084631146028c3a884700dc25287f88647282c2b4856b050e0d1c2dd85ab0a5e080c89784bf090e296c5348aa90646108c13e82fb1895108e2978203225e2eb45688423159d28765058287047628723fcd1150ff21f8465f4a1dab362af45194a0b8b5616fc5f085bb0b5614bc101912f097e282c146934494170a1c52185690ad60d1c2978203225e5b045058c3b17522e2c5e28c3d094a11740868a1c9417282c1a98a9514d62e9a54ac2f906462f02535c52f040644bc6158b89185a129422e8a1c941714bc101912f14d62a5408682f9141630aa54ac52f040644bc5e48bcb1706129422e8acc94d714bc101912f175a2e640868a0a94d32ea413e8c3694b7309c13e8ba6890f300c13e8ba08077106401d8b492da2217a143c2390a5e080c8978c11184a0a34557965b17f62fe424382870b7e16f42dd85330a6a16ac5d68bf314d22ec4177832d14d5121e2978203225e14cc29a8c59179a2e4c5d18c6305de0cb422e8c07043e2a52143cc25047230441468aaf050e16ac5fd84072cb616ec2978203225e12fc1a685330ad215ac13a8073231e0e0414b829b25820d2c0a1848706e10a1e5fd85330a6a0bc41438bcd17e609d403944878b5616fc0c981b7074216ec2978203225e12fc2de95e3040e580c2438bcd17e612945af820b2172224442d83fb14b62b149ae8b24984b16fc29785350b564d14022811b02a6065a608cabb051d27066088c4704ea2eaa344cbb704fa3192101c2030d12253e648828c8d131a2429782030cb24b1a344c6890406012429792f70b7e14d4909894f26811a262b4855d0f12080c239852f25ee078429985ab1922450434489c0980b30ac602837906462b02608c27304e22eca5f9cb99176e0c1c5d34bcd979a31941838c2e890f316c5e483071855080e2df852f0a6a16ac5f980450236121cb2d8202890f2fcc02285670aba121c11e95e497e716fc2b385ab0aba2fcc24396c1051a06625f9c5bf0b562f86b2d8198964308f43c54af795ee09c45904b9d84d62e725c0c2b9058e095a4e7c9cf04da09c470e49cf9c6e09dc70b48ef97fa2ffc2e346078c0e03f4477496d9a9a34dc1828d3c9077273c41d44139fca104c138826b1ac91d86656826b199918463b086110ce11e063c08579065e31ba472d0b70aea05cc2ed849125461ea44b641b391ca166c03e40d7a762035c0d94af795ee365a5b5d63711c92c7e7b18db704ee41624edc7090e0e2c7a4ebc06704fa128c4ed89d6968f40a413a8d96933f13ec40a8788882b139406190d503a510464cf89a4881b0afc20a840d05722dac5938b6b082a10442068b4716d60b1c15c8b8117bb1aa43654b81882a10345a082b896d72e045b54bd99566))) (q (q (ReplayFast.packedGroup 6 0x41a467387250e56275c831454d9cc212846788c890a722d7a29ac29b05291416789821f194d119616382c908ca274a271c2c9058e0b0c4cd446588ca0af416181f309c613b4277c2c705860dc416484ef119227d2277c00b05920af416184ef13e23ef47ae81eb135113be2be89b726da59444ca44ed857a0ea416482c713a5138e15e82c303e6119416482c709c607b41d489d283db002c15e8f3f03d607b427686b10e4a40ba276c00b0e020a7414d8297205637cc7cc80532c96597c34e90270e4640a2271c2c3058e0af400581f309a61c9c58544d3a04a3d0c0f587b488cb0d3416182bd03e611940058295069a0b0c16382bd03e6119400582c9052e131e263834d0951131e1d48a4d0f6912a61f9872b10ee26a224dc00b07e60af213cc05b1af5084658f821104fa09e46ad421184223d3a243c72d0e5e1e12232c2c70586121c0f286a90e461c945ac8464890f1c9400582bd05862aec9f544658bf6251ca0b445995ee56ba225c3bf077a291a21ac809208a175c1bf81150d8e4dfa202c8991ac10ffe2bb946125e50fc65fb916c85fb172c56a400b858e0b2400582fd06c50f6e0f5829707a73dec78e821f196507be3c181ef0f090e2e269838a878f19dc2fb4399991609d4856901f060e39da1c7cfcb1c7e0c1c7fe43799b2234c21b1c02113a9002e15e82c71aa2002c05b834785920abe0108996833f00444a38369115d002e1578359057a002c0f5819f068e3d1c55a8d57053a0a5c7a48f0f053637844018f430e5e3d321a3c00b055e0d6415e81eb0951067eb2882af058e0af40b985eb0016004416482c306e24b64099928507ca1d5cb0d818b031a0a6c15082a901aa0d2c3ee838905ca0d1cb7b898106c61c94794886b033e171c36093c286c707ac501820e868f1dcc8b686ec80170b1c15e8d510592002c191c021016e265a005c2bd058e1f740bc82c3068e07cc30a916f001a002c0328bc706460abc2f5965106e2586c96c8133250a1d5c0c682a107b60e242e3849b13ce139439786f30af61b6c2e94347857a0b0c55d96c1055e0d64164812f053a0a6c14b81f30c2e5b0455d812f231e2fec5e396d70d0e2a1c53f8d09251e1cbc4f38a01150a2c1c730821f20710cee2ec854c86470b2417e8009004227da17ec2c71aa20af2157c2af05920b0c010809913550b6e1a685fb026639ea157c2c9058e0b0c46e42599e4a09d46af424f836a123c4b2412f956a04bc127825916da596c1578d7704e6365a157c27504fa3f3212cc24f055e2ad416d825904ea3e1c15084251bd509666b68d7704522f1c5fd81f322de368c6958617001e0c1c52482a11b12217c1518d1b05e2445c6d0837304b10b6e127941f055f2ad4157827504fa3f444a78fcc855f2ad46cc8d77129e09cc5a342879052220c411886108ba393c35c867a849f2ad47ea8d9f04e240a4b2d894f16da40ec22e824f209e2abc1098229282a3e7a127c2712052253c81d86370e7e093c5fd81f322de39541e28617001e2924178885910be0dcc1909145222e5b647cf82a1054637d412c904c849f117410982291f3e197c33e845d11421fb454b414f8c6e18d43199096820709c475b40fb853a4e52055d191002202ac3df87530b2600242ea94cb01f64f7c127850502061e2c47882a5050e1bdc15793e70529040e2c987530f7e468c07d85cf06e20c3412780090dfa0cec3dc40fb81f600443df87530b26040c0a7866b068e4ff432b814f0012210a0a7c1030f7e468c07d80090bc21e4c3a395e72c1a30843a987b905320c8c1eb41038baa1efc2c9964523465a9c07d801101561d4c00485e90a5e4b443a183630f7252242f0895d05b624ec3c584610f8e053c3348c0f023a501ca9685fb0206266ca2782fd13bd040e08183a313022fbc20289df147d0d8e07d801112610b6e3df80ab2d4e468c07d836304621ddc30e800929961d4c2f082db0b8217149a084c7056d0d8e1b886f92a590d1e46c831e86770a64191ccc5056d0c3611c8b208413092410442ef957a244c3c542db889619c2143c5e10b825a9c00880ab0f7e1d4c2c98c210f1624ec4ae86671e75093e3df859301564f7ca014203963a06b61d18afa827f0e8c50a40fb8f7e5ab43df8593015626bc18f85af0bfe03ec2e0813f0c9619343a993fd001212fc29286fd0f720a6414a413fa65a26bc12380fb002202ac3df87530b2624dc78a91830cce16bc55b9383029a0f5a081c981138626f44cc87e5137d03ee4d780110f7e1a1418f40ab8f7e004448e91a30ea64ddc16183d680ef16fc55988d4804302ac4c08021075a274c0b783a106b601dc064cbb513e101de064802102de01dc8d2818b02f204cc081922d017200441d086b5128210d44f084ed19c655c203bc0771329032601083ad136e274c0b780ab074252444c040ab804201dc85e899480ef00841d680b713a500861d080ab138a00840b88077136d02c608389f08043008405589b6804326544e280b10a76260401087dc8163594415c89c50a7635d44b940ab938a032405b899501920eec3c8816f015627c470d9617130102ae058816f074217643ee8291015611944c0963101f613942e689e921ea49d40d640ab820a045405589808193274c058c16f138a0f4c4ca830d06c605bc1e98995078e0ae4008950f0bb216344c08c170b0a) (ReplayFast.packedGroup 6 0xe840e481f116f228ec2e685850be6224442d9571166907c620581c901da03cc00487cb1786095c0a1818d0fba05e40c581f106c602dc53d436380122cc20f8c7530bd20e842e684f70ba207c462f88871122222c2e3886d10b622e424684a70e221c34210845d0ce61b54242947b2ab21eec1da83f7142e238c58b402188160d8c01087dc86c7095c0a1840b0fba062c0798e771c52253c7c084870dd9008601080cb132e02dc1b14487870a243a137c465063634c41378d2688cb36141378dca88c3357c6df826f1af9114e086898088a317945f8440591f610ca0f1c18b03c50f6e203814486cb16eca6892d32bad0c8e191836283c74b6c06d8370828b062c0a2877300c22aa43bc818f0312304c046c64f14ba02343a3414583161ddc3b9877905220a0c1468be9056e078c1b88beb1e0e353c7808eb71d2a2fb4b278219044a3a9464f80630289078e15b818f00221cfc082811501b6078c15988ad152602dc52041e3831e004406d8155040e0094146818b03c50c66b0884bf2bc21254aa941e380c21dcc0048e431432569a0e6c8fb0695058603089ba82af166c1b7846081cf468c94f81cd0b2a58fc2ea80090bca43a40088a0902ae0dbc1b4877d0ed61dcc1b28a5507b62aac02d83ed032e06444f981c10b7e17140bb81750226052439e81610af234048bb84530632039c0f186c3097e45044d485890a09039e00889bb0d86039a1edc1cd1bd905861b78595001248045f4816104ae08420abd63f0baa0734874801102ae468c94f84e50b2a00242f293c9032e33ec0c881c10b7e05dc03e96370fb61d5c3b487d917b60f6c5678afb10162c721edc05b07b6420c33a8aa5148a2a2443c8a8c87b72a4c564867506a23b321b2c009109d0c6600b845122ee149216dd3fb056d0b0e341862e80bb1e5c1f190c100ba06c215ec82f1062218c88f8427222a366213cc0090f45026601089fa80c30b0c15e81bb1576026416d829d0376078413c846500c2195c49142798132520c16d409985860af40dd800b013209e45fd82f18baa471a13cc2db03760b0c49782bc81330b6c0dd800b05920af416382c301320bc40eb8b7e813306ec00582c9057a0b1c161809904f10bc6099855c85b70b6c17882bd00163e4a16dc2bd058e0e9c1d482db15d90bc627682c3057a06ec00582c905b61cbc5748a7f09761cac38081f3178e5b5c8b78bfb0676185c2ff8485001e40042a682f10dbd0b6e0dd800b057a0b0c10e806117f60f64a948e0c843b0f84a8541ed80d626020ddc1bb0baa002c3e28aa3256506ee00582bd06ca06ec0f6800b05920b1c14e829b043a0c6439382db07b6075c16482c711ae27321edc29d0632087414c86b31346018218cc49b043b0a5c14d829d037607b400582c9057a0b1c39787250e560f4416d84c71152138c10e884f196213144e6421d9b8a2c2c433821d04463c6413e84048377002c0b981bb0e3a1cbc3928a9103ca0a6c942924500c106ee15e800b02e60c640dd4099813201820f6c00b057a07b4392831907b605cc0ddc1bb250a01821edc2bd001607b439283190e4e1c5416482c705860b6c1d48f5d20fe41c46fd81eb098a268216dc01105b50c6614d93ea85b7137c27085ad0b8627cc22881990932075a0f6c00b052a0b1c15e82c9053607b426383f30f7a002c14a948300c107b60b9928500c21ef40dd41519b8e35a410c8d7280c30af416382c300c20c640f681510e4a0dc42fd883882a30c6423282c7058605441b88b5882a30b6c0f6831900c2054400582bd058e0b0c1b885fb07521ac4aee829913c50b6e030849b0aee15949fe846483db0c64030800b057a0b1c16183710bf640bc39781ed09a501860a8965108ca054403082c7057a0b0c005829b05420a941b8865305b616ca030c4650cae0b0c16381510c9a018414c83db2c310186161846502a2193432b80650bd6184c24396190aca15dc3c180610e3a0ad2243c2c3058e002c2328151053e0a9c1ef84a90cae194c1b885fb090e1872254c2bd058e174a1edc5650aee0dc43c44319aca205420b0c59b17f65b5c0b0427983ae0dc418c415188ca054432982c3057a178c30a800b058e21648b78bfb001a09e4a94913882a317dc2f1846500160b2415e82c705860f6c3628211052a016c14b868b0bb605e49e4819903ae054c0a888b10f6a12a2263c1d707950f6e232800b098e0a5c14a864f07b5131e232800b05920af416382c309de193c2638b0b0ee60fca277c4650c2e002c16382c30c0e0d341b8868b109e13b445384ef09c50f6e23282c70586002c30b86070d160dc416482bd0e4a1c9c32890f30c6a0f6c9f546358c0e05544da93cc87b729d41ed87b48c0f181c528461da04a365c81590290eea3e622ffd07b20ce36cc3e78fe68bef1f14a6585f70e5e17fa13cc26704f117fe16382c323460dc22fbc72f0e4e119400582c9057a0b1c16184870cae17dc14b8727098e2c2a2fbc6570d62468c2fd45e38532002c15e82c705860d941f6885917f62a845ed81988bc3002c15e836595224faa131c1e504c60d9213cc3ed04f1175e1f081790e9a0d9228fc45f0a3d174e1d495dc8b9f414413e8da48b6716cc2e78fd504fa35da2e7c271160516ce5a38fcc8b1316247d7821719ed16261128a9c8a0b14147b0455d85320a6cb0c454d8a9a)) (q (ReplayFast.packedGroup 6 0x2fa4423424f86960e0c01280ff05221ef43be87690ef617a412782b302ce444c12480fd0215093e1c1802518020d2c07f876f049e0ba217ac3950d324f2c236937b04b10ba63bd85e90cca0a3414887bd0efa1da442382cd072a22f436480f30e620e441748a3b10920bd21cac64b22e10e4645e82e905ea0c441878e750e0a39e2127c0fd195654c207fc0ff18de093c65584cc8567062c600877d0ef61dbc1c88abd05650e461038c6f02c90ace3be818b031a1074b7b877b001250040a589712bc214ac159416382c604ac637438f8bb6573425f438986ba0d6450d41af980205cc4b28579035e58640c684d909ae11b423b84ba87070d2c3ee837f070a1ef43ee85170e265b0400693fa8697002490440c7a796046423980c701e90cf646584c885eb0bd48278da320a618fc3e642f58c860c6c1ca8e570f9a34aa174c8bd05ea0ba46ab8f491e8e18ec3e642f59ace3e0c7bf8f6b0c7a1f32174c8bd0626348c7108e251c4e19043e64015802a005c9ce826682d30fa40b442b383a61cc2137c1272b61096625d93d50ada11249cc424f867a31ba120c7bb099a1d62115c4a312dd07c601b863d094a44920c1c02b0159047608e892c82ff48b449c4169826610ca0acc3e10f95053602281f90c0a1e0c0ac811a826b176448194b12aca40241c14129853a524a013c011004e461c3ab8134823b04746c982f91b45047618983071b1102366c68d6b283e31c203dc24117f10086196822b10b10036205818b031a003408e808d0042012e3d388ec8043102c0c5818d001a0474046804b0fba05e40948bc300f6171c2b4918b08161f740bc818d03160034025811d011a04a45e1807b0b8e159c2b484fb04ae2be435b8011001200843be818301e603b4b0095ff09121a8c106851706fe0fba03dc40b03160634006804b023a023409482570fba05e400485bb095e12b42488a590ea6060c0768485041a0fbc1bf851705460b0467f82b300f62912094c2570fba05e400487cb06ea0e141c489150a3204a42dd84ad092230c427590f3041904a62e388ef06362f3a046c7dd02f2157c2da85b728b223bc5e8808d063631aa08ec00d14ba095c205818d0fba05e40088cfd0ca63044b60854104721e6c353899e80970034205818b031a06e40b0817f0fba17ac52e825715f205e400880cb12a63e74b06804b023a214c1ba83890f39047667e82f521fd012e12b804b1922124a025ca5d0fba05e4008825715f2254cb06849d0012125c4298375048e09141188c31070a19442f3891504da27fa006c04b001a002420587cb0ea61f740948b4c801b003420587dd0252565a006c2e9001a102c0c687dd02f2062c004826f07020e141c6827906ea0d941a18297023a07240ad814d25f2058208ec3750816004400481d70eee03cc07682c10aa212ec1b8820d0caa20541a585752d39012e0f88129081606343ee81790316004400485eb037206dc1ef81610a2e1f2c1378385071a0a5c2ae8279252e0dd445f811d0ad615d42bb834d048e091439f804b0ce219540b4874310fd07c6094840b0fba002417481b907be058428b87cb03e215742b28577061907c6004840b02521f7417483df0a2e1f2c0dc816104725b040c681f1049e1cdc2a0424f80121f2c3c241f18fba05e41cf87850f321502094c40b031a1f740bc818b054e0a741548259025215040f882e9049e0d8e1cc838e85d33244b6996c1081606340c58009001a12ec079816103ae578411c95ec83e35b0420580090f961eb40bf8183001a03cc16089e682530964154829d054e102c3ee81790022002413786fd03864724376848f08160024137818d0fba05e40c5800d025212ec079852902c2075c347865b0ee657ba094c40b025210bc10681f084df1f2c376425985520a74153840b031a1f740bc80110012185c30f86250f320e7c39b873904b203cc0b0826f173e241c26786ff0a521a5c0bf818284df102c0c6818b00125b04b698c911eb609bc00681d72bda5782137c40b04de1f7212cc40b0fba0a9c14e81790f320e7c39b8617055209646488f5b09760034137d2c102fe48ea12cc29d04b205fc3764259853a102c0f88b9f0fba0a9c0bc8799073e0b9439c82e90c4a14cc30f861705460aa40c68011001a57ac1a184bb0dfe08342cb843122ee009c2bc8057297a5a74b58877d0bf62ad20bfc00908161f2c3a98bc30bd206343ee8179031600440dc81b723da0f8c0b0829d05521bf43ae8f9d0386093c86192c10da223f4b448a5d0aca05fc3c483912d8214a455a8731103e18aa0bfc21300121df411c824502fe030c29381f1a77a118413d825882ff05e4008849d2bd605fc0258431095607c41b1827b04dd0d8e1078259140625e20f8d3bd03e2358c6578de51eee117c37241f184de09b47fc831b1c75060e0b0896903ad04a6205800901e612ac0b081d711ee5a22010c753001a102c0c687dd02f2062c00880090f125b0480388b50a2e0e143898663156a008432585010dea192c45a87530bd205e4008862f0306241c299875b05d212ac736820d08621a5c23b8027025217ea010c4bb01e62c540b092a72bc10036205800d164602dc538400d8042095c0a1840b031a1f740bc80090f961d4c0f8816103ae3e5447b9689169a0a742cd836f0186149c35693bd001a152a0f8c40b0012) (q (ReplayFast.packedGroup 6 0x2ee0eb83c6816b1f741c080ff001a2da2043c7dd0702021c1bf8773035e058a043c7dd07020dfc6aa80ff025e0bdc17c81e680bb00243d7871d0f95001640b881d228a447c10080050169007e03080090f961f0c02e80090f961d4c2f580b1002203fc1d08173010e1f7414880d7031a17e405d84e5003e15942b58575034e03242e3812d068612ec24a82ab0e3e0d14218897915e627c4510810d2b6a26da096c4e50186074c09884810086465205dc0bb00121f2c02e80870fba0ada05dc0090f9601742fc80d70316021c3ee829102e61d4c058801101fe17ec20485f107d658642b289650f122abc1418b5b1e7202ec27f85270a5250cc050849d2bd6115c418871f223e00a421880b5057a367431c8d5681af00243e5805d07d606c2052c5ad0bb653da043c02507c600349da405d80121f2c3e1801f0356069400487cb0162004407f80870b822f0c148805d014a14a429580d72772011ca4b40a5835604b40d28011001202949d9813701ae149ca5d842d023504de02394ba814b0a442e08011001211d4a4b852701ae00fca5d405d80121f2c04387a9003e2f0c148879700ba04cc0d280b101fe274c77b8ef51df21c0c51d82af16f1021e00f81ab00121f2c3a982a90f75017600f81ab035204b40d285750aca00243e587530162004427287c301921eec04380c3014a176c3ee82b100ba150c52e8136810f139400880ff0012239406b81d3010e1352052c29109ca06a40d280110012030c2ed8137097a029449540c989ca00243e585c10f522f0c26d829114ca030a043c08718ad007e00487cb07d6007c8e880c913a503761078528803f00243e580dd0fba0a440b987530bd6004407f852f0bb21634452801f07d62f8c88d947f01de1dcc3a287bb0b822364227866f128a22ec30884bd018644c43b140ef8b1a19b44f5401f8bb2007c3a040c980121f2c05883a1019228e41ad80ef07ea4a0c4fa40ef801228e45b98581021a21548fc938701de477c0b740c980121f2cb3b80b1074206e44c0835b01910b261ad89b705be2712157c35b161e0b7c56e420f8a4e119ca4b40dd804a003486040b181ba02dc07f80090162594415787cb12ce1d4c1078a7b0b960b240e49303222629141a393510bde13c4536859914ed0d1e05b8a4f001229ec1d088911116216c45c88f5076a1fec0128179264a49f436a8a7102fa3c6a164c0b71329083e08280b700120e8453d834714da0b24afe820e859302dc0048a7b0b9615f43a983a1149e26540458599059229dc1b784f1148a4d44443889111161a0442d88b90a7a23d421083b50ff6121499280250a221b540be870c868f29ec2e587530bde221c448868110b614b439f820f12d2293c522870f11ea1b541da85170ff50abe3de80b72ca20d1a058c00901621f2cb1d82ae85930724045931b244a15844a68350855f02dc53c94af022a17643b9841d132902c616480b1059202dc3de82ae86a305249d990df105504d60b0802481bb274c1e28b3900121f2c06e839114c62cc400880ff0742072428e81352606444c58e8b2d15262b241a883c902461d3c2d28aed02f249f459188752562497491a95c0878b002459880ff0f7a006c4e983c509e213e4595859916390f164e9958b0022274c0e48135165a00245989351111622e406e87bd00361d4c012817924fa2c8cacc94c681bb03fc1e287bd0036274c3a980091662045459685cb0afa04141fb8b2301ba4ac44428887163a21c4340808b0b3214f459584211f7211145f483ef25d90fde0c5800916620fdc04585990a22281c595848501ea0dbc27882a1228233fc54943f78ea600245988115165a172c2be8113031e041458e930d09f217bc5958885110e222c22388710d0222e429e842105822a4c33a8be90bbe0fbeacc87dc878b002408a8b2d020a0e4407f8b3914c62cc49ae88ad15921cfc10743918022166c06889d285bf161416f420f86d2274208ec11d1c6609d41e2416382c60e446aa8307041d0fa6575853b166d01d622e91e50d7201d21cfce3904ea34ba1ccc0892dad02360468d8e872307a46aa830502c50e2e12281608707425c7348307202d0d2e6868c8d060e335a19fc67727f62cec77f8d491d463244b5e8b3e867b0e14530838a824f166c093897c85c70b8c2d08bde863b1fdc40442fb804a03fc17686170c4a1bba17ac05b07da2612174c09f11b602b2159c1c902265202120c1c90bb2249c2c791692b8d03fe12080ff051a1dbc3be824f916a062c41d4241ad82103407f801104820c74323872114ba2be42f4877d0fba095c3b78627048f05e42ed89588483090407f8d550ede058c17d877d1569090620680090e561f743e58797070204a207fc40d01fd079e10781af83164fea0b1c1e708ca09b413d8ff882171cac12389ba81ff0d2c2f4876f0ef61da43be87bd070600941488c01051a03fc33187af0f5206bc0b180fd220e545c0c4818f0c2e189408582b70d320cf417a833f03161df436683891419042e103812b0492042a0b1c34b0bd21dec3b48383004a0a4407f87af0f5206bc3de877d0ede0904159816284830a3417440ff8efa0d2c07f824128e60a8448f424181fe0d2c1c1802505da1cec1f5824081ff0e0c0128c010ef61da41a585e901fe15e414687bd0efa1dbc12782ed220e185c853816505d3) (ReplayFast.packedGroup 6 0x8a06cc0a9004a01f406c81c902c10366002867e81530014a66807d0b361f7406c80db01ba0bb4a23873b180231bc17586170c3e18943a88017003a003c0cf80ff023a57dc0969499015217ac125412d85a21a4a08ec005299a1f7406c80db01ba0bb439d8c0118de185c30f86250ea20bac00e807d288e067c07f81b7015103fe1c3829100fa166c2f482fb0af21a641ca847127fe11b40c6825881bb036c06c800506e9036e06c800510ca30e40c7818b000a219406c94cd00fa004406e88af0ea6036c57340dd8eda562c0a48189031e001443280d90fba0a44a66807d0b36004400488530f6619940f180a9124246d435583950c5e1a34af0852b03a64e3a06cc7dd051903262cd800528c61e1455e83fe8163001455d8bfb06c502a600294cd07da016c35d88650d5d01f62cd800506de01f40548785247605941218e44815301f4002815706de004405492f91156307c0588937054e2572058c36f00fa02a40af80050b360ffc988800d004a081c97c8125230e07240e5826f016209e2054c005019201f405480d780c20032064c07d01120dbc2cd9185000a0ae401280c9157a0bbc8ea875307da02c2064c02505720dbc2cd807d230a0014124820923aa1d4cadc82f481530dbcb418d4a80fb0dbc0c581150312063c002859b00fa596c12482090ad215bc3a980c916b202a42e39519071a0eba054c11500fa00141b782490022062c0d9859b01922d64b2d80a905b501f6008836f031606cc08780050b36081ca3583ff183e48ec9889665061a461c08981150882062c977807d031e0044004894b0e8e23b439a932b12320cd424c820d0a425212064c005177102c61b792510b36004400280b10cae02ec554811505722ee449b83228177001414696c12da622aa058c36f0b360014a31878504860ffa043d0b913e901a63cb8b90800b1034002405da40a04049f8401f8bb6095a003cab3010d00160308005000e16bc00487cb0ea65312003c007000a063402e828d05060a4407f8eff1d6635247478ea3006a086494c88170c1204246ee82a91e05001e02e8be9000a176c0c6818f000e017414680b10012007c04b92e3059e09140e98ecb1d160c3c707401f80ba0adc00f80b1001200142ed818d031e017400385ab0b520a3407f80690ee610243b5877f12120cbc2bc926d08de02ec03080c2800f0014064818f000d0326002805d051a007c07f818d0ee60934034c85d0d99001e02e828d003e02c4034884701921024030805d051a007c058800901fe075c00285db0d9a326c2d787cb000e55a4384852719fd023615b837080d301745f4400580ba2fa40024007966a02dc53e400580c202c4004801f03ae023402e828d05060a4407f87cb01ae036424e800701fa32ac012910706420cb4acf80051cfe3a3c69b8e8d1cfa375c04f94490cbe5132002c069000a34ec6a38d152d2234e2002c0352d1a3ac474b82190cbe001494c40699dfe3acc6a48ea30432110a003c00701b2127406b808d00121dcc058801f03ae01741468283052225b4034803512ae5a3476083051e0901a602e828d00121dcc00f80b103ae25b414182911cfe3a3c04f944900ba0a440588009003e075c1468e8f01fe3a3431982831cfe1a7c7498bd312da12743e585e910661f8435e88cd227e0b9c7488e890bea1ea4255869a800f036424e80d7011a00243b987cb0162007c0eb805d051a0a0c148801101fe49d4248811d09fa12fc4b68047056e0f5c37e806926de102404b8ebd11fe0c8436684410c62037473f8e8f1d1a3a447408e93013e1a7c32e837b0e66001a06ec03512ae5a344e440d981ae023400487730f9602c400f81d700ba0a3414180ff01ba047406c852b03a617d206cc0b100ba023400487cb0ee6035c07f8283051a007c0eb80dd023a00243bf876b0f9602c400f81d700ba004407f82b707ae538437e80d90812596415084cd080a04dc974411d81fa32ac0129569220d037614880090186149c2fa8ef71d5e3a2c6a28025220e0cb497a964e81af00243e585e9011a1dfc3b587730162007c0eb805d051a0a4448480c908120cbc0128c01032652ec2bc85c32ad2037425e80c30175032602e82b681773bec3a58e8a811b017415b808c816b139425d8414811b0174012801f0d9a002403087cb0ea617a4058801f00ba2fa40eb828d05060a4407f885d298a16f43c994bb2d9e20ec3b88389011a00fc5ec408d9a7e3b347548e8319260894b278ece80bb018402e4087831e132438c846b23b9017600487dd0f96017428b87530f2e17a400681790162004407f94c5053a1d7415486f50386023407e808714ba20dc87e8cd12162254c3d0811b02c238b43ce807328a22e6a043c0090fba1f2c02e8517053a1e5c3a994c5001a03fc043408d801a1f740bc81930bb6095c043d3fb2da60cfa02ec7dd00120174392815880bb1f740048159016a021cb698c9100ba1f741c0837f076a007c05880ff00121c0439784bb01760b5c5578bfb067645bc08e80290db20a94046834b070603240e288f2811b04741a684bb0742035c04682750456082c5af91bb16450236096812f060e0232097cdcf1b76370428f8c7a825b0e7c0e28c6c81af035c6928d6b060e35c206bc27504563e3c7c68e111f1503260a7837906960e0c22e81c5072e3eda05ac0610169))))) (q (q (q (ReplayFast.packedGroup 6 0x466b2d800d0d6e00143768be881f701ec507811a81df001479a8d3481b708fc60440d1823a3a8204cc0050cfe4334a2b400d8506003404c84071395026600686a90fba034403088ec801b03ec0778099000a03ec0058385001a036c1ed880881b7002c00680db000a03ec1c0829d19a602641c2816c8133001407d83810536002c06d838519222abc554823b2d8208e48f0800d02be0b2c04c40db81f6102c2038385057e2f1c06d40fb8fba03ec08c840b080e0a6c14e8a6100160b1415f83350bb604dca68812504ce252c2c688130022002425e84bf0a8a10b40c98a2d11a9049653080a704ca4cac25e8193024a1514a0c8a830ae243649bd41378c2a1954995826681f71f7420583fd05360a745308011000a03ec3db89630b16158c00582c50b5e2e4419a932b097a10bc4bb4119880e05ec41e80050232186400583350bb60e4c19e4119880e05ec127411180220014420858d058503be1d680d180c203440128005070a003401140d1804a001403d80ef17f21e14068837081df00140774099a09640f48288df71b4a1094672408d800a3a8403d82b902e6023409a8169013103660028d951ad20c0c69a40c780f6009415c800503160adc0888c0d018e441c1b88808818f0adc0c58111181a01ec00280d90eee031c23c93cb0992008a063c18b056e03640888777181a115c1488005018e3c1c6a78e9500463bcc19684a52b4e34ca06cc757056e062c0888c0d0b2e009400280d8818f1d5c15b818b022230342cb8025000a031c06cc31d0f0d031e0c582b7022211a40238757181a01ec01282b9002200143bb80d910ae04643c0938501fa031c2284119800a0adc0c58111181a1ddc01141118222165c15c8011000a046c4a5959b023204dc0a2878a826f15cc4a386551f71046e03d800503dd0466148800500f60444268803f023613240c78597004a252c08c8e0917721e2c311859d247a4e6c32a93ec82330ae40a24111857200140098e09028a331a06cc07b06e24b8404c4057807e01ec15c808f012e134402b844d0ea6004e03d801301b20a44002829f051a0a0c15282a7056e0dc42fd904b20a23d347d18da51fb237dc82a8219112903662ec858d000a21bc03d80d8802717642c6800510de01ec00980d98eae18343c58783181e0264012800500122fa41ed81d71d2a5b3cb094013804a17642c6800510de01ec148801100120bb4009908f211a405409b87010e1242241468f6501b255341828371022204648498245059a151418c4137804a01ec00483a100c22de45378a3b15ba0fa4a4882df1621004e012801100b6004c09b8143136226e20a1cac9026f004402d801313a60efc1db89c6826b04cc19982a1036904c60028c3317fa0c0c5e7409982660f948e88098808b01140fc412f8b82550a096c5ed0fc50496133950714c2206a07fd19101cd03be11e96be81bb185c30f86988163037400280b1051a1ca2058c0dd07fa0a9c14c87dd000a00241bf9597016218a206ec3fd000a01ec1b8832b01ba0a34077802281bb0ff403d80dd06e103be0068be881bb1f74068c06101a20eb4012800d02c247c40bc800501ba2fec93e81431e0d0376012800d000a304a068c025075a0184006816123e22aec0028e9503d61b3205dc56d01dd01f60028f0680f702ec00280d10afe04ac1b491d50eae01ec03e859b0022081c1208cdd08f2010c50f94e30dcd034603d807d01760344adc83ad02690346adc8025230e003c88e8125070a1cdc008890d2c1a037205dc07b00fa2abc05d836d06d203440a9812f004a06dc096815b01fe01ec3bb807d000a286446e8127800a0f4c65a812706060864739412d800a1b8a068c0d1025904be05d836d00fa03fc0b0412d800a515a07fc07b0b360044068896b01fe04b401281c902f249f4a50894b037e01840028143125104b603d807d0cae07cc0124127996a0c0c7178225190d03fe05d836d2b15034603d83db0177001406880cb01760b14ac540d180f602ec06881c900fa0acc88e800508690366002898881a302ec2cd807b00fa0acc88e801101a20b1400280d900b60fb44c440d98176072400280610d2102ee030801101b202ec3e0859b0572003403d833502ce15c444e92f302be00441d685db2b8e1f6c2ce8495123102ee06c859b000a0ffca0b80ff0176001413c811d8316202205dc07d181a02ea07fc0d900f600142cd83ff282e192403e8011074224dc1da80ff2282049c66e86cd13a6077c4a889f081ff00142cd80d907fe505c008807b0c9224dc103807d00120c7cab182a52c761e4c49d88d90e8e199c08a87b1041a14a43c740d981b20ae403d807d155a166c00280ff0316052c13c85e90ea6505c32494d10f8e1d94042917281ff01ec03e8aad01b7001440440d980fa058419a828b001a176c00880d923860e3c0c980570086235206cc07b0bb60d9403e859b002200140048147007e045406c8bb90caa57849958b6a81b31d94a00966080f701ec15c807d000a0db43c28bf928c61d44a66888f057200143c28bf918710326002893307a64b3418d8225191d02a678e831b1f8101ee00294cd00fa166c054802501b22fec0648a3100f64c2c45787532632072419140d98152009400294cd0b36036408780db21620e1475580dd0e46297206ec0050dd9036e06c818b000a) (ReplayFast.packedGroup 6 0x3c005802d005f08c409283330ef2553409a806317d20334871402d800a3e5c1818e308047007c00980d9052200140fd802f005a553415280e10046001c00680051e5e32cc30487f10fa500b61488007001a00140118f2f19663e0479e805106f60c9c96440238046593c016402f8026003c0038777024d00b6002892480470034002815c802700740c3801f0522003c0058007001a0014adc833100463cbc6b48cb317fe3e0401580130caa5a342528f6c8047003c00595b9066200740c3801f0522001c00680050046333c5cb8c7d1a1e004c01a8655004b144cb464023801a003c00595b9065a3c3486680f706620c8400e8187003e0a4400280231f22302c7df8d730c7e004c32486551f763ecc11284a50ea9004e39b9257172a004400287470eee004c45280bb1345008e017801f052200340028051042e008c7fd8dcd013e07f441188930c1e1f42011c21700a2007ca328904803b007c148800f0012002c00380051e163c1c64f8e9528ae18fcadc805d06420cb43248ea513163c02007c00b0fba0a440128007001a0014146800f1c7e323c7158e77140a34d2007c005051a3a840058e45219a03dc0128007001a0c3c7978d691966077404f8033001e379c02787d30fea1f545f488e0801f0a340028ea100163914866800f003a008cadc4025803e00146d2829120a2396c0038ce5005a00341748fd880470a9415080c48013002c3ee8009001a00140118fd90626182c71f40238012001c002802319ca0c4c647818b193d008e0048025031603bc002829100720c4c01190508073008c73b40258522001478380231a9d002600f828d0011008e04f88db013e060a004c01f05221cfc002802303160dd4004801984620cb409240098e7e007c1488023000a062c1ba800d122a00e40058857000e002400c802506420cbc19880650192085c5ff8d691f0200acb46849d094a128c7b684eb08ee1cb4079852a80cb01440fe88231032224c0328643282101966b494091f01009615b81248047002c003800d000a19fc74a8eb700463c1c8838d4f065a569cb27401f80161f7200cc00500f638c2005c00d000a009400f800b03160062005c005001600940068e3f003e38ac1368d34803f002c0128179000e00340028c912d82021471f8c8f1cd639cc31b8d3517a2019413a809f1cee22cc3298e710e4e007c6184085804a0034002818b05260972041cd0f213242946e68a671f7d002e01280d70106041401281790326176c0054083804a003400280d704b9002e005825680f700140544057844e4292025c2d5051500e600380051966323c18d8d12800f596c02b8007000a36945dd8039001a35a4188830f05ee374469a8d9501fa433402586ed0049012e3d3864f016a012a01cc00700ae0034008800505722eec6d2965b1ad20aec188830f05ee2e046e88d35217e03f408090cd0c5a245c145401788160972003c00700ae00141228407002e010455e8a3101b6244c30b8c8b02360094b6a8094802f101c02b8007000a34d45dd800d1ad2036418d8dd10e6e040400b83f10dd9005e02b800701b2001469a8d690636374401c8407048a005c0ad8d4e802f00146b483710eee0c841968dc71ae6054432f942f2531001e203805700f60f6c0aa8005048a0dc43ab8007298235a455e8695002e0532003c75702aa4e7c01f832f270a1634003407b800a2eea02bc0050162021404180d1048a01ec0c58bed00ad01ee04680832cb6034412280b7057202c40028009004a01ec3b3877908a2075c0ff8099001e2f62046c0832cb6034405b8085016217ac07d808d0122242a07dc24500ad038600285a281a3596c00280e101a1031e063941881c302dc04180b101c2024607d8005004a06dc86695b9002e003c047933d012103ee15c800900f6075a070c0b70e6e020cb2d822f000a411205bc0830572021405880b7048a03ea05bd65b000a1ca205ac1112409020e03080052cb600343768c23010a02c405a8245016e012c0418e4504da062c74a40b7800a596c00680b10dda02d4122828a816b231c0b040858162596c0068005010a1bb412487231a060a2c0b040858162596c008800500120a4412480b50e36198c08c81170552115c23f847908e212ec22a80e1018613742d685c3010a047426888c523b902160588249022e021403f80b681c30a44006800501c1047600282911c5212ec0068009018624d426e85ad0a922d7c0868e2b1c7e39dc6ea8adf158502de058824900f6023a05ac061016a00341488249057202c40028119022e115c23c84bb1c5202dc070c11d1fe902de004837d018602dc070898c823b027c84f90951652512205ac00d0522596c12480b1000a00242f08119022e115c23c80b5213e428484a882110c63fd4417878d1bfd046623e811780f6025a058c0b10522001408c80ed1e0d02c608e81172cb600340088005184609b437680e505b209245fe86470e46012c0588137056a1a8c621866322d6435c37f41378e46191c8539583046e1d5c23f83370f0d047608b965b000a047413680ed1d29049603d8370823b045c08c965b000a0a440788f81214a039484f86391c06047485582a31f7e0864304895a823b2a9c3c641178232596c00680051ff60a440768018810700340028f2f022e3ff448a80fd06223f649b480830c09)) (q (ReplayFast.packedGroup 6 0x6f476e401f855237e2000c001003e009c010822900a900060028fa9003e008402a8005003e009c0168ced000241b411e90bb005d00ce09d8062805b007c01380210059007e002801f00860014013803319da010400f8daf000241b40258021050208ec7f1950502121fc40018061253e12742084033800a00cc7d48005004e0a040268fe280670a8400fc0051b5e0004836804b004e1b540108df9013a13144c88fa9003e33b4027961f00f9007e0f08041045a0232000c005004e00840008281003e33b4016c23b00a9007e002802700020a5c7d48281004201940b0823d20e600cc83180490cb236bc0168005000236bc14b8fa90096127414d801e806700140138001050200840328161047a41cc14b8fa90096299c6d74001800a012c0138fe3000208ec11e822919da41cc7d4809b009a50dc41488830066418c31b806c80673244013401f816637e2000c00500ca1a8401081611b5e027c12a882f10621f5c88f807b19da0004412800500720194010801f00f633b4350802702c236bc04f8255105e227c2fe804b281a4b8c11a906308ae41cc31b935e800300140258021000200cc01b94251cbe418c7d484752d0101ee00286a1004205846d7809f04aa20c488f804d1f520a843e98df8809b001402592c3013e36ba025c0051dba00140258df9042600840328161004e36bc1408fe300b241b4030804c80b31e34418911f013a131405680012c3d01360028213004201ec0328161009637e401382811fc61e3441787d70082078436a8085009a01647d48661040a0c8403f8b3320e60dc45de407f81ce01fc5164085800a023c46a81c127c602940cc407b800a009c037807b00fb0a047f1407b800a012c6fc806f19da36bc3c68831223e1f4a037c21300420152025c005009633b403782a11f52086c03d406f800a012c6769073043e010a02ac06502c1012e15080051b5e009c0378213004201940b082811fc6027c83680412a0a01540498457188e3124a16882f10c6012c5de907308f2418c01b84a1084e190476e907b02961d92037c0051b5e00141098027004201940b082811fc6027c1508005004e084c010806502c20a047f180550082024c23a906308fa41cc22b8bbd285a244cb2c882f20f61b7472f406d88ba19f2025c00500dd010e1508fa8807f001414a4027800a14d4013403b898a148a013c0051bf23d5c6d782950086009c01d8ced0e5a00140278035013a008414b8fa9042e2644a1584c3104e1fb403884570a4a1274059403b800a009c3968295004211f41248097136a03740328b1504b6520c179806d2919009e00282951eae41cc01382190075009e002804b20c641cc6d78295004e33b422e95a50fce4514a15803a804f001414a8297000a012c83184191eae41cc6d78035013a0a540ec80211f52014ca15882310321f4494c80f700ca0e2c814949d061e59ac72f90cd007e09840134065800a01f2025c00520e60084025806519da11d41228bbf1db901960028f570042089403287e70fd2451440c942b0a623ea4118816100fb103483e4065800a3d5c1128daf009e00d403884570042027403e8fa92856264441184c310321fcc29881bb00ca276203ec005052e0a52025c00520e636bc14a804b19da00ec0028f5720520c3c59f8e5f293a115ca0c404b800a40a47ab8475061e5274a0c8e5e808700140f28df91b5e027436a802120da13140258ced00fa41cc837895f20c6010c042902904464ce47d48233011b2a044d04085808600841228a8100c227b203ec0051bf236bc836809d052e3ea499c821500f740a4036c77d003d012e0028df91b5e0274002906d0096085c01d404b800a37e499c803b852e3ea2011c45b0942502cad24021800a01b4002804b1bf2008414a82971f520a7483c8f571b5e027410b933900750086002803b000a008c6768005004236bc0258df917d20b0453f9063094229ca011c00500450086002802100db008c676402197d2001401096c120e5008600280670426012c6fc8673043e2d847d482971fc600845f4403b958e41b2010c00514fe2f1c5fd906320f6397c29c803b01f200848064065893a02ba031c05100d9017600294190321012e0028ada8073001476e402d805a2cfa017d073038a3244831402d800a115c22e843f20c50096002887c804703b476e401f800a41f200ec0051db500664ca89c5253a26da00bc0050795004e00283f2801f001401e8009001b3fec13e8d8680170014b5c400984e22c02003c45313e1001600680070a12001c2038009000e0ae40068005002d002600382b900962aea003c00f031600146a7801d001e062c004800d000a007c3768007018e3c2a003c005001e062c0048f0b001e00140c58ef3000a003c006801d003e1bb400c818b0c7a129400389ad013e3ada003c005001e003400e801f0dda002c3fb8007003211742118f2f1f963fdc17b87771fb1001e002800f001a007400f86ed0012001c6898cb3018e00d4009401f803e0a3200cc019003b002c1d94019801e062c03e400f803e0a3400740138522001c0068005199e0094687400f803e0a440078009000e003400280131ffa344c7c28dd106ea42b400c8fc1042e593a009c01d030e007c007800b000a004c098951f004600b40178f1c805b008c00f8013000a547c098801d030e) (q (ReplayFast.packedGroup 6 0x11ea088c179033a486c0f18885217204445a740d581aa17641ad8a6d0782381c4bf83a90387041459740d594da38145a7405f914a017c0e180d511fd078e53690c71449015e00483a900ae0d9c0b041df82ba2d4a03cc1c900f243220eec105014305e405041d98f2e06a41f0812883a7048c2c283571835073e00489d283973eec22e8fb28307060c0fb41c382f2176405041bf87821b3c1fc416d80120dc209fc3a306b2015a08dc9b7108a27ea086c10505fe0c2c18a811b0752026c08c882d02da072409f8b2f0b92043451a89fd147215f451c88eb0dc228f49ad8a10821b041459785c902da20b408c810d16e629e42c288eb0dc22ddc9ad8ad6827f0e8c584810d027d046e1d485d9165e02840ba81c3037e51ecb7b9141219a3cc43b9811a83870ea42ec8b2f03830e8c4e241bf87520b32092c5af0b8a029201ec105013500262068125081e002415c8c13007a05e40858b8080ab04dc02a41bb8c2a403a092c2c7007a002415c840d079a05e40a6801316b21b2a006ca7f03120492004c009057e3042004c40d05725b4c01c96c1192200240064005800a0ce20dbc005162506d60028412836700144e741b1800a4fa20d7c00508b106ae00282f08353001410e41a7800a175a0d2c0050835068e0028ad8833f00144c7419b800a213a0ccc0051151065e0028210832700145c24191800a276a0c7c00516a106360028900831700144464189800a2c9a0c3c0050915060e0028b7a80f3001403c417b800a2a820b7c0052d8d05b6002913282d300144214167800a0f420b2c0050761058e002836082bf00140cd415d800a0b820adc0051235056600289f282af001460e4155800a277a0a9c0052a1505460028c4e829f0014517414d800a1d320a5c005171d05260028c4c828f00142a94145800a5a120a1c0051b8904de00293c8826b00141804131800a449a093c005144d0496002969a823b001444b411b800a581a08cc0052a51045e002934082230014ab0410b800a484a080c00527c903ee002825281f3001445140f7800a35ba077c0051e2103860028dac81bf00146d940dd800a36a206dc00519cd03660028fdc81af001476b40d1800a4182066c0051f4903260029064818f001467740c5800a36c2061c0051f5502fe0028e1c817700147ac40b7800a356205ac0051ea102c60028ca4815f001469640a9800a3b52052c005032d02860028198813700140c84099800a0e6a04bc00519d502560028c74812700146a04091800a3a6a047c005196d02360028c94810b00147634083800a378a03fc0051a3901f6002839c80f700147c44073800a3f32037c005190101b60028dda80cb00146cb4057800a408a027c0051b6901360028ee0807b00f4026804f142a0afc002836d0601013e02682b9074e013a026c005007a103415c81cb0f92285201ec40d000a00f400282b9074e013403280572d8d019615c83a7138a00145c082b9039e2d0402ac00508023052026c2b9074e013402a8057839e271202ac00515620ae2026c2b9074e00140bd805516f60134201835306822b0202ac0110572264c5c3916f0c2a185c1b5404f800a1034770404d800a0ae440385b2809700148358ff104d63dba021c0051db101060028073171e09c45ce4039800a00f2017c00527d500b60028b1316a21b942628d791ade02844c84027800a2d02010c377064a4b2200fc65f22121f5c3f79298801b0ae400f82970019007e00288070572173c00f895504fa015c687401f8572020c13e8dbd1b8e31f46b98051050e353c06f84031b7100060028021003e02ac8c8803920b2274c07389810002009c0b0907d005a4a2c1de89b906ce0d6c8144027800a0084013801f0156464401c905921c60dcc4e9802f000241e412d8fe305520a8c15b8df91f52112c6944039800a00041539078804f0014013801e805f001400f800120f2008403782b901560a9c82c802f21c606f4b77402f800a000483c801f004201bc15c82a91bf20a8c7d48053053a3f8c05082a720b2039c4c0802f06be40a41b9937d105e20c483e87d710021df405f9073077a197c102402f804201bc15c89d2803f001483e840d000a3b74002801f20fa000483c80210e3a05841539059053a00b40ce81d713a61f2c00288f72a1652ca016c005000241e401082a91bf20a747f180a105463ea402981610426424405f865f0ffe41cc3eb810b0059007e002907d000241e438e800520fa1f2c002801f000241e4010802f20da1bf4061402f800a000483c801f004253ea00fc005093a36bc00187f10fbe445c3fa87d7003e000483c82a7053a00bc15482a320b23f8c6fc8fa9013e0944029865f07860812017c005000241e414e82a905463f8c6fc8fa9013e28da00fc005005e000483c907d20e6007c01085db0d2e1c5c4d389a50ede151c4f890b9111622e438584e509e249d44d0402f800a000483c907d20e61c5c01082130efa1da4814802f03ae00e41aa87cb000a000483c80210f5e4164ab182a32a46261a01cc02113a500be0db835d1301007e002907d000241e4010801f042600142ed871d2bc24504421401f805e001424e800120f236bc00187f50fe2442401c8f5705460a047d48fe30c12007a01cc035253100be002800120f241f438e90730cc61df49f3876f293900b60d19028804f) (ReplayFast.packedGroup 6 0x27ba02bc087027200641a680a113f6073c02b89f501f2017c0bc899503ae0f044bf810527e2001a02fc0f9010e015c4fa858500320d9c4d48139069a48b405c805f13e2001c85c85cb05fa2214443888900ce033c438868123f214f40a084210ab21ad40a6929b13f227a428795f880bf03e491681330bd61d5c46f805e81f3015c4fa801906ce26a4043834d014227ec0e789c503820eec3c895a317ae15541fa91a113e2173408288550ab627a48fc90f513ca017202bccfb039e00641b38061025a26a40438139069a02844fd89950cf20f0491985a707b21b5436b80cf00ae27bc0978582810f260407f89f500320da407c89b6803302844fd8107138a04544ca8b45110a05444c0801901fe021c4f841518cf2073a08ac0a113f6073c08389c5022a35d44db411582e61d5c09983e5250a0a841a4410780c2041c4d48115136e073c4fc80a113f60f641ac81a910a254f41fc86e102a20f043cc899502fe58e4b2480b90d6a26040fb89f48353073c08389a900c204544db835907b20dcc4fc80a113f643e40a68995078248cc0df8057206e3b244fa825b035640c47e785a70de257ca0a6c0a113f648b4b2480b90d6a132c4fa4115814227ec0e783bf06aa492c428921b022a2652083c1cf020e26dc1a780a113f61d3c1df8061022a265409191a907520ada08ac3df19f6065481b41078eae05e403089f9014227ec46f81cf07b23e74aec814d23c226544c082e507820d6c47c9037206606548188707246503e605089fb1302006407c89f10afa4d6c3a48995217a271200cc9810142041c00c899481f302844fd85a10b3e172c25b89f1020e2652050c0a1015627d40e780f913020b2408a899521a227bc05583eb02e627d407c89810b0a02844db81cf11d606a44fc851709e21b549548099111227a48fc920b022d06a608a8de91329045607c8981014226dc05589f501aa073a07cc0a1136e073cb1d8995077a048c0ec8d8b138902860e7875f01f226541f3811511ee02841dc8369138a548c09fd559055a06a208ac0f9039e02ac4ca898103ae04541dc89c502f223ac00580a4822b028407c80ab039e04e40eb835b06ce3b2404283dd038103e697081bd13ea17e405c8603130205cc0e7806113f23e7407c86b5135213c41af8ce303820fea054c44900b9028605589f51352073c1f3891113f202a44c0835f01420fe40eb81f30bf227bc05c8cf48153073c1f389a906d20d6409f805711d62712050c0a903da070200cc9fb130203fc0e7819d078202844fa89c50d9e00641d183f506d21d5c095884b06b20b7491f89a8814317644c08115014107f62c8805c83ab0ea40ea41fb82422214444883f23f20ca417f88c283f347e490586e883ef13c426588852551002600485d283e70024473405b8012016a0f7c0092ccd07b6004956283d70024a2c4161801205820ebc00903ad079e0048ae483cb002459541e380122cd20efc0091661074e0048b22835b002455f41a180122b8a0cac0090f95064e0048b3882df002452941318012298a088c00915dd040e0048aec81cf040c6a740278b2e41d2005c0090bb617542d680270016095c38a872702de1c9426f804d07522cc45918b2b09d2067a03ac2992925002e00485db0136002c00b8bfb052e3244b6996c1042608e4073819300ea0184b33407587520d6c06b801d00ea0232073cd491d4632747788a671dfd009e013829b0015009e0b7829b004d038e0308256819f07b402e40a3890a017204cc4f7298e33542e8405d80c22d544f0809900ba29b204cc7c30131017602e8acf014617b404c87010ea6033c0ef8b4d11d63e5436a8b4b09ce570c5a140cf814607944f080e30022057c16080cf15722d3a067c0a303ca2a2c0678af481c728940f280a301ab0ef40e940a3813202ac5a9405d80ba026606a8b5680bb02ac02e80e714da079404c8a4b15f502660f28b530ebe0f747028b4f00db14bc2ec81e280bb250c3af85e9144a58fc0958b5300ba02e44f081c902be038c5a785ab06d2166c68f90c923861f6c0ab813522060e6412f405d80ba28944f08b53039201b405185d9169e0da44408dd880bb039c5128b5300ba42e444290f90132038e4f080a3928601e204cc12b0ebe17a40f285ab0b5e16c44f0894314da07240d083690b36470c57d87db07ba028c04c405d80ba17645a7405d8ebe17a40ca852f0b1e045466e94af022204c407181c900b906564f8893f00f10446095852f292a0044a578cdd0caa2364ab440e78bf202e4970860323be0c840f28b530e02591c0f78b4b19c625d407387ab03cd039e2fc817301f2477c4de83a303c9035603081e501ce03540888ded01cd05ae0b58e5881cf00240f28afb07761e440f580e7144a07cc0d68a4b2486065453641eb8012080c00480610f3e1f2c088804c83cf00240eb899d1f3a26ca0d5c00903a2039c4c0411183d6044451281f703ca079c1e081eb03e60fe420f81050355079e0f381f6822300240f280e7022107de0f5811103c907ce1ad81e483df2d4c2ab961b169507ae0f581b913c107ae5368afb079e07920f3c1bd14d907960048b1c83c705e40ae8f95028d071e089809a8223018406ac0090f3e2d4c3e58111159e035453691f113c103560888acf033a03540e38a248223078c0888a6c83c70d3c85e8a250b0a)))) (q (q (ReplayFast.packedGroup 6 0xee6308b0e806f07240e3801102be166c042810d16ea22b495881570e7e01749eb9643229d00ce008815f0392166c1ac834f15ba026c86494b5020a022c54c8a9f25620172018c3a317a900b6002804b090a32ec02e845d199609ac7b34029800a00a4016845b1ed209ac7f7402d8ec20012014ca8f0009009e0028c7d04ee32ca012c485010d003e3e18061274206e40b98e59004a06545f4829904ae003a011c0fd00461e248bf93808047163449e401d82f201f200cd3d90099005e6428dfd08ba380200ac1cb1985001600a8027003a31dc0308017003200a401180b5010600c401680050202191c30d81b509420274034803a805b00740188019005a001a018c061000e005c01980170d52005403080368047005c030801500461aa40188033006f306400240318062005c01186a900c200740b0829718320932018c007002e008c0308031006703cc12b84b300a900c600a80310009008e00c826d003a009c01182250442052403980318efa00e2011c019004e00a400e81b7000e09b400a80d90c8a31dc0118101005b03cc0934029805203ac0034029803a0a6c15481b505420064013801518ee001408081b1005202d4077845b005a1df40aa402d80a200c2014c26d00660364250842a8033001c0168015000a013c00e80b70efa0194188805f01bd005e0138015003a0004014801702ce000401f8037017a218c43d845b093e58a400c4017803a005c003403785360662018cd05286d00b607980928053037413d80b4803b0054014801d005900a601b8027005203dc00a80dd02c2084c11e80e103b6117432f86372839007627281e9003a1adc01b827f106a22dc013802901ee014400a80dd006203ac03f805301c2033c22e821f00e21f9c8a2942b0e19014e079823d031100de0138029002a001c01b96c1000a03cc0298091167e062a01bc01d05823c5a00ec02700520054b608001000a007401b8006803b007406e80cd167e034200ec00701e601bc00e8fd7012101be070941f01ed018e02e851b000d014e0038015000a00de07980d2805308a414b8161005200dc0798144806f0054016d6c1000900a61148aba804f001c013818f002a5b040314027800e00a414d806f005a1aa414b808f00a60a740638bf5093a025404e801501b600dc0138c83098a0304034d34f0ff900b600a8005005a012616080068053025400a8001052e023c01480970092084c14e829b018613040374063804e0012024c015012a00040148005005b009c0b0402984f602c414b808f047a058414e829b018e01bc4018c83004f03cc0464015800e018400a4019853a006200bc0f3002d0066062827b017500560138015008e01240b4809b03a2046401f80750031005600a8027005244bc21e8acb00321d4c01f85db05320a745a68129031a03cc0924029802a009c00090ef007200648778c91005200b40e48016805b00fc3a9937b02d201a414c87ba8053026c07981c9037200a452f8116805307bc1348c4102fa3814b364015804e00042ec8015085a43bc0f78c410022056c0af817d2cda336408f8585030a07740ea40158bb2009c02e8029005a03ac0c3809b024a04dc05280111922526c05388d5052e005414e82991636065c3dd81cd00b500b602e80290a5e1b4c00c858d0bd21d4c00880fb0d7e03d2014c5d9004e000407981d1003200446488167005210dc0c68169034d00a662084f909e62d92013c0070052009c030865104ae1b2c258842d0872018c160802c80c7264c0c7402d80ba29fc0dd810108be0692014c0610191009e0308651004e44bc220843b0052011c25884b5095e2f7402e8101031e117c57c8b050c36069478a81bb036a560c0d78213005a00cc031813b036602ba019c07b04da03da016c0bf006603ba013c061004e12c412b402781c6435c03086510c36038c06b817502ee10c432880810bda009c0f081f522ee5ac2013c0d702ee05e460a81750b7216fc3288061096a00e407c8431093a115c080818f036a14340ca88d522ee009c3a9969d0efa524c35f81af053e047401640d78ca2018425a803901f22f7406b40818ca2018407184b501f22f7404040f98b7a16dc2e28c308103020403080e3007203e406bc1eb01ad03e6218817702ea14348bb8b6f15965ac40b0408180c2038c01c8081086212bc25a8651160a14345ee81eb032a1a94013875301ae16fc0bb817511aa45dc35f8483036e040426281b48103018425a8431095e19442f28acb0b220584582850d17ba1a9404088d501af32440a5880c81031a5c04040c98ca22f72061c703018e030ca0f80c881a7023400e845d01ad033e06e81c501c102e606980068143524c0ca406980d20652002c485000a0172043c45d00b9017e3b7803880af01840ca4019832a00e2003c0a113f6073c02b89b7000e35d44e2400780ae26dc043813900320d3405089fb00be27c42c080b913ea33ec4ca8007219502e60438581014227ec02b89b70e9e073c1df8019069a52440fd90b880bf02844fd8057136e1d3c0e783bf010e00641a6805f132a33ec4fa858529220ea40fd85f30b3e17348d689e903f2233a02fc01900ae021c09c816d02f202844fd89b70e9e073c1df834d11be431c08d8811118227d48fc82ff00c204b4b3890cb027a01742a780670d2e140ca6989e925be) (ReplayFast.packedGroup 6 0x14c1b48033002900260068003007a17b4021803700ae010402983c100110036001803d003a010c020812b00a60da401991c3001a2fec0ab401d8772172c0b8880f2b7e013a001c003007a2ae4008c055008600440324003803a17b401e8043006e015c02982e309ca000a00ec019007a010c1de8123004e01542be85dd085100363a985e90136044c087859b0022049400b85ab0fb600940168029005600748c38023001a00fc15b81828027004c36a807e80db01b40378020806b17540348016800b01f4002803480d701ac03e4081800a354a03fc09900f901ee00280e2803f01f4002801e80f33d2c03e400d800a003403e4077a39a01f2033c6d700f9018e0028ad280c31ae403e405f800a2a6a02ec00516b901660028b6280ab00145af405189ea01f2026c4f700f9012e00281d2808f00144a44045800a28aa021c005145101060028ad0807b0014538400980123bb201bc00516cd00d63809442806301e401e402f80aa00f200ec01d0079009e0b1803c804b053c01e401f8e0207ba00dc0cb0079005e09b803c802b0dcc09a4013969a00f2006c70129e500261ec803c800f0dcc0044005809e00142ed8137021616e42df8125009200340d1400580e6176c030804f0092001c00284bd0976056453f864b00d206340b4803f04c606540094005800e013c02480610bb6306457c86470d4e060425c803114fe00bc00240078092013c030801b0bb6007c003829d0c3633443518651006a2c12003c5db00c2006c0278049003e127401284b9297e124c0ac806900e201bc0518007052e0a6405080151a22009c4ff8017006e02ca012c01b0ca229fc5ee8024803f12ec53f801e805f14345ee8af914ba010401781eb048d00d60ac806f000d00b612f803c805705ec01e402987ba00f2009c25b00c22f740094025836a06943838100803f059c0a1816903210066475803c800f00b401480a28007018400c8c9f0006353c003802b05363adc025809f056e0a3c0568e950fea1fc429f87eb1e02191c1508ea52b4e042402895931e12198c0c040038042018400d8f070e123c0400c8c9f009a353c04d815904fa128c9ab82b700061fd443180bd1de6011c86f864b1e16453c18b8e94803301340108d4f00323c1c13e804e8033353c02f8ddf013a1bec74a8019006a0a140568eb70fea1fc402c8f09062e0a8c7858ea5003e182478082150eee3b4a010cefd00423a2c021831706123bec3b98eca804301747578043004209c46a24021804208ec02e8eaf051e3bdc34f8d45013e07c48a08eee80430a3c77b805d1d5e010c64c80451d96018c77a8025044e4504167822900363a7c38180511df200841538ee280c708f40c1404580c60094022809a80c708e48a040259dea32640128eee80bb018c02e807c80c7067c12d8285056e0a740308ef71df2006c31087031dea1df409a405d8e020a040b282891ded00f6081800f14ae01740348b0d007a381403d403d807a2c2202ec063001e01ec04d810500ba019c03692a1161a01dc5f28a2306be05ba03bc05d00da4a84586803d0b962c2201ec03d00bb0014027403d802216342ec803d22d201bc052806d00ba4a843ab8b0d010606b2031c0491519016e2ea806900c500f6030807b007a016c007816e80b7016c03f810280b7067400d832100f61754055805b010201a403192a100ee00f408881e727ee0682020cbdd008101ae035919309f219d4444886923f2118c4f2406383fa018a03dc07b142900ee054803b09c1020e2f6807f1581020603480758baa164c03a860080f7014c040819b00f50206081805301fe01fc8648ac0800b0024002407f81022c3403f8a148103003c52b801100ca2c341de8123069e2c242be8c1a80fb018400d403386ce014c2cd8033264500f61ab807d077a0204034803d00d21754041816b26e5020e2bd858700c7018c3004081961a01fe027858506ae048406a807d076e0e941698067000901f60078a568037003c00d81e280f700cc09a407987ce176429787530bd23e543ae817913ba254c0a3400781ea001a01dc03b000d01de28a800680eb142c003407381e6001a038c0e9000d01be076800680db03c4003406983a2001a02fc0e5000d003e0078006804309cc010405d8b7201da025c0e70099007e10c801e8077141c02e403188f2017200dc01b15ba29f4003805f12c202ac5bc80310bb6057403c8b0f149628ea018ca7d00be02ac5bc801b15ba1d7c0038b65006228eca6c888521f2474c58783dd1c0a01b45ba401b80be02ac53e805f16f2006c51d94ed0076292c53e401b94fa25845bc800700be006c0e4815f009a2dd41d188810095017e096819516f2004453e8b7d00be28ec03485370b9615f4a1d935b161e4d8c56e406980be28ec5ba806582be001a02fc1e307822de41ad8a4b1c0a20148c48e07161e2dd408283a90f2901561ab83bd038625fa027cbe9000d00760a9801d07ba42c201bc3d318ba089420b40338112001a00dc01b16f200dc1a683d5069e2b740958007039200cc0ae8d1f026900de5bc83d500aa013c003815d006d01561b4819500be0e8c02a405f82560da43a98b0f07ba04fc1a44055810a014e0e48006809f0f5456e8123299e2c3a01bcb79032a0f545b280318022057c5b8803300621d4c01b836915ba2dd4025c3bd2376)) (q (ReplayFast.packedGroup 3 0x6402b4009800601340368039001201cc0388d071b8637fc1d5884d0fa5002600185ed009a006c006400580060024002804d03bd00163cf80050012013c006c07300f6007c02b909e801301a4002c00f000a016c0044005800600340288011000a0082008c003001a175409881e500ee21cc4688079002d003603a80098f3e015c027807b003e3c1a001c04b001e00f4001800900b203fc0214009949600d402c8003800600f4004803707821bac8b088d30f4a1b54033805d017200ec035804900bd00260238a4b1c0a01542ec800900620102004ca4b29da0ea401740038022000c29b800d001200f4040804500c6) (q (ReplayFast.packedGroup 1 0x2001c061000500161d4804f000a01ec00f800700010016004800503be02ac0c94009809e002400580168013000c2f6800900ae1d4c00985ed0012) (ReplayFast.packedGroup 0 0x13c001807b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32579 : (runProg 6 (evenMask 217) (s32579,get4 s32579 0) p32579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,Z7689,(R u1 Z3 1)⟩,⟨(R Z959 u23 23),Z4942,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u88 Z1656 88),Z6350,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨Z2483,(R Z7166 u64 64),Z2483,Z2483⟩⟩,⟨⟨Z177,Z3712,(R Z7796 u64 64),Z177⟩,⟨(R u88 Z1122 88),(R (R Z5312 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1884,Z6739,Z1884,Z1884⟩,⟨(R Z2654 u60 60),(R Z7296 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4240,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1314 26),(R (R Z5730 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2078,Z6870,Z2078,Z2078⟩,⟨Z2840,(R (R Z7391 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1494,(R Z5956 u70 70),Z1494,Z1494⟩,⟨(R u43 Z2246 43),(R Z6967 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3098 124),(R Z7485 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7732 u64 64),(R u65 Z30 65)⟩,⟨Z1003,Z5024,Z1003,Z1003⟩,⟨Z1731,(R Z6446 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z7195,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R Z7841 u64 64),(R u1 Z206 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5406 u62 62) u126 126),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1956,Z6779,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7315 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4510,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,Z5764,Z1360,Z1360⟩,⟨Z2096,(R (R Z6901 u16 16) u70 70),Z2096,Z2096⟩,⟨Z2877,Z7413,Z2877,Z2877⟩⟩,⟨⟨(R Z748 u16 16),(R Z4792 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,(R Z6046 u70 70),Z1519,Z1519⟩,⟨(R u45 Z2301 45),(R Z6998 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3232 u64 64),Z7529,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7755,(R u65 Z64 65)⟩,⟨Z1030,Z5202,Z1030,Z1030⟩,⟨Z1781,Z6562,Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z7238,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3861,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5661 u62 62) u126 126),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R Z1995 u70 70),Z6803,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2763,(R Z7349 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,Z5792,Z1407,Z1407⟩,⟨Z2195,(R (R Z6923 u16 16) u70 70),Z2195,Z2195⟩,⟨(R u26 Z2956 26),Z7445,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z809,(R Z4854 u8 8),Z809,Z809⟩,⟨Z1582,Z6178,Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z7025 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3297 124),(R Z7566 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7777,(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),Z5273,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1858,(R Z6672 u64 64),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z7263,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1280,Z5708,Z1280,Z1280⟩,⟨Z2047,Z6845,Z2047,Z2047⟩,⟨(R Z2813 u23 23),(R (R Z7369 u16 16) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z613,(R (R Z4714 u62 62) u126 126),Z613,Z613⟩,⟨Z1445,Z5828,Z1445,Z1445⟩,⟨(R u107 Z2228 107),(R Z6941 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),Z7463,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1613 87),(R Z6266 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7072,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,Z7600,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z7696 u64 64),(R u1 Z18 1)⟩,⟨(R u87 Z969 87),Z4992,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1664,(R Z6398 u64 64),Z1664,Z1664⟩,⟨(R u49 Z2490 49),(R Z7177 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3760,(R Z7807 u64 64),Z184⟩,⟨Z1128,(R (R Z5361 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1888,Z6755,Z1888,Z1888⟩,⟨Z2664,(R Z7300 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z463,Z4252,Z463,Z463⟩,⟨(R u26 Z1318 26),(R (R Z5741 u62 62) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2083,Z6875,Z2083,Z2083⟩,⟨Z2852,(R (R Z7396 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z703 78),(R Z4773 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨(R u107 Z2269 107),(R Z6982 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3102 124),Z7492,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7737,Z35⟩,⟨(R u88 Z1016 88),(R (R Z5034 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1755,Z6502,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z7200,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z7848 u64 64),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5462 u62 62) u126 126),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1965,Z6786,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z7322 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4548 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1383,Z5770,Z1383,Z1383⟩,⟨Z2100,(R Z6906 u70 70),Z2100,Z2100⟩,⟨Z2883,Z7419,Z2883,Z2883⟩⟩,⟨⟨Z761,(R (R (R Z4797 u8 8) u62 62) u126 126),Z761,Z761⟩,⟨(R u26 Z1530 26),(R Z6062 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2313 109),(R Z7002 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3239,Z7535,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7761,(R u65 Z71 65)⟩,⟨(R u88 Z1034 88),(R (R Z5220 u62 62) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z1815 107),Z6588,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z7244,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5670 u62 62) u126 126),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2018,Z6811,Z2018,Z2018⟩,⟨(R Z2781 u126 126),(R Z7354 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z594,(R (R Z4642 u62 62) u126 126),Z594,Z594⟩,⟨Z1411,Z5798,Z1411,Z1411⟩,⟨Z2203,(R (R Z6928 u16 16) u70 70),Z2203,Z2203⟩,⟨Z2999,Z7450,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z814 78),(R Z4859 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1591,Z6206,Z1591,Z1591⟩,⟨Z2329,(R Z7031 u70 70),Z2329,Z2329⟩,⟨(R u124 Z3309 124),Z7586,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z149,Z3654,(R Z7781 u64 64),Z149⟩,⟨Z1095,Z5280,Z1095,Z1095⟩,⟨Z1866,(R Z6710 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z7274,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 Z387 88),Z4104,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1299,Z5712,Z1299,Z1299⟩,⟨Z2051,Z6850,Z2051,Z2051⟩,⟨Z2819,(R Z7374 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z617,Z4720,Z617,Z617⟩,⟨(R u124 Z1449 124),Z5839,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2233 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3083 124),Z7469,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z883,(R (R (R Z4881 u8 8) u62 62) u126 126),Z883,Z883⟩,⟨Z1617,(R Z6282 u16 16),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7091,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3352,(R Z7604 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7704 u64 64),(R u65 Z22 65)⟩,⟨Z986,(R (R Z5000 u62 62) u126 126),Z986,Z986⟩,⟨(R u88 Z1669 88),Z6414,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2505 49),(R Z7184 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3764,(R Z7816 u64 64),Z189⟩,⟨(R u88 Z1136 88),Z5378,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1918 109),(R Z6766 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z7304 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4361 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1322 26),Z5749,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2088,(R Z6882 u64 64),Z2088,Z2088⟩,⟨(R (R Z2866 u24 24) u64 64),Z7402,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4779 u8 8),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1509,Z6008,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z6988 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3121 45),(R Z7500 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,Z7742,(R u1 Z39 1)⟩,⟨(R u88 Z1020 88),(R (R Z5040 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1770,Z6526,Z1770,Z1770⟩,⟨Z2522,(R Z7214 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3821,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u87 Z1190 87),Z5484,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1981,Z6790,Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R Z7327 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4558,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R (R Z5781 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6913 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2887,Z7434,Z2887,Z2887⟩⟩,⟨⟨Z774,(R Z4838 u8 8),Z774,Z774⟩,⟨(R u78 Z1559 78),(R Z6082 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2317 109),(R Z7006 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3252,Z7542,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7765 u64 64),(R u1 Z91 1)⟩,⟨(R Z1063 u23 23),Z5257,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1828 107),Z6614,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z7249,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,⟨(R u88 Z1243 88),(R (R Z5685 u62 62) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2026,Z6829,Z2026,Z2026⟩,⟨(R Z2785 u126 126),(R Z7360 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z602,Z4676,Z602,Z602⟩,⟨(R u26 Z1415 26),Z5807,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2213 43),(R Z6932 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7454,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4864 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1602,(R Z6232 u64 64),Z1602,Z1602⟩,⟨(R u109 Z2356 109),(R (R Z7036 u64 64) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z7590,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3680,(R Z7786 u64 64),(R Z164 u8 8)⟩,⟨Z1103,(R (R Z5290 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1873,(R Z6720 u70 70),Z1873,Z1873⟩,⟨Z2626,(R Z7282 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z398 88),Z4118,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1305 u90 90),Z5717,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2057,Z6854,Z2057,Z2057⟩,⟨(R u87 Z2823 87),(R Z7379 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4740 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1460 u90 90),(R (R Z5852 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2237 107),(R Z6957 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3090 124),Z7475,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z930 u90 90),(R (R (R Z4892 u8 8) u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1626,Z6300,Z1626,Z1626⟩,⟨(R Z2457 u16 16),(R Z7127 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7721,(R u65 Z26 65)⟩,⟨Z993,Z5016,Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6434,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z7191,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3774,(R Z7829 u64 64),Z193⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5393,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u109 Z1931 109),(R Z6773 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R Z7310 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z503 78),Z4470,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1326 26),Z5756,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2092,(R Z6888 u70 70),Z2092,Z2092⟩,⟨Z2872,Z7407,Z2872,Z2872⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4788 u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1515,(R Z6034 u70 70),Z1515,Z1515⟩,⟨(R u107 Z2277 107),(R Z6994 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3150 109),Z7522,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z7749,(R u1 Z43 1)⟩,⟨(R u88 Z1026 88),(R (R Z5049 u62 62) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1775,Z6540,Z1775,Z1775⟩,⟨(R u49 Z2526 49),Z7220,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5501 u62 62) u126 126),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R Z1991 u70 70),Z6798,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2750,(R Z7343 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z565,(R (R Z4584 u62 62) u126 126),Z565,Z565⟩,⟨Z1395,(R (R Z5788 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2175,(R (R Z6918 u16 16) u70 70),Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4848 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1575,(R (R Z6098 u64 64) u70 70),Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R (R Z7015 u64 64) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3262,Z7558,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7772,(R u65 Z117 65)⟩,⟨(R Z1068 u23 23),Z5267,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1849,Z6638,Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z7255,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4010 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u88 Z1247 88),(R (R Z5700 u62 62) u126 126),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2041,Z6839,Z2041,Z2041⟩,⟨Z2801,(R Z7364 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z607,(R (R Z4702 u62 62) u126 126),Z607,Z607⟩,⟨(R u26 Z1424 26),Z5818,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2223 43),(R Z6937 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z7458,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4869 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1609 87),(R Z6250 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7058 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3323,(R Z7596 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z172,Z3690,Z7791,Z172⟩,⟨Z1113,(R (R Z5301 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1879,(R Z6725 u70 70),Z1879,Z1879⟩,⟨(R Z2650 u60 60),Z7290,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4210,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1310 26),Z5721,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2066,Z6859,Z2066,Z2066⟩,⟨(R u87 Z2831 87),(R Z7385 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4744 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R Z5864 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2241 107),(R Z6962 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3094 124),Z7480,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4899 u8 8) u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6336,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2479,Z7141,Z2479,Z2479⟩,⟨Z3380,Z7628,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,Z7691,(R u1 Z4 1)⟩,⟨Z960,Z4946,Z960,Z960⟩,⟨(R u88 Z1659 88),Z6366,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨Z2484,(R Z7169 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z178,Z3756,Z7803,Z178⟩,⟨(R u88 Z1123 88),(R (R Z5325 u62 62) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1885,Z6742,Z1885,Z1885⟩,⟨(R u124 Z2659 124),(R Z7297 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z455,(R (R Z4246 u62 62) u126 126),Z455,Z455⟩,⟨(R u26 Z1315 26),Z5733,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2079,Z6871,Z2079,Z2079⟩,⟨Z2841,(R Z7392 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z664 109),(R Z4750 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1496,Z5962,Z1496,Z1496⟩,⟨(R u43 Z2247 43),(R Z6968 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3099 124),Z7486,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7733,(R u65 Z31 65)⟩,⟨Z1004,Z5025,Z1004,Z1004⟩,⟨Z1742,(R Z6448 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2514 113),Z7196,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z7842 u64 64),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5410 u62 62) u126 126),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1959,Z6783,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R Z7316 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4514,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1362,(R (R Z5766 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2097,(R Z6902 u70 70),Z2097,Z2097⟩,⟨(R u88 Z2879 88),Z7414,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4793 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1520 26),(R Z6050 u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),(R Z6999 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),(R Z7530 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7757,(R u65 Z65 65)⟩,⟨Z1031,Z5203,Z1031,Z1031⟩,⟨Z1782,(R Z6568 u64 64),Z1782,Z1782⟩,⟨(R u49 Z2531 49),Z7239,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3866,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5662,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1996,(R Z6805 u64 64),Z1996,Z1996⟩,⟨Z2770,(R Z7351 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4614 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,(R (R Z5794 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2197,(R (R Z6925 u16 16) u70 70),Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z7447,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z810,(R Z4855 u8 8),Z810,Z810⟩,⟨Z1584,Z6182,Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R (R Z7026 u64 64) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,Z7578,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7778,(R u65 Z130 65)⟩,⟨(R u87 Z1083 87),(R (R Z5275 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,Z6674,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z7264 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,(R (R (R Z4044 u8 8) u62 62) u126 126),Z348,Z348⟩,⟨Z1292,Z5709,Z1292,Z1292⟩,⟨Z2048,Z6846,Z2048,Z2048⟩,⟨Z2815,(R Z7371 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z614,(R (R Z4715 u62 62) u126 126),Z614,Z614⟩,⟨(R u124 Z1446 124),(R (R Z5830 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2229 107),(R Z6942 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3079 124),Z7464,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4876 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,(R Z6270 u16 16),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7073,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3337,Z7601,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7697,(R u65 Z19 65)⟩,⟨(R u87 Z979 87),Z4993,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u88 Z1665 88),(R Z6400 u64 64),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2491 49),(R Z7178 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3761,Z7808,Z185⟩,⟨Z1130,Z5364,Z1130,Z1130⟩,⟨Z1889,Z6758,Z1889,Z1889⟩,⟨(R u124 Z2665 124),(R Z7301 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u26 Z473 26),Z4274,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1319 26),Z5743,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2084,(R Z6877 u64 64),Z2084,Z2084⟩,⟨(R Z2861 u64 64),(R (R Z7397 u16 16) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4775 u8 8),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨(R u107 Z2270 107),(R Z6983 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3103 124),Z7494,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7738,(R u1 Z36 1)⟩,⟨Z1017,Z5035,Z1017,Z1017⟩,⟨Z1756,Z6506,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z7201 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3817,(R Z7850 u64 64),(R Z244 u70 70)⟩,⟨(R u87 Z1185 87),(R (R Z5471 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1970,Z6787,Z1970,Z1970⟩,⟨(R u113 Z2718 113),(R Z7323 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4550,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1387,(R (R Z5772 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2101,(R Z6907 u70 70),Z2101,Z2101⟩,⟨(R u88 Z2884 88),Z7420,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z767,(R Z4798 u8 8),Z767,Z767⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z6066 u70 70),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2314 109),(R Z7003 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3241,Z7536,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3595,(R Z7762 u64 64),(R Z87 u70 70)⟩,⟨Z1035,Z5247,Z1035,Z1035⟩,⟨(R u107 Z1818 107),Z6594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z7246,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨(R u88 Z1238 88),Z5671,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2020,Z6812,Z2020,Z2020⟩,⟨(R Z2782 u126 126),(R Z7356 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z596,(R (R Z4644 u62 62) u126 126),Z596,Z596⟩,⟨Z1412,(R (R Z5800 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2204,(R (R Z6929 u16 16) u70 70),Z2204,Z2204⟩,⟨(R u43 Z3011 43),Z7451,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4860 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1599,Z6214,Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R Z7032 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u126 126),(R Z7587 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3660,Z7782,Z161⟩,⟨Z1100,Z5281,Z1100,Z1100⟩,⟨Z1867,(R Z6712 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z7277 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4108,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1301 u90 90),Z5713,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2052,Z6851,Z2052,Z2052⟩,⟨(R u87 Z2820 87),(R Z7375 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z618,(R (R Z4730 u62 62) u126 126),Z618,Z618⟩,⟨(R u124 Z1457 124),(R (R Z5841 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2234 107),(R Z6948 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3085 124),Z7472,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4884 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1618 87),(R (R Z6290 u16 16) u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7097,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7708,(R u65 Z23 65)⟩,⟨Z989,Z5002,Z989,Z989⟩,⟨Z1670,Z6422,Z1670,Z1670⟩,⟨(R u113 Z2506 113),(R Z7186 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3765,(R Z7817 u64 64),Z190⟩,⟨Z1139,(R (R Z5380 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u109 Z1924 109),(R Z6769 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2671 124),(R Z7305 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4362 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1323 26),(R (R Z5752 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2089,(R Z6883 u64 64),Z2089,Z2089⟩,⟨Z2867,Z7403,Z2867,Z2867⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4780 u8 8),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1510,Z6014,Z1510,Z1510⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6990 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3143 109),Z7512,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,Z7743,(R u1 Z40 1)⟩,⟨(R u88 Z1021 88),Z5043,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1771,(R Z6530 u64 64),Z1771,Z1771⟩,⟨(R u49 Z2523 49),Z7216,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3825,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u87 Z1191 87),(R (R Z5486 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1983,(R Z6792 u64 64),Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R Z7328 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4574,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,Z5782,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6915 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),Z7435,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z775,(R Z4840 u8 8),Z775,Z775⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6086 u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2318 109),(R Z7007 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,(R Z7551 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7766,(R u1 Z100 1)⟩,⟨(R Z1064 u23 23),Z5258,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1830 107),Z6622,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z7251,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3885,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u88 Z1244 88),Z5686,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2028,Z6833,Z2028,Z2028⟩,⟨(R Z2786 u126 126),(R (R Z7361 u16 16) u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z603,Z4680,Z603,Z603⟩,⟨(R u26 Z1416 26),(R (R Z5809 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2214 43),(R Z6933 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7455,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1604,(R Z6234 u16 16),Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z7043,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,Z7592,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,Z3684,Z7787,Z165⟩,⟨Z1104,Z5293,Z1104,Z1104⟩,⟨Z1875,(R Z6721 u70 70),Z1875,Z1875⟩,⟨Z2628,(R Z7286 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z399 88),Z4120,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1306,Z5718,Z1306,Z1306⟩,⟨Z2060,(R Z6855 u64 64),Z2060,Z2060⟩,⟨Z2827,(R (R Z7382 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4741 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R (R Z5855 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3091 124),Z7477,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4894 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1647 u24 24) u64 64),Z6306,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7128,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3373,Z7619,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7722 u64 64),(R u65 Z27 65)⟩,⟨Z997,(R (R Z5019 u62 62) u126 126),Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6436,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z7192,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3793,(R Z7831 u64 64),Z194⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5395 u62 62) u126 126),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1939,(R Z6774 u16 16),Z1939,Z1939⟩,⟨Z2681,(R Z7311 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),Z4474,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1327 26),Z5757,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2093,(R Z6891 u70 70),Z2093,Z2093⟩,⟨(R u88 Z2873 88),Z7408,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4789 u8 8),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1516,(R (R Z6038 u16 16) u70 70),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6995 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3151 109),Z7525,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7750,(R u1 Z44 1)⟩,⟨(R u88 Z1027 88),(R (R Z5052 u62 62) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1778,Z6542,Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z7223,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5504 u62 62) u126 126),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R Z1992 u70 70),Z6800,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2753,(R Z7344 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z579,Z4586,Z579,Z579⟩,⟨Z1397,Z5789,Z1397,Z1397⟩,⟨Z2176,(R (R Z6919 u16 16) u70 70),Z2176,Z2176⟩,⟨(R u113 Z2937 113),Z7442,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4849 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1576,(R (R Z6100 u64 64) u70 70),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z7020 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R Z7560 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7774,(R u65 Z118 65)⟩,⟨(R u87 Z1070 87),Z5268,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1850,Z6646,Z1850,Z1850⟩,⟨Z2574,(R Z7256 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z343 87),(R Z4032 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u88 Z1253 88),Z5701,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2043,Z6842,Z2043,Z2043⟩,⟨Z2804,(R Z7365 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z608,(R (R Z4703 u62 62) u126 126),Z608,Z608⟩,⟨(R u26 Z1425 26),Z5819,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2224 43),(R Z6938 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),Z7459,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4870 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,(R Z6254 u16 16),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7059 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3324,Z7597,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z174,Z3691,Z7792,Z174⟩,⟨Z1114,(R (R Z5305 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1880,(R Z6729 u70 70),Z1880,Z1880⟩,⟨Z2651,(R Z7292 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z4214,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),(R (R Z5723 u62 62) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2072 u8 8),Z6863,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2832 87),(R Z7386 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4745 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1477,(R (R Z5868 u62 62) u126 126),Z1477,Z1477⟩,⟨Z2242,(R Z6963 u70 70),Z2242,Z2242⟩,⟨(R u124 Z3095 124),(R Z7482 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z936,(R (R (R Z4903 u8 8) u62 62) u126 126),Z936,Z936⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6342,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2480,(R Z7144 u64 64),Z2480,Z2480⟩,⟨Z3382,(R Z7629 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7693,(R u1 Z8 1)⟩,⟨(R Z962 u23 23),(R (R Z4950 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u88 Z1660 88),Z6374,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2485,(R Z7173 u16 16),Z2485,Z2485⟩⟩,⟨⟨Z182,Z3758,Z7804,Z182⟩,⟨(R u88 Z1125 88),Z5352,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1886,(R Z6747 u64 64),Z1886,Z1886⟩,⟨(R u124 Z2662 124),(R Z7298 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,(R (R Z4248 u62 62) u126 126),Z459,Z459⟩,⟨(R u26 Z1316 26),Z5734,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2080,Z6872,Z2080,Z2080⟩,⟨Z2843,(R Z7393 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z698 78),(R Z4768 u8 8),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1497,(R Z5966 u16 16),Z1497,Z1497⟩,⟨(R u43 Z2249 43),(R Z6969 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3100 124),(R Z7488 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7735,(R u65 Z32 65)⟩,⟨Z1005,(R (R Z5027 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1753,Z6494,Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z7198,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R Z7845 u64 64),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5417 u62 62) u126 126),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1962,Z6784,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4540,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1365,Z5767,Z1365,Z1365⟩,⟨Z2098,(R Z6903 u70 70),Z2098,Z2098⟩,⟨(R u88 Z2881 88),Z7417,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z755,(R Z4794 u8 8),Z755,Z755⟩,⟨Z1521,(R Z6052 u70 70),Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R (R Z7000 u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),Z7532,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z7758 u64 64),(R u65 Z69 65)⟩,⟨(R u88 Z1032 88),(R (R Z5206 u62 62) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1784,Z6574,Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z7240,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R u88 (R u87 Z1235 87) 88),Z5664,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2006,Z6808,Z2006,Z2006⟩,⟨Z2772,(R (R Z7352 u16 16) u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4616 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1409,Z5796,Z1409,Z1409⟩,⟨Z2201,(R (R Z6926 u16 16) u70 70),Z2201,Z2201⟩,⟨(R u124 Z2986 124),Z7448,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z811,(R (R (R Z4857 u8 8) u62 62) u126 126),Z811,Z811⟩,⟨Z1585,Z6194,Z1585,Z1585⟩,⟨(R u109 Z2327 109),(R Z7027 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3307 124),Z7579,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7779,Z139⟩,⟨(R u87 Z1084 87),Z5276,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1863,Z6694,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z7266,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4046 u8 8),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1293,Z5710,Z1293,Z1293⟩,⟨Z2049,(R Z6847 u64 64),Z2049,Z2049⟩,⟨(R u87 Z2817 87),(R Z7372 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z615,(R (R Z4716 u62 62) u126 126),Z615,Z615⟩,⟨Z1447,(R (R Z5833 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2230 107),(R Z6943 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3080 124),(R Z7467 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4878 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1615 87),(R Z6274 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7078,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3339,Z7602,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7701,(R u65 Z20 65)⟩,⟨(R u87 Z980 87),Z4994,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u88 Z1666 88),Z6406,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2495 49),(R Z7179 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z187,Z3762,(R Z7811 u64 64),Z187⟩,⟨(R u88 Z1132 88),(R (R Z5371 u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1890,Z6760,Z1890,Z1890⟩,⟨(R u124 Z2668 124),(R Z7302 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4284,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1320 26),(R (R Z5745 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2086,Z6879,Z2086,Z2086⟩,⟨(R (R Z2864 u24 24) u64 64),Z7398,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4776 u8 8),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1501,Z5998,Z1501,Z1501⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6985 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3104 124),Z7495,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z7739,(R u1 Z37 1)⟩,⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1768,Z6514,Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z7205,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3818,(R Z7851 u64 64),(R (R Z268 u8 8) u14 14)⟩,⟨(R u87 Z1187 87),Z5477,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1972,Z6788,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z7325 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4552,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R (R Z5777 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6908 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2885 88),Z7421,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z772,(R Z4805 u8 8),Z772,Z772⟩,⟨(R u78 Z1548 78),(R Z6074 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2315 109),(R Z7004 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,(R Z7538 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z7763,Z88⟩,⟨Z1039,Z5248,Z1039,Z1039⟩,⟨(R u107 Z1819 107),(R Z6598 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z7247 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3882,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 Z1239 88),Z5672,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2021,Z6813,Z2021,Z2021⟩,⟨Z2783,(R Z7357 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z597,(R (R Z4666 u62 62) u126 126),Z597,Z597⟩,⟨Z1413,Z5803,Z1413,Z1413⟩,⟨Z2206,(R (R Z6930 u16 16) u70 70),Z2206,Z2206⟩,⟨(R u43 Z3016 43),(R Z7452 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4861 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1600 87),Z6218,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),(R (R Z7033 u64 64) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z7588,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3672,Z7783,(R Z162 u8 8)⟩,⟨Z1101,(R (R Z5283 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1869,(R Z6714 u70 70),Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z7279,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4114 u62 62) u126 126),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1302 u90 90),(R (R Z5715 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2054,Z6852,Z2054,Z2054⟩,⟨Z2821,(R (R Z7376 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4732 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 Z1458 124),Z5843,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2235 107),(R Z6949 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3087 124),(R Z7473 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u26 Z901 26),(R Z4885 u8 8),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1621,(R (R Z6292 u16 16) u64 64),Z1621,Z1621⟩,⟨Z2435,Z7098,Z2435,Z2435⟩,⟨Z3357,Z7612,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7711 u64 64),(R u65 Z24 65)⟩,⟨Z991,(R (R Z5010 u62 62) u126 126),Z991,Z991⟩,⟨(R u88 Z1671 88),Z6426,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2507 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3769,(R Z7822 u64 64),Z191⟩,⟨(R Z1146 u70 70),Z5384,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1925 109),(R Z6770 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2672 124),(R (R Z7306 u16 16) u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4363 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1324 26),Z5754,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2090,(R (R Z6885 u16 16) u70 70),Z2090,Z2090⟩,⟨(R u88 Z2870 88),Z7405,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u78 Z720 78),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1513,(R Z6026 u64 64),Z1513,Z1513⟩,⟨(R u107 Z2275 107),(R (R Z6991 u64 64) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),Z7517,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7744,(R u1 Z41 1)⟩,⟨(R u88 Z1022 88),(R (R Z5045 u62 62) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1772,(R Z6532 u64 64),Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z7217,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3826,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1200 87),(R (R Z5492 u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1986,Z6795,Z1986,Z1986⟩,⟨Z2731,(R Z7330 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),Z4576,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1392,(R (R Z5784 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6916 u64 64) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),Z7436,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z776,(R Z4844 u8 8),Z776,Z776⟩,⟨Z1572,(R Z6088 u70 70),Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R (R Z7008 u64 64) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R Z7767 u64 64),(R u65 Z115 65)⟩,⟨(R Z1065 u23 23),Z5264,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1833,(R Z6628 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7253,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4006 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 Z1245 88),(R (R Z5691 u62 62) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2032,Z6834,Z2032,Z2032⟩,⟨Z2787,(R Z7362 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z605,(R (R Z4688 u62 62) u126 126),Z605,Z605⟩,⟨Z1418,(R (R Z5812 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u43 Z2221 43),(R Z6935 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7456,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z821,(R Z4867 u8 8),Z821,Z821⟩,⟨(R u87 Z1606 87),(R Z6238 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7052 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3321,Z7593,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3686,Z7788,(R Z166 u8 8)⟩,⟨Z1105,Z5294,Z1105,Z1105⟩,⟨Z1876,(R Z6722 u70 70),Z1876,Z1876⟩,⟨Z2647,Z7288,Z2647,Z2647⟩⟩,⟨⟨(R Z401 u70 70),Z4206,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u26 Z1308 26),Z5719,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2061,Z6857,Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R Z7383 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4742 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R Z5858 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2239 107),(R Z6960 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3092 124),(R Z7478 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z932,(R (R (R Z4896 u8 8) u62 62) u126 126),Z932,Z932⟩,⟨(R (R Z1648 u16 16) u64 64),Z6310,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7133,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,(R Z7622 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7728,(R u65 Z28 65)⟩,⟨Z998,Z5021,Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6438,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z7193,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,Z7837,(R u1 Z195 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5397,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1943,(R Z6775 u16 16),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7312 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,(R (R Z4506 u62 62) u126 126),Z512,Z512⟩,⟨(R u26 Z1329 26),(R (R Z5759 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2094,(R Z6892 u70 70),Z2094,Z2094⟩,⟨(R u88 Z2875 88),(R Z7410 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z724,(R Z4790 u8 8),Z724,Z724⟩,⟨Z1517,(R Z6042 u70 70),Z1517,Z1517⟩,⟨(R u45 Z2299 45),(R Z6996 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3153 u126 126),Z7526,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R Z7753 u64 64),(R u1 Z45 1)⟩,⟨(R u88 Z1028 88),(R (R Z5056 u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1779,Z6550,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z7225,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z318,Z3831,Z318,Z318⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5508 u62 62) u126 126),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R Z1993 u70 70),Z6801,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2757,(R Z7345 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R Z586 u16 16),Z4592,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1398,Z5790,Z1398,Z1398⟩,⟨Z2177,(R (R Z6921 u16 16) u70 70),Z2177,Z2177⟩,⟨Z2942,(R Z7443 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z807 78),(R Z4850 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1578,(R Z6170 u16 16),Z1578,Z1578⟩,⟨(R u109 Z2323 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3295 124),Z7561,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7775 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1071 87),Z5269,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1853,(R Z6650 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z7257,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,(R (R (R Z4041 u8 8) u62 62) u126 126),Z344,Z344⟩,⟨Z1254,(R (R Z5703 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2044,Z6843,Z2044,Z2044⟩,⟨(R Z2809 u23 23),(R Z7366 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z611,(R (R Z4704 u62 62) u126 126),Z611,Z611⟩,⟨(R u26 Z1427 26),(R (R Z5821 u62 62) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2226 107),(R Z6939 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),(R Z7460 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4871 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1611,(R Z6262 u16 16),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7064 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3325,Z7598,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z175,Z3707,(R Z7793 u64 64),Z175⟩,⟨Z1115,(R (R Z5308 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1882,(R (R Z6730 u64 64) u70 70),Z1882,Z1882⟩,⟨(R Z2652 u60 60),(R Z7293 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1312 26),Z5725,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2076,(R Z6868 u64 64),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R (R Z7387 u16 16) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4746 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1489,(R (R Z5871 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2243 43),(R Z6965 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3096 124),Z7483,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4935 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u88 Z1653 88),(R Z6346 u64 64),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2481,(R Z7157 u64 64),Z2481,Z2481⟩,⟨Z3384,(R Z7632 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3433,Z7695,(R u1 Z16 1)⟩,⟨(R u87 Z967 87),(R (R Z4964 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u88 Z1662 88),Z6386,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨Z2486,(R Z7175 u16 16),Z2486,Z2486⟩⟩,⟨⟨Z183,Z3759,Z7805,Z183⟩,⟨Z1126,Z5353,Z1126,Z1126⟩,⟨Z1887,Z6750,Z1887,Z1887⟩,⟨(R u124 Z2663 124),(R Z7299 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u26 Z462 26),Z4250,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1317 26),(R (R Z5736 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2082,(R Z6873 u64 64),Z2082,Z2082⟩,⟨Z2846,(R (R Z7394 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z700 78),(R Z4772 u8 8),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1498,Z5978,Z1498,Z1498⟩,⟨(R u43 Z2251 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3101 124),Z7491,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7736,(R u65 Z34 65)⟩,⟨Z1009,Z5030,Z1009,Z1009⟩,⟨Z1754,Z6498,Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z7199,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R Z7847 u64 64),(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5452 u62 62) u126 126),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1964,Z6785,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7321 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4546 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,Z5769,Z1371,Z1371⟩,⟨Z2099,(R Z6904 u70 70),Z2099,Z2099⟩,⟨(R u88 Z2882 88),Z7418,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z756,(R Z4795 u8 8),Z756,Z756⟩,⟨(R u26 Z1524 26),(R Z6058 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2311 45),(R Z7001 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3236 u64 64),Z7534,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7759,(R u65 Z70 65)⟩,⟨(R u88 Z1033 88),Z5207,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u43 Z1789 43),Z6586,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z7242,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3875,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5667,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2017,Z6809,Z2017,Z2017⟩,⟨Z2779,(R Z7353 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z593,Z4636,Z593,Z593⟩,⟨Z1410,Z5797,Z1410,Z1410⟩,⟨Z2202,(R (R Z6927 u16 16) u70 70),Z2202,Z2202⟩,⟨(R (R Z2997 u90 90) u126 126),Z7449,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z812,(R Z4858 u8 8),Z812,Z812⟩,⟨Z1588,Z6202,Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R (R Z7030 u64 64) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3308 124),Z7584,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7780,Z141⟩,⟨Z1093,Z5278,Z1093,Z1093⟩,⟨Z1864,(R Z6698 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7271 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,⟨Z1296,Z5711,Z1296,Z1296⟩,⟨Z2050,Z6849,Z2050,Z2050⟩,⟨Z2818,(R Z7373 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z616,Z4718,Z616,Z616⟩,⟨(R u124 Z1448 124),(R (R Z5837 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2232 107),(R Z6944 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3082 124),Z7468,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4879 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1616 87),(R Z6278 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7081 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3351,Z7603,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7703,(R u65 Z21 65)⟩,⟨Z982,Z4997,Z982,Z982⟩,⟨(R u88 Z1668 88),Z6410,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2500 49),(R Z7182 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z188,Z3763,(R Z7814 u64 64),Z188⟩,⟨(R u88 Z1134 88),Z5377,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1892 45),(R Z6763 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2669 124),(R Z7303 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4300,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1321 26),(R (R Z5748 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2087,(R Z6880 u64 64),Z2087,Z2087⟩,⟨(R (R Z2865 u24 24) u64 64),Z7401,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4777 u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1503,Z6006,Z1503,Z1503⟩,⟨(R u107 Z2272 107),(R Z6987 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,Z7498,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7740 u64 64),(R u1 Z38 1)⟩,⟨Z1019,Z5038,Z1019,Z1019⟩,⟨Z1769,Z6518,Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z7210,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3820,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1189 87),(R (R Z5479 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1975,Z6789,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7326 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4556,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,Z5779,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6910 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2886 88),(R Z7422 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z773,(R (R (R Z4811 u8 8) u62 62) u126 126),Z773,Z773⟩,⟨(R u78 Z1553 78),(R Z6078 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),(R Z7005 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3246,Z7541,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z7764,(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5256 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z6600 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z7248,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3883,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 Z1240 88),(R (R Z5678 u62 62) u126 126),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2025,(R Z6817 u64 64),Z2025,Z2025⟩,⟨(R Z2784 u126 126),(R Z7358 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z599,(R (R Z4668 u62 62) u126 126),Z599,Z599⟩,⟨(R u26 Z1414 26),(R (R Z5805 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2212 43),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),Z7453,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4863 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1601,(R Z6230 u64 64),Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z7034 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7589,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3675,Z7784,(R Z163 u8 8)⟩,⟨Z1102,Z5287,Z1102,Z1102⟩,⟨Z1870,(R (R Z6715 u16 16) u70 70),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7281,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z397,(R (R Z4116 u62 62) u126 126),Z397,Z397⟩,⟨(R Z1304 u90 90),Z5716,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2055,Z6853,Z2055,Z2055⟩,⟨(R u87 Z2822 87),(R Z7377 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4734 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u124 Z1459 124),(R (R Z5845 u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2236 107),(R Z6950 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3089 124),Z7474,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z906,(R (R (R Z4887 u8 8) u62 62) u126 126),Z906,Z906⟩,⟨Z1625,Z6298,Z1625,Z1625⟩,⟨(R Z2456 u64 64),Z7118,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,Z7613,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7714,(R u65 Z25 65)⟩,⟨Z992,Z5012,Z992,Z992⟩,⟨Z1674,Z6430,Z1674,Z1674⟩,⟨(R u113 Z2508 113),Z7189,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3773,Z7828,Z192⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5386,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u109 Z1930 109),(R Z6771 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2674 124),(R Z7307 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z500,(R (R Z4364 u62 62) u126 126),Z500,Z500⟩,⟨(R u26 Z1325 26),Z5755,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2091,(R Z6886 u70 70),Z2091,Z2091⟩,⟨Z2871,Z7406,Z2871,Z2871⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4783 u8 8),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1514,(R Z6028 u64 64),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6992 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3147 109),(R Z7521 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7747 u64 64),(R u1 Z42 1)⟩,⟨Z1025,Z5046,Z1025,Z1025⟩,⟨Z1774,Z6534,Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z7218,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3827,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5497 u62 62) u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1990,Z6797,Z1990,Z1990⟩,⟨Z2734,(R (R Z7331 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z559,(R (R Z4582 u62 62) u126 126),Z559,Z559⟩,⟨Z1394,Z5785,Z1394,Z1394⟩,⟨Z2155,(R (R Z6917 u16 16) u70 70),Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z7438,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z804 78),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1573,(R Z6094 u70 70),Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z7012 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,Z7553,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7768 u64 64),(R u65 Z116 65)⟩,⟨Z1067,(R (R Z5266 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1837,Z6630,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z7254,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,(R Z4008 u8 8),Z341,Z341⟩,⟨(R u88 Z1246 88),(R (R Z5696 u62 62) u126 126),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2038,Z6835,Z2038,Z2038⟩,⟨Z2795,(R Z7363 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z606,(R (R Z4701 u62 62) u126 126),Z606,Z606⟩,⟨Z1419,(R (R Z5816 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2222 43),(R Z6936 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7457,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z828,(R Z4868 u8 8),Z828,Z828⟩,⟨(R u87 Z1607 87),(R Z6242 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2360 109),(R Z7053 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,Z7595,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3688,(R Z7790 u64 64),(R Z167 u8 8)⟩,⟨Z1112,(R (R Z5296 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1877,(R Z6724 u70 70),Z1877,Z1877⟩,⟨(R Z2649 u60 60),(R Z7289 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z406,Z4208,Z406,Z406⟩,⟨(R u26 Z1309 26),Z5720,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2063,Z6858,Z2063,Z2063⟩,⟨Z2830,(R Z7384 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4743 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R (R Z5862 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2240 107),(R Z6961 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3093 124),Z7479,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4897 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6314,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7136 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3378,(R Z7626 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7729 u64 64),(R u65 Z29 65)⟩,⟨Z999,Z5022,Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6442,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z7194,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R Z7839 u64 64),(R u1 Z200 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5404,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1955,(R (R Z6778 u16 16) u64 64),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7314 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4508 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1330 26),Z5763,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2095,(R Z6897 u70 70),Z2095,Z2095⟩,⟨(R u88 Z2876 88),Z7412,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4791 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,(R Z6044 u70 70),Z1518,Z1518⟩,⟨(R u45 Z2300 45),(R Z6997 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z7527,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7754,(R u65 Z63 65)⟩,⟨Z1029,Z5196,Z1029,Z1029⟩,⟨Z1780,Z6554,Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R Z7226 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3854,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5653,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R Z1994 u70 70),Z6802,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2759 u62 62),(R Z7347 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4598,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1400,Z5791,Z1400,Z1400⟩,⟨Z2178,(R (R Z6922 u16 16) u70 70),Z2178,Z2178⟩,⟨Z2946,Z7444,Z2946,Z2946⟩⟩,⟨⟨Z808,(R Z4852 u8 8),Z808,Z808⟩,⟨Z1579,Z6174,Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z7023 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3296 124),(R Z7563 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7776,(R u65 Z127 65)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨Z1856,Z6658,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z7261,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1255 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2046,Z6844,Z2046,Z2046⟩,⟨(R Z2810 u23 23),(R Z7368 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z612,(R (R Z4713 u62 62) u126 126),Z612,Z612⟩,⟨Z1430,(R (R Z5826 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2227 107),(R Z6940 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),Z7462,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4872 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1612 87),(R Z6264 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7067 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,Z7599,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z176,Z3708,(R Z7795 u64 64),Z176⟩,⟨(R Z1121 u24 24),Z5309,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1883,Z6738,Z1883,Z1883⟩,⟨(R Z2653 u60 60),(R Z7294 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4238,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1313 26),Z5728,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2077,Z6869,Z2077,Z2077⟩,⟨Z2834,(R Z7388 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u109 Z660 109),(R Z4747 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1493,(R Z5954 u70 70),Z1493,Z1493⟩,⟨(R u43 Z2244 43),(R Z6966 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3097 124),Z7484,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z958 u23 23),Z4940,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1655,(R Z6348 u64 64),Z1655,Z1655⟩,⟨Z2482,(R Z7162 u64 64),Z2482,Z2482⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32579 ok32579)
