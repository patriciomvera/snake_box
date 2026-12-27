import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15906726091) (lf 6936714436824497684488) (lf 57349)) (node (lf 7969714099905612644488) (lf 3211601) (lf 7674611236765148987428) (lf 7969714099905612644488)) (node (lf 102816619585683) (lf 123154966773776) (lf 102816619585683) (lf 102816619585683)) (node (lf 121509793800333) (lf 1144027563506122796) (lf 121509793800333) (lf 121509793800333))) (node (node (lf 13745036271621) (lf 2023607) (lf 6936714439023520940044) (lf 13745036271621)) (node (lf 29140078370853) (lf 3539327) (lf 8707718980185845383210) (lf 29140078370853)) (node (lf 103916399648923) (lf 9371954879332323426328) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728707) (lf 7822284278442500816950) (lf 1728707) (lf 1728707))) (node (node (lf 1171471) (lf 3350935) (lf 7231970431693979353102) (lf 1171471)) (node (lf 128104984289417) (lf 1008913530189774888) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200686117023) (lf 13422362652) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 1004406080123928584) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1204243) (lf 3359023) (lf 792724804620124198) (lf 1204243)) (node (lf 105015240155307) (lf 1008918479804039244) (lf 105015240155307) (lf 105015240155307)) (node (lf 15503843527) (lf 900812289283096616) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1062972118612672548) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1204359) (lf 69826438324303) (lf 7010555456314998652936) (lf 1204359)) (node (lf 10478164998020038606868) (lf 3490139) (lf 7231970443788607258660) (lf 10478164998020038606868)) (node (lf 64324987297813) (lf 7526983234382605828120) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 7527109347266800336942) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 84122371432581) (lf 2056435) (lf 7674611223571009454092) (lf 84122371432581)) (node (lf 30239724216359) (lf 107212584484888) (lf 8707746005082144538672) (lf 30239724216359)) (node (lf 1548349) (lf 1008898681950502940) (lf 1548349) (lf 1548349)) (node (lf 974937) (lf 7822284280641524072506) (lf 974937) (lf 974937))) (node (node (lf 113810124955783) (lf 3440913) (lf 1098966279941685268) (lf 113810124955783)) (node (lf 1053944579064422562) (lf 878301994572759086) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9371806279240076607646) (lf 954849988058644510) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510321749) (lf 950367282910494732) (lf 6510321749) (lf 6510321749))) (node (node (lf 46732801187861) (lf 3522869) (lf 1044928582776586282) (lf 46732801187861)) (node (lf 131404458746023) (lf 684626311150501904) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614601) (lf 8265006128515753967656) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 950362887279837232) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 2483200005) (lf 1144045712696983726) (lf 7674728314962298044424) (lf 2483200005)) (node (lf 105014032031887) (lf 3178857) (lf 8560081975002093977638) (lf 105014032031887)) (node (lf 12819292327) (lf 783709901536215064) (lf 12819292327) (lf 12819292327)) (node (lf 1712209) (lf 864791188308672564) (lf 1712209) (lf 1712209))) (node (node (lf 1006739467) (lf 137455329968316) (lf 7674692288364302270476) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 13086654492) (lf 8560226102284798001212) (lf 8486322024707295297670)) (node (lf 1564735) (lf 954858784151683100) (lf 1564735) (lf 1564735)) (node (lf 1827015) (lf 112163071557696) (lf 1827015) (lf 1827015))) (node (node (lf 44531361882121) (lf 3375389) (lf 8781415872393642328084) (lf 44531361882121)) (node (lf 59926672416805) (lf 139651063988276) (lf 59926672416805) (lf 59926672416805)) (node (lf 12953460897) (lf 100066161770526) (lf 12953460897) (lf 12953460897)) (node (lf 1843423) (lf 90170691575844) (lf 1843423) (lf 1843423))) (node (node (lf 3691192343) (lf 3244351) (lf 1062947379332612146) (lf 3691192343)) (node (lf 35737416605737) (lf 6862945479326081286160) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663051) (lf 918829986595848236) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 1071979319478042684) (lf 108203214782563847118569510) (lf 108203214782563847118569510)))) (node (node (node (lf 2617319431) (lf 1675403390463279156) (lf 8707529812508821061644) (lf 2617319431)) (node (lf 123708011454609) (lf 3482023) (lf 7231916403891613597738) (lf 123708011454609)) (node (lf 1581209) (lf 9371765728147973521432) (lf 1581209) (lf 1581209)) (node (lf 114912858284177) (lf 13422362676) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 42332338626571) (lf 1148553160883421374) (lf 801728704132038670) (lf 42332338626571)) (node (lf 92919941079177) (lf 89620801224734) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705567) (lf 1008906378532012060) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272265) (lf 123158993305676) (lf 15101272265) (lf 15101272265))) (node (node (lf 88520417976457) (lf 3309861) (lf 8707718968091217477652) (lf 88520417976457)) (node (lf 34637904994319) (lf 12482797626) (lf 34637904994319) (lf 34637904994319)) (node (lf 125908377215173) (lf 8265096195010743402526) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 116012436684880) (lf 876647) (lf 876647))) (node (node (lf 1261056275853262856) (lf 3293511) (lf 1071964474192019524) (lf 1261056275853262856)) (node (lf 105564995960976) (lf 7084369458605781860368) (lf 105564995960976) (lf 105564995960976)) (node (lf 100344237589254090412032012) (lf 1144014369366392876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059530792) (lf 6936642379230459625480) (lf 1621353597059530792) (lf 1621353597059530792))))) (node (node (node (node (lf 90119) (lf 16040943787) (lf 6494001586253917896712) (lf 90119)) (node (lf 1946378251) (lf 3424597) (lf 6567833613938326896676) (lf 1946378251)) (node (lf 1089971177395601554) (lf 83565836730392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117504253868195217548) (lf 15033172012) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 40134926082057) (lf 16577781943) (lf 8707601870102859120652) (lf 40134926082057)) (node (lf 29140078338053) (lf 878285499884830736) (lf 9003074050948594499626) (lf 29140078338053)) (node (lf 105015911276715) (lf 864777994168942620) (lf 105015911276715) (lf 105015911276715)) (node (lf 64327135043605) (lf 9371846809433940754486) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 43433863667727) (lf 3227913) (lf 8781496933888400261134) (lf 43433863667727)) (node (lf 32438747504683) (lf 10939170860) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015911243935) (lf 954876376337989660) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056413) (lf 950349690724188172) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 3244337) (lf 882796797167697958) (lf 10134659219)) (node (lf 97318524477583) (lf 14228414548) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120453701) (lf 6863008542915004121128) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1004406082137194534) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 1335435) (lf 13503584176538450182190) (lf 8781442887394336833544) (lf 1335435)) (node (lf 1302559) (lf 3408225) (lf 8781496945983028166692) (lf 1302559)) (node (lf 11363716799950764670996) (lf 7822176175558769311768) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 131405666967751) (lf 9371783754641110941742) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 110512261111941) (lf 17114816747) (lf 6567833600744187363340) (lf 110512261111941)) (node (lf 88859811084653856798556166) (lf 107212584615960) (lf 8560136024794692288562) (lf 88859811084653856798556166)) (node (lf 33539064504365) (lf 100059182366748) (lf 33539064504365) (lf 33539064504365)) (node (lf 974919) (lf 112162668904506) (lf 974919) (lf 974919))) (node (node (lf 7600842263877932630150) (lf 3358995) (lf 6936714443421567451156) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 11678277678) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362592305) (lf 7084333437505344225310) (lf 4362592305) (lf 4362592305)) (node (lf 6241820701) (lf 1062965519932293132) (lf 6241820701) (lf 6241820701))) (node (node (lf 117108257235091) (lf 3473719) (lf 801737501433020464) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 711647907975233552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906181) (lf 109962437656616) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1044951123838697520) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 10000343173) (lf 9372022478413690945710) (lf 9002947931467330224136) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 3342697) (lf 8560090982201348735014) (lf 8191210140627843104910)) (node (lf 105015642841255) (lf 864774695634239512) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750412361) (lf 1144014369366392884) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 2885804043) (lf 134156258083004) (lf 9002857861673805905932) (lf 2885804043)) (node (lf 57727112241189) (lf 107215269134364) (lf 8781695117560772362300) (lf 57727112241189)) (node (lf 69823350956091) (lf 100059182432284) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076798002143725928598) (lf 116561118134336) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10035389090457605750796) (lf 3490077) (lf 7674638249566820237332) (lf 10035389090457605750796)) (node (lf 33538124849165) (lf 12215148598) (lf 33538124849165) (lf 33538124849165)) (node (lf 1614019) (lf 8264979101420431556638) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 116009618112550) (lf 1843297) (lf 1843297))) (node (node (lf 10671562903) (lf 3408193) (lf 882808891795603516) (lf 10671562903)) (node (lf 91880723694654925561987088) (lf 79168327221264) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13893214411) (lf 109955995041836) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 6272523563778688778248) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 9597689991) (lf 16443662549) (lf 792721504743063564) (lf 9597689991)) (node (lf 1008911880453079184) (lf 3342709) (lf 9002803834970951778346) (lf 1008911880453079184)) (node (lf 34638710399027) (lf 7527136356769936703512) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709085556881) (lf 1008922871206674484) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 42334217707533) (lf 25770836032) (lf 1071944681774759950) (lf 42334217707533)) (node (lf 128104984289447) (lf 819744752982736926) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216607263) (lf 918836583665713180) (lf 69823216607263) (lf 69823216607263)) (node (lf 14564270233) (lf 123159127523406) (lf 14564270233) (lf 14564270233))) (node (node (lf 114909770817677) (lf 3227943) (lf 765702107344224292) (lf 114909770817677)) (node (lf 25841409253391) (lf 918839888039215168) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412670172896167502018) (lf 9371954882630858309662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 130852622024787) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 88520954929289) (lf 3457353) (lf 1099008062188847212) (lf 88520954929289)) (node (lf 32439284441139) (lf 9371783738148436525072) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323595) (lf 12482723884) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241481) (lf 738678308946083848) (lf 15638241481) (lf 15638241481))))) (node (node (node (node (lf 548883) (lf 1639370194860933196) (lf 8560036922513145774088) (lf 548883)) (node (lf 10671579275) (lf 3359063) (lf 8560081973902582349860) (lf 10671579275)) (node (lf 33538661834773) (lf 900803493189877784) (lf 33538661834773) (lf 33538661834773)) (node (lf 8707854109071898083468) (lf 837765192095268910) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 79791760605869319544422404) (lf 2007257) (lf 6494001588452941152268) (lf 79791760605869319544422404)) (node (lf 88255274414891845003001860) (lf 878301992559493136) (lf 7010609521500759752752) (lf 88255274414891845003001860)) (node (lf 102816351084699) (lf 954849988058529820) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 87420906365063) (lf 3244301) (lf 765699907515662356) (lf 87420906365063)) (node (lf 58827831877675) (lf 102265520603180) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200551833775) (lf 15033171996) (lf 140200551833775) (lf 140200551833775)) (node (lf 1728715) (lf 950352989259120652) (lf 1728715) (lf 1728715))) (node (node (lf 12013723795) (lf 3227955) (lf 1071947981517602854) (lf 12013723795)) (node (lf 131403519221903) (lf 15033720928) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166948361) (lf 9371765736944066543656) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 950363986388828202) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 7158066364012550996100) (lf 140203773485263) (lf 7231970428395444469768) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 3514795) (lf 8781713118765142343716) (lf 10551960982613777399822)) (node (lf 11437260579116744491030) (lf 819738698689380376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 113813078204559) (lf 8265006131814288850990) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 110512261243017) (lf 16846332141) (lf 7674638245168773726220) (lf 110512261243017)) (node (lf 127005338443943) (lf 918841536568459288) (lf 7674701321951836094524) (lf 127005338443943)) (node (lf 35738221977629) (lf 116553870049308) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777875) (lf 9371900854828492554298) (lf 1777875) (lf 1777875))) (node (node (lf 1187857) (lf 3277077) (lf 6494001592850987663380) (lf 1187857)) (node (lf 33538124898341) (lf 107214597963828) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691421873) (lf 864777994169122846) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843421) (lf 950352989393338382) (lf 1843421) (lf 1843421))) (node (node (lf 116558434312338) (lf 3391803) (lf 936845490254381104) (lf 116558434312338)) (node (lf 8781505959233624260750) (lf 1143993478645252112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 9371873823335123632168) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 950362887414054962) (lf 1892455) (lf 1892455)))) (node (node (node (lf 11074117765) (lf 16443662515) (lf 7674485122781442850828) (lf 11074117765)) (node (lf 106113677910169) (lf 3309933) (lf 8560136018197622521894) (lf 106113677910169)) (node (lf 12953510057) (lf 954846689523826712) (lf 12953510057) (lf 12953510057)) (node (lf 44535388905489) (lf 900825483422728244) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 13624254603) (lf 8523800639) (lf 8707908114877520871436) (lf 13624254603)) (node (lf 26940786647049) (lf 116559171977244) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356146207) (lf 112155286732828) (lf 35738356146207) (lf 35738356146207)) (node (lf 5973385241) (lf 7822338331533634011208) (lf 5973385241) (lf 5973385241))) (node (node (lf 88520417992845) (lf 3440927) (lf 9002812830075578630164) (lf 88520417992845)) (node (lf 1433647) (lf 1144021519950659638) (lf 1433647) (lf 1433647)) (node (lf 46734412161093) (lf 7527136360068471586846) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 116010289201200) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10671546503) (lf 3522881) (lf 1071960076145508412) (lf 10671546503)) (node (lf 11215908654132681310224) (lf 1143993478645383184) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8634004080183119200394) (lf 123151745187884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 10134610055) (lf 16443547861) (lf 1044923083876270092) (lf 10134610055)) (node (lf 319523) (lf 3219847) (lf 8781451913285289263146) (lf 319523)) (node (lf 94902964506261946789871642) (lf 7822320290746845429784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 941365585509941392) (lf 1144037459110920244) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 112709673787531) (lf 3195139) (lf 8560036925811680657422) (lf 112709673787531)) (node (lf 11879653541) (lf 918841536971112478) (lf 11879653541) (lf 11879653541)) (node (lf 106115691405487) (lf 1144016568389681180) (lf 106115691405487) (lf 106115691405487)) (node (lf 1007709) (lf 139652204838996) (lf 1007709) (lf 1007709))) (node (node (lf 114910844559497) (lf 3424553) (lf 855774099891798052) (lf 114910844559497)) (node (lf 61026049810447) (lf 12886237248) (lf 61026049810447) (lf 61026049810447)) (node (lf 8412670172895966150788) (lf 6715398561528040243240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 950352990869733412) (lf 1876163) (lf 1876163))) (node (node (lf 10805780629) (lf 3440973) (lf 6567788577942053109796) (lf 10805780629)) (node (lf 63225878454323) (lf 105562780467216) (lf 63225878454323) (lf 63225878454323)) (node (lf 130305886871693) (lf 954873077803057196) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 801728703729385480) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 1204357) (lf 15906726093) (lf 7674611221371986198536) (lf 1204357)) (node (lf 837756402512576650) (lf 3539287) (lf 6936777502612443775012) (lf 837756402512576650)) (node (lf 64324987412501) (lf 10200776728) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 7822239238048180518958) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 92918464454791) (lf 8523833451) (lf 6567806579146423091212) (lf 92918464454791)) (node (lf 125355601207458) (lf 1008913528579162128) (lf 8707709976285125509168) (lf 125355601207458)) (node (lf 9224227824150620029082) (lf 819747494782369820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002018649834406036) (lf 9371954895824997842998) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 113811198713999) (lf 3293455) (lf 855771900063236116) (lf 113811198713999)) (node (lf 90068884532266470469812234) (lf 1597484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9371810785588751548590) (lf 92369580261406) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1663131) (lf 950362884863918092) (lf 1663131) (lf 1663131))) (node (node (lf 46730922074131) (lf 3375413) (lf 846770199171924010) (lf 46730922074131)) (node (lf 105015105904783) (lf 1144037463741677664) (lf 105015105904783) (lf 105015105904783)) (node (lf 99135754527527676485877768) (lf 9371783751342576058408) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1062965521945559082) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 2483101701) (lf 140203773452463) (lf 8781496930589865377800) (lf 2483101701)) (node (lf 105014166282395) (lf 3228003) (lf 7010528451209908797478) (lf 105014166282395)) (node (lf 12819292339) (lf 954846689523761176) (lf 12819292339) (lf 12819292339)) (node (lf 8191291231262545068174) (lf 123156980039726) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 7379454317793297612932) (lf 16443613373) (lf 6936777489418304241676) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 1144021517937393688) (lf 7674728343549600366652) (lf 6715398561535624495238)) (node (lf 11658630518499585720364) (lf 95661001654300) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1777815) (lf 7600959383852160712768) (lf 1777815) (lf 1777815))) (node (node (lf 26939175854089) (lf 3424537) (lf 8781397857995132813332) (lf 26939175854089)) (node (lf 59927477723179) (lf 426019) (lf 59927477723179) (lf 59927477723179)) (node (lf 106115691323553) (lf 6863008537417445982238) (lf 106115691323553) (lf 106115691323553)) (node (lf 794719) (lf 122606285127700) (lf 794719) (lf 794719))) (node (node (lf 1237015) (lf 3178813) (lf 1098975076840013872) (lf 1237015)) (node (lf 26941189365777) (lf 86871082516496) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560226109437932765320) (lf 9371954888128416448552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986864231) (lf 1062952873400885308) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 13221798021) (lf 2007157) (lf 6493920523659648335884) (lf 13221798021)) (node (lf 123708011454623) (lf 3244399) (lf 8781505954281794551846) (lf 123708011454623)) (node (lf 1499305) (lf 7379517368183718068248) (lf 1499305) (lf 1499305)) (node (lf 114912858317001) (lf 12885426228) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 11476885643) (lf 140204310388927) (lf 738678309348737038) (lf 11476885643)) (node (lf 10920940892388331929636) (lf 1335324) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 34638576148511) (lf 139646432870428) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272277) (lf 123158724870216) (lf 15101272277) (lf 15101272277))) (node (node (lf 97316511015049) (lf 3178789) (lf 8707709960891962720276) (lf 97316511015049)) (node (lf 61026184060971) (lf 954870335869190202) (lf 61026184060971) (lf 61026184060971)) (node (lf 97926681115941660810297348) (lf 9371810767442782191646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 116011094507580) (lf 843877) (lf 843877))) (node (node (lf 1261021641035644936) (lf 3227973) (lf 1071961175657136190) (lf 1261021641035644936)) (node (lf 106114751733905) (lf 864770297587728400) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388872717) (lf 918834384642424876) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 6936615357632695353352) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 13356032135) (lf 7986798647) (lf 6125057699778824273932) (lf 13356032135)) (node (lf 1368227) (lf 3408255) (lf 8560136020396645777450) (lf 1368227)) (node (lf 105016045559987) (lf 8265096191712208519192) (lf 105016045559987) (lf 105016045559987)) (node (lf 696403) (lf 102266795671606) (lf 696403) (lf 696403))) (node (node (lf 918813498284261508) (lf 3285391) (lf 6936768483318561112078) (lf 918813498284261508)) (node (lf 15637749925) (lf 13087522846) (lf 15637749925) (lf 15637749925)) (node (lf 106115691372703) (lf 954868679756480540) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 116009215262728) (lf 679963) (lf 679963))) (node (node (lf 7674638247921714299016) (lf 3244331) (lf 1062939682751217700) (lf 7674638247921714299016)) (node (lf 61027123585039) (lf 1008916280780783688) (lf 61027123585039) (lf 61027123585039)) (node (lf 98531217785703672605851654) (lf 9371729708147047514152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 950357388916310052) (lf 1892547) (lf 1892547))) (node (node (lf 10805780617) (lf 3408207) (lf 6494019616045590200356) (lf 10805780617)) (node (lf 92487031319406406334308386) (lf 112159850332176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306960662733) (lf 1008918473160097836) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960523) (lf 1062937482117349384) (lf 7449960523) (lf 7449960523)))))) (node (node (node (node (node (lf 90117) (lf 15906726059) (lf 7674584199774221926408) (lf 90117)) (node (lf 1269787) (lf 3244369) (lf 8560054952304818077732) (lf 1269787)) (node (lf 133603213598867) (lf 9371954874934276915216) (lf 133603213598867) (lf 133603213598867)) (node (lf 130305886822541) (lf 1008922871206674476) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 22541666230281) (lf 17114783987) (lf 7010501415318493364236) (lf 22541666230281)) (node (lf 24741763391493) (lf 3178881) (lf 8781505956480817807402) (lf 24741763391493)) (node (lf 138001394393267) (lf 139648178307096) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990867) (lf 8265006136212335362102) (lf 1990867) (lf 1990867))) (node (node (lf 25840603766799) (lf 3547567) (lf 7674692289463813898254) (lf 25840603766799)) (node (lf 15637749897) (lf 11275624488) (lf 15637749897) (lf 15637749897)) (node (lf 105015911309487) (lf 1144024264971190300) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827037) (lf 950373879711924232) (lf 1827037) (lf 1827037))) (node (node (lf 3422724115) (lf 3457327) (lf 801732003874881574) (lf 3422724115)) (node (lf 97318524510351) (lf 13691805772) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165191) (lf 918826688061014056) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 950352991003951142) (lf 1990851) (lf 1990851)))) (node (node (node (lf 1335431) (lf 61030076637231) (lf 7674638242969750470664) (lf 1335431)) (node (lf 10478164998020038606860) (lf 3539291) (lf 7674692301558441803812) (lf 10478164998020038606860)) (node (lf 11363464594523139899412) (lf 8264852997332330070040) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 100949364644900102929465358) (lf 7822257252446690033710) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 92918464454789) (lf 2056427) (lf 8560054939110678544396) (lf 92918464454789)) (node (lf 56628540203047) (lf 878288798956634136) (lf 8707908134668730171440) (lf 56628540203047)) (node (lf 35738222026805) (lf 11274616860) (lf 35738222026805) (lf 35738222026805)) (node (lf 729111) (lf 8265006138411358617658) (lf 729111) (lf 729111))) (node (node (lf 113811198828687) (lf 3457297) (lf 6272631656766815633428) (lf 113811198828687)) (node (lf 1053937981793255562) (lf 878304193596047406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1581121) (lf 1008893184392396830) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 1004410478438940684) (lf 6510321741) (lf 6510321741))) (node (node (lf 83417800140907063963435012) (lf 3359031) (lf 1062942981286101034) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 7822104113566684741648) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 105564391079976) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1004406082808283184) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 4630683653) (lf 1076488969238724782) (lf 8560226073697495678984) (lf 4630683653)) (node (lf 105014031999119) (lf 3211625) (lf 8707655927592038826022) (lf 105014031999119)) (node (lf 12819292311) (lf 7379481339386699038744) (lf 12819292311) (lf 12819292311)) (node (lf 44535523156041) (lf 954863182198259764) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 2885787659) (lf 137455329837244) (lf 8560136003903971360780) (lf 2885787659)) (node (lf 1384489) (lf 100066497314844) (lf 8707800054874742849596) (lf 1384489)) (node (lf 35738356244535) (lf 1008901980485435420) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023623) (lf 7822347334334842257472) (lf 2023623) (lf 2023623))) (node (node (lf 44533509398541) (lf 3391773) (lf 6567833605142233874452) (lf 44533509398541)) (node (lf 33538393350157) (lf 878307492667850806) (lf 33538393350157) (lf 33538393350157)) (node (lf 869299194305052832) (lf 9371765731446508404766) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1827023) (lf 116009483894820) (lf 1827023) (lf 1827023))) (node (node (lf 2080563207) (lf 3277119) (lf 1071954578587369522) (lf 2080563207)) (node (lf 26941055115281) (lf 7822176171160722800656) (lf 26941055115281) (lf 26941055115281)) (node (lf 5302231115) (lf 11677319212) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 5239505895649074839560) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 2617368583) (lf 13724904574675183108148) (lf 738678309214519308) (lf 2617368583)) (node (lf 864779649745617040) (lf 3178869) (lf 7674638261661448142890) (lf 864779649745617040)) (node (lf 1384601) (lf 102264782405656) (lf 1384601) (lf 1384601)) (node (lf 123709085573265) (lf 954875276826345524) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 15944059559941) (lf 9408965512754617893054) (lf 846764700405825550) (lf 15944059559941)) (node (lf 128104447402149) (lf 107212987269150) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638307647519) (lf 12214255644) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843417) (lf 9371954907919625748556) (lf 1843417) (lf 1843417))) (node (node (lf 97316510998665) (lf 3326245) (lf 8781505944386189901844) (lf 97316510998665)) (node (lf 61027123601455) (lf 13087752250) (lf 61027123601455) (lf 61027123601455)) (node (lf 117111478853765) (lf 116558836432926) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 122609506451536) (lf 942183) (lf 942183))) (node (node (lf 1261056275853246472) (lf 3375433) (lf 1098992669026058320) (lf 1261056275853246472)) (node (lf 864788446912512144) (lf 100065222246416) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 100344827885064449117683724) (lf 900822184887795756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353596925313064) (lf 7010429355525432049672) (lf 1621353596925313064) (lf 1621353596925313064))))) (node (node (node (node (lf 155655) (lf 16846250155) (lf 6567788562548890320904) (lf 155655)) (node (lf 3959660571) (lf 3473749) (lf 6936768495413189017636) (lf 3959660571)) (node (lf 1089973376418857106) (lf 83566373601304) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8707800064226900869260) (lf 1144037459110920236) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 79790579942186610048679940) (lf 2023669) (lf 8781388846397831544844) (lf 79790579942186610048679940)) (node (lf 88253503491431971867082756) (lf 107212047613968) (lf 6936777509209513541680) (lf 88253503491431971867082756)) (node (lf 105015911276699) (lf 900806791724777500) (lf 105015911276699) (lf 105015911276699)) (node (lf 102762974726248130400632900) (lf 112162400469046) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 81604190059559036492267526) (lf 3293449) (lf 8781505941087655018510) (lf 81604190059559036492267526)) (node (lf 25841543503883) (lf 13086654508) (lf 25841543503883) (lf 25841543503883)) (node (lf 140200551866543) (lf 13825064988) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810587) (lf 1004392886252634124) (lf 1810587) (lf 1810587))) (node (node (lf 10403094675) (lf 3260721) (lf 936839992696242214) (lf 10403094675)) (node (lf 131403519221927) (lf 14228676692) (lf 131403519221927) (lf 131403519221927)) (node (lf 40136939708425) (lf 7084369471799921393704) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 950356289807319082) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 1597579) (lf 13503516619794991923246) (lf 7674647250169005228040) (lf 1597579)) (node (lf 34636696838159) (lf 3440993) (lf 9002857874867945439268) (lf 34636696838159)) (node (lf 1499191) (lf 92369177608216) (lf 1499191) (lf 1499191)) (node (lf 114912858267791) (lf 7527136368864564609070) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 92919001391241) (lf 17114816699) (lf 6936768482219049484300) (lf 92919001391241)) (node (lf 88859811120682653817520134) (lf 107212584681496) (lf 8707709977384637136946) (lf 88859811120682653817520134)) (node (lf 33539064504349) (lf 102258474057756) (lf 33539064504349) (lf 33539064504349)) (node (lf 581655) (lf 113262180548666) (lf 581655) (lf 581655))) (node (node (lf 7600842271574581174410) (lf 3391763) (lf 7010501419716539875348) (lf 7600842271574581174410)) (node (lf 33538393350187) (lf 13087653934) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362575921) (lf 95668115193886) (lf 4362575921) (lf 4362575921)) (node (lf 6241755165) (lf 1062972117002059788) (lf 6241755165) (lf 6241755165))) (node (node (lf 117108257235077) (lf 3506487) (lf 846773497706807344) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 756683904920027152) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 7822338313941447966760) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1044957720908464176) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 11074084997) (lf 1990771) (lf 720654015100207116) (lf 11074084997)) (node (lf 8191210140627843072142) (lf 3178861) (lf 7010609516003201613862) (lf 8191210140627843072142)) (node (lf 105015642742935) (lf 900803493190074392) (lf 105015642742935) (lf 105015642742935)) (node (lf 44535523123217) (lf 954865381221548084) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 9597722763) (lf 2089087) (lf 7674701295563557027852) (lf 9597722763)) (node (lf 26940786663433) (lf 112161125400604) (lf 8781713131959281877052) (lf 26940786663433)) (node (lf 35738356211759) (lf 102258474123292) (lf 35738356211759) (lf 35738356211759)) (node (lf 1777753) (lf 9371900858127027437632) (lf 1777753) (lf 1777753))) (node (node (lf 10035389090457605750792) (lf 3522845) (lf 8707655917696434176020) (lf 10035389090457605750792)) (node (lf 59927477723173) (lf 12214362166) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630403) (lf 102265185058846) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 122606687879206) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268893319) (lf 3440961) (lf 936852087324147772) (lf 10268893319)) (node (lf 11215908654132681343016) (lf 819734300642869264) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15772262603) (lf 112155286732844) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 6493884492663606050824) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 10134560903) (lf 2007269) (lf 846764700271607820) (lf 10134560903)) (node (lf 8265006124671624741008) (lf 3252619) (lf 6936777505910978658346) (lf 8265006124671624741008)) (node (lf 34638710399019) (lf 7822284261949826400280) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709085524113) (lf 14227767348) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 42334217805837) (lf 211114689036352) (lf 6936714440123032567822) (lf 42334217805837)) (node (lf 11342766217) (lf 878301993499017246) (lf 11342766217) (lf 11342766217)) (node (lf 96114251527134608856891438) (lf 954865381221548060) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1777817) (lf 139651802185806) (lf 1777817) (lf 1777817))) (node (node (lf 114910844559501) (lf 3260711) (lf 792723705108496420) (lf 114910844559501)) (node (lf 61026049810471) (lf 918841539252813888) (lf 61026049810471) (lf 61026049810471)) (node (lf 7822338331541218279556) (lf 139648580960286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 130856044986478) (lf 1892581) (lf 1892581))) (node (node (lf 10805780631) (lf 3539273) (lf 1099009161700474990) (lf 10805780631)) (node (lf 30240126951443) (lf 7379562399781945344016) (lf 30240126951443) (lf 30240126951443)) (node (lf 114912724082829) (lf 1144016568389681196) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 747685508200841224) (lf 15638241449) (lf 15638241449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1639370194860933164) (lf 6494019600652427411464) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 3424599) (lf 8707655926492527198244) (lf 12550660251)) (node (lf 64325524299827) (lf 918817891967795224) (lf 64325524299827) (lf 64325524299827)) (node (lf 1695823) (lf 954858784151732270) (lf 1695823) (lf 1695823))) (node (node (lf 79791760605869320014209030) (lf 1908953) (lf 6936723446222775697420) (lf 79791760605869320014209030)) (node (lf 88255274414894044026257412) (lf 878304191582781456) (lf 7231970450385677025328) (lf 88255274414894044026257412)) (node (lf 138001260109995) (lf 10603446300) (lf 138001260109995) (lf 138001260109995)) (node (lf 134704470204565) (lf 116560447045686) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 113809185431687) (lf 3293453) (lf 792721505279934484) (lf 113809185431687)) (node (lf 90067113590792198824411146) (lf 107214866432044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833759) (lf 17046683676) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 1004396184787566604) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 3277107) (lf 1098969579281874982) (lf 12013756563)) (node (lf 105015105904807) (lf 15033172035) (lf 105015105904807) (lf 105015105904807)) (node (lf 57729259970569) (lf 7379535391378320605224) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 950367284923760682) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 1089541) (lf 140203773485231) (lf 7674692286165279014920) (lf 1089541)) (node (lf 10551960982613777367054) (lf 3539297) (lf 6494019617145101828134) (lf 10551960982613777367054)) (node (lf 11437512784544503578662) (lf 837753097467297816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131405532717199) (lf 105564793733166) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 6198790635083801870468) (lf 16846332093) (lf 8560081960708442816524) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 954870333587488792) (lf 8560145037491505184828) (lf 127005875314855)) (node (lf 35738221912093) (lf 123151745122332) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827033) (lf 123157785346106) (lf 1827033) (lf 1827033))) (node (node (lf 9346855575561) (lf 3293461) (lf 6567788569145960087572) (lf 9346855575561)) (node (lf 24741897609229) (lf 107215269134388) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691421857) (lf 954849988058710046) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832804045) (lf 950362884998135822) (lf 14832804045) (lf 14832804045))) (node (node (lf 954846693886673028) (lf 3440955) (lf 1044931881311469616) (lf 954846693886673028)) (node (lf 1450033) (lf 6198817656675055681552) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 8265096200508301541416) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 950373883201585212) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 13221601413) (lf 16577880243) (lf 720657313635139596) (lf 13221601413)) (node (lf 123705863954585) (lf 3342701) (lf 8707709970787567370278) (lf 123705863954585)) (node (lf 12953510041) (lf 1008889885857579032) (lf 12953510041) (lf 12953510041)) (node (lf 53331750395921) (lf 918839882200645684) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 10403045515) (lf 8523735103) (lf 9003074034455920082956) (lf 10403045515)) (node (lf 57727649128485) (lf 116561319460892) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956079) (lf 113254932578332) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510288969) (lf 112163608428616) (lf 6510288969) (lf 6510288969))) (node (node (lf 97316511015053) (lf 3473695) (lf 7010609506107596963860) (lf 97316511015053)) (node (lf 26941189349415) (lf 878307492936286266) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734143692805) (lf 7600923336363444011038) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714764448) (lf 122607358967856) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 12282224791) (lf 3547567) (lf 1098981673909780540) (lf 12282224791)) (node (lf 106114751783081) (lf 7084333429808762830864) (lf 106114751783081) (lf 106114751783081)) (node (lf 1679437) (lf 426028) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 720654014831771656) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 11208351879) (lf 2023543) (lf 1062937482385784844) (lf 11208351879)) (node (lf 352291) (lf 3416479) (lf 7010609518202224869418) (lf 352291)) (node (lf 94905178124558541550665770) (lf 109961363914776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008921229322190992) (lf 17046683700) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 112709673787525) (lf 3219847) (lf 8781397854696597929998) (lf 112709673787525)) (node (lf 97318121808009) (lf 954870333990141982) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691405471) (lf 900825483422728220) (lf 106115691405471) (lf 106115691405471)) (node (lf 761883) (lf 139653010145376) (lf 761883) (lf 761883))) (node (node (lf 114910844690577) (lf 3457321) (lf 882795697656070180) (lf 114910844690577)) (node (lf 34637770711055) (lf 13087801408) (lf 34637770711055) (lf 34637770711055)) (node (lf 1630279) (lf 6862972514117985091624) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1004396186398179364) (lf 1876131) (lf 1876131))) (node (node (lf 10268876937) (lf 3457357) (lf 6936723459416915230756) (lf 10268876937)) (node (lf 32439284424723) (lf 9371810759746200797200) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510062301381) (lf 1008916274136809516) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 846764700003172360) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 1335429) (lf 15906676941) (lf 8707628889501600137224) (lf 1335429)) (node (lf 33537050976269) (lf 3359067) (lf 8707664933691781955620) (lf 33537050976269)) (node (lf 33538661720085) (lf 1143997876691763224) (lf 33538661720085) (lf 33538661720085)) (node (lf 61028197556295) (lf 8264961095818015064110) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 110510650499207) (lf 8523833403) (lf 6936741460621285212172) (lf 110510650499207)) (node (lf 1026913085091496068) (lf 10939924496) (lf 8781496952580097933360) (lf 1026913085091496068)) (node (lf 9224227824150619963546) (lf 837761893560287260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9002984002601856041108) (lf 139650191573046) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 96217938911371) (lf 3326223) (lf 936836693356052500) (lf 96217938911371)) (node (lf 90068884532267569981440010) (lf 139648916504620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9371810785588751548574) (lf 9371702681051725103134) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056347) (lf 1004406080392364044) (lf 2056347) (lf 2056347))) (node (node (lf 29139004497941) (lf 3391797) (lf 855777398426681386) (lf 29139004497941)) (node (lf 131404458746027) (lf 17046986878) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455614661) (lf 7527136365566029725736) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1062972119015325738) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 4630585349) (lf 131407143362735) (lf 7674701293364533772296) (lf 4630585349)) (node (lf 105014166282391) (lf 3309923) (lf 8707628905994274553894) (lf 105014166282391)) (node (lf 12282388647) (lf 1008889885857513496) (lf 12282388647) (lf 12282388647)) (node (lf 8781650092566125297806) (lf 9371954891426951331886) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 7379454317793767399558) (lf 16443482301) (lf 8707664920497642422284) (lf 7379454317793767399558)) (node (lf 8486322024707362447522) (lf 107212987154460) (lf 8560172059089269456956) (lf 8486322024707362447522)) (node (lf 11658617006051033448476) (lf 819750793317302300) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1728711) (lf 7822320312737077985344) (lf 1728711) (lf 1728711))) (node (node (lf 44531361898505) (lf 3473689) (lf 6494019607249497178132) (lf 44531361898505)) (node (lf 59926403964941) (lf 1335348) (lf 59926403964941) (lf 59926403964941)) (node (lf 12953559217) (lf 7084369466302363254814) (lf 12953559217) (lf 12953559217)) (node (lf 778319) (lf 950352989795991572) (lf 778319) (lf 778319))) (node (node (lf 1677910035) (lf 3195197) (lf 846774597218435122) (lf 1677910035)) (node (lf 35737416622121) (lf 756683905188560912) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262138234951729288) (lf 139649252048936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927751) (lf 1062965523153518652) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 7231862348606289805445) (lf 64329148440629) (lf 6936642381429482881036) (lf 7231862348606289805445)) (node (lf 106113677861009) (lf 3260783) (lf 6567833617236861780010) (lf 106113677861009)) (node (lf 1499289) (lf 7527091320773662916632) (lf 1499289) (lf 1499289)) (node (lf 123709085573325) (lf 1144019866924613684) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 13624500363) (lf 1148555360443678942) (lf 747685508603494414) (lf 13624500363)) (node (lf 10920940892388331929608) (lf 1597468) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 69823216705591) (lf 837769590141796380) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368585) (lf 139651399532616) (lf 14564368585) (lf 14564368585))) (node (node (lf 114908697059465) (lf 3195173) (lf 8781496937186935144468) (lf 114908697059465)) (node (lf 34637904994343) (lf 1008913531397734458) (lf 34637904994343) (lf 34637904994343)) (node (lf 97926681115943859833552900) (lf 109961766567966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 116011228725310) (lf 876645) (lf 876645))) (node (node (lf 10330573011789929414664) (lf 3260741) (lf 1098982773421408318) (lf 10330573011789929414664)) (node (lf 864788446912512144) (lf 1008885487811067920) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 59928820162573) (lf 927841584031383596) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760168) (lf 7674485120582419595272) (lf 1621353597059760168) (lf 1621353597059760168)))) (node (node (node (lf 1122313) (lf 2023667) (lf 6272631652368769122316) (lf 1122313)) (node (lf 1400995) (lf 3441023) (lf 8707709972986590625834) (lf 1400995)) (node (lf 105016045559979) (lf 116558433779736) (lf 105016045559979) (lf 105016045559979)) (node (lf 942163) (lf 9371783759039157452854) (lf 942163) (lf 942163))) (node (node (lf 112159850864778) (lf 3293443) (lf 7674638246268285353998) (lf 112159850864778)) (node (lf 128104447385737) (lf 1144021518340046878) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200686117047) (lf 12885426204) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 950352988990685192) (lf 1007691) (lf 1007691))) (node (node (lf 7674638256168252850316) (lf 3260715) (lf 1071946882005975076) (lf 7674638256168252850316)) (node (lf 91277957943850287122137102) (lf 13423370312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893181639) (lf 819747494782468136) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 950362886474530852) (lf 1892515) (lf 1892515))) (node (node (lf 119307817394313) (lf 3440975) (lf 6567806592340562624548) (lf 119307817394313)) (node (lf 92487031301390908245950482) (lf 9371864802941729341456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510062301325) (lf 13690830892) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 6125057697579801018376) (lf 7449960491) (lf 7449960491)))))) (node (node (node (node (node (lf 155653) (lf 16846282987) (lf 8560027915313891016712) (lf 155653)) (node (lf 2080612379) (lf 3375445) (lf 8707628904894762926116) (lf 2080612379)) (node (lf 837769598262853778) (lf 139647641436176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 130306960629901) (lf 14227767340) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 40133852274697) (lf 17114783975) (lf 7674584201973245181964) (lf 40133852274697)) (node (lf 55528357437477) (lf 3244417) (lf 8707746001783609655338) (lf 55528357437477)) (node (lf 103916399583387) (lf 86864371630108) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728659) (lf 105565330604086) (lf 1728659) (lf 1728659))) (node (node (lf 43432789811215) (lf 3457287) (lf 8560136005003482988558) (lf 43432789811215)) (node (lf 8560081976655523119240) (lf 13087604776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015911309471) (lf 954875276826345500) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 1004417075240370184) (lf 1810643) (lf 1810643))) (node (node (lf 3422773267) (lf 3178801) (lf 846768000148668454) (lf 3422773267)) (node (lf 131403519221931) (lf 13826023502) (lf 131403519221931) (lf 131403519221931)) (node (lf 8486430125394151096454) (lf 954855485616848936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 950356289538883622) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 1597575) (lf 61029808201775) (lf 8560081958509419560968) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 3318163) (lf 8560136017098110894116) (lf 85837127663780156267462668)) (node (lf 11363716799950764785684) (lf 86871619387416) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 100949364644900102929432590) (lf 8264979110216524578862) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110510650499205) (lf 2056379) (lf 8707628891700623392780) (lf 110510650499205)) (node (lf 88858040197222780681601030) (lf 878294296514854936) (lf 9003074054247129382960) (lf 88858040197222780681601030)) (node (lf 35738222026797) (lf 1144006672784883740) (lf 35738222026797) (lf 35738222026797)) (node (lf 680007) (lf 105565599039546) (lf 680007) (lf 680007))) (node (node (lf 6420178585566483398790) (lf 3490065) (lf 6493992585651732906004) (lf 6420178585566483398790)) (node (lf 1053944578863022218) (lf 1008901984982138926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 35738356260913) (lf 10603560990) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321693) (lf 1044951121422778380) (lf 6510321693) (lf 6510321693))) (node (node (lf 83418980840614172431630340) (lf 3408183) (lf 1071950180540858410) (lf 83418980840614172431630340)) (node (lf 131404458745999) (lf 83572547584016) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035269) (lf 9371810772940340330536) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 950367285326413872) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 4630814725) (lf 1144045712696787118) (lf 8707800026287440527368) (lf 4630814725)) (node (lf 8191075032088930599054) (lf 3228009) (lf 8781442903887011250214) (lf 8191075032088930599054)) (node (lf 12282290327) (lf 95667712540696) (lf 12282290327) (lf 12282290327)) (node (lf 53331750412365) (lf 1008906378532012084) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 5033271307) (lf 137454792966332) (lf 8707709956493916209164) (lf 5033271307)) (node (lf 26940786663461) (lf 107214597963804) (lf 8781587031169715273788) (lf 26940786663461)) (node (lf 35738356244527) (lf 11677319196) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630359) (lf 113262583201856) (lf 1630359) (lf 1630359))) (node (node (lf 44533509398537) (lf 3440925) (lf 6936768486617095995412) (lf 44533509398537)) (node (lf 59927477755949) (lf 1008913531129298998) (lf 59927477755949) (lf 59927477755949)) (node (lf 565315) (lf 7527109338470707314718) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 90170691674148) (lf 2089183) (lf 2089183))) (node (node (lf 3691241495) (lf 3350935) (lf 1098976176351641650) (lf 3691241495)) (node (lf 35737416605713) (lf 8264898028930557345808) (lf 35737416605713) (lf 35737416605713)) (node (lf 7181295691) (lf 100059182432300) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 720652915320127496) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 4765048839) (lf 13724904574675183108148) (lf 747685508469276684) (lf 4765048839)) (node (lf 1008894837821472912) (lf 3228021) (lf 8560081977201117233194) (lf 1008894837821472912)) (node (lf 105565331456152) (lf 9371783742546483036184) (lf 105565331456152) (lf 105565331456152)) (node (lf 123709085556937) (lf 13690830900) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 24740957921293) (lf 8523620417) (lf 855771899660582926) (lf 24740957921293)) (node (lf 11879653543) (lf 878297595452440606) (lf 11879653543) (lf 11879653543)) (node (lf 69823216672815) (lf 1144014369366392860) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272217) (lf 139651667968076) (lf 15101272217) (lf 15101272217))) (node (node (lf 114908697043081) (lf 3162407) (lf 8707908119275567382548) (lf 114908697043081)) (node (lf 61026184060943) (lf 1144016568389681187) (lf 61026184060943) (lf 61026184060943)) (node (lf 125908377247941) (lf 9371900839435329765406) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 129756533358700) (lf 942187) (lf 942187))) (node (node (lf 84122774184073) (lf 3408201) (lf 1062977066146562152) (lf 84122774184073)) (node (lf 105564995911824) (lf 9371765723749927010320) (lf 105564995911824) (lf 105564995911824)) (node (lf 100344827939109294114947084) (lf 954865381221548076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 7674512142180183867400) (lf 15638257865) (lf 15638257865))))) (node (node (node (node (lf 155659) (lf 15772246187) (lf 6936723444023752441864) (lf 155659)) (node (lf 3959676955) (lf 3490133) (lf 7010555471708161441828) (lf 3959676955)) (node (lf 8929061901273685835922) (lf 819738698689249304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854109071898132620) (lf 17046683692) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 79791760533807327459983364) (lf 2023657) (lf 9002749775282748817420) (lf 79791760533807327459983364)) (node (lf 88255274414894044227608610) (lf 878288798419763216) (lf 7010564485504485965872) (lf 88255274414894044227608610)) (node (lf 105015911211163) (lf 918821190502694940) (lf 105015911211163) (lf 105015911211163)) (node (lf 102762089264516544363790356) (lf 9371864823832450269238) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 81605370723237347941498886) (lf 3326217) (lf 738678309751390228) (lf 81605370723237347941498886)) (node (lf 58827026571307) (lf 100066497314860) (lf 58827026571307) (lf 58827026571307)) (node (lf 140200551866527) (lf 14227767324) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056415) (lf 950350790235832332) (lf 2056415) (lf 2056415))) (node (node (lf 12013707411) (lf 3162419) (lf 1044926383753330726) (lf 12013707411)) (node (lf 105015240155279) (lf 1144030866671910996) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874309) (lf 8264961092519480180776) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 950357389318963242) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 1335443) (lf 13503584176538449985582) (lf 8560090965708674318344) (lf 1335443)) (node (lf 10551960965571011592206) (lf 3473761) (lf 8707718976887310499876) (lf 10551960965571011592206)) (node (lf 34638307680295) (lf 783709901133545496) (lf 34638307680295) (lf 34638307680295)) (node (lf 131405666967695) (lf 7600923345159537033262) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 110511187435657) (lf 16846315707) (lf 7010555458514021908492) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 878301993096364056) (lf 9002857882564526833714) (lf 88859811120685952352403462)) (node (lf 33539064438813) (lf 105557411594268) (lf 33539064438813) (lf 33539064438813)) (node (lf 974871) (lf 8265096210403906191418) (lf 974871) (lf 974871))) (node (node (lf 7600842271574581174406) (lf 3178773) (lf 8707601874500905631764) (lf 7600842271574581174406)) (node (lf 26941055131661) (lf 1144009973803499566) (lf 26941055131661) (lf 26941055131661)) (node (lf 1441187619047702576) (lf 819741997224329246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 950340894765252622) (lf 15101305045) (lf 15101305045))) (node (node (lf 83572884127876) (lf 3522871) (lf 855780696961564720) (lf 83572884127876)) (node (lf 8781505959783715651726) (lf 900799095143366672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668971721) (lf 112161460944936) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 1062965522348212272) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 13221568645) (lf 8255348851) (lf 6493893502061884063756) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 3195245) (lf 7231970444888118886438) (lf 8191210140077751713934)) (node (lf 135802505322663) (lf 918817891967991832) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750412305) (lf 12482723892) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 10403029131) (lf 8523833455) (lf 8707718963693170966540) (lf 10403029131)) (node (lf 57727649128487) (lf 112163272884252) (lf 8707746012778725933118) (lf 57727649128487)) (node (lf 35738356211743) (lf 105557411659804) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288981) (lf 123158187999296) (lf 6510288981) (lf 6510288981))) (node (node (lf 10035389090457605734408) (lf 3359007) (lf 8781442893991406600212) (lf 10035389090457605734408)) (node (lf 59926403915789) (lf 13087719478) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663171) (lf 9371783745845017919518) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 116009886548010) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 12282175639) (lf 3473729) (lf 1044938478381236284) (lf 12282175639)) (node (lf 11215841098488869093392) (lf 864770297587662864) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13758980235) (lf 113254932578348) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 6936606350433440595976) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 11208302727) (lf 2007253) (lf 855771899526365196) (lf 11208302727)) (node (lf 1008911880453030032) (lf 3449251) (lf 7010564482205951082538) (lf 1008911880453030032)) (node (lf 33539064487979) (lf 105563317338136) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008921229322191048) (lf 1144030862041055284) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 81000834017446539126980612) (lf 3162371) (lf 6494001589552452780046) (lf 81000834017446539126980612)) (node (lf 15637749927) (lf 864780749256523806) (lf 15637749927) (lf 15637749927)) (node (lf 96114251527134608856825886) (lf 1008908577555300380) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761939) (lf 123159530176596) (lf 761939) (lf 761939))) (node (node (lf 97317584773257) (lf 3309863) (lf 801730904363253796) (lf 97317584773257)) (node (lf 34637770743823) (lf 927847087293972544) (lf 34637770743823) (lf 34637770743823)) (node (lf 8412634141899923931268) (lf 11274649640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 134154579869812) (lf 1925349) (lf 1925349))) (node (node (lf 10268893321) (lf 3375437) (lf 6272640672762163413028) (lf 10268893321)) (node (lf 63225610018867) (lf 7527136352371890192400) (lf 63225610018867) (lf 63225610018867)) (node (lf 130305886871749) (lf 12885426220) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 765699906710355976) (lf 15638012073) (lf 15638012073))))) (node (node (node (node (lf 1106053) (lf 13429720636300764741676) (lf 6936741458422261956616) (lf 1106053)) (node (lf 12550627475) (lf 3473751) (lf 8781442902787499622436) (lf 12550627475)) (node (lf 29140480991253) (lf 927825091356753944) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523139655) (lf 11677368366) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 79791760605869320014209028) (lf 135256306680024) (lf 8707610877302113878028) (lf 79791760605869320014209028)) (node (lf 125905424130181) (lf 864780748316999696) (lf 7674692308155511570480) (lf 125905424130181)) (node (lf 7010609527555859234970) (lf 1144001175226662940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9003002018649834406084) (lf 9371900852629469298742) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 96217938927759) (lf 3162383) (lf 801728704534691860) (lf 96217938927759)) (node (lf 90068884532267570048622626) (lf 123158389325868) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551768223) (lf 756691602306826270) (lf 140200551768223) (lf 140200551768223)) (node (lf 1728667) (lf 950356287794053132) (lf 1728667) (lf 1728667))) (node (node (lf 7748434236364146507923) (lf 3309875) (lf 792727003643379754) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 15033983072) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 8264979106917989695528) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 950373881993625642) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 872488965) (lf 131407411798191) (lf 8560136001704948105224) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 3162467) (lf 6567806593440074252326) (lf 86441664369572064459407374)) (node (lf 11437512784544503578646) (lf 900803493190008856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131405532684431) (lf 7527172397661583638574) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 7379382255801213173892) (lf 16846266557) (lf 8707655913298387664908) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 1008913529116033048) (lf 8707718990081450033212) (lf 127005875364007)) (node (lf 33538661785629) (lf 360476) (lf 33538661785629) (lf 33538661785629)) (node (lf 1777863) (lf 9371954898024021098554) (lf 1777863) (lf 1777863))) (node (node (lf 26939175854093) (lf 3375385) (lf 6936723450620822208532) (lf 26939175854093)) (node (lf 59926403964965) (lf 116561319460916) (lf 59926403964965) (lf 59926403964965)) (node (lf 12953575601) (lf 10603626526) (lf 12953575601) (lf 12953575601)) (node (lf 1810645) (lf 1004406080526581774) (lf 1810645) (lf 1810645))) (node (node (lf 116558232961156) (lf 3506491) (lf 1062946279820984368) (lf 116558232961156)) (node (lf 26941189365801) (lf 711647908914774032) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262142083443769540) (lf 116559507521576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 1004417078730031164) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 11074183301) (lf 16846315699) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 106113677910161) (lf 3162479) (lf 8781496947082539794470) (lf 106113677910161)) (node (lf 1581239) (lf 10200973336) (lf 1581239) (lf 1581239)) (node (lf 53331750363153) (lf 954868679756480564) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 11476787339) (lf 115457101795695841518534718) (lf 720657313769357326) (lf 11476787339)) (node (lf 57727112224777) (lf 123158389325852) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956063) (lf 116553870114844) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288921) (lf 113263120072776) (lf 6510288921) (lf 6510288921))) (node (node (lf 114908697059469) (lf 3490079) (lf 7231970434992514236436) (lf 114908697059469)) (node (lf 34637904994347) (lf 900827140340645946) (lf 34637904994347) (lf 34637904994347)) (node (lf 46734412128261) (lf 7822284265248361283614) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714698912) (lf 116010423418930) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6715326495144419672198) (lf 3178821) (lf 936853186835775550) (lf 6715326495144419672198)) (node (lf 97318524493969) (lf 95667175669776) (lf 97318524493969) (lf 97318524493969)) (node (lf 59928551710789) (lf 139646432870444) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 6124958618387998687240) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 13355835527) (lf 7986896951) (lf 1071944681640542220) (lf 13355835527)) (node (lf 417827) (lf 3359103) (lf 7231970447087142141994) (lf 417827)) (node (lf 94905178124558541550665754) (lf 112160387203096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008921229322158224) (lf 7527109351664846848054) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 79174300680324) (lf 3227907) (lf 6936741461720796839950) (lf 79174300680324)) (node (lf 128104984289445) (lf 1008913529518686238) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117051) (lf 918839882200645660) (lf 140200686117051) (lf 140200686117051)) (node (lf 778267) (lf 950336496316022792) (lf 778267) (lf 778267))) (node (node (lf 6493974569610265067656) (lf 3162411) (lf 936838893184614436) (lf 6493974569610265067656)) (node (lf 61027123585063) (lf 1144021520621748288) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302198343) (lf 8264925063722461151272) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 950356289404665892) (lf 1925351) (lf 1925351))) (node (node (lf 119307280490633) (lf 3539277) (lf 8560036937906308562980) (lf 119307280490633)) (node (lf 63225610002451) (lf 7822320286348798918672) (lf 63225610002451) (lf 63225610002451)) (node (lf 130306155323589) (lf 13422362668) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 936836692550746120) (lf 7315742763) (lf 7315742763))))) (node (node (node (node (lf 1597573) (lf 130307833233612) (lf 8781415865796572561416) (lf 1597573)) (node (lf 10478020865789331144716) (lf 3391835) (lf 9002812838871671652388) (lf 10478020865789331144716)) (node (lf 64325524299813) (lf 6715326495137909162008) (lf 64325524299813) (lf 64325524299813)) (node (lf 61028197523471) (lf 100067235512366) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 110511187370119) (lf 8255266875) (lf 7010528436916257636364) (lf 110511187370119)) (node (lf 125355399856260) (lf 13087408144) (lf 9002857881465015205936) (lf 125355399856260)) (node (lf 9224218816401005428890) (lf 864783491727163420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003002017000365523092) (lf 7379562422871689527354) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 113810124955787) (lf 3375377) (lf 1062937482922655764) (lf 113810124955787)) (node (lf 129205167055019) (lf 139651063988268) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751483038) (lf 86864908615710) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9224371956932425629850) (lf 950363984375562252) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 46731190542357) (lf 3424565) (lf 882798996190953514) (lf 46731190542357)) (node (lf 131403384971407) (lf 17047249022) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147973) (lf 7600923341861002149928) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1071972721200316458) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 2483134469) (lf 140203773255855) (lf 8707718961494147710984) (lf 2483134469)) (node (lf 105014166282383) (lf 3342691) (lf 6567833615037838524454) (lf 105014166282383)) (node (lf 12282388631) (lf 10200907800) (lf 12282388631) (lf 12282388631)) (node (lf 8781650092566125265038) (lf 139649654702126) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 7379454317793767399556) (lf 15906611389) (lf 7010609501709550452748) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 107213658325020) (lf 8707746011679214305340) (lf 8486285992611741450374)) (node (lf 12953559227) (lf 837765192095219740) (lf 12953559227) (lf 12953559227)) (node (lf 2023635) (lf 109964048269376) (lf 2023635) (lf 2023635))) (node (node (lf 44533509398543) (lf 3490073) (lf 6936741465019331723284) (lf 44533509398543)) (node (lf 33538393350181) (lf 548916) (lf 33538393350181) (lf 33538393350181)) (node (lf 12953559201) (lf 7527091324072197799966) (lf 12953559201) (lf 12953559201)) (node (lf 1040479) (lf 950356288330924052) (lf 1040479) (lf 1040479))) (node (node (lf 2080579607) (lf 3244349) (lf 855781796473192498) (lf 2080579607)) (node (lf 26941189333009) (lf 6420223621556246741008) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443769480) (lf 95661001654316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1062952873400983612) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1105927) (lf 64328208916533) (lf 7010429357724455305228) (lf 1105927)) (node (lf 123705863905425) (lf 3285391) (lf 6936768498711723900970) (lf 123705863905425)) (node (lf 12953395353) (lf 8264961083723387158552) (lf 12953395353) (lf 12953395353)) (node (lf 114912858316945) (lf 918844280247222324) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 1155085) (lf 1148555360443547838) (lf 765699907113009166) (lf 1155085)) (node (lf 97318121824421) (lf 139651063988252) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576082975) (lf 864791188308672540) (lf 34638576082975) (lf 34638576082975)) (node (lf 1777877) (lf 113263388508236) (lf 1777877) (lf 1777877))) (node (node (lf 97317584773263) (lf 3227941) (lf 9002857866071852417044) (lf 97317584773263)) (node (lf 26941189316623) (lf 12482723875) (lf 26941189316623) (lf 26941189316623)) (node (lf 117111747322053) (lf 112160789856286) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 122608298491966) (lf 942181) (lf 942181))) (node (node (lf 1261056275853262868) (lf 3293509) (lf 936856485370658884) (lf 1261056275853262868)) (node (lf 105564995961000) (lf 9664102416) (lf 105564995961000) (lf 105564995961000)) (node (lf 59928551661581) (lf 1008906378532012076) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 8559928836122088685576) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 13745036271623) (lf 2089207) (lf 6493992581253686394892) (lf 13745036271623)) (node (lf 1466531) (lf 3473791) (lf 8781496949281563050026) (lf 1466531)) (node (lf 105016045559963) (lf 9371900836136794882072) (lf 105016045559963) (lf 105016045559963)) (node (lf 679955) (lf 7379562420672666271798) (lf 679955) (lf 679955))) (node (node (lf 112159649513604) (lf 3318163) (lf 8781442890692871716878) (lf 112159649513604)) (node (lf 11879653513) (lf 783718705078321192) (lf 11879653513) (lf 11879653513)) (node (lf 106115691307167) (lf 1144019866924613660) (lf 106115691307167) (lf 106115691307167)) (node (lf 614427) (lf 950356287525617672) (lf 614427) (lf 614427))) (node (node (lf 7674638256168252850312) (lf 3309867) (lf 1098968479770247204) (lf 7674638256168252850312)) (node (lf 91277957943849737030778894) (lf 954875282128011340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15503794375) (lf 837761893560385576) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 1004406082002976804) (lf 1990891) (lf 1990891))) (node (node (lf 14563942553) (lf 3457359) (lf 6936741473815424745508) (lf 14563942553)) (node (lf 92487031319405306755432466) (lf 113259361976336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323533) (lf 1144026463994478636) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 6272631650169745866760) (lf 16040960235) (lf 16040960235)))))) (node (node (node (node (node (lf 548869) (lf 16040943819) (lf 8707601867903835865096) (lf 548869)) (node (lf 1946378259) (lf 3391829) (lf 9002776810074652622884) (lf 1946378259)) (node (lf 1089973376620322978) (lf 711652306021744664) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8707854109071898132676) (lf 1144030862041055276) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 40134926016521) (lf 17114783927) (lf 8560027917512914272268) (lf 40134926016521)) (node (lf 55528894308389) (lf 3277185) (lf 8707908131370195288106) (lf 55528894308389)) (node (lf 138001394393259) (lf 819741997224149020) (lf 138001394393259) (lf 138001394393259)) (node (lf 1744981) (lf 109963377180726) (lf 1744981) (lf 1744981))) (node (node (lf 43433863553039) (lf 3178761) (lf 8707709957593427836942) (lf 43433863553039)) (node (lf 1400875) (lf 1144006675268616232) (lf 1400875) (lf 1400875)) (node (lf 140200551866551) (lf 13690830876) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 950340894631034892) (lf 1810635) (lf 1810635))) (node (node (lf 82814444134824463330082835) (lf 3211569) (lf 855775199403425830) (lf 82814444134824463330082835)) (node (lf 105015240155303) (lf 1008922877850550356) (lf 105015240155303) (lf 105015240155303)) (node (lf 1646665) (lf 11274715176) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 950362886608748582) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1204363) (lf 69826438094895) (lf 8707655911099364409352) (lf 1204363)) (node (lf 10478164998020038557708) (lf 3375457) (lf 8707709969688055742500) (lf 10478164998020038557708)) (node (lf 93091568025196665124454420) (lf 9371657641756916432920) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131405666967755) (lf 102266258800686) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 110511187370117) (lf 17114816755) (lf 9002776796880513089548) (lf 110511187370117)) (node (lf 88859811120685952419553314) (lf 89620398571544) (lf 7010609522600271380530) (lf 88859811120685952419553314)) (node (lf 35738222026781) (lf 3490021404) (lf 35738222026781) (lf 35738222026781)) (node (lf 679959) (lf 109963645616186) (lf 679959) (lf 679959))) (node (node (lf 7600770206283894702214) (lf 3522833) (lf 6567779561946705330196) (lf 7600770206283894702214)) (node (lf 8633913991695749628042) (lf 1008913530592428078) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4362592317) (lf 1144001175226777630) (lf 4362592317) (lf 4362592317)) (node (lf 6241820749) (lf 1044957718492545036) (lf 6241820749) (lf 6241820749))) (node (node (lf 83418980840616371454885892) (lf 3424567) (lf 1098971778305130538) (lf 83418980840616371454885892)) (node (lf 7010555477762724118670) (lf 9371630615761105649680) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 7822320299542938452008) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1004410480854859824) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 9463472261) (lf 1144045712428351662) (lf 8781587002582412951560) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 3309929) (lf 7010564480006927826982) (lf 8191210140627843104918)) (node (lf 16577388711) (lf 819738698689445912) (lf 16577388711) (lf 16577388711)) (node (lf 44535523155985) (lf 12214255668) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 1812062219) (lf 1126034063100707004) (lf 8781496932788888633356) (lf 1812062219)) (node (lf 22542605918217) (lf 107214866432028) (lf 8707908141265799938108) (lf 22542605918217)) (node (lf 35738356244511) (lf 1144009971319816220) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023575) (lf 8265096213702441074752) (lf 2023575) (lf 2023575))) (node (node (lf 10035389073414974177288) (lf 3473693) (lf 7010555462912068419604) (lf 10035389073414974177288)) (node (lf 59926672416781) (lf 12214255651) (lf 59926672416781) (lf 59926672416781)) (node (lf 581699) (lf 7822257243650597011486) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 122606553661476) (lf 1826975) (lf 1826975))) (node (node (lf 10268893331) (lf 3375425) (lf 855787294031331388) (lf 10268893331)) (node (lf 35737416572945) (lf 92368640737296) (lf 35737416572945) (lf 35737416572945)) (node (lf 5302214667) (lf 105557411659820) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 6051162634893771505672) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 79187223900077411688054791) (lf 2007283) (lf 765699906978791436) (lf 79187223900077411688054791)) (node (lf 1008911880453079192) (lf 3277173) (lf 8707655929791062081578) (lf 1008911880453079192)) (node (lf 1531963) (lf 7379562404179991855128) (lf 1531963) (lf 1531963)) (node (lf 114912724066449) (lf 13825065012) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 42333143965709) (lf 25770836064) (lf 1062937482520002574) (lf 42333143965709)) (node (lf 97318121824393) (lf 107212987334686) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216672799) (lf 900822184887795740) (lf 69823216672799) (lf 69823216672799)) (node (lf 1777865) (lf 116562057658446) (lf 1777865) (lf 1777865))) (node (node (lf 97317584773261) (lf 3211559) (lf 747687708834709540) (lf 97317584773261)) (node (lf 34637770743847) (lf 1144021520219095098) (lf 34637770743847) (lf 34637770743847)) (node (lf 117111747289221) (lf 123155906297886) (lf 117111747289221) (lf 117111747289221)) (node (lf 942115) (lf 129757338665068) (lf 942115) (lf 942115))) (node (node (lf 10268893333) (lf 3424585) (lf 1071986464424575084) (lf 10268893333)) (node (lf 1466419) (lf 102264245534736) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 1008908577555300396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257833) (lf 8707529810309797806088) (lf 15638257833) (lf 15638257833))))) (node (node (node (node (lf 548875) (lf 1941613) (lf 7674593206973476683784) (lf 548875)) (node (lf 10671579283) (lf 3539285) (lf 7674638258362913259556) (lf 10671579283)) (node (lf 33538661834789) (lf 864774695634042904) (lf 33538661834789) (lf 33538661834789)) (node (lf 8707854107422429315212) (lf 819750793317351470) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 79791760605864921497911300) (lf 2007273) (lf 6272640659568023879692) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 107212047810576) (lf 8707664940288851722288) (lf 88255274378863047984037892)) (node (lf 138001528610987) (lf 927828389891653660) (lf 138001528610987) (lf 138001528610987)) (node (lf 102762974726248130400632852) (lf 113261912113206) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 87420906365067) (lf 3178765) (lf 747685509006147604) (lf 87420906365067)) (node (lf 32438613270539) (lf 107214597963820) (lf 32438613270539) (lf 32438613270539)) (node (lf 105015642808479) (lf 1144030862041055260) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826971) (lf 1004393985764278284) (lf 1826971) (lf 1826971))) (node (node (lf 10403111059) (lf 3195187) (lf 1062940782262845478) (lf 10403111059)) (node (lf 131404458762415) (lf 15033172003) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120437257) (lf 100066832859176) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 950362886877184042) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1597587) (lf 13503584176538181550126) (lf 7010609499510527197192) (lf 1597587)) (node (lf 10551960982613777399830) (lf 3490145) (lf 8707908128071660404772) (lf 10551960982613777399830)) (node (lf 65425170161703) (lf 83566373732376) (lf 65425170161703) (lf 65425170161703)) (node (lf 131405532717255) (lf 7822284274044454305838) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 110512261177481) (lf 16846250171) (lf 7231916387398939181068) (lf 110512261177481)) (node (lf 100617059377319) (lf 878304192119652376) (lf 8707718984583891894322) (lf 100617059377319)) (node (lf 35738221977645) (lf 113254932512796) (lf 35738221977645) (lf 35738221977645)) (node (lf 103367511432038938879508502) (lf 116560715481146) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7600842271574514024582) (lf 3227925) (lf 9002749779680795328532) (lf 7600842271574514024582)) (node (lf 59926672416811) (lf 1144021519413788718) (lf 59926672416811) (lf 59926672416811)) (node (lf 12953575613) (lf 837756396002246686) (lf 12953575613) (lf 12953575613)) (node (lf 15101305037) (lf 122606285078542) (lf 15101305037) (lf 15101305037))) (node (node (lf 954846693886673028) (lf 3359035) (lf 882802294725836848) (lf 954846693886673028)) (node (lf 8781505959783715618958) (lf 9663905808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311039013001) (lf 113260972589096) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 1062972119417978928) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 10000375941) (lf 7852679219) (lf 6936615359831718608908) (lf 10000375941)) (node (lf 88521357598865) (lf 3244397) (lf 7674692302657953431590) (lf 88521357598865)) (node (lf 9076653868811560468630) (lf 927825091356950552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53331750395977) (lf 1144016568389681204) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 11476770955) (lf 8523833407) (lf 8707745985290935238668) (lf 11476770955)) (node (lf 57727112241161) (lf 113260637044764) (lf 8707908142365311565886) (lf 57727112241161)) (node (lf 69823350956087) (lf 109955995041820) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973385289) (lf 139650862661696) (lf 5973385289) (lf 5973385289))) (node (node (lf 79724190736521) (lf 3408159) (lf 6936777493816350752788) (lf 79724190736521)) (node (lf 59927477723149) (lf 1144014371850010678) (lf 59927477723149) (lf 59927477723149)) (node (lf 1613893) (lf 7379562407478526738462) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 122606956314666) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671546515) (lf 3506497) (lf 1062952876890751036) (lf 10671546515)) (node (lf 11215908654132681342992) (lf 9664036880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893197963) (lf 116553870114860) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 13355786375) (lf 16443547861) (lf 882793497290637324) (lf 13355786375)) (node (lf 303139) (lf 3187075) (lf 8707664936990316838954) (lf 303139)) (node (lf 34638576115755) (lf 7600959361861928157208) (lf 34638576115755) (lf 34638576115755)) (node (lf 8265082710607389065360) (lf 15033172020) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 6936723447322287325198) (lf 81000834017453136196747268)) (node (lf 128104447402121) (lf 878307491057238046) (lf 128104447402121) (lf 128104447402121)) (node (lf 96114251527134608588390430) (lf 12482723868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 761931) (lf 9371954912317672259668) (lf 761931) (lf 761931))) (node (node (lf 114909770817673) (lf 3326247) (lf 846766900637040676) (lf 114909770817673)) (node (lf 61027123585067) (lf 1008913531800387648) (lf 61027123585067) (lf 61027123585067)) (node (lf 8412670170696942895236) (lf 783718697629237288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 134155385176180) (lf 1990885) (lf 1990885))) (node (node (lf 88520954912905) (lf 3391821) (lf 6494001601647080685604) (lf 88520954912905)) (node (lf 32439150206995) (lf 7600923328666862616592) (lf 32439150206995) (lf 32439150206995)) (node (lf 112713566560397) (lf 918844280247222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 792721504474628104) (lf 1049465172316979368) (lf 1049465172316979368))))) (node (node (node (node (lf 1138821) (lf 13429720636300764741676) (lf 7010528434717234380808) (lf 1138821)) (node (lf 12550627467) (lf 3490135) (lf 9002803831672416895012) (lf 12550627467)) (node (lf 64324987412517) (lf 954846689523630104) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523106831) (lf 1144009971319865390) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 84122371432583) (lf 2056315) (lf 6494019602851450667020) (lf 84122371432583)) (node (lf 92370051022980) (lf 918841536031588368) (lf 8560136023695180660784) (lf 92370051022980)) (node (lf 9224227824150620029098) (lf 92362466721820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8117540287063797563540) (lf 123157516910646) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 113810124972175) (lf 3244303) (lf 846764700808478740) (lf 113810124972175)) (node (lf 90068884478223274941366282) (lf 1335340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7084410014100092207262) (lf 7084306415907579953182) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2056395) (lf 1004399483322499084) (lf 2056395) (lf 2056395))) (node (node (lf 1220629) (lf 3326259) (lf 801734202898137130) (lf 1220629)) (node (lf 131403384971431) (lf 1144037461594194016) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135164195684672269221896) (lf 102265856147496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1044951123436044330) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 1409359877) (lf 140203773452495) (lf 8707709954294892953608) (lf 1409359877)) (node (lf 88521357615247) (lf 3195235) (lf 6936741474914936373286) (lf 88521357615247)) (node (lf 11437512784544503480342) (lf 927825091356885016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8781650092566125297862) (lf 116559910174766) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 7379454313395251101828) (lf 16443613405) (lf 9002803818478277361676) (lf 7379454313395251101828)) (node (lf 127005338427527) (lf 13087473688) (lf 8781505966376422457404) (lf 127005338427527)) (node (lf 95507501207548606221221916) (lf 139646432804892) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2023641) (lf 139650460008506) (lf 2023641) (lf 2023641))) (node (node (lf 44531361898509) (lf 3408153) (lf 8707610881700160389140) (lf 44531361898509)) (node (lf 33538124898317) (lf 123158389325876) (lf 33538124898317) (lf 33538124898317)) (node (lf 12953575585) (lf 1144001175226843166) (lf 12953575585) (lf 12953575585)) (node (lf 1810637) (lf 116009215361044) (lf 1810637) (lf 1810637))) (node (node (lf 116558434312324) (lf 3522875) (lf 1071953479075741744) (lf 116558434312324)) (node (lf 35737416622125) (lf 7084261372214724771856) (lf 35737416622125) (lf 35737416622125)) (node (lf 7969930299079227113608) (lf 123156577386536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 1044957721713770556) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 13221666949) (lf 9224480056519836713138) (lf 6272559594774731063308) (lf 13221666949)) (node (lf 123705863954577) (lf 3211631) (lf 8707718977986822127654) (lf 123705863954577)) (node (lf 12282306713) (lf 1143997876691959832) (lf 12282306713) (lf 12282306713)) (node (lf 12396576851988690042896) (lf 1008911876090232884) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 13624270987) (lf 140204578824383) (lf 6493920524759159963662) (lf 13624270987)) (node (lf 57727649128457) (lf 286748) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638576148527) (lf 426012) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973286937) (lf 116561655005256) (lf 5973286937) (lf 5973286937))) (node (node (lf 88520417992841) (lf 3522847) (lf 8560136008302017871892) (lf 88520417992841)) (node (lf 26941189349391) (lf 918841538850160698) (lf 26941189349391) (lf 26941189349391)) (node (lf 97926681079912863791333380) (lf 105563719991326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 122607493185586) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1253401) (lf 3195205) (lf 1062953976402378814) (lf 1253401)) (node (lf 106114751783057) (lf 819734300642934800) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162629) (lf 900819985864507436) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 6493893499862860808200) (lf 1908841) (lf 1908841)))) (node (node (node (lf 11208417415) (lf 8523800631) (lf 1098966279404814348) (lf 11208417415)) (node (lf 1351843) (lf 3383707) (lf 7674692304856976687146) (lf 1351843)) (node (lf 94905178124558541550600218) (lf 113259898847256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008921229187940496) (lf 8264979114614571089974) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 918813498284261508) (lf 3252619) (lf 8781415869095107444750) (lf 918813498284261508)) (node (lf 11342749833) (lf 10940039198) (lf 11342749833) (lf 11342749833)) (node (lf 106115691372719) (lf 927847081589604380) (lf 106115691372719) (lf 106115691372719)) (node (lf 680011) (lf 1004379691844468744) (lf 680011) (lf 680011))) (node (node (lf 7674566190327676371080) (lf 3195179) (lf 1044925284241702948) (lf 7674566190327676371080)) (node (lf 61026049777679) (lf 954873083104755784) (lf 61026049777679) (lf 61026049777679)) (node (lf 6912811079) (lf 95668786282536) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 1004399484933111844) (lf 1990887) (lf 1990887))) (node (node (lf 14563877013) (lf 3359055) (lf 8707610890496253411364) (lf 14563877013)) (node (lf 92484965266054652776169490) (lf 109960827043856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724033677) (lf 1144024264971190316) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 1044923083607834632) (lf 8255299691) (lf 8255299691))))) (node (node (node (node (lf 1138823) (lf 1957999) (lf 6936768480020026228744) (lf 1138823)) (node (lf 10478164980977407000588) (lf 3440987) (lf 7010609514903689986084) (lf 10478164980977407000588)) (node (lf 64325524299797) (lf 6862900447727854010392) (lf 64325524299797) (lf 64325524299797)) (node (lf 100949364644900102929465414) (lf 9371765740242601426990) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 110512261111943) (lf 2089211) (lf 7231889365801174908940) (lf 110512261111943)) (node (lf 1368103) (lf 1144021517400522768) (lf 8707718983484380266544) (lf 1368103)) (node (lf 9224227823600260169882) (lf 954855485616750620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729159) (lf 7527136375461634375738) (lf 729159) (lf 729159))) (node (node (lf 96217938911367) (lf 3408145) (lf 1071944682177413140) (lf 96217938911367)) (node (lf 837765199679471754) (lf 107214061076526) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9371810785588483047582) (lf 900806791724892190) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810525) (lf 1004407179904008204) (lf 1810525) (lf 1810525))) (node (node (lf 46732801155093) (lf 3506485) (lf 936842191719497770) (lf 46732801155093)) (node (lf 105015105872015) (lf 6198790635077291409424) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035271) (lf 7822284270745919422504) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1098994318964588586) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 4630618117) (lf 1144045712696983758) (lf 8781505937789120135176) (lf 4630618117)) (node (lf 87421577519247) (lf 3539303) (lf 6936768496512700645414) (lf 87421577519247)) (node (lf 16577388723) (lf 1143997876691894296) (lf 16577388723) (lf 16577388723)) (node (lf 8781650092016033906830) (lf 837769590141796404) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 1138699) (lf 137455329968348) (lf 7231970430594467725324) (lf 1138699)) (node (lf 8486322021408760414342) (lf 95668450738204) (lf 8781532987974186729532) (lf 8486322021408760414342)) (node (lf 12886450362) (lf 864786790262095900) (lf 12886450362) (lf 12886450362)) (node (lf 1728663) (lf 7600977398250670227520) (lf 1728663) (lf 1728663))) (node (node (lf 26939175837705) (lf 3522841) (lf 8707628896098669903892) (lf 26939175837705)) (node (lf 26941055082509) (lf 1597492) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115557105825) (lf 8264961087021922041886) (lf 106115557105825) (lf 106115557105825)) (node (lf 778271) (lf 950363984912433172) (lf 778271) (lf 778271))) (node (node (lf 1677910023) (lf 3162431) (lf 1044932980823097394) (lf 1677910023)) (node (lf 35737416622097) (lf 756683905725431824) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262142083443753096) (lf 819750793317302316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 1062972120223285308) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 1006706695) (lf 1675403390463279188) (lf 7674512144379207122956) (lf 1006706695)) (node (lf 123708011454617) (lf 3342703) (lf 7010555475006696325162) (lf 123708011454617)) (node (lf 1581225) (lf 100065759117336) (lf 1581225) (lf 1581225)) (node (lf 123709085573321) (lf 954873077803057204) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 15944059559947) (lf 1148555359906676926) (lf 792721504877281294) (lf 15944059559947)) (node (lf 11342766245) (lf 878294296917508126) (lf 11342766245) (lf 11342766245)) (node (lf 69823216705583) (lf 954863182198259740) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564368537) (lf 116561923440716) (lf 14564368537) (lf 14564368537))) (node (node (lf 114909770817679) (lf 3260709) (lf 7231979442191768993812) (lf 114909770817679)) (node (lf 61026184060967) (lf 12483584058) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713432342661) (lf 113260301500446) (lf 112713432342661) (lf 112713432342661)) (node (lf 827459) (lf 116011631378500) (lf 827459) (lf 827459))) (node (node (lf 10330573011789929414664) (lf 3342661) (lf 1062957274937262148) (lf 10330573011789929414664)) (node (lf 97318457376912) (lf 1143993478645448720) (lf 97318457376912) (lf 97318457376912)) (node (lf 100344827939109294114947140) (lf 12214255660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 720657313366704136) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 40133315338247) (lf 2023655) (lf 6567779557548658819084) (lf 40133315338247)) (node (lf 1351717) (lf 3506559) (lf 9002857878166480322602) (lf 1351717)) (node (lf 103916399648939) (lf 123155503644696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1745107) (lf 7527136373262611120182) (lf 1745107) (lf 1745107))) (node (node (lf 112159850864772) (lf 3326211) (lf 8781451897892126474254) (lf 112159850864772)) (node (lf 15637815465) (lf 107213658423336) (lf 15637815465) (lf 15637815465)) (node (lf 140200686117039) (lf 954873077803057180) (lf 140200686117039) (lf 140200686117039)) (node (lf 1007643) (lf 1004399483054063624) (lf 1007643) (lf 1007643))) (node (node (lf 7674638256168252833928) (lf 3326251) (lf 765703206855852070) (lf 7674638256168252833928)) (node (lf 97318524510375) (lf 954875284275494988) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512007) (lf 864783491727261736) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1062965521542905892) (lf 1925315) (lf 1925315))) (node (node (lf 14563877001) (lf 3539279) (lf 7010528450110397169700) (lf 14563877001)) (node (lf 92487031319406406267060242) (lf 116557896908816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130306960629957) (lf 13825065004) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 6493992579054663139336) (lf 16846266603) (lf 16846266603)))))))
set_option maxRecDepth 524288 in
private def p39955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f929cec90114a54e665378964a72f09c480782df04ee4e5c9cc938aa72f09d48158273203209dc9bb8296852b4d648118277052a4e5c14c82970f520144822939b868e3f3a9cbc29504ee4e5c9ccc7a905314e5e14a938aa72b4da418c538f8f22177440b538ba08a09dc9aa8297208201449c548f384ee1eb414c485f92ca23bc5258812852b217c14a902b11e6014402c80551fca104420c9033271e41229a3d3470bba4e4e45c9044a71f22e49a2d38f208123ce42f82f920860b7c80787b7268a0a5481582c326b2408c13b829d0eda1e1c3d487af0f5a411482090490a8a213c209903311e640649c880cf064a03d423d813120760f342168989054e23de47b8968a72309dc14e87af20821ea49c7d04527173f3c30585dd1bf523ce9c187f512fe1da44808a3c90bf4d64811827711e6217c80c48f385f2410c16f900f0f6e4d1414a902b05864d64811827727124e2c823938f053a1db43c387a90f5e1eb41929045208241241a287f30a8a213c819876908f628dc81d88f3085a259c153538f852a40ac9ac902300a201547e78fe5068e0d0c20c904520664e3645c9048a7174e2416f900f268a0a5481582c304ee2024191839d07363f6c81d8063085a0a944b2896711de23cc52088f127160a74019805100b201547e790411fca03042a2818300254e2e17c904305be403c3db82c30f0e1f6a9c4d359204609dc00b80cf053a3f3c3d4834720894d169ac934505be4cd29a2c35126b2408c13b82df268a403a9c3c1f11fe932b62a580750c6a1f342c2429584ee0a547f28055053a1dbc65692d2a70b0cbc1a2934ba6964062656c18d19594e0e3fa8314a7031ffc9bfc8010e394df64b28a6f130932b622b81ac852b0a5480c8277195a1db43b787ad2092107c819847f0816009c1924cad84ee0a7400b8019195a102c9bcc77d064932b613b829d26ee01447e793592046122423f903b2066086c20f852520924dec2288caca6ef01447e7801726b2408c13b8343068e40cc822933f88fe24ca14ad359204609dc14a885f865a0cbc7e7904500a21ea414e4295a6f210ac17c9043060e4d6416f93350586408c13b885f0ede1ea43d78295267e102482290410ba6009c3fa85dd062a3f3c4ba80f911de04c44c283cc90bf4dec824878b26b2408c13b829d0032014402c84091f9e410442593770d1225d44778a6310bd4dee13b87ad10a20a7400c8408a6f30c1c1619359204609dc16f82f9201e4cd482187b7054e259c479897726ee3f3c028829d0f5241143fa832f06294dde061832d06254dd65388976a6bf0b7413b837f26e60a6c3b5876d26bd4dce00a8017057a1dd4191486390c626345378a62a6e3060c1fb534386ce4d0c80c536f91a613aa47cc8f913254d0e1a8837506e64d0a9b6c54900b21ebc2b6536b8a9201643d7856e9267200c19248fd91fa24ca9b4ca6f12e94d9e401881ca6cb0a9c1fc936392ce29c44c7536182ce3fd29afc2bd0c23007c191460b8c221c1c30549d994d627629adc85108154d66178827726aa41049ac935b05314d761c0831ea6b701547f280511f9e00cc00c80170a8a09dc3b6876f0f0e1e8c3d487ad2086411482485dd0d12156c4ea89d911de23dc4b28a35149e4d6c80c87f50676205a9adc32306a20e141c1837f208e3f6c80787f30f66018c1388769055a213c215840920554d66178935784ee0a5a9aac27700b21ebc14d5353949e4d46535895ca69f1e540208292a69b203406d8324a69711fc81953498f5a2144205801905394d1e061934711de25944ba82a7062610ac1f48467080a40aa9a3c90f13aa03bc0d0855aa68b0d741af93439fb6411c06a934190120c8a99fc7870f5241143fa8315102a25d45378a4aa67b101420380190ede0a7299dc27300c60da41545339923a40fe53b894ca0531e9c45f412d8d5e25445368a12825704ac00f812ca043400c819841b1fc9407603087b70551405e80b901d20420dbc814501d86b20d5481f5017a02640741b19016a66f0354401832693d329844f45335a01e408c1a99018a6671d04370866b0ea14cc601280150f5615ba997c3bf18894cb61dc8deca6571d0433f86d90d91401616682c520094ca63a086e30ea54c9e3a0865b0b9218e2982c743260916a606780f48b3b16a42ce86c8a64b2024421532390160c8a990d31d107d22b645788ad0f0916fe10880308b7316fc35a85b8a63f152434987ab0ae14c7640388050e391f8e5398a068fc31f8c3ac87e0a6371ca4346821f2633282498bca6d12894c56392821f0e964c4e4a18a7314514c462e185e0a61f45cc17891aea61b418c1789068a6171b843a0865f26061c1c3a753098f862102983c7430af6172432c8638a60b15ec31e53038af64c063a0865f0c714bfe45588dea5fb1d04332872f0e9d4bee45288c6908f20241934845908e1dd442252f983c24bde4a68a7712694bd610584ab08e94bce406871c9403121406c8324892f275c5388a00892b125c38d8494a5e31ecc3fd882aa5df0e8c16052ed9032206c3c252eb894e12cc6f352e98e7e081496f52e78426091a972c4c325c70fa421a41df8382067c0ef52e187d2128c21252df899a4b760e2822ea5b71c8c32985e081a30334068871ca5b31e043b692d780aa0a7296ac27306de11ac18a52d3831a1022968c26f051d) (ReplayFast.packedGroup 6 0x4dd29bcd033067a396a9bac27d26f2101a72dd3cb0a4a396a99fc43b04fa009c20248c9852a400c19e826f062e35f43fd846b1192411a99ac27d06a24cd400f802705821ddc206533586a209f499a82c1004201cc2068fdb0efa0d5c9ec533586a21dd43e78327208e0d6480c4d15a04609f48078d1506a20d7499a835f06b63f6c823903b01aa202424483269a2b403c811827d052a400c1378f031e0a34545378959279640cc99f93d5051e00cc0008003008a010401e90411fca3f3c2a4818d035a06d40fb81e703e21a449ba876f10aa214c06886c9006215fc03a856d0bde1c742408219080a10e41255375831a09f414a900304de4b4c205842b08ce11fc152901912ce4dd418953d5852a400c3cc93d520914cfe13e829520060cfc19483411f9e406482280cf267d4f5614a900327a71e549c953cb852a400c13784a1067a4f5482493d3208a1e54146828f204200cc022818d279641029e9c27d10a24f4c14a900304de3c0c78287a527460a2c14790210f361e3c9699041208610fc2a480570d2616742b753a38f4a0a548018033008a010401e90411fca3f3c2a4869327454f561378799083a0a3268ad00f20464f5468a53df819e0c929eed045208e1fcc40953d5937e25d44b2827d052a400c137842b27aa10e415287b10ec21ef481d800900c6411c7ed93dd062e4064404839d01aa0c9c233847f2066149427588cb10814f7613e829520060cfc19e83291f9e40cc80c80cf08fe0e7418f4d15a01e408c13e829520063454202840910a241249ef829520061e64233826f1a3a4064244847f207640cc292841d1afe0a3268ec97512ca0c54189876100120aa268ac975201e408c13e8027032606440c68fe51a2a4f74203877d10a241249f083251a394f962e98814a7c741049edc92d0ae1347614a900304de10844ba896520324eec18a83170f7a00240649047054a3f6c7828dbd074a40ec23584c309b240cc6e393db1a394f8614a900306520c9480c53dd852a400c9ee93df867a0ca49a553dd88ce0a548018fe5008209bc18a9019091211fc81d9033204214941458e5b92b629c44c383ca9a2b0a54801818d1fca01044ba8965201e408c137875b0ec20a9c154800900c63f6c68a84671afa4064244847f207640cc810833d0a4a0a446bfc95d14d626f425c4d7d84de0ca41894d158fe20a54801818d1fca06440c98027204609f478284070eee215442988512092108472d83051ade35f419290190ff6411c1d2903b08d6130c26c90331afe34549edc53d048d4f6619390189cb70a5480184210fe23c0c7828e5b064e40643fd9047108618d49ebc8930d91396e14a900304de1fc4782832520321fec194904706260e9481d846b0986136426d90331cb614f446e82471a6d396e46e8e5aa7ab0a54801826f085610ec80782c5054d4f4e21e819108114f4680782952006256401e879525a24f3e16493cd911e410a9e5c69303694f264479048a7834f0482053c780f20afa9e2c43b04f2214444584090042064415f93c38fa61b229e0c2952006105420b8fe520924efe02b931e94d309e414a900320664084207841d2056412421d885125a524064808a68801f0c5c0078768948b29ac52253bd842e085401853bb84e625944ba82a900120c5a9dcc73711854ede4bc88f726754ed639a8570a7671fec82353b189f621029d6c77d108123b64768012a70b0e5403983230eea0b029b2c8f100250a764289048852b0a7414a8dd2a6b3090c09252d984e20d4415382a9085a018c81d83991fb50a7696c82c3052a4d648118277053a1db43d187a90f5a410c8229049068e0cbc1a28fcf203240cc0678323064a0d44233938508f640ac81d8275109e0b7c80787b7085a4d9214ed359204609dc14e903306864eb2477c60301f90a7613b88ef00660a72477d359204609dc4779045068e4eb29d7c80b0e3923be13b88ef275b3f3c028829ca75709dc14e53a9917a22d406853a7a6fa0f429d2c5492747180c2b848efa5ae3f94477938ca6ef14f47fa52d784ee4b5a477d35920460cb480c8277100623bc14e492d8bfe17b438e48efa6b2408c1969019052a09dc00b805926ee0c94820902b08ce15143cb868904ea213c0c183fd131a23bc49689d5034e03ac2ad493f94de2632481c903127d4e8613b87a905354e7e4c88a6b12f123261d0903a9183230438488c8a73715242b8539780f21b229c8c5450ab64e2e43289db27132974533429784ee014414b534980e60af29a3c2b90576007c3ba8326a68b09dc14c4295852a4b669ac902304ee0a6414b87a900a241149cd938a87e309dc9a4429585864e5c14a846726b2408c13b82df05f2403c82187b707e21eb414e80190066014402c805526b63f3c8208fe5205615143c6841120664b6480c9335065a4d1a96cc277272e0a5423387ad053a01447e78059002e4d648118325100641141a3934487e34e5c14a827720920fc481593a120664e7c20f901925b23f921f8c2f920861e2c16f900f0f6e0b0c9cb829526b209dc1f883e908323f9402a829d0f521ebc82290410a8a4b6480c93350fea0a9c3b4896714e228da96cd2d900aa4e5c14a846704ee0c94067938927214e869cb829508ce4cf49cb829508ce114425f533d84ee4cf29cfc46708d640ec21c8407080a21440c69049083e)) (q (ReplayFast.packedGroup 6 0x7de0d19395209209f414a90031e063c142458527084210247f28855009e06d40d681f70e6a1c74068869511df17bc07e4527852a400c0d1939520921e6499a846704de0a4c4ae8a6b137a23bc80c847f091240cc81d8527097123be4ac8a6f12ea03bc822829520064cd4233800f04fa09bc3fa938306320d4448780c920763f6c29a815307c1122e0779045052a400c0d1939520921e6499a8467001e09f413784810922122c819901920760a743fa890f05260c5425bd36912b103be14a900303464e548248799266a119c007827d04de12dc077821709021244109848b2066406481d829d0662243c477829312b229bc4ba92d50626411c06180c91f9e3f6c0a9839101ea005409248ef852a400c0198045007a41044778fcea72b09f44288408921f0db41b393ef1fb601cc80744b7914a4cd2077c1a3266a119c007827d052a400c1378f031e0a12dc2e9892d034e41047e7879b008a02fc9e280ef27b640cc23f84790a76102480c87770efa214c45e871d11ba24bc2e48131107e03b4823890f0ff64e529edd335278a0a5480180450f3615140d1826f053a4dd4149868712c2156c4eeca2513b94f1614a900306660d249a540ef88ce09f414a900304de03bc488890f14d629bc4ae8975051e0a4c161829d081240cc3bb847f08f2406481d831306a20d9c15d900e817f02fc06180c120323f6c401937987060c8a9bac21b1fca3fd40f881b0853b09f414a9003083a0a742044a69a7322562498c53505ca0e1c1ee4605852a400c3c7826f0c0924be14a900304de0f941f082c305fe0d4482183130f1e25e49a8828e8fff4d8407f460585260a3c53493f4896f068c13e840908071dbc3be881c83474cd414a90031e063c1401380190326068c25b903308fe120c80c8333066a3f3c2019044896f4cd414a90031e063c141a4833106963f3c80c90450926100e07e81a78be2181438e41a3852a400c0c68fe500824cd42018193030200bc00c802708ce003c13e826f1e063c149e2903320424dd48229379034641243d288a5097626f4535895d125e0a4c0d3879b0d0e4f8a0d1c295200601041378799052625744af8a6b14ba26f449881a7034612dc343868927b6075c29190410ffe11943d3856f0f0a1b9c17f857d0b794de610d8ff526f23f3a9bac18d052a4f1481090331fca0064013933508ce003c801826f0f2a4d3c4ae8a6b149e26f425d821b1fea3f3c0b385a901ee40642e99374a78b0a54801818d1fca010499a802108ce003c13e826f1e063c149ea847f08f2406481d93ef27e6108482488b9208a4e0c4bc8a6b12ba0a3c161888f1122410c9e293f58592403a9f9c295200609bc149895914de25d418a83130ff603248238fdb072236f29edcf031e0a1a1c34490410f4e4f6a9f7c35106ce403c17282b8a7db0b9415f5335852a400c13e93ed080e21448248405031a3f9421093ef26694fb600793ed0876403c21c903b08564fbc13e8295200640cc9fa904926b6009c0c68fe5204201049e68295200609bc3c787b705920a4c9f98a6f12b14fd621c903b27de4fd48198295200610742938dc6a7eb003c2a08ff4a7e70a54801826f12ca25d415393cb06a20dd480c8847208d4fc62f7871ca7df0a54801827d001e4fac80c833127dd4fae9f593efa0664fb629d84bea7d70a54801834906963f3c8228933819e24ca9f4c383208e3f6c3de93e780c60ab29e5c36708d60c54189876100120ab29bcc16701e94dd63fa8816a67f15fc018533590960a54801826f0f320104149895f1cb7297453388609a2b15143448558801f408c14a9003001e0b1480782c3087609f416990430f920afc03b807900423c0c782840910a64f5a007d02304fa0a54801826f1a2a10ec99a84671cb60d449bc901906524cfc9e59375057e40cc17693d50906410c9f387831096100c428904927d225645378975146a35f400780c9208e0e8c7ed53e9852a400c1378f031e0a0a3414784210066011401e8fe5006241047e780d10d2206d29f3c29520060ca41a8827d04de4b4c9f48fe5208e01041d1828f1fb625640648a6f12ea0c4a9e5c29520061ddc3e787c9208e410c3c793e8a67f119c7818f05002a008403c807700e64f9c7ed885310a21b2499f9048a6f3408c68a93351cb60d4414a9003072611fc9bc903a9cb7119c21d827d052a400c9e593e705720b0417687cf2086411c3c793e9203211fc244903320760cf41b18e5aa7d309f414a900304de0ca41ac87fb062a25e4535895d051e01049698fe4a7cf10ec13e802108114f660648d7ca797119c21d827d1e063c143bb877d0806214c42882c12092005400f807900ee01cc3648fdb267e0c8c80c533f852a400c3cc826f06ae0ca4064831312f229ac4ae828d08423f940fb81aca66b345421d827d266a4cfc3bb93cb05814cfe13e843b080d4cd668a843b04fa4cfc99a93cb8042101299fcd15087609f43bb8406a66b408c68a843b266a09f414a900304de3c1415f82ed20861e3c99f90190652101c202884b10a2064c0c8818d20923f940208421051625644ad8a6f14e225d451a8987001e411c1d083a3207609347ed80c91afa0f2c26384c31a59003e3fd87b3001d4dd614a9003065210ec13e93cb12b229bc4ba88c901923f6c977839f208e40ec96ac7fb25a94cfe68a933f0876) (q (ReplayFast.packedGroup 6 0x9bc20b884f000e0a4a0fbc43f132225741468295200609bc81182c505a6403c82183a1073e411c7ed860b12fe271452993dd001e40ac14a900304de3c0c782888f2092105c4278293000a0114020803d07fa41047f28fcf08da180c0fb9032851b003c8158295200609bc146900f070e0e4c1d0839f204640648238fdb06521fec305897912fe29ac4e2895d14a60a2c20b840f209240cc9e98401801e40ac14a90030516105c82484151fca09bc1478033008a4e8c820904527ca4c7a146c351001e40ac14a900304de0a3480c8571208a1e543fa83350802105c8248d1d07d236f45358979062e000c004828f14d20a926dec26f12ba25a414780010549347614a9003066a1e5413793831a3a25e45378a6b12b225a41478001055228de3db93cc8ae328dc2b89032946f0a3480c800f20560a54801840f066210022b8c00f20560a548018a371b7a10061469019052a400c145857112b23f6c53783a50802411a51bc28d2032003c8158295200609bc1949023071a0e3c7ed90470ff61ef499d896512ce29bc5388959146e370445c90490f32213c1488007800e1da26e0c00f20560a548018dbd882e4e32146c00f20560a54801827b07020e6c81190470f7a4b644b28a6f14962564146833f067a0d047e79033208a11ec499428da08e003c8158295200609bc1458417081e412481988b9208a1e543f98815051e174c02293c085170a54801826f05160a340198045008200f43ca879920823f947e790452092180c98f4a6781b21c724dec38110060c82497c0cf26b9244e1c793b3052a400c1378351071a0c5c0648fda81ff1e9446140fb81f6005c07f48ef8a464dba40bc35106fe120c80c46118f9e202430882c085d309f422487c905d20e1c15d44018ff610023ffd0471fb6182e3fd837101920c5a302c3890f920ba49a4457180c60da4137857105521d643b0828d096e124a2b8c26f12ca259c5378a7112b225dc146875b0925149e09280710d9112ee44f88c2892703241b4831688030dac3de93ba86331ef4414429d8e5a1a62077c079057902fe06a9378801f02fc81980ef0876403c21c903b266a10ac007827d052a400c1378f031e0a0a747f290210082100480c8491092610fc18c93c506964d0c7e79045019e069c4018323070a0e0c8238fdb0f7a2074031879d055a410c4b282c914de256414843198802406414a9021200609bc18c895914de25949a18dbd070a4fa221fc29520061e643c7843e86330a548018fe500824084137831888030a548018fe500824084819826f0662149c537895906331814149429d863202fc8199335052a400c7818f05080241042b8901906623c14781800f266a02fc18c8401208215c480c80ef0876403c21c903b206610ac14a900304de149c5378959053a12ec302c6050f3210fa14ec295200600f47e78603053915c602b87a70a921244249892d0ae24c7c39a88c2897702fc25d4401817e40cc077843b201e10e481d842b052a400c137879b008a100480c833109762564537852792ca25d49e544bba0660a5425d900289070a54801833104de4b54189904701920e447ed440184fa03bc21d900f08720c6405f93350856003c7818f050922124c20093c51f9e069c14e4401900640ec9a19033052a400c7818f0508020c8c6de80db083a1c7445b904888030a5480180450f3640cc13783850706411c7ed87bd00c60ab44b28a6f12b2120a18cc0bf206603bc21d900f087240ec99a84010856003c13e8295200609bc82287950696149c4ac895d14de29ac4b28975149e0c649e58fcf2032124c9a187ff2082182c2ee8dc1070a411c3f988168fff1ffc477490f8ec20ab2477c05703691ffe3498691118d149e14a900301de4cd42008527007a0c647e74527817e40cc14a900306961e5425dc26f09070a4c302841d087f4f248214319809e4e1c0d6429d809e1ffa05fc0ef0876403c21c903b266a100421f843d08ce003c13e8295200609bc7818f0527aa11fc241848120320d9c14e80bf208a1fd49c1897912fe29ac4e2895d14a60c647e793e50976013c07e81b50e6a034225dc295200609bc7f28041269e108414793cf20910c6614a900304de40ec8078367270625fc4e28a5312fa2894489897914d625744ba8a6f0fea14ec7818f05007a030c9f9828f27a20b24824904308424e3c7f29041125e152402b859d0f4204c42b685d301d902fe29d8295200609bc7818f05063212ec7e7803d017e0c4c4bc897d14d628944ae8913051e0b24821879d125e04c407685d3103a22f49bf44bb834e07da18cc29520063f9445c8041209210849f9429da66a11fc80c800f0902120c14a90031e063c149e283351f9e41140d393a926c203ea0fbc04f03474ea407e40efa66a0a5480180ef208a068c1a583352695068e0779045052a400c0d1939520921e6499a8467001e09f413781f71f9e00f414e903308fe11e429d901920761fd4061890f06324fcc4bc842114d63f944ae828f05864e1c232429d852a400c0fb8fcf007a068c9ca90490f324cd4233827d04de0a74149895d12be29ac52e89bd14ce12ec10d93751fca1a1c969884b10c907de07781a3272a4cd413e829520063c0c78281f70066011402090411fca1524969876f10aa149c46387372769149e24081b50e6a122e38e80d111dd) (ReplayFast.packedGroup 6 0x408c003903b0a520a1a005c00920460a5480182c5001e40ac003903b085a00441a8826f051625645378965131a0a9400583f6850f00440049023000e40ec1a8800f20560a54801826f054e3f6c143900f07460e5482390190ff60c544bb8a71130e0f3a143c42d058a0f244c48a6b050e36f2153c0092046001c81d8351001e40ac14a900304de0a9c807842d058a018c1e4937d05490a9e20080110012408c003903b06a2003c81582952006120c20a8fe5054e26144c58a6f14ba25d44df8a8727b240641cb904711a613b41148ff503e2099c3a488ea890700440049023000e40ec1a8800f20560a548018483208e0e5c80c80c91afa25dc5388987054d15c6149800507f9120e13788d3079e26244c28a6b14de25744c88a5509060a4c00283fd0eca1d8c4144401802210049bb9033054e261c53889bb0971120e3ac875b10511006007902b052a400c207937720650a9e004902306a20f3a008c0072076003c815846f203200441cb9047072a0024153817920460a548018fcf067e3f6c09a840105860b4c82187c9090641143f9879506a215c41e7898714e229344094571800e40ec00485292045120e81d800f205611bc80c827b08d240cc2338f0510062804192801f057e11141268bb5098e4ddc5e644018012408c003903b001e40ac237901900220e547ed82a71f9e04d414a9003007a0cfc0bc826f08020a3c3c7904305da2eea200c0092046001c81d800f205611bc80c8011072a3f6c1538fcf026a0a54801833f06a2256c538898707990fe682183f38f3a2072153c0072076003c815846f203209ec233800920460a548018933034641143f8879506820a9c1f7c95d14d6293c40942a78012408c14a9003000e40ec007902b08de406413d8467126641141a0879508d240cc0678011072a09bc15383ef052600cc25f80f50a7a05f21f7d023052a400c1699043001e40ac20b93c8854f002481182952006001c81d800f205611bc80c827b08ce24cc82283410f2a11a481981a30fe20d442008a4d14e2261c1e5828d8a4612fa008c0072076003c815846f203209ec234903308ce00248118351052a400c137900f085a0b140088fdb073a411c3de82a712ca29bc5258959051a3f3c49981a3208a1fc43ca834108010a3614a9003058a003c815826f067e00f4145828f082e1e549c990488023002481182952006403c162800f2056001c81d842d08de4064233835104de040403183af054a20244b2896714de29c44ac88f100220a2c1f781a31f9e00f4060828f0ebe004a0d1c27b27bd004613d829520060cfc9f080cf1f9d0026003903b06a2003c8158295200609bc0d19049082e1e64427800908ce11bc80c827b07060dfc1c28fdb201e411c031842d0f7a0ab44b2896714de29c44ac898f07f600149f582928013003c81581a32092213c14a90030f32105c1a8826f1e063c1414690190012403c13c838b07120fcc8238fdb01920c6c4bc8a6b132228e41fc83fd085600443b487b10f664fb4821807900ee22349eb4009851a4064007902b0346412442782952006105c003903b06a209bc21683f9132629744b5897b09063f6c1c890470ff61ef400444838192018c487831a851b003c81581a32092213c14a9003082e001c81d835104de0e0c1bf83851fb6403c823842d00c61ef41fc936305590a1e3ae875904de25a44c882a7050e0fe20d1c29520060a340d1878f27990a36003903b06a2003c8158295200609bc3b083f3201e10b43ff9047070a0e442b890191fb641142378063055a259c538897709060a323ffc00f2056001c81d87f3208a1ffc234828c8fff0d4414a900304de0fcc8078761001e40ac003903b085a1fec80c83831fb6018c156896714e2263c3f990450eca0fe4207828c87e70dfc1c593b32031068e0d183f3208e0e2c51b900e87e71ecc9e641a3834641142b883f3208d15c6003903b06a2003c8158295200609bc1c2838b072240648078fdb087e10b4031897911ee0ab21f9c1a3208a001c81d8351001e40ac14a900304de0fcc5388977087e40641c1837f1fb6403c031842d03ee0ab221fc26f08de0cd49c143f3800e40ec1a88a5705090a3645c9032850b234c414428382a603d20fbc96911a629ac52c882883474e8c003903b06a2003c8158295200609bc45c903308d2103c0d18331069240647e7838306fe0e147ed900f208e018c21682ad12ca25a45378a6b12b22704148936111de0b0c1f241a3801e40ac14a9003081e001c81d846906a209bc149895914de25944ba8315102e40648078383085a4f9c7ed4009855a002418d400786a20a54801826f051a07dc80c800706520cd41988333050a408c82290331f9e0e1c1c6838f201e3f6c82382c901921fec3de904305060c6c4bc8a6b1472223c007902b052a400c13790490346213c3b44283852a400c0fb9019000e0cd4822832920460a341c3900f071e411c3de87fb071a3f6c064806306663f3c1989033050a0a0c1a8800f205609bc45c9049109e068c3b48a3d138a25bc47f82ad07e6004a0d1cf031e0a1514820860300a6068a0fbc28d052a400c1c0839320460b148074007851a0a54801826f000e29ac4bc891320460b1480783a1073e1ffa003c28d001e40ac14a900312ba28e421f81f7070e0e3c807904705921fec3de90432792)))) (q (q (ReplayFast.packedGroup 6 0x4e32a09c08303c150465e880e71bf937665e580e71bb11a6639a88c30d3212840cb8220a5bb1cfc27392dca81f1d14145540d8e7e138c96e540b8ebe247aa03c1d90b3227a449d53f9a7f2501c6924a0d94622832493c9d3124d501e39887410dc61d3c32088f104ae094c6f68d6d280e14149ed8101179e0f1c61e8dd30106066c0a5940983b24d0449049f794ee27daa03c74111e2094c2325405878e2f3aa01c04701e926ee13d89ba83c724e40808a6d1242052a0ecc1e30d460762504c6790e521b4450481e2a7c313949f054018e624e8e3a0825327454fe69fc8d24a7ff1bfc3788220a7f34fe470453fd91ca38329fcd3f91bd94fee9a089caa6c319fc9b053f9914a23949fc93eb1c194fe6472850d1c19403e33f900ea7ef039c3238148890719fc24153f58776132c29650eda46643b41b89244a7e71cdc45f53ef8ac21a529f5c74510fa23729f2ce0d27ca37b29b0c86d26c14fa61dd8dc2a7cf045413653e591ca38229f1c6d127054f861508436930729844c153df833a08829eecd7f03b94c5e0ed872b01ce24e498b821ea7b71d1c0e9821304994f6610584ab033608829eac0e7043d4f4e2e4871ca7a306f44ae53cf910e292a9e6c06f01714f2e384870b093126363a3898ca7931d049d140978142025c01853c78e8a227c44384fb11b94f1610693c3886a4f0623a93bb934a26c653989b0a76b19e42a8868aa767011c07c49a394ee268a9d1c6e50ea54e4e419938e942329dc50886aea71f220c4428784a71b1b7c34c49d193a627424feca6113f94e1e04281e0a70706740ee537f8e821d729bcc3e925e94dde3a3850d25cd4c7e25e931ea6eb02140ed42998f460a629b1c74726c54dc61078030a6df1b4c32a874aa6c713cc97353618e6a1a629aec119260d0a7633f829c92af274c4ab47518e5e19a43a8534b92a210d44d3ca6d134d4d0e515934194da24e299ac87f10f61e1298fc8a511854b66357893514ee2842532ca6b14c941263a28501048e1c6c46e5047838213648224a3d947a2532822c6d50e72083405e822ea08722a44538784a083013c0d6802701f940ee34188a710ad40ae1b8929aa047045c31c50218cfe1ccc34c50198cfe1a62807c55d0d29400e32e85c90c113f9633f8694945f28c45174fdb8e6e3f3e3fe83f29e0b06f436881dc9e0706342024dc78416129c1104dc183ba36f61108d7f8ebe24da6bec205037a173c11740bda5ee077205dc0bb002a02f268ec89f179b1cc44614bbb8f862ed63ce87ee950f20cc41c878494eb02142cb4a57833a23be33c88ee94a721f4525c7451495293e43e87450a02292e44f88dc947b29dc5134a398e8e13e40e982468a0f1d042834a378422043c122495d8da219e44ae4a09927a1a3a4d6c9d31359270651889ce937f19e436881bd033e077449a893714ee29cc4a68a07045e1bcc34749bb90060c8a4dcca7714e9264e099821e931f084c3a392e70932073c0e98408931b14140e992e68a0f1b7439687528517141c145498b8e8223c24bbc57b0b7925d639f84c7041a08ba4b4c3e9084925965368a0892bb1a3c0ee893d940e29cc49b4913915621f43a284f511b9243e5038a73129d23c6371875c91df1a3c475ca0914da251411048c98f86236a40bc86710d61e12409c9cf25be1ffe51889548fa74c4c110475f94e6250a3aec7310ea51d6e4a68a77138d1d6610292e90b9f08842b8c94d14ee250225cc5750b2d121e36a874a851f011414744838e66157434b44018b9e4c0a1fcc0cf072e4d02153c08f12ca29bc48342a590122102145c8ab050f221c46e40ef8f161f6a008c2790fa64f1a007c279001e111c36487d301dd003e13c82bb001b21fc9e140098efa1e040c9840a800f003c8158295200609bc7818f050012408c008800706520d0419f833d203241147e7903304f6200c49980cf1402121c0d3800b1fca010420a8183001a0a1c148895914de26341fe884f27190a1e0049023052a400c0038341208a0cf48198799271900367828f030012408c14a9003000e0d04822832920320cf4819827b1006280419f8fcf1266121c0d382d307f1002e02780fc800f0044004902306a2003c8158295200609bc1438131054a002c80782a720860b4c145895914de25d44c6800707fa00340c18d7d0eb23f921e4c04f01e9001e152800920460a5480182a720860b4c145895b14e2261c4ac8a6f14aa26344ba800b201e0044003903b06a2003c815826f0eca1d8c18a9019072e411c41483cb099e4dc43ae8fe4854f002481182a50802001c81d83c920661494008800f20560a5480184831fca0a9c2b884b9137229bc4ba875c8ae309bc3ad87650ae10a9e0049023050e0a9420083c92066002c807813106a20a54801826f132629744bd875d0eb60a4c0198003007a2324153475d854a002c807828702620044004902306a20a54801826f062a1d6680c83951fb604d47e7804f0b51120e1528401052a400c137804105261e649e44401854a001c81d800920460f248198525002235fa1e7ca3112790f2615280092046001c81d852926ee371a152c00f20560a5480184172092223c14a9003050e04c400880092046001c81d835104de410c169878f054a26244c28a6b14de25744ba828f0066000c01e8d7d054f3f3c2d49018854b14a41e542878012) (ReplayFast.packedGroup 6 0x1cfc96f53ef8e6a4fba464c74511911d463a08750a7071ba49c14f0384fa3c0a3aec7450eb9182e139860a817f09ec05f534984f24d221fcc27b07f14cde13d9336a6b709f49ad532384f64c8a97fc74525fd211e13d88468ad315242b4456f8a9215ba42bc68310ad280613d8a00832b1a140ca429b84ee0a6a15fc279057d0b0613c82c0863f09ec18f47558e821d523a9c7410ea51d3e3a0874e857b09e415e42bb84f20aea15cc27905711a7633f869c8d2f19fc34b469b8cfe1a6a2e8c54d0ba115ae2a4856a8adb15242b646398e8618e23abc7410ead16162a58584864f09ec193432184f60c82192c27b06490c8e13d83228c771d0c31d46378e8618da31ec7430c7918fe3a1863e91c71d1447148db8e8a236a46fc74511bd102e13e840a881b09f4206440984fa1022202c27d0809101e13e8406a5a709f4969424b8e8e092a122c74704894b9e3a392e6848f1d1c12342498e8e092246ec74511b923863a288e0a7b714149ed503b910640ea499c27b1265181613c8604a69b09ec9a652fd8dc24bf2126c7470499514e10684c1283551462be86c8a89f08b437e8620a89b15ec33085bca89700840d954498382121e36a873903c24d0c24354478b921832822c1bd2089511602380b2a88705bc05d53ef8cfe21c49f748c9910a2322a20c89f050d50c63a1857b0d91501e4d8894e946f1d1c51b53fd8b461b229f5c575280d281e5038a73126e0762088c7a30fdd043e087811100614bde0e49376928736f40ec49398e5e196c303428b9ada0a2c6f693fd128624e436e86e30dce50c249cd2f7113e4fac260894327fa37b414589391ad9509633482629273382449c8de8a8371cfc0de822ea6c31ca40ce8dc692874ff497b8ded051635b44a186dd0dce37a461e8e05284a37d24a1c89f27d613043928de9094e506c29689c914e6250c6e3819726c230f4a15c19d1c09506e44f93eb09824fa461e85151a4a06f48228197033a506a9fec6eb25ee37b41458de9094e4ff4a15429984ee0a62a15c89f0e8a21f446d84bf1ada382458c8b170e621d746e488c504ba219c43587fd280a1e1441c9440a7fb37b46b6828b25ee37a4253889f27fa12fc3a28e0528560f749f491ab28830f747d08dc31ada116c0f58ddf001e50ce150923ea8571c9444f93eb0a2214546ef8d250eb206846e953fd90da1cd46e452f79bda0a2c6b6943325ee1b7437186e7285650c297bcded286635b41458de927fa4bdc706543f8d92168405d52f78992382449cc7310e821d3c9bf84a7187a4bdca028bcf0a5a020c4e5941d14da381449c93612877065c0ec52f784ae19ac69292f71be950ce3758e0d1ada37b4a1d828b1bd2129c2648e0926fe500412e940507ca116c28d9432a87b228c4508784a8774ff46f649e794da279a346c679033a371c98c868ca86337cc6f38e03284a30eaa15d43111ca50aaa1cc45b0a2d50de3c2881710f62252a1ac52d27f607824e0c2c5084525564aa89c10a5950ce25f9290a86323946f5542f9b8e50b6a14852c9297274c4a5542b987e37dc703942581125076394819d03b235fc6e354118942230a97bc6d7011206f40f092f712e94fe64e3852ca707072412780ad040126465358990a0474f640cd8dcd928a4d040ec4dc9897e230a4a6c89b09b64de2478c7470af6198481142878e8e144c143481381e600c234cc6790d191a560738222851735b445293f90452081434c87410e6237b440988f10dc6098c3a7866b0cd21a546e6828b037a253426093eb1baa37f46fb84b103361cac6e0c6d71b8125360de82050e7e08bc4a68a77138e24d429684a10962230c6e494250dae4e0a145d3f91bda204c34c873104521b8c3a088f104c61d3c3348695187e0a2c2324dcd914a4fa4706850b27d51a5626a873f187a37ec6e9872b0962066c6be45618d2a403c2b0881c9b971ca46dfc19d12b9204e6f6869927f250ac6b688a5285a1d0439888f104ba501440986e50e9e36fc97e865f1b9536fea028dcd0e82204c32082050e7e22944e389cd14ee29844a6892325d208c40818105283a196ca0893eb0516142c6df54119bee50445e4c0870299204e102873f114a2f445e493eb051612c42608bcb102614b2a16c4c1099a4fac22d8de0a85735b46f686990e8223c412e93f9280a13546e689c714ee2534974845b1bbd373629684b11ba5372e102873f1b9629dc4a692e90462041422d8dda9b97271c48e852d096237346e5810527ed50a63af89c8a83f0e3c1ee541d9c020a2c6ed45998aea16629eac9f7123937e639593d48d334fe410288a51bda507ca0e8c3b037a50ac4a68a77126a2504a1486cb0dae1b446f98e030cfe21b439a900f1bf21cac34c542b840a1cfc974822f1bba1354a078e0aa8534e0c0ee8e03284f065ca11c6dd26c150769fc8ded283e5074a11940f11ca3752a11d41f08c93f6e7ed88c0a83b2394a0e86cb0d9a1b54a118c3f281e377aa0ec8e509621c94102941d281e30fc0de819b1b8150762588725283a1b74a13819b034230e2a13c7591bbd507ea0f8e0891df1ca4477542590da373aa11c4b10e4a1d640cb941aa83f4fe46f6845b283d50860d088eea83f1bac6e9941d8e4a12c46ef8759032e0684a0dd3611c0950660d0822091f7004c51288faa82f1e743c25415837a07729c6c67f0e6a)) (q (ReplayFast.packedGroup 6 0x12844a144bb837a08140ce872926ca257449a893710b240fc3af931f29e208846f584a10975376e0ce87292ace2f444ae8937113e52ca6ecc1bd040a1b843a78dd90cbe087ca448ddaa96721643af94b2a9130414a44490f845e243c3474dd99bb21cbc97e874f1bae190432d80851bb615d4a6a556b81ce037c009c55713be004aab4c05101e9292606a8a48aacf4d945e553258c724c92ab2c79d1181558e404839706455586a5d8624aabf1c1c3a7555d833e0772aadc0cf0645556621a9557934624d2aaac06d2889554e2a6871caaa30424116554f810e052aaa0c4e92a815536390874aaa97216498f554989fe20f447055478f86410aaa2c6c70499550e2719541820608caa9fc4dd046154f629b8a52aa771ea4a9cc051275554de3d295358ffa1e12a99ca1913ba155aa77c10529de188aa98c6fd0bc954be0828146aa5b041411654d9841a536261cd52d18721b54701552d8da21b3461d552b81065122a94c9df12c5549e41b88310f0954963d3856caa4715440d08a6caa3f236c46e881f0982547c3125521840a4b72a42c205045d16162c286c88d171a2ca4285e6aa3f27fc4ab8230aa3b250481f89f729eb53d4116551b8f5615a2a8cc4c125cd545e06580f4aa2b22ac47155138af618daa88d2ed287a22faa87c20504415436029856aaa171eac2b75509820a08c2a83c575284118362b787a70c19046e08d811f0061274e03989d2aa0b28f43a55503913e540643e88daa9ff203c45f47eb8fd61e12a7ec7af273553ee329874aa9ef53dc34754f98d3253de3f18a290e9553d63558620a9e71914a1054f189b20834a2d54ef8dfa08b2a76c57b0ce553ae26088dca9d320e44198816a9cf1d7c10f54e58e5e4ca2a71c08503b1538645288c4a9bf1b0c31f54b181ce52c2a6ec513048d531e2b994c6a9b7153c2f054d989c2506aa6bc0530ad953560de810503b635f69a08d7ca9a7032c07c54d18d8e091aa32d4650d1d533e3708752a99b216434554a38dae216434e854f2946165aa65c7170c1d532602680b4a98f01ec2dd54c58fda1fac2b654c380d202d2a60c50d297f22ac46e54bd91ba236c260881f0466188ca5dc9fd12a552e60cf895ca96f50f438e54b58c0e014c2b754b3a8220882a58c72b0ebe27bc10f86fd0bc152be05485630b6d52b63f987890fba2054a55ca1f148552a6109824ca94f012405a54a5804e06b26bec95113f635f2a51c6ab03c152863558596a93f011c07c801f0169527698e86330ba1526ea1e88c2a933173430454978aea1882a4ac04d0ad5524e98d80b4a9231b8c3a7548f80a603f2a46c1bd040a08b2a45c8b50e3952262b8822ca89b02bca2654878d5a076aa26c6e70fda5132a42c9f31415520e28a8a52942b285453f548194564d0436a81dca8ff073c018547d848a084c28c547b8f5615b2a3cc6e30ead51de2ba85c30c4151d637e8620832b073c0ca5473901e2302a38c89f11bd4e46395819d272151be47d8a18a8db221c46e546b8e6251a6370874ea8cf1e842b65465927a076aa31c72d0db21d3aa30c8090649517e02c87af2755513e44f88daa843170c30f54058e4a51629f6c0570ad94fa62e48638a7c324f434c53918aa24e1634c8a0f12064f8a9b9c5e90e394dbe397874ea6cb07049f1534f8e5251645159347a6824f8a996c7ed0b714c6e024804d0d2d4c5603786c8a5df15947f2501d8f4a1e9c44a86c30b6940162ef861f13ee27b26bec73b289d158633f856094ef1ff440e4a738e525082538c73f1af9295e3948a5694df1e5c9c84a6d8cf24c6a535c7392629298643b93e0937f1cfc4df42858f660a120efc6d103bd297e1e0940494bb1ce49b74a5587824fa2147c79b051d293613d9346949309ec9c249bd84f626f2249c271092528fe13c93ec8c2309ec3084a3b8596401251ac3bf265928c6167901c944b09ec9b94a2384de4d3a118c73f0461274e13c92ee87ff09d41ff43fb84ea0fea1fec27507f90fde13a83f6855309c415442ad84e20ab218bc273062d0c4e1398312862b09cc18a431b84e60c6a2abc5450aad15662a285588ab715142ad429384de0a4a310c73b0c411a3e33c868e8d1719e434542358e7e08d2116c73f045908ce39f823291ab1cf446a46258e76189230fc73b0c3d188e39d8622852309bc14849b793a626da4d0c9d3134128565188a14920b28c44824925946224924a4ca31129123d653588f4921329ac4844a2194e24d924ebca7113ad256e538895a943f29c4526406794c2019a4f9ca6113e5248e530892292e729844b9492994da24a24b8ca6d12e12676536899c93c329cc4f048ff94e623fa4f7ca7313dd266e539899a942729dc509418794ee061a4d7ca77135d260653b8980938b271452f4a1d938a29224efc9c513bd15e651285789233289448c490b944a242a4e1ca5d13851da6537876891db29bc4764a1b94de295248aca6f12291f0651f87c08ed328d43b44a1994761da2380ca230e01285e50f8700942b28843804a1394361c024f0ca1d0e011abe50a86ae92572864357492994261aba482ca170d5d15e64f08578830f24a40c348ff9256061a033c90500cd004e47f801291eb23d4009545d8f6e0aae13882aaa8b70714117c73f045d516636a874b8e721d2aa2bc85128ab064421e8408a01f1b6c399900ea5bf) (q (ReplayFast.packedGroup 6 0x1e9c3d588c09ff73ffc16982cd05ae3fea7ffcfff05aa0b248044fffac4e3ffa924d217069242da8fdd1fb244a430c19f9296a3f747ec859833d210d47ee1a48343242140b65e38ca31b6e36d46d68653034253da805d02d05aa0b24805502da4920b1c81651bfa2da460c16491bea17318e44215099a3f642e49358349213142e61988333217147ee8fd9219066e41fa842d08524460ccc8605085866e0cc484250a1a4ee42841a49200aca306342065633aca258cc84d8335210158ce19d9632aca34314913833324f5593eb27833706924812b27d0a506624222b26c52304b612eab25c4e32b5d59260a9816b0c71591e16482cd2415034e11b80d3024959162fe80fa8047008c012938eac87590cb22922d068a487ab22c33d06824ad2b21d20d253e0d2c948564180964e82b1fc789102153de36694f6ac7b0e5c15d54b38d9a52cab1dc4ab14e558e6073814cac6f196c3a7563584be4dfab19c34d23f948e615084d7061248e261ccc39129d40a640481a293a71ff43d489d3275521c639a887120523f92b18c9370ebe08724d0d313044510a650789a1085158be1c2962aac5b4d344048a010e3958ae4048320ac430a84b105629866a4472b13c2cf23dd58961119623a8160522b10c3b523dd587e1799356ab7b0704923c6d52b79486e923961f251e0ca490d561f865e0cd4904528d804e06d2923d26f24b60d048fd523da48e0d541b3923ca48f4a341a99246ac3b0344af080f4ac37586c83f83292151586e199832d241158665858ac101ca2a3ab0bd09924b60cfc8fd56158f524d12b09c04f0369274e00d801d271d089639580eb0449089e3e789d2843b08743798226ac2316d418185b6ac1f06b434b560d8c461bbc3a5560b90e21e9c7f256098a02043ab03c05329a557a604295e8ac0b033c07b5603948e1f72b00c27904ee0c12affc0550d3957f602a80590d2d55c6ab88a288def254c4fe89510e7e04142ba89290dee1882afdc83d25fd539e4a780e70e56539aaf8cfe52be24062afcc53d0ea5214e203885510a62372afbc4992beb084c13255f3a0323f940c695f180ae06b2af7c7090e16126aaf6d06d22e254ec8eb55eb8e6a4062af4c0e70ca2051a241c6db0905579e452871cabcb1b6c2de55e386ba4642af0c04f00a61a5a087c1cf021d16fe3ce8304821f043c0e8c1cf049609240e885beabbf4e3c47055dd8146026401855db819604a2aecd043272723749c988deaaff1954abf55d784aa13cc2a153858a9e4e12aeac2130491574e0ce9118aba328aca0241138b06044c31c5595868247fa8ddd1bb2b2a1054208916ea37744548dd841b22d9073e10781cf048d573e39b931eab9b104c21a5529aa52155a0cac20f0329572e2798248ab931b34392894f207e1d7c3f18a27043e1a642ec874a92d31a3c4cf8968ab8f1cdcaa555c586be2352ae1c1b92775375e36687290ca6039c3a58a6b14521bf44f787e30bca375c347556b81c655aaae0c7dd011e56fe4858a46ab7b066c39293dda7ba4f62addc62d0ce54ece06793b2ab2f565ca7855b9914a1262adbc71711bd085610a8408a8ff0744a3f55b5822a0922accc72f2b3156ce2508542ab63039c82955af833a1b4410280bcab5b198c3aa55ab904e43a2ad4d3630d724dfaacdc89f2b35569e0e081bd190d569627e94d1822a092a824d4d10ea61adc35c9048a9a31c2c384850129a2568e28088dcab4313f4125559f8dc219ac3ab4dbf8e5207046df559d840a506aacdc8c30a5e292aaccc6690ea9565e3ff89aaaac3558411a468b8e4e15443455595a22e103c88640bd838a02f4a2d54d58aea5352212c68f133e1092ac9d0b7066649a2ac6d58d2b2a564c92e8349212d5656194833f067a426aac9c331066642aaac6d58d241641f419b91f8ab1b563483d834323f956461948341067a49eaac7c331066a4a62ac6c32d06564202ac5c329067e429aac4d29d216e0cdc934544b802a512aac3c0552b0b1eb49d5558389b246f29e8c72127a156060de80bd283555fe0428486a9ab0214a6a557d8e4e1a3a2d6c5ad0b3e1b223e2c7c70f8a1b22abdc7210d1d25a62548968aae75594a1e557193de1792ab2c79f2ac92836ab98a0d082655c2abcc7a9275555de0e081dcaae7474cab991c4aaeb154434c4e1989ce13a470c5573881e45f2ab8c41d22d928368dd841722dd267e506899eaadf07049ddc3e909b621dc4a693bb086955b6989950e897712ec70255678336077225dc4bb187930e63af8222897737b461c8cb50da2067412c82610e522f3c6928205037a264c42c8731263e37a425d94d9129e25443af9341043e076c07380851bf64bf46fa44bb9c1a4f1c25d4c39987230f2a59ca3d2a9906de04181d8836306dc00c81b0a8e740fca904c39a8e632d461c8ded1c1252cc22a8ddea96721dc0e0873d033a1ca433c85370a7a117c4ae93e31ba635b442c8935126e4d0446089a3135e28443f18a2b14c225342b986990e96370c6f4854f0c821624452931f1bea1c2c39b86e7093616d418e83f2a9134d1c4a854739bda54f47064ddb802e02d24c9c1bd040a1b440ce872928ca1a3c5028a0f207e252c4c9822c9bb3284c4a04dd790b251ca25dc259097654f469344bb8da20674398872904c208140de8ddb097637846ec889f1bae0214a3288591186) (ReplayFast.packedGroup 6 0x414a8f572d80da02dab95c63b0c7e15ec33b5729810a528ab93c10304615c9627f8a529a9b0c2423b45618db6158269cc4cd098e39ea569cd3915a63532b91c015002e04924bbc6e10cbe25dab90ca5f078a35b2b8fc5c3020a08b4a5d8620ae3b102c22752af8a224f3a955d2132a1e499a235c46b25024abc23692b488d711ac93d846924dd11ae237846b25555c6e192876d27554a162a586810d91238e1c5838711c510a6214957ca16f42dc3449058a4c349841a3832d25094986950833b24c1350eb0a93450f5a22fa575d293253a1a248a24ad3898e350a568c6790e4e2782562cad115a600c204acac5158600c2049c09300020252574cae915d600c204ec1cb013a0802b8cc5092ba94b9e28492e6ae2f227c28a88dcae2b227c46e93930d6e21c2b83c88711061022b5ec1d30a1e092aabac7272ae95a763bd827904f61e0441f83a89a87130c2648d42ab1f09e4b4e49df859a277a34ac72b0d29559e0e09566a03b1e7480e554382e25af2a7bc72129ed543e194958ea95f0714aa148ff8db652ba33ec7252a1d15e633e88fe830f19f40c345478a8e15e2b73c7452e0d59ae17396e6ac7b1f3cb1e56378e5e58dab29c0772cd54e6e404939aac3f033cb2955a58096587aa6ec2552b490a3e0e994dc84df09bc147492f84f624ba308c3970c2153e6366872129f15b0636c96c0ac6b1b94b1a504984b24122b89c73129214fbe36d93eeae2354f44c5570f8c9215d430f462fa6561f343178842a93b1c7406b949ca00b170c8024a2d8ca6179c516954cae1b084c3a388a50e6e1c72b85c21304895c262e18b7eae0f1a042a586eb10fa1b22b82c0ab0fdd24e62a4854d12715c0e36c872d1fc947d62a6877f0a961de433191f50c715c06397875283cb079436451f58232210431b5025908218fa808c2f305353fee38d88c494773fec8128a3b23ea0b4480850a18a92152c37485baa10b421485056ff8d02152c448888b0d915bf613f96330696593aab8c48d0e39243e394890e839b221c0e6550989c25422920c7230c8a170cab8954c945b27cc51652118a92152c05686e90b6d40967fd902524220b1c92056fb8e422684aa656f98dba1a5ab7bc6eb0d02152c44081cd839a1b22b7ac4ab04160882b79d40526264f62b78c1bd248d5bbe0cf819b15a552cea59822e921f0684102890eaddb12c40d087290eb1450e88a8417221944ce8a19127058a44cab60c72d0d2d11ce28594be88e311cc37f84708fd71f9c3f54a578da2295a9bec7c3100a1e127dfc6e50eb93ebe06a880926f93e0606789bb09e224ca780cf011f453dde00a8da5803e03e26c5cfbf1b160cf41a58fae9b173ddc1a28f809a2f369468b84e71b154e9602987a72749346e0828d1a9e5728a4aa64f1b802a005c0974f0bad823c6c785834b1e555bae29a83dcadd3033c4dd4a3184e228c2b73c1632aa95b9603680b2adc71dd419156c98e1e1c343a287470932127422096c8adc309ec192877f00615b7e00d80fc9f7f3efc7d183411ef95b7602893a0adb35b647a356db819e0c7ab6ccf5306523d3ab6bc05105355b5602f861902193e6e7a38f6706823d4a789cf9b1e260cd47954f9b86660d347cd4f739e163dcc19d8f80862b1fec18a56d388825b463e482baad9f213c1fe56cdad9a3c5c78d833d1e155b36b668f7706863df2b66c33f06923e8ab65c20d28355b1e3d196c6ad930e4c28f56c785f65ace025829a85df0bbcb5956c1ad820d341a48fbead8b1fbcb61c77510395b067be834f1f015afe17e83e4ad7b0c041f24def8bba37bab5dc61917f93c0678082d11ef95ae63e782bead6f1f2415f460b8c1625e49a88a22ad6b213c0c183faad671f24b58c06d057d5abe3e782baad5b0de44698e3c9c5b01cc15c4bd39c5a04145e956ab9efa3e8c1628f88ad3b1f24b4e56a980da0af2b53c06d05715a963e482bcad47017c04756a194d25a3a369c6d31d755a7e3cc884f10c134e626a84cf099234e2b4ec2bd004a1e12652cca111ca3292b4dc0612d115a6603082aaad2f17f4add56798e861d1c0659678ad2b1d0c3a085fd2d2705943395679829e59e2b48c7b30fb95a3e03183772d115a360319688ad171f0c3a187450ffa20fab44c7bd05515a1e3a1874510895a1606a8846ad070814392821ead0319346d7567f944e5536366954cacfb1f74b3dca1d12dd59e6034812688671f3c9a4443188661ab421856778dce1bac05c567581aa0e54191567380724b42b38c07900e618e205fc803017d4d4e9a98814acdf169c9b649df80c6277a9bec39d0645277e3db835d079a4df4154490d811e277c48655b589fa56d23a8c6e504ba1d425bfc5750c9218825becb7f16fa00c2adac2552b6959b609193daacd71b1c46d88dd0f9e0e8422582c0acd3011c0a794d29dbb59a476986491db959a6322864f1da9599e36e873510da3f92a5bc737296d59962d587a1009a15baa97c6472a5d598e34793191bf11a2e367868aacc31e743d28894947b1a7c355874b147a08bab2fc1d309f20954125565d8dbe02840d58200acb742ac905834d2531596602687a10b5615b2b2bc8032cab1ea440e565380a203f2b13c16102de18229cdc385064549b65a28ab515aa36fc5c3523d8e6a1cdc9cd523584f609e413e923d24da48d41ad925aa013006c01480f49fff))))) (q (q (q (ReplayFast.packedGroup 6 0x4f22befca072ae952664fb903f040a5f7a02dc0ad0dd21ccc2ae84830cce016c2db81a9267e03c4a4c4a6f8d12213c537587388721012a76d86f29da19dac38c57d0b7561be37386e30ced61b65ea83c71c6561ae0108027025161a600a8021036a0272c33c4051e060644100586583160862c31c7210e461c94682586180220afc3e485bab0bf095c999585d8a1a084ca5f92ff0d8e3ebc126585b8f460a6ac2cc9b108e1615e06a831eb0ab1a1433f81b4a91722f4a45585390a2101ac28c78d1462613e2ab89d712cd61360fc80b294431e6c4ad89d714420a42b2dc13f1fe5551600b8128a1f7596c87d549da93a5512b9ec3212e7a0c92c25cfaf09353d8e40583249ec33d847b1871cb0331934c0c5849822a4f6ac23c2a106f5611631b863b0b060492c21c01f05796106031835d055160fe03682e10171596ec1f965b067a0cfc862565bb07e42d41a4965ab07f0d2c1a68341215543eec1f90fb20fa0d3cb2d50fb868a43eac1fd21321120d0c913583da2fa443434491728b0b00342c2443790ee10dac1dc80b064160e60cd8a70b06f27dc81f94f4a7ab170c32381070c464f549fb58358e6a227c45f5833831606b2c18c6a50c362782c17c8ab11b560962209824b05b0244510c19f0ab103862a2896712da275c510890b0aae0384047582b8032005c23f83250efa102ac14c0350f121774c13c5930aad0c4e0648312b04b0e7c16f82b8afeb04c4bfa8eccb047068425a905ab0431cd4436931eac77082cb1d581f901a0c8ac0ec19d2b01606e0ce8a70af5f08342638230ac1b239477854ef93ee40fca77554f878e553a977c9532c1a27f434f86249a7321bc36e92ee95a734e4569501d8dce4072abdc6cd2af555d63679574813b1ba404e56638e52598ab0ec67f2c391bde32586f6a7231b449c855238d9e548aa32c6d128c9263ebd7898eb033195476a54dfa9be2382c0bc81f11a96056436900eb0272fc4c06c8e5180959fe326980d2cfd5eae08297ab0c4560464559500b01f602c24c580d8c9a6002a7bc19f29ed524e0038583292554562859514a1f70d1c8404bc3978602146d34565ab0a15949d55051a0a204fc87d580b8d0a1a0c204579baf362182bfec1092ff9602698383912fc5601e32e8178b00b1b748104fa59f4a1c72c01c0250056152c0928638b00327dc81f8105046608c43559474afff0efc5f1577b82065deabfec4d104655fee1df8e26aaa71a04aa957f9878a0522bfad7f51d795fde3e68842afeb19545f857f382321974bf8c5c90c755fbe1e28ddeafdb193474753d38e864f4abf5c5fd0be218da41ac3a7075a0ad441a8784afd317ac38e57e793ae290aa77c10529de1aac31257e5810a001aa9fc20d2a7d5f8e2e486592a2553ee39194faafc3221c27d88e0afbf170ca7ac10529e958364a9903f13fa289cb06553f820654fabeec19f20894f460cf93d0844b12d411257dba47a22fabecc4ad1bd95f5e0ce868eafab037410e57d3803600b40d657d1a0321a7436d936caf9f0cd48cc57cd80721e5414857cb80aa06d2be4d2ed117d5f1e1a691b4af8b1ad431c57c38f5e15babe0c9c512dd51ee34b947b20315efe02a9356af7b154463a57bb821256aaa7fc85929fd06ae0e284cd0465016e37481ab00b534e626a8d38af731d7435b8a4aaf6f066c258872b14e15ed6102819b2b015ece165969aaf6330642588c54af5f09f413d8494af5b01cc15f57ab93fe255c11657a99afe50529f4c65d27d15e9e4018a00af4b06f497c822ca80f501c23b57a380d200c2bd0c0e70aa229b2bcfc039052118363068608af3b1bbc111550d8bee5432bcdc76914c55daebb58230af330efc0a545658aca1a72b90ca5f2e422f1aa84c20d2a115e5e1d9817caf2b0394111579389a2133465d55e180e6049202dc56326365784afe805aaf230eec65155078c86541a997d32f17495e3e1df8bdcaf1b1594b81551d820a170ca8e8222af1728ec6515789899a39e2bc3c65f1d795dfe08285c32efd5e161e38db6af071e9c2b457818dc25d92bbfc23329765ddabbec80d0ba14c463239310aef70efc0a45779a572177486054c78a9e531abbbc6470c415dd63b58842853b1b6414e57738d525082bb8c6e10af6197c2db533f8a964cfa4fac92713e90c76452849b063a2072bb7c91d029129d63288a74aedb1b64af09752aed74ce40a457678e7e5d9abb4c88711b55d9e2e181050c8e5c7c11686a513c2253abb2c65f0e9d5d8e26a84cd1d310a9e5188061054d5d8671c83bb1b6d4d2e47d896c817b06f405e945b08224d2abafc66126095d7600682bea04b1de42a5877f0a9a4092614c0cb00d204925d1cc29010e2e8aa7ec05929f910a60cf8428aeb724a450b57599ffe15a2babc05505351e0602a95788ee71dcc3c0881caeab0ae415d807700195d4e36c829d28f65b02ba8c5a7263615b22f3c8030649178e2f186ef0bcd39de73b84e109b23a6273bceb509ce39daa33c5a528cd5d3e0828620ae9b01a4059546d89f651b2ba5c7ad2dad5d260de952cae8f221c47046b38d661c72ba2c7a50f4e1a72ba1c80306415d063d6829aae7f227c462573d81aa0ebab01c7af2a71151e2a39602ae7727bc2f0573989ea4bfab9bc4dd2d955cd62be87d4ae67040c1dc8148ae632d245a68030a9db16eca7685b8ae5f) (ReplayFast.packedGroup 6 0xdfc1c583e7313610ec8b690e1232e470c19a860a87cf203c1f34313813a0a4c8c1888f23260a648b384210e1a0c4c407853b11810c4e447919311263d247a58465087a1c3c3e287ef0f420c4a386c88f23260a648b384211126116c230870d07ca10843ca816b02e24194100834d03226264204895f1096396a386d193101e1d5c72c8e6f284623044728e6b1ce61a24529918908f25994c3345ff8dca1d5a04ec293053202748c1918f0f3a0a648b38f491e96224c2ff87ef0eee51543e245ff911e464c21088930e1e161c8c98799084201047a48f4b0e1a06442028409109623f48c48855080624b42ff8481118523f6344938b1a291c368c98f491e961c32387c88f2326224c7a48f4b087a1c362ce8313a3121a6c3448e6a813b1f24449859f013a0c4c174d89b087645b204ec7c90e1a1c3c7b38f570f3a10ec17487ef05765adc04e837f00421194202853b0935167e7aa843b30150c4e449888f0f920fec364989b00f210ec22082bd238a46f41c584212386238449742939e723cdc88a910f08760a4a0d2d6a1111a218c14c81a51e723cdc886910f0f9218141fd90d5062644743ce88930fde1b24c4d84552862167c03c844122361d5c15e838b223e238421fc61911d10c4e79b8f390f920fec18982bd00f24f5a189c313088244643ca835106fe444421f897914ca223c890884f082e2182189cf371e720a4e3e4889331350696b50888d10c60a641498313034923e686c917106da45a225bc6190cad0fee35c844531350fde0b580fa86271f24447889311c60c541a8838706fe0fec1fb842b00225adc03b831287f7238c8be91db234e487425b843e87ef060c42788fd07f50c4e4718183062623e442788fd07ee11bc8ea916891fb1e4448048f99eda3dbc36443159126223c3e482bb057a111403c831491c7105420c917c862b203c18a86c907cf1c0c38688be862b203c3828713117d0c4e7ae8f5b0d9106960d2830f8f920aec22a83dc834b0f9c0d2830f237618143e4818306a20e1c1bf838b092a223c44988e111c6393c189917b11a645c2189c8e307ee23e44bd83150626234c8e8431387ee23e44bd91d506624b5418990e8862b466c8e391d906620c52471cf5311c6471a1fbc3fd07ee213c2158f6d1ede626a471c46908de46620d2c6050f92060c3c387a10f3e1e748ef91e922f2439c210884f034a0d441c3837f0716475c8d191e70ff60324237831b273e0ff20d2c4210d12010c0c182bb057a10ac03683fb1ff2265449f89dd11fa25642ac81a501126232187c183061e45e420a860521ce3d9c7b287c9111e224c8f4989b0856111422083fb001e475c47c835106fe0e2c4bd91a323ce1fec064846f06350c3e29d86050f920f9c45a83e5111e224c1ee87ef11c624c442b835106fe0e2c187881d0fe226f4537917b22fa45c420c892e94df060c20a91d514de4394874918b209547568d38f4f1e9a5a7cc4d8a63085624fc1fd4a6f819229bc4bc8a652d3e47ac83b91db23170ccc4698dd494df0c6c18b846f066641b24ded4230a760f741c5975f2b3e24c40b593a5137a47848bd91eb0d12105473549bd937a45d48f191dd23aa105434488d31cd926f6474861921b2439420a892f91a639ca474cec51dd22394775430f8f921fbc449853b07ca09e433388bd25da152c2a68549242216dcb3586088527060cb5088630532459c0208415137a461429d88e9231e1e7445a83e507ba223c8c98293300a24ba149c84f0f320d44098881d26ce1ff48bf88612322298c9c48915127e257c1fe8293061e11bc199918720ca0e340b1816b21b63facb6a918a925f174c4278799082a01047a48f4b1032218453793892312257c9d2892d05264194500833322fd23a643196a10532459c3ca84150306223c8c9884f10c2298c9c48a65127e257c54283fb07fa4874511846722fe0d34b179065232224bc8c388d3098623a24dec29922ce10540c1888f23261e64427886114c64e2449f895f07fa62744de918eb13b0d2c51149bd88ce11a42369187137a45fa7a9c46908da466a4cbc0150535218e44696a1222646044cb87c91ea63d4444788932372626c215843b23524d5420c8183109e46bc1fd87970d12218a4cbd1810f923d4c7a89113111a5a848b5888f112646e43cc8421313610ac21d91a90306213c1fd8901932e2404430589b80220afc03b86c88ecb1d9440858998842288ac4bc9dd14a22042c4ac53b07c9624e067939aad430bfc1769180abc75a84148547da8fa147a956d2ad236e578c87452ada55a0d941bb9180a55b437c1af90daa43b0cd4511515d803e005c05b5151a2a2444c88682c5221d45468a8916f0436418a8a8d12f043641a41629064a25f46ac1629184883744bc20d915d083a103c8a8512fa25e4874915841924314876208841f243944be8939129082644ba8aec41b229e105c8ae441b8842106c20a92acac9f007c00b80b2ac6758ccb27834f067241eac48c163311f011c2d445b383fe16cc05d41a5830606921fdc84f07f562363cc842100820a42c45c017053562263c78290b10f1354538588584ae567ac41c109038a08caa34c66b28d1620612e93c8a70f1b5c9c3587f8e46194ca2c587d90ee071410684a911360fa49e1587b80d2576ac3cc15b30ef083c122576f820a53bcbb7587584be)) (q (ReplayFast.packedGroup 6 0x93c0e486eb04010c660e4824f146e61e404b43178e0a1b220e1c06704a63efa033d4eb1d2e019cb938be280cf53ac74b86e500ce190406fc7310e9d019e67197191d0a5d1473c84a71a824784a758e970dca081403380df1c3a4dbc745872b01ce088ca8e89411d1e40fc41e82310202557c31d40df99c6081499c80e72f11019e67197191d0a35041028067267201fe0728dde80cf338cb8c8e852e8a39e42538d4123c253ac74b820511962d2c5a3961d01c6039407380df1d16199432d8e871d1e15d408298012f5e25044a78953136227f4312974f0ff21bec377847708ea371c18b818312f225fc47a89c500fe070c18c8066ac3b38746ef97191d0a0f140988ce32e8a39e42538d4123c253ac74b86e50e8a2d245a6889f0e625894bcf8e9310e2587425f88c521560e3c1c688db209e1b0c9c78105100218fc747579f878a338c25382050e5250b41115715939214b2b12c89f19c608145a48b4d11be5c5441e8e931d1e1ca40829624ae8b338c6a097191d0a53ac74b86e5040a5d145f187310e9e19046ef80e526723874bbdc87d08e54ce6ae593392ef55e5e491977aac4b338c6ef97ef01ca5892a8ec20501ce191ca8e57898e9e1cbc7455753a5fa3a2aba2d4eb1d2e5c9e12e8fbeae3353acb1a8e96a9d7118443e8d411d0a53acb8c84c1297e4782b8ccce32e325c862588e46ae335c640cb8ce30e4a081411089410ebe40fc514948504621a8c080874b0c82513c529883d071e5fb40f881f302fa2f8ab8cc1971c3a13446718725040a391c258822112821d7c81f89c91452521411895cb0d4604045f1874b0c8207c40f997970a5953ae742887d1a8253ac67182052846391c74984630962363c7ab875f139214b41e08ddeadab0d1c81b56a1a9d2540aa75c89f29d5582674384831d15572e2689726aac30eec1e38e1d022a2f8a9c2d4232cce015c43686dd0cfe225423287a10fce5314a1e892d117d4cce0cf9580924b239474d4807a63a1faa2e8c8070ba123c608a971891df24944e7457f8f42225202dc8f11692016c2bf8c5f0ea23a5c4778d41041e06d49c1457f969a2d2402d8e930e5223c41018667033a1b442bf8e9711de3504108821328fe39e4052950f0d5a4d1a2bfc6d1033a1ca43858b49169a4cccc2f86e104c2350474281bd2ac24ef404d857f270a16daab0c7291cf24784253981a91df2d2402d88ef1d25016e478848300b660ca477c8ef0342391a477c8ef18be06f4ab09347a68e2512ab0c725040608846ef84b51c8d4cfe36688e51d36294c260958091df1b34343822911e21c6c101870b16922d3405686e9267e118474288e51c8e61a474d84b1277a5404529887d11de619c28b885910ae20e4be4533f9692016c74987511d2e1b3438d82030e16096c6718e851c8e12c40d088ef11ca216474d88c314a611f425f48f18e321c2c333855f2b9502966718725042639e4108820f0e321c54101870b0e8e2d244788e8f2ac21d2c32086451d16543c4a08945137225940528e8511ca3a6c373981510fa3a4c3648699267e153cae5c0f30c11029638c88f11d1e084c73c871b16922d34a6e82551c3a54cc74d95a32c121adc361855f014a16daa87d50f044155861098e7919c6289c51489b90ebe371c74294dd149e387474d953389be209c44d88d4aa631d7c33e950f895a377aa3dc6e70b7951963168844a8ab1eb4bab54198f1a609a9f3c2131156143424d4493a7324da499d87610925168e36086b50d8a1aec3e283010b461fba9eec2ff0fdd4f5e154967b0fb54f2610281052f494ede2868a52a73f193caa6538b8a0e07c414e531581ce54c453552f7877a611a96ac073072a0ae2533d34d1006299c192521d8ce6403c33a43e78fea0f9a37bc1c9048908d637b8234a3d75ffc70e51e79a6a352c1f48d40a3c75c846f68da307862fc206bc0d7025147862639788839b1d140e651dd83964c52006c2bf03da00328e3d1c722d5475619d91f8a38f46541999068a3871e64bcf518b8d924c74bfb517d904e37fa88fc5970a9e599a2ccc5750e761b5c33c819d0e5251940ed8859126a24ec50889e910e616643eb8894a2370704ab3819b096224d449b8a110ebe1be43768220a1cf503cc1d962b11b5438629491c69ff33fe4ac8950f24b93fe69059227065e47f27b7c6d1040a0684ac04f678ae23d5a17ac2f505313d7605f88c09eb715d432581052ac13d5e39494189ea7093c97b4f4b8dd621f40e4874704a64f2438287090e161b24a808cad0489396e47887112861353612985fe98e312c4392875897eb0bb4b5b4bc3806e1e2c2c986890ab22e8ebf387de83fb07f40f586c8801f5d54222800e94df11fc2054a6586be20aa4dec2592b95265602481b492f709644c54955841612b46a649318cb65fc23adc4cb0a5a1d6cc41492f83364f72480c6e310fa225247ec95528b5218e98d947a90ab1cb498d97528eaf067cbef470f83a61c3612393e70499182e2a295328b3f0c8c2788324887b129cbec43e7a76e124a18ad7450d3a406430186db29ad0c4e1ca87c926910ba61748bc30112020c5fa42e9974631c2149c7a10add06962eb858f0aad0276b50888d10c60a640d28293013a0c4c2cf83150f92223c44982e9084247147b783e685d33d1c17443e78876626a18ac59f0c0a1f244478893062a) (q (ReplayFast.packedGroup 6 0x2f8c0338c5f0026012403d80850106363c7438641063251ac74b43199d0e1904bf6857b0fda51ea024c0130c82019c62f83191d261b44671819d0e5211d45f180491d0a29ac74b873104b21d52535ca4f1d36190432a86532fda3a1c74581230b92544c70e881f14d639e410984f3114a12f4c254a6b80ce317c671820b2a1e226c26f8941128a26e49a0948711a901260338c5f06323a4c6718049283a39e2024c5230026338c0338c5f06323a4c0ce847517c601fc74b826d0ca65fb4745811d02421724b8686851e6e3be4024973080ff1904b89401399c6019c62f83191d26067423a810117c601fc74b801312f63a1472384b119c6377cbf780e50296502c10e408192aa377a009cbe300ce317c0418d8f0026117c742401397c6019c62f80851d0e01f403d807f1d2e0c6474986d119c60674394847502022d2c5a3801314d6247448f892113ee1f8c9a0869913c6153c3cb86ab03765dc4ab58e8f28ea087a009c06718be0214743807d010201ec3688ce3033a1ca45a58b47128225144fb934112ca278c34c86ab0376004a535c07f1d2e11d40808a6a8027153c3cb97711d1e18842e185c7002529ae5f1806718be02147438ce314d6039cba94a6b97c65fbc0a449e380ce317c9f18ce280ff019c62f83191d261b44671819d08ea04045f18b4b168e5534a7c8a330f2e249c4f1807f028e29ac040808500fa081c104801293c7338c0338c5f17c60c64749954d14521d7c0ce869b81ce08742508dd6863311d4080885919c6019c62f8be306323a5c34d81231c3a4064a0289e3145628cc74289e72682249c8f585990292039c74550198caa194c9c149e380ce317c6719405145628cc4f39341124e166474580e702920ef44dec45f1b1d1a6e0338c5f1d2e21646718be31d1e5fb490e940514564d0434d8197137a3a2c80789e2937b019c62f8ce3280a28cc4938a2913de289c4fb80e70b863764bbb9709028e153c2b98e8700f61b6c2db469b80ce317c67197ed280a28ac9a089e7145227bc51389f71d1e21642cc8e8b1bb25c242a78e870db61a6a2ccc85900ce317c807873328750c6636c83192946165c742431990b25c0c14e81970a9e1cb436c84750202338c5f18319043a251c25c89231d1e048c4f58e8523d60524320874e8b2f09649bf431986322f8a23ac85908ea16645f185971cf226f474289eb84b2141a4ded703053a065c2a7872d0db226f44a284b926823a3c0338c5f0e9e197c4f1d4e31d0d26f667184a7053a065c498c07f0439165e14e81972e06153c3968ce300ce317c5f18b49169a084c4de8e852622528c10e93ff01ce3a2c80789311d0e3a3c36b80850c9615d42cb89e313ca27ac4dc89032032076ca5486ad098214342848e9b1c3a53ae41388d4a9475c84671531184265c0c2a7872d0cfe1d1c5f18b49169a251c4f984b91d1e24c474593110c82518a988cce301ce1cac2f085c12bcd29d60338c5f0ae615ec74386d714e924c6396867f2f1a24c49e993270f9a22b225cc94713e625144f3806718be338c6ec8e8b201e3a1c36b80850c9612e26ecc72b01ce4c422ccc4750e6211d4749897b1d0a21645f186e30e9e1904671806718be0674a518e9b1bb23a1c042941d03b25f7c73c893b1d16248c32d8e8f0b3206e4a5485091c3a041cbcc4dd98dc61d3c3208ce300ce317c0ce92fd0cbe3a2c74780e70b86376473c94eb2e420872a75c06718be338c4a0894513ee4d049f181b90d5652a4a108509104e38726ecc73d0e5219e4105936111363762a51c06718be338c43e94c1112a39e4a0e808501063a1c3f68d8e88eb2f8c74b84751d26557c5f18e9712fe528c73c8ce300ce317c39286d50e9628ac9a0826d29d65c2aaafc97f1d26528c73c8ce300ce317c39286d50e9628ac9a084f3295253ae0dc93e2a947338c0338c5f033a1b54105807f14d511d674b8be312fe338c0338c5f0e4a1b543a58a2b2682279c42c84751cf21cd4a138e8b201e50ee74380852876528aa13cce300ce317c39286d50e9628a43af820b284e37e223ac47530423a1280cc1b90d72338c0338c5f1fca40642a7819703b652c404293839d16403c7434fbf8e6a1c7223ace9717c625fc671806718be1c9436a874b14564d044f38a290ebe148c13684751cf2084c124850d124911d642c8ce300ce317c10584a71b8e1a540cb8e8b201e1cccb948e8680cf11d40338e9b1f7e23944c58e969f7f11d40338e9b2706094c7df538388ea338c9c18be31c8e12c429180671d36350413484d5040a1b94398874f0c824e2c749872903423d5c4a08945207e60044b2822f1d1e1a8cb1b865f0d323a2c2a88e86a71721b49c5538388ea019c74d8fbf267309744c551e18392093cb854fbf91ca3a5a4bfc97f0caa3a1a2ffc25d0bfd2f261e18bc884a3072412895a092ff194cbf693071d1511d62308e84863301fc67141c3832e37e2033c0670386293c74241c380ce070c9db8e788387118c6c7831917c6338c253820b03863a5c39280671c8e11d44e489cf0ebe28bc6e382231eae29740cb80e72c123a4a18ccce303863a5c39280671ea639e410584a70632065c110875f1392118c6c7847590fa294cb8b84c11c3a0eec29643198392093c51b8b49169a4e0c74384750156025c18c8d8f041e091408b956102b23a3c32491b088eb) (ReplayFast.packedGroup 6 0x15f446486e70b69016e0338c5f19c6001c37e86fb0b82170c74587370cce016c30480dd01e603c46ef8049128240fc4d787f71d361d1444f871d0d621aec34285b701365cc23fbc06718be338c00388e51d0a4c7c73c94d91a8256d470e84df12a9154e671872500ce317c4b2957b10b255d43248e8b280a1cdc514875f0aa61bf41108ddf096612b4742931f1cf1154e0338c5f19c61924a028a290ebe289c4fb85750e4a1b544b286990aa655ec3cb970f16fe25dc06387b903764d3a063c0c1018e01223dcc81f0cf2338c3928739000e04c40338c5f16962d1c47a89170f721fdca37884d14260814a81810b104e3a6a3fbc7250e721fdc4118a13040a042a3dcc6d50e7220943dc810b037a24a24bbc05f037e076a49dca0513ee541a498c4c10abb21f4a5f421f84c24ca203fc1b9248d001e5f1821f0c82001ca318e9712fe195432997ed1d0e3a2c2e4857b0aba1b6c39985b70c124c6ca8b4007843e2f8c749807f1d2e194c74597ed0b92338c0338c5f000e264c6a0819d126239e4109970d0362160c1368f369263019c62f86d1000e338c394819d0d1e283c4a585998416543a2c1c8a52e1a12f4279980e80ff01fc10f4483a98239e2200c7292fad087e10f8e850906338c0338c5f17c6100474580e70dc6391c258819b043a25044a289470ebe27dc9a089f31392076403d808501063a1c6c787ed12ee3a3c2e18dd90a9e16ec2b997770c3e04e440f852d0982234ca388e9a88eb066c6e6821c8803120c97e8e8708023a4c36c96371d1e15d45f1806718be021436b8ce31c8e066c0ec893b13d2447a200cbe300ce317c24192fd1d0e021436b800719c61ca40ce8a072fad087e2418ce300ce317c5f1821f0e5e24c42008e8f25fa3a1c042932904b24f246a044018e5e196c0038be300ce317c67194630eaa3a4c12c89931a81087e671821f1cf2082c241800700ce317c5f18e8b01ce11d474984010b0625044a3903f1246051c4f581011a821664a0d973729b23a3c2608e1d1d3620f447fd5b729bd160e671872b00ce317c25cd3d91c8d1006671806718be070c2418be300ce317c0428e8719c6001c10f8e7904163a2c23a8e9313d635042c1840088eb06743689662843f087c241806718be12e46a081bd126223fc97c847491ff2f8c0338c5f010a23fa498c06718be1b5c47fd2fd1d0d11d62418ce317c6019c62f800713263a4c39686d9040a06f4a96822d1d1e0404081865b260e4c9ca498e1c843f338c5f1806718be12e46a08205037a3a2c23a8e870dae021410f931690ab039c39686d90d2a25149a081db032e2154bb68fcc88eb12e46a08be31d16338c0338c5f000e264c74984830e5a1b6423a85992eca3a3a2ccc0e729322474a97447597c6019c62f8083137910060338c5f17c6020c6c7807b1d16338c00389931d26120c23a80e7040a37e44a094991d1e197c20097710af623fc07b869320bd160e5f18ce31d16019c62f8205037a0404116894f0ebe070c6fc44b98906001c671806718be09649b181b90972372c74944b993d6120e0038ce300ce317c5f18e970e4a1b54a028a290ebe1f8cbeb8e9309723a2c2c185991c8e066cb798e79042613cc4e88e87201e120c49884a110d22294969849893a35014515934129c516662c180671d2e2f8c742826d1c8e019c62f8ce3280a28cc4e88a2b268228a43af86d50e4a12c40cd96f3043a39e40ee81d9027e06e4a8c852c8b0712e4745806718be338c74b940514564d04513903f17c635040de82052a5a08b47478101260e4e1c74344b9800e019c62f8ce31d2e1c9436a940514521f8cbeb8e9317c612e4a138e788973019c62f8ce31d2e1c9436a940514522f8c07389ef0ebe087c98a821d101e1284a708ce300ce317c74b940514521b5439280070fc65f5c39a8e92843f019c62f8ce30387066c72340138a1252a2003cce300ce317c5f18859002635040de82050386001c0428e8709723a5c3929405144e28a481f875f045a04cc024821f1d26065c36d95ea89732f8c0338c5f000e0214743807b0386004c6a088592ea6338c102806718be039c23a8e93033a1b4453680490a9e2504bb894991d1d11d667180e70e5608140338c5f037a5c0c14e854f032e52c46fc894f128e12e411689f31d1e04042f085c12605001e0e18ce300263504102806718be06f442c8be308ea3a4c0038e8b0e56039c2c19703053a153c0cb94b11bf2253c4f28937128e12e411681db13e63a3c08086d70bc229d474385c12601160e67180071d161cac0e180131a82019c62f81bd090e3a5a003cbe3002635040e184751d26019c62f81bd10b2338c8078e870dae001c0ed8197053a166474b89e72ba1001e5f180131a82070c23a8e9310b2403c671820500ce317c0de8935268240fc515952d045a5014747810102063a5c993865b1c3a0a742c194a7000d11d6671820500ce317c0de8729033a1b440ed8935126e4d0481f875f0fc628aca9680491bf21a64a028e8f01ba3a2c2a78e970b920c66397865b0c11070e67180131a8208140338c5f037a21645f181c306323a4c0ce86d103b624d449b903f0ebe08b409b804886332f8c42c86412032518c74b41c399c608140338c5f037a02140a0813b1d0e08b44a7875f00923a4c80c900f1d2e3a2c0e1829c80931ca40ce821e8027)))) (q (q (ReplayFast.packedGroup 6 0x243616182df05f245fc8d087b70b261f7201bc037013a45a4407882510460144ac291a70f2234542c982f9234122b604e91690ecb0bdc3484693829e545a348c04b26ad027640789eb06820cd41a6919520ce02747f685ef82c6278a245c06b03da02ca0c6c01f01e903be023915d01e902761a08335232a203c4f5853b04fe0274538834d20ce03bc17f83e5031a05ac2c7919e831b00e43ca83e507ba04c40a9816b031a43748cf82c7034a175c8bf89d90716280c25b91a4831b04c40a9816b21ba467c02f890d034903be4078a1504fe0274538859305aa00e43ca80ef0ba6155c4ee8a51148e1f743b0881081df203c50a827f013a29c42c9807b066a0d348338341232a03ec0b5919f0b72175c769409d901e27ac53a8341066a0d34833809d007246540c68a6b0a7617bc5a3988d12c628744af938912b224fc2108335069a419c7a78795101e29d44f584bf08ce2294348919709161e8450a88610ec603ba348c1832d9d17be0298f4f0f2a1eac25f88b31176119c24580d1232e03f420a81830ba60a444ac8963127e4e743b283fc831b203c4f58a7506820cd41a69067013a06340eb91951e9e014c29d84bf036260cc82088a50d224fc204ec0530a9246547a782d5058e02748d0917f0f4214ec13c87c9097e17bc45697da831b0cd41a6906700a600e41a091950f2a203c5f1911116fe0634148896112162d34045418d93d6014c7a78a750bde2d1c20b91970a76063425f81b50e6a229445f45ef80a64efc34986010bde06d40c588b30e392f8e19a834d20ce0d048ca8f4f0f2a203c53a89eb17c610542109197234e14ec3d588b30917014c25f923d0902122a5f1c05300722f8c148409d85aa0b1c04e91a097c725844858b4d01162dfe098805301f6545c2fb90dd0276467a5a6c05f21ba0a0e065828294e329c48b94b4b91e61eb4a9c8b4b05e220925a5c2f1104524b6496906b20ce0ce48394b49a2d245e419c916e968f469c19a91e894eb3d3419a8f6494e3477c19a919c94d758a488847df8f32164c16a91c312be258c9c48a1d10c21d8c3ef4a15a3420cd48f249eb93d60d2cbe749eba3460cc48e749e99486291c510890b012127963db93d693c70bf4c4a49db809640424e8c04d2a4926f65fc80eb175d0026240800892ff14ec17f83e492ef25dc8b48349233125de19b833322dd2556178961492770bc49aa492d925a468c19b91ce925b0d3c19d9198924b2494833832920c5249619f832d22d123d61969198909b03ec426919520d223d419b88bd2355245ebf387e091eb41a4199916b066e46ac45c87a925ae444cabc91b90c0e01648d7868917fe03940748d0491b33d441948f42909b209407d8822904b20941a3833b232920968d1832d2369208e8349073065e419a3fbc105040a03941e28149123a247cc1b875f2f391ee60ec93fb0a591d9e263820d2665189649d95748c0f0164aff428f851e1c6c1434599822a5af22bcc4cd2b5d1556394819d098e129c5384553a8fe1b2211ac1c510ee139c11a44b98aea192c31244838e2654020e1c5450f2e155c4ea89db271221843b3884f0af223b20ddc4b3076e14b2063c19d0d31029639a867f284621b4b3388bf00ae24b4a92405b80ce317c67181c3000e016c74b8731014a087c74240a580b63a5c398800700ce317c67180a51d3651a474380c71a82095cbdc85072b3214347498e8b1cf255d498c9360818f029474d80c70982294a063cce3040a019c62f805b1d2e1cc400394691d0e1b5cac040a599c6019c62f805b1d2e001c0528d412e2619a4745872b2946621a052c05b1d2e001c040c2571315016e0408e8500b63a4c39a806716922d344728e9b0e8a508cb33887d0137015cc1993848103016c749806718be338c0038b49169a026c4a0903f135e608473c80a51d36226ca6c8d4104aa508cb338057021e130427e80811c3902960338c5f149e294ca298d408137019c62f8ce30e4a029402d98211d25016e0338c5f0daa338c392805b126e4d043af87e3145655ec34c940510b2026c6a082052d064cfc2ec8e852a623a2cae78e788137016c49b87e32af621643af800701363a1412a80c71cf24c7c25e84f32bae084c1248f5d2bdd031e671872500b624dc3af859880b7019c62f8ce30e4a001c02d894513c606e40de8d4101363a1412a9363014b12e473c409b99c61c946e388e51cf24edc74d405b80ce317c671896500b63a3c9f1874319c61c940338c5f0daa1a642a7800716922d340de8d41022e026c74395751d161cdc32e85c90c7618e408986090c0e1f3435d80f301e2206ca1e93710e39026e003806718be06f46a081170d5a06e436a8661260a0294126824504aa3a144728e9b11b21b9c72d405b99c61c940338c5f0daa259434c854f2af6216433c8739000e154c743805b01363a6c0638e8513c606e435681bd1a820954a6e93631c3a39e4105889b142a54ca063c9250137154c74389652af62164671872500ce317c36a86990a9e026c514875f144e27dc02d879709063a2c3228555269e1aac0dd81bf29e6188406387b88907227c671872516922d3439b88bf1186206c40c84a1271e088433e820b0906350204dc89f0c26338c392806718be2d245a694050c8219147458737117e230c40d881909424e3c46d88dd0982606c6a097171086) (q (ReplayFast.packedGroup 6 0xa0c70442ab832e067ca118e02850737b447282831bc230fc0e08dd50556349c2848deb0617491c65b42ad832e067ca118e06855737846f68cb7033631c2141c50b187a37a46ef8dd305061b548238767032e508c702429f817a4f0a141cd250a2a3832115c05f0b26023cadf87e0833311e42034187b08a04aa085ce331c722394a818e3c813b17dca3340918f42535a021ca1d0fc100de0b58186800b010c01b833b065e0ce404e880f000a2d248e4893b23550016002809120de4c349aa4091aa720a5c3d7930e800b02448b5906322e6042c0029175030f17dc07d4005821600144f18fe881931b24223975c800b042c02987890fea175403d81010192017c09d800482171e243fa813102c6054c0b58fe921b245d4064805f000b00148bd83710c324bc40cc810c800b3fa486c8595030e459c172805f01923d047a28f471e860e2c3e796af057a10ac223843b088a110403c916d22e223e4364846f0d960c6c4bc897d132229144848919021a042c30b822b0fb21d8c3da83ff142200140c1893503ba02320c3c7b7059e1f74b3d933a812302448319177030e45ca0ccc9c51235061e407916b0f42014c29d888f097e2294bed4091833246bcb019068808700dc19d832f013a0aac0218091030e066483489612365066617882f5052e41c20c3c03b0f261fd48b5906322ee14ec17f818722ea06944ea936907ca0f740a9835121b2032418d8467097d061e0b583e481230aac01b833b065e02740c3916b20c617bc7f44043806e0cec197809d0086161c2c9858d0122061e0c3829726ae012c7e2418785e2151a048d16b20c63fa404882fd01dd02460b1816b1fe9010e01b833b065e02740c3804322d60a5c8344043830e010c14b80370556061c021809106a21e4c19d87f5101e2d2c9ab95a520ee01547e290530f2227549cc8a1b146241941c3838b20da0a1483a40918676024414b93572b4a4d1400a8fc50ed60af48328181859e1802048c33b052e0244836853107b902461b3836f06da419483a84332095010e0c382ab006e0cec04e90630122459c0c090d900860a0c0cc837111f245ec139c4412d5d066614187d70a9e0a7c15e87cf033214c41ed816304e50a7e2a78015003e01b407c827382d645d42dc85d71c6906668b8827303310a0e1398351070e0e2c8b88199a2f606642eb828283331e4c0cc855684e700ec7f4816301f5010e04e80370676418c04891670f26174c1398351070e0e2c8b8917b0332155c01d80431fd244340f9966a83331fd40cc89d484e7174c01b809d0676418c3c987f504e6058c7f4803b312e5062139c2ab030e14ec1ed419994360a120c0c15307120f7a048c03706761fd41978273013a1edc2ac81811fd20b3c0cc860126760c2c1b58090830315643db809d006e0cec83181870fae0aac3c987f502c6011c29d83db06a20fd486c80fb01ea174cb27818103e644320c0c06301920a7c2a282730c16155c42589d5273223b499d82ad0302060c8df842b08111756a8b90d88ab3027401b833b20c6061c019803b00863fa4886816301ea07ccb274187806e02740c3803b0ab2175417e8fe88bab0bc42acc32f22d6151e17b8fee830f00dc197809d030e1edc2ea82f1013a061c3db854685070fdc8ba4187806e0cbc04e8283030e15642ead16b05be46022acc2f1013a0a0c0c3854785ca459a141c2c303321e4c01b833b013a4cec2a38a43148e275c48585570ba61564141805f011e04c42ea82dd01f6418a2eac0fb20c915661618037065e02748b59181109a0b8409896a31fdd151e161860685070a0c7f582dd1fd10a0e17382f322cd06663c9967c830f0b0c0cc8601006e0cec197809d030e0a0c179906321b20fd602381632a2d0a0e8b5906921be012c349419985861e4c01b833b0fea0cbc139809d06160da41b58091030e1f7452189d70aae174c2eb8199109a41a40b291b083330bcc83190d9008e058ca6941879fd23fbc7e28fd300a20a0a048c7930a8a01843038a411486291c9cc876911da275c48596990cf60694a0c85590122023c0e083f510ea175436881990292247449189f7030e188c37a85470d5d181e3c987dc855700dc1978339013a203c5a491ab05e20aaa300c7b70b261e4c2b2d67d14610aae407809d16920a5c49640378c0e46743c98565013a45a44078b4b05560bdc17882f91fda20948d080371046180448642aba34e1e4c2c39357052e4d1400a801900aa012c833876b0ede1e8c8888fed0bba4684344879113aa4e6449f82ab234e22b4167917f057e10ac21d96b5232d22b66c1900f1b091806521911100a218023c8c0431a29181e04e945f22d1159604e91690aca0bc4303460193ae1802303c565013a45a430382f52341181e04e91692f7e22b47f6809d22d24d548ce859322220a5c83385dd305227549cc9357003223cc9a291a70ede1a2430382ab8832465c204842b087645fc03087b7059e0aaa303ce5f1cba1ccc3034565813a45a44078825104601449ab809d22d2203c412882300a256148d38791115a3fb42b292d70f461ebc8d0919d13ba180601d85930ab2506434385d3036a009c0054565813a45a44078825104601444568fed222200dc8ce936d2f8618042b24037813a45a4407882510460144ac291a70f2200dc4eec9dd148e24324b0c7a32a71) (ReplayFast.packedGroup 6 0x5c4c29b8ded06164bf433582ad07ca297c447886b268a119422184411476168425dc6c91f523dd41648f8486171cc4a81889f10fa0c2c44788c9117e0ab440d87ee8617262cb89944314a614dc371887d112a21ac9a284650a2211041ee8a3a855b1cc437188bf1f9e22520eec1dd06160ab46f6846113165c4c29e84bb2cce21b4a1188c100ae17d4a9242ad81360ab22b1c8ef0a590c2e04d82ad03ba1d046f684610616141c396853d0cfe599c43694230ac62304c1983ffa7021582185c4bb13150ab6291828a853f0814368981c83bb4f9422a8ddf08c230f4303830b08c2026c0ee8d271baa1b5429182ad208e50546f58937304212f43af87e31c0e12ec37a957b196e06c433e841d22190776303830b03b908ce27388770382226c1f4829e83bb34941198197284650ac0ee423389ce21dc0e086d50e725054ac089352682240c37986f90dfe081481f89b9145624ac11988d528b215cc080861d103e190431e8cae83bb0774653430b8c0e1154230809b1ada185c18583ff185a30c461787d910660a8461983e9086226944d8894d18110ffe22a83ff1bbd212e36a956687ff374c41983fe8d4f0704a0946178c2e0c2c22a846110661a9c4268de91ba60ffc425407f80fe5372426cc31174230bc61994dd2b863022353c73908aa11844268c31185e30cc43b83e91136302497a87252776082c4da89b1136e1a8c3538701145e29e42e0874b14ba2354320864d186a207ca898c36909b115402d83ff1ba5185e22a809b1ada0c2c3ec88330c2e37a426d8dc510972f2ca6e807f1951185e04186171bd10c2e22a84611bc230fc6ea8833061637aa30bc4db1952185c6e247d988aa1184618883309b630ca303ce0b0fb2348c22a84611ba2181c419c4610a4622942798213097a608424d849909764d8caea85430fff515c7ae47d988aa3774273846118761f646f398211c0656bc65947d988aa377427384611876070443b8dd107d21f623fad3c108611f8615d96af110a513a3ecd59708691ed63ff94f08f5f00ac01782192aa51d9e4a6820b095626d44a48f568bab294c52784c10ba91d8e329952a8deb585447988c08d5f020c4a1428b851632d230bc7252045151e13095ac81371164231809a86db1caca8e409b8c2e026c22f836d0a8e294c6f0454788be026c30b8ded06da151c25f86af194e32ac65b84c309460fa442992a68d5f117c04d86171bda0db42a384bf14a637546f584b109860fa49538f03187e066c8a945478aba38321b6c6af1ba6377c6f6873d0dc621dc61e8cb506da4bf4b1b8df50a8e37fa1b6cded2e26190465a84b1187a066c452898b0e62133c3a08dfb06da1cac12b821301f62f3c073821d20ba3c744a381b10e3a27ccb3385c129b51abe6e98c3d07fe377a34fc6d10ecd1a4e04287568cf721dc0e284cd0946226c1f493c48c474d946bf93608c2f185c04d8a528c2f117c9f2429f841a0a7a303cc3b1bba379c70581c1277632ca185c1c10615175669282052b010a0e7ab89410ebe268c4d789c9086211c41a9852c8137118c61e845f1bda118c22c828306a213046e9809b1196239428c851f114a084c2ea8e088bdf24d449b9341134626e43af89cb086e4ffcae2852c8bab1d1c4c58257196a37b40cd84b10baa17bc29683bf179d17be4e4875f043a37ec0738bce8bab1b8cb8988cb1bda0d44332963707c22f3c052884522fa0efc0d8914c81370a0c22f84591ba637b423183510982026c4c597130baa147c6f082ad04ae070465b8bd109620efc29689c913961d7c9a0821d270e039c6fb86651bf917561a885d510b221b46ef8e050382372c65a45d590fa540c44f86e30e6222fc44a87fd2cc21f0c40e9637108507760cf819b1961026e6e9835103ba38343a1889f2a0621f441b88311c12377c58b8b19102e175470296670e6a026ca1145d58daa1c840cf9577126e4d043af87e314561a643a5854f0c8217546fd87370b92230c30484a101ba087465a45d58c9e61fc6fa944d179d07766ff8e0d2a06207c0ee45b98c8a50120eec1dd1bbd15660cf862483bb21f4a81889f0382382436a81dd1bf61cdc2dc88bf1032210c3e188950dce1b746fa8e050c9215622dcc85910da16e470241dd9c121b5432281dd1bea1fb4373889510b221b4a7b8e048b731c84a5c4559833e55349a1957683bb541c4fd89f72682289c0ee82ab07eb1c8c3a5431b877e209c9ea428388be116423182831b860c6c61e8dd31bbe0fd41ff45478dae15d488d43ff9bd255bc65a43f593165c4c2608509284a0db66fd8d251bda5edc65a431b87ea0ffc18d8aa715520db461f43ff96162c241b68dd487eb2c3c6f08b0d06db142c1ff431b9bda130418d836d0a2a540c28585470ab22c4c58894e907e9156610687672b02065c0cd94231961151e5708ae307ff5a841fac4bf1a390db60e08ded09820ab40ee8935126e40fc4d7875f06da37ac2518cb727fe4de21b6c4c10a12349ca428cb6863707044c586e32e261cc43a084c10d3e1a8436b86d106362c7458d8df71c0e1994a3493ef0fda197c33f886d1bfa2f4470088952efe21fc43d8d27287a1e1411c9381117d0c6e28a95030a1620cc1b692e513561ffca788ae115c6347c69096a106350db6a81883316262c446f28de329d20c6e2b098348507116422f84631b86))) (q (ReplayFast.packedGroup 6 0x2d3203ec23516e61184371823500fa2dcc5a485c70b2e2bca2e3cb8500fa08d45b985c712ea170c2e9801d169200bc0d7874108ce1cec01586790e4e262c12c8261157603dc546820b033a191c0738df920be25043a68a13112e1eba4bac6e30b2e2a8a2e3c07d046a2dcc2e3872f2652096457c45c78dc6165c578407d846a2e1403e8b7313161cc42a49667041a08a43a0846704c21ebc44b889f0b8e25d45a68bff0e5616e24bac5c3041a1cec3938ad10b72253ca6c8a9e8b8f170c106873b15662a2455c8ad1129e54222dcc1bd2ecd01f61148741046a119c2a4966713161cc4b89807d0b7219a45448bff0f5e2a2c44f8a9f09c23dbc54745b996d6098454b407dae26190439885492cce0834114874108ce2e1439d801d005e00ac01285b915622df40de86790da254b43d78acd129e254444b8729132606743af87e326824f644f080c729aa076c2e3803b00f916e61068ab7037a54b44a89341171a2f3c496819d15b508d62a485b917c62be41068b4b046a2dec5569667163a2acc0dc8aab12ea128c4a7875f1eae2a825bdc23516961d04b7b805a846b2e142dc8be315f22d2c55b8741041a119c60487310f5e227c5bd810517062f3c5ce8b8d0d9e08d2604cadb179e4ce425387292a3a2a725a5cb4b17292f8e5a585b9156e50045ca4b7b953a1d445c14b4b96962be45f184c7041a23945bd8bcf296606e40e296e708b62d425bdcb850c8219243268b7b24222a725f1c5b9156d2d2e4728b9d0b722adc589c1c92dcd16e62dc8b13172a16e45a581c111ca2e745e8d44100b52d2e5a58bcf8a92599c5c54b1383ae2d245898b8b1697175456d4b1790fa2d2c58b4b138dc62c4c5e5c1c100b52e862a4801d005e1b74399960e971b4bf45bd45b98b721524b338b8b0aaa2b6a1fac64507e916e65c28b8d0a922bec44f96670e8a2bcc2338abb0f5e4d8439887370ebe2bd45788a290b712e3657c81d7171a2d2456d892b17152e364728ad512562dfa5c3c5492cce2e325bfc5492cce2e1a5a6c549003a00bc01580252cce2b125a5ca530476262a5a4c549003a00bc0d696c0968f08146de9414963b220458b4b1b914a1d1c1099552962f1d04371928493d727ac5a447ff84aa1ffa589c8810e8e074c9424b11840a539ca424b0f961e0cfc199925e961f42b4194909c961b200cb3a42af87c20abc1f24b0b980a35ac0828eea954f12b4bca482f8e163fea416c8a5154d1d864168761105d2c2639296f295c355cc4624aa7a796231253ac16901f51e463c585930f21297e23f971a83870bdcba040078a6e001a03ec07d0385001e00384f309f213f4297886d2cce508c39a88c31ffe2284b28845f2eae283470a400794be13cc27c84fd0a02001c7138e3d1c6e33143b38e1494e312ac9bc81a127fd29aeba0889494d306d400a954494bf297c27e8e3904aa262a52fc46109fa311452f84f309fa14045348a6b038238a49238e1694d7389cab78e1494d313f46624a5f89f2016a52ad001059647ca528c2550e8e045447895b529ba0f5c522871504221ae4363989b0eea1f3c19283ac948b095408a88f12b6a0f5c1d383af0422518250ec73727a51ffe10988a526c613cc25e82490932126c3ff95d6942b27f4a834a0790da230a4f1c859117d277620080c70f2e5e6a227d5f3089d26de00b93aa93230704971497d8392093c973497987220f824b0c9ed0bc925265348a309287066c6fc8d7f125924ee0828234919b067ca0a46a58e56081439e85c30c8e5c7ca9697ab0d4a253c46689e0925b1b5c9ba492b89aa0a7a48dc4d1053d2466082864b0aea06f46be9386921b1cbcc3a45ff8cc617fa47cc7fd2eea29da477d5fd2b0923b633c892a915b1cac073820518724b7a43ac23d025516169cb858490a7081452b422f840a19f42b8822e909b16c433b4833a5e6127a3ecc85125a51be60de867d1afe076a379c1c114c11b2e4d192e48c3b22849dc84028c2f1384c1c46078e4a0814a82940c8bab4d1c9b0448780765062185c025005e075494242ad90fa51c4aa388dc85571d7c34a428ba47e43e41b4925c81371d14b5784832ea901ae04d806b08c20a2a0eec3a12d5d01ae04d81dd2a0601ac447887d14a60a2c2978fdb2b3501ae185806b03ba227c143940f0c2e026c1568a53098230f42438dd1055637cc6f38d230dae0834ac04487813635b46fa8d251bf602240de87230c9e121a185c06b08aa0774a0784bf013607743798d6d14a6540c30e8273113e1cdc6a1806b08861d1446288c30ffa224458b96ff061612ee3e6881680d7026c23281dd10fa01ac39b959b14a614bc3798d6d2a06187413986f50c0d01ae04d81dd0c2e1bcc6b68a532a06187413984650a5e1bd451d953d149e244c156889f10fa1d14035959b112a230439a86cb080606c4203841b185e329ca1585d480d71bd46b6885910d6224443684bb00d6011c9e646f3aa06294c29a941e8c2f026c0ee950314a6187413996eb0c2d187628884ff08c9185e04d8d6d03ba21f4373889510d64d14303ca3b00f630f44368e05013607746e982ad10b238240cf8a072af512ee0d884ba80d729dc462870503621b2403581d5004e006407e84bba2a232cc6048cb1194e4f44642430b90fa1d1422a8511088637b452a84ba855b540c44f8a5310fa1d146b686e31316) (q (ReplayFast.packedGroup 6 0x14248658b150cde02c4580829b166e0a048414a3d80ce095c2cb807d16b613a429181d704da2b540eb8a99003a1534340802f00562dfc343819d2e1a06bc5c080f72b61165e03e8b630e622c6a274c4e90dc6165c5b944e980ce2dbc033807d09d22d6a12bc257131626860338b9484af019c12b8b948fa71cbc12b932880cf1f4c0338b83134201f404a8b6293432e1457c8b9d11ca2dcc4d08461156d2686322872328b228a43af8adb040a2c640758049179d212623082648fa7212427487d290932dcc42488e5173921269db87d28c0f1b9c2dd44e9842613cc3c1802f114a12f41bec49908aa102204ac77f0ef221f4a8184731085019e2748a9d09d21d244d08a7300ce1184134406794e62e143e9809500ce0414bbd8afb08c223945774067812a0094274802b14e6049c3e98f2f2dee5dec033837d004a13a40158a73024e02543e98b9d09ce239487284f116e50df65398af8812b0094274802b14e6049c5c2801d005e1de41be8f2f2dee0b0486d86070d8e2cac04a8ae90542118c56f4095970a1f4c595837d004a13a401581270ef219343bf8a61012a2124ad58b50812b1d2400e802f0056009448988ab1686171c04a84d11479298632694af25de207cc178a60947b081451e951e8c0f2e14539837d004a13a401581270ef23cbcb7b877f2dce212430390e894c3209c5ce46078c9a298457d8b51170e2cbc366860715b929864138b2a86fb04141be49a193422984539c54d0d025c343e94a61970a2e84559801d005e06bc55084e90e9200ac01281271546099408290d503422aaa4d0c54d0d021f4cb868b8515f21b5432687490b8e1d2c513903f037a54b41028ada89d313a43e9c07d16c513a6274977b0fa629f42308af915b62adc10286d5179e1cdc98f8b19167e216425a8a7289d326845308a7d04b61f4c5958b9d15f22b6c55b84e9179e2a067b78b3e94fb2e744728b7294c326843e987490d02152c3a2891310fa07f413349a18fa61dfc3bc89a11156210ca8049a18efe1de44248b9d005600940978b8516565eec57c4975837a0814aa847d38a9a1a04b86474d84b256a239dc2610a0d186e13095988b331c949ef45338e6a152400e802f2c1d148693b9263067a48021bec10715c90c9e12781c90a2a534211ac1150ded01feb6095872e0501f6193887d0e8a01fc3a6807d046a2e1452995030982207c1be8b6f156a4f1c5278b4515ea0c2c0e0820d0dce3d6c5bc446d84161c94a0280e5095a2682193cb85046a01f43a6807f064e0df45b78ab5166e2b54ab7845516890df65c2807f0c9a1d342a4966706fa2aac55987211542082c0d084ab0fa50df65c2807f0c9a01f411a85c706fa2cccb798ac886fb19342a4966706fa5164514875f026211b4560820b2c320122236c64d003a00bc01580252de65bbc23681c108aa0252236d48128b10df600e802f0056009456296f316690c9e55c8b990c9a2b7439296f3168101fe03f8b9d0b322b041be874d08da1154193446d803a00bc0d6861a864f16643a68aab0b320c9c0ce8b34864f01f43a6837d0a42007401781af08ce1e0c2068327222a11b48a7853314a511b61be84ad2c990c9e03e874d06fa14842cc801d005e06bc59b84670efe00ac39d8327163e2cc426b81c108da08bc573850104aa4462236c46d2a7a444239dd72506f9166603e874d06fa119c00e8783005e102c0d6861b08aa2adcb778599168a2b541f484ab229e1a5e2978a528b330df4017874d003a06b430d845500fa1484b778599005e119c3c1840b003a00ac3bc8771004a02541f490471576117c28082bf157a0a6c4ba91328c3721f43a285490dba1a5c38488dd2b4613ec185459980fa0df42e393d9128a4d0442593c700b514865278a8915322a2c54696f1151d0df611a8b7280ff08d45b9873b0c361664290837d11da0074017802b004a01fc22a8ae880ff0074017802b004a1154590809500fe2cc2476c45515211f4e3e9954c8e77148456d956f167d186e2cc852106fa01f454c8af5164e112456a8b452ade2cda2ccc52100fa2e1422a805b0b32171c43b81bd09c2083444d873b16fe19e436894d9129e25444ab89e112522a0430d88d48b3321dc0de84e1041a226c03e8b850e761b54a0d894f12ae171c54088d5306223b45e745218e9a2ada224c2550b310df6465874d170a1dfc3bc8351104e212454e844914c22aa40808455104e137c55688772a6629f44c1852106fa0a8422f8aa495531dfc233802b06a20c9c3c1802f2cbe1034556852124e20fa45554a618ef21dfc1a8884908ce00ac193874d170a0094551812f021243dc290c3091551112646587790efe0d44424846700560c9c5c2882709be01f40128a61025e14845718af1221643dc2998539221243f4236835321fe11248794af182122be2290c77f00560d441938779004a0b04290910b24b20da49414ae3904e29843bf846700560d4419391a521d20c240848ae294c3209c26f825515e22f2c5304af189f24762530c01d005e00ac012845f14c22d1459892470129298626f88772a6629ec4d3899114c22bfa568c06b2dfa58ca54bcb0f241a47fc1969082816302c43f690a094275414a42497588561de401282bf08ce1dfc01583d7160a0c9c595923916311d3611a846116e5171e2e38ad50e522dfa2e3c7250e42) (ReplayFast.packedGroup 6 0x14ec5118f4d0e2a1c4c341868504da09a4231845b07b61024284849e9447059c7a646018a761ac406f816b006e3e4c1f283e105860bf417283511df63e0c30082ff1f2d219666b819d1cd510767c5841d10ca3e7c45c8a231f3121967c5806b067e0d047888f9910ca0b0c16982c505a23e5c7c18efb04f21f2417796a915de2c0422083ac90cb107458a88650a7a3d3258cc6891e752c562108af31e75219601e8799083a0a444af93890cfe4e947c9868315e63cec34488651caa213c7c681990a523e42587c67f082e10847c68f3b3016115c0d8441d9f1e0cf4035440f8d0a103c20e8f8d1f3e10e49ca4af1b0820aa45788f3096031a0c340879d2a6900f633f8045007a3e4c9d28f1095ff05cc7a64afb8b0e164c2ca8f932a1a3e5257ac05f0272023a579c04f30a92bc611e83510a2d2bbe02386810d0a032cbd146b386960cc47cc46578d621aca24bc557092e195a25bc13b0bae12da574c7bd2d1e5f044154ae786564312572cae515ce425c19c90aa95cf0d3c19d925c95cb42d4933833725312b8e571833f068e0cb49024ae395c6422419490a495c70cbc1a0907a95bf0cfc1a38f7e95bb4db4a2a8fe495ab1dac3b68840824b0094015812495930e3429c815d07c12b1e36793b48c631d0c35d86310e392b162b19798958302c41344a03891e55c225bc1a50b1e276450184b6957b431c914834d25952aee60083bf1c71249685b90ae8aff24948e345698ad2546c2bf4ab9aa4e540a55bc80f2e7d07be0f78da5294d0fee36383fa956b00ecc284a2180822882559c4d930f913be02284ee8ec71c8c3b140c78da2031a558c88721cd06963c981a4955f105cb4f4aad8a56438252fd82b14bd09ce1d08272833310e40cc4aab829e30a2200c6d1080116ce18185b29553012cc1f4aa585da5b4a545c54d15152a8e8128066954347d403341c38096070a54fc0db2ef92a6606d981e95271ccc69c49399272019a548c39526921dd4b3a4a8f8a8a55aa546c6472e3d28b63918a2c9517600c0334a898daa5052540c1f9060929f62b8869494e7065c1174a138e4a284a537c4b32f2929860e4965d021d296e0e2822e948b011ca8b4a3d98ae067466c4a01a1f601aa3aac047019e059407a44ef8f3654a4137443380a64e9430195e52a490e8e1d1843289031e5496841938902064c9ad400980124c721b1c341068e418a108c6712e0219d208fc2110a760b0c4ad852f023e0d8c0238a3b130e0c7c52280fb04f60c943b687750efa007439b888f2a210d8e2978987063e14ec192880910061fc43be876d148a047c7b1821104f613bc8b38a0106c6425419f806a86c728041a0836289df14bc29d84ef058a46d4035834d20d113be00e939306a2073c114852309de01ac51e83c3245a1d549184a3d803a4e4c03583c3068e420c3aa908a89df483490a87bd11a620a452d89c309de10ac216840d2411288e1a0806a9403490c848834d00d5047e13d81cf130e5b8418f8025023e07424d0c7470e3a1afc12349938c8a2ff24c3c27b002e00ac06a81d092b74d149ab876d002e0c92108c45f042120563ca96728eab234c602446d81d20394683421193160844c2b84611ada04540918bc71b6e5a0423642118eaa1d1c124870b0e2a1c6c108962d063e14ec1d7446d994636dc615846d1b2d1d56298800709fa615cb1592ac883f0e74b4243cb8a5e073a1b1c3630a4646448c0910f083e41948b3918f14461fcc3ca896312b64e744c388150796174c2ee82d305a246248c696591fd5107e1b18007039e56cc8c2841f230611fc537877d2e79107e1b18007083e443cad99185039e1d548c9841722ce0154bdf845d03591d56ac3916700d60cfc1a09065231e033c02780f52dd25e9cada441f800e073c3aa91850822107c8c19193272a26349ad4755800e073c3aa9183083210548c9916711db1eb422f93448eab11fc20584050efa280451c43638eaa23b48c8918706c64602476c8ed06b60d7c8ec48eda35a0dd48db4755a55a0d44279875530ae23b48c8835922fd23b61af835323491d569568351230246dc1b59857232919be8c291ab06be4742118c10909a208c22cbc4f107ae150a18dd05b20b20cf482a40b18e621d5406f86e504c50256259806a80fb1b1ca60406780ce2be4058807d0636165c04a8b748b2f0c6c03e89a112262b744c596350e624c7c5c38261157221644c98a9e89d30984acf431b93421cc418d80b116e50c6e4d0987516922e2c56d89a100fa0c6c10f987515120674368872909d2253ca9088ec89d31f8caa5868e86371ca44d098750dc61d3c320807d170a041418d84e90b865264073951d123a27b40a485e5068a01aa274cab12a96264a18dcb8513422adc368819d29aa2e3203ec0b113421b8c3a0806700fa2e145a98ac7040a58d45578b4916b21b44394819d0e62087c3d7874f1526225c32085b929aa2d5c97e8b548163268403e8b8501620c6c2748b670e825bdc5578b1d03722d245638b5929125ff49578b2289d30c6c04a8b9c863726843a080b12dee13545e78ab715022b6a058c01d005e00ac01280b12e61095e102823081632b6c2a4966717165bb459f406780ce01f45c2801d0a9a1a0401587710e8e095c274859716b62a6451e8ab516265bdc5cc8b45099e2b54b868b8101ee191c073831b164e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8cb1b449f9156127a5b7cae32426499c19990b4842f0c8c54c8321042e1c72412d72512260c82411c82510452d9e5b38b6f23fe0cec8414b6f869a0cd484e4b67a19a48b41999280801703440054b638d7a52725add70327da0a725acc4b116af06847ab8b55a63255d25a9c333066e3dea5a8c76b2d85215e4338856854f00d41534b4d800a41cc8d1833322f12d2e36e86c880e301c49ac4b458e6e18222dbc6e70b6d2d0e03388432bb220fa5a0d14f167f0fa402d48a7914e22a454395de966f0fa422f87f518552cd636c95f09667545c00a95da9663136426e8e0e8d5f066c35747f589ae0a843fa45cf8416173ca9f4b2f8f6e1e3c9eb4b2788b62f82483c90720192c8e16a916e964306840cd8c6a963f005ca524b1d866637b258dc3e91d0521be2308c628f3f1b743cf886f11292c6622a805a8f43067c67c479f8f421e7c7f247b589b21ed49bc4b15a6262c3e3928a5c96171ea44da4b0188c6361a57fd78f1c292bee03187b706ba4f5a578c47706b214b2483c90724a12ad604b8200955f07241298246944751a413149d586d20dc492a49b5ab1a01aa2dfc7a90b7d26567fc806a92bf559c35089908f6b1ed44da4949a03e0b3c94b490785aa47ca463c1d3022a09323d1c65b0b9252d4a234791872a615a3b2c4cb099e38f22d3c5a72929149644788c287df1fcc1f7446984f61a0c3408468893b1dacb5944699006505a21cc45f19f510463fe965485eb1ff43d3881c85d311041cf8e2c85231f3c1d082c084571a0c3409536836708f4133403d807a3dc40d996c7007a3dc40d9804b05d23e2c38886830cfe1a143828f9712be3e4c1488f1103863e7c11582f71e764e843448f990c1e17746d58e63059a10647c18f8d0876102214cc04b05ee6132148c03d1ee206cc17b8296836700f47b881b304370be414c41b39f2e086c01e8f7103663bec35d86b128be3e4c2dd859305ea22e43c08f9f05223cea17acf931e220ba47c587110e0a3e6430783471bdd0a4677d803d1ee2517c7c9859305d23e2c16b867f0d121e446d38df113aa117c16f93991d763e0c1db8a3084370ba47c58efb05ae00f47b8805105220a5c57993ab2b0a517c16f8f3b0f0e3e7c7c98f830f221edc5d141b38d0a1a0c3898715036610e424e41b39f1e0ba47c586830d0a102c7c681b31f221494234821b0f463bec01e8f7100a20ba47c5897f1f2e231c16b82911b26117c74e421b8d0a00f47b8867f2f963c447c786830d0a102c7c681b31f2211a479d821b0822332a0d9c6830d0a102c7c68f8f05d23e2c01e8f71036610ac17a8f11068611047c1876500aa3cec10d8411194d1d9678882e91f1600f47b8935712fe0bdc7cb8efb027e00d44a442f58f463bec01e8f712a763e64028842b05d23e2c4bf84411f2e3e0c16b8789052201843db967d28b906ce341868508163e347c7803d1ee219fc3b28f1100a2241c20882f503663cea483c7651e221e8c01e8f7100a2241c4bfc2f930b5241e77d803d1ee23e5c1488e61118f19fc35d86b10b7616f42fb94fc8f4700f47b8953b007a3dc438987050386231a3b2c03d1ee21e8c3b28efa8f471a0c342840b1f1a3e3c01e8f710f463e0c48382df2f7e0ba47c58f8f06863cec10d8ca6920f00f47b882df05e91e8e01a82e91f1604fc7c786830d0a102c7c6803d1ee219fc3d1841105ea3cec02a81b388c606ca3d1c2e91f160b2c01e8f710f4625fc22f945f1f2e1edc1748f8b059601847c98593011e241c7a6939915e125fe7cb807b007a3dc435d86b126aa3e4c2dd85931b011e8e01e8f710cfe1e8c4af82f9111e5d5c7c98d8516323e7a4afc03d28be3dc24a4c2e91f160b2c030803d1ee219fca2e896d1216023c2c3859326d63e4a21cc4090872126a17ac03d1ee210442098f3b28aa3e7a174c03d1ee20ba4479803d05e23dc2174c03d1ee23e7c17482f1007a5efc7b842e9807a3dc417482f51f2d0ba679d803d1ee20bc49aa8f930d12252477d86bb0d7e1ac43eb85930b760ba4100854112be0a5c788495f8cfe37c4388870501ba257c768860902e60f924afc0eb19fd0ba635d86b112921f5c2dd8efb1f26164c388867f0e0a0ba47a6816702e63c447ca86090bb23b424a4c03d2b4a3dc23ccc7b730811ace22a96d0883b0d7cbd9440f8f862c021edc8d316150a4633f8afa845719fc342899480871104b53403d808621643898705117e00f42078f8f07b6010c42c841d0d7a1ac444a966105fe25fc1ee829115fe3e741ed841d045600f438886bb1f2a18dc47486191e6205747a642918ffa1f0c53b93dd26ba20fa01ec40f1f1e0f6c021879910b2107438986830d7a1c1446d88dd03320e3c7c68417117e00f41ee82c30522257c9c48aae8457107435887050e9e1d4c0b9840f1f1e0f6c02188590e2622fc01e897f07c20f947cb835105860bf41728b0f045518062c98ab4881f010c42c87130e0a50421edc04310b2107438987050a76230a115cefb1f062524c444043883a010c2a08f4c808710741ed803d1f3e223c7cb867f11723e3c03583491e224e947c9822b2d7e3e4c7cb878f0d761ac477d85bb05aa164c20782910086258a207cf8f0e2a1c4c25784a9081e126c74e422b8262054c0b18f311df60b5411543db883a01ac3598f8f0a7612fc3598f8f083a3e641a68f110c02) (ReplayFast.packedGroup 6 0x1226735806b00b6204c52981c5096a1cdc45288c51032081411487250982147c3a2945b045e253c3af822301ba118c45283dd1a86563424482171f6210547bd4c3d8c7e019a442c461001103c6072806a80133abc0788009281e204e6b28ef08b07066c73540f188aa00260048ede817b03c44094009817a160c61e80091d5d127ec2e93e680131d2413387470e6e22941098ef129821434c2e849f0d8e1af444292ff27ce002438693d3108530f66b2858398f602f46b8825517fe14f40d88eaf0e6e084c65c806b1a1a39ac25a80e50b06066c2f8905a817b02f461e8ef100fa3aba6b9c0e5043930f661e8d6591ca3b2261ec0bd0e6e3abc452931f097a13cc433898e817b35c405e8c3d14a6130463d8e6b1a1f3b246b18d0d186b12c461a4c3d9d2a35946878e6d1d9630f46384d71817a3bc44898eae817b358c6868c7b00b639ac39282050daa21dc27380bd307101f603e937696c722ac5b14d6d81ca414a5b1c2130e8e1434a608b6325fd0d3e6b68d71244a0d3c8434d7186960d348614d6da1a248bc1a492c6889b2a7c501444b889611342c24addabfa2b74ba097d09ad31b9412981c9040118c604294090299035e03a86bb0e3a18c406b441b8812106a607d58d1ad92c866668c491ca6395c7288e55033a193a3d0cb210f42303a6a4c8171181350608985c91a4d348662f96129a3f347c690833d067e4322690d2492539347e915921706864232290c5211a420cc468f4d219a42488a69fd61b2c2d34e671696a702e934de8698419217534ce196833b251e10649524d2faaf25614460479986ba1e62696c16922dd1e669d387989a4f005400f80fc9a4b01843db95c095f71e2c57d4d23a4fa0d9487a4d218a420cac9074d1fa4ee0ca494a4d15a2de466419491aa8c6f152c2a6863700cd0ce67fc8d1506720cac1a292048673484c19c91f89a2b3fe4ac8834b25552b96572806a9a0b033c4998f631189338e73b8d3f1a92136c6b44ca9819e32a266cc3492249332e18f806a997312f4a704ac78e4e2b1a65bd74330762312434c735114221a44614cb3963e009c00b87352be21a7436d95249963410418a4caf91a6456a655c205037a4d1c0244ca780525b7a63ed58918fa4324196927e98fb0d0c19590a695cf2b9c87882d71fa92b9e16682cb1fb92b965728c7d194e0cb45734ca798fa49ec1a190a498fb0d141a3832f2135317e013801901f930b66169124986f0d7491b4c098cfe3efa5ebc57f00d522263bb88892e392f3e025817496df321403548d9a07e53c458c431f99ae0c7c0fac46118a907960fa985503c9074664280cf06c5046e08d81d08dbf1b7c61f4531979e302218fc53b11b20c1c18f81d718fa082c5b7853d097a12845eb81b10a6206748898c37221a117c4ad4c37867e0d04829893322392f5e9a6867f0e6a599ca11945f163e61942f38f631f361c72298cd331c265c94736889b0a6213845f084f71c85236629e88d90a7615fc5c6882291b3075c63e820b16de14f425e84a108be14bc29d8455052e294cb6c8c85117a22e445a88d9007a4ea45eb9111062a067469985311cd9236645a88b9117a294c14b81d718fa082c5b7853d097a128461b88d90a624ea45eb8d2d062a317cae98d32990b00146538c85236932a602380fc994f00148d14c378a7a0c1c0028c37104646d414b8c85865245e261bc30703ae2dbc29e84bd117a22e445a961511b215fcb6c93a917ae0c5473693a5033a60f4194911297af61940d390408a63226ca6c84e1129e46b44d88477065a0cbc19495ec89bb39bc2838e6a863f1a5c63e830906a22dbc29e84bd09ba2f5c298919b2e860c7cb6d91d722e20d348364bd786a214f425e8bd72e860c7cb6d8363986e0d8c8bc833f20e530de8b597c720d12f5e63e8b6f09ba0c2429e852f2335137626e84df1a6d2e3622f961496df14ec23083cb036214f425e8b6f023e14bc5c64b6f88c20f2c29e8c7d097a14bc52781cf08be11542028b6f0362336462b8e6d033a4454888846f22312e363c88747130e0924125845f064a1c543ba83fa96df073c2028c8516de46b423791a896df0c240d8832d06522dbc61b8bd714a22e3261bcc37225532168ca8b6f23352f5e7098cb9033a31025b7c4db186235ec52883c317ad2b8e5718b6e879714f439a886d0dba0f2caf84c7d897a393262fc4db09ce34ba61fc73511df517c477469d8e6a1a7261ec1a1033631f261dd13b068e415a61cd269214e0d1c94449b7936e0cb419d914a936f41641979060863f0c8418f876d136d30de8a3905d065e54ec8b048ef91de3f9261ac725307130ce3fe930896df2dbc619834d23a930ce83e8335212d30c66188e1109b6383a618c4df09ca38fa604cc09241930be846832d240d30b65cc832f225930a6013801901e9302694f833524bd2f8e00b928c97c30834a0394f0979f2f3c916832925012f3e197959497971eb4a9c464f8aa2193ca7c477d880e10143be802706492e8619a914a973344fc89d834122452e365ee83c31b0d2e2e1d98145027241425c2c1bd0daa284a5c1c021003202ca0dac50703692e063bb93ac96fb2f1c3298dac96f72dec6b88d7309b635e25bdcb7b09be135c6c84b7b9b1213946cc4b798ed61dd4aef4a7d94fa5482534d86b14d11a6e329954d034228a43af869a96eb)) (q (ReplayFast.packedGroup 6 0x39bcb76940f00b5173e1938d671cde5bb4957805a884b0fa4970842513321a8c35086ca89a3371ca1493f48557216420b88950fae0b62118c5230462173c2ea8ba505564cbc622875d04c630949949479040a040c268872f0c825dac0738c748ebb1754155932f276e5104631805b0416129c2618a2318a90aae2ea8ba50a465dec9578c6300b6082c25384c32906098c612932928b61cbc4a782ab18e9175637185230baa098c3ae45d5833a1b449db94832882016c0e095771b9617549a088591c4e2f9c4e584cb2ff614b42508d1c9427294c260852c8b9f08c43948a13155e295c610940f188a30945d28c63094e173c0d08c549843351c6124a57955e284c11892af14ae309402d8ba52a06133441e967f18ed295e52b8c22955f284c291823104da0a3ca41887d0e525304631805b174a129c55789c90ebe2a9c0354aaf988a132c997852c944750b47ab4a1384623084557940f1426155414f84d11c4d284e1188a13155e503c44f8c4714452abe5098aaf0aba130414f8c409843284cbbd92af155f016c2bc81c10baa352a509c19d0da2148c136887d2982520c1478a1300b508c6118887d29822abc631889f14a6520c10584a7050e1304622805b18aa0fa41414bd18aa242fa588c6e711292abe43e94c129062f440ce86d114270704abb85d52682389c4e584cb162124c608b93e8846308c450986e30cd62abc4988c211a7a07046df85d5113e540cb89873110b2351433188bf2ef623e2498c6e30cd624c462d96ed189924c62aa8579053e24c473a4aaf8dc619ac957940f1aba1b8c3358c750aaa0a7c2688e209427284c5578c251883294c260887d0da2067402d8c411a5655dc9a089cb162306ec0354aaf94a6130414f8d4694af294c260829f18ba5bb46294a138462503c509889f184a288e2918d5d1a961cdc10584a714ae21646e44a13a81e148c133868714a6130414f81b118aa5ec40d084bf222d19ae334936e8463312c6128c4b2a06207c44f887d040a08c4b8986410cd6198c5098a23155e2c442e181092a3e1aaca5e4b1198de2d646274a13a5d25bb45884231840a294c260950310fa148c343826718fe1b346c08c63094e284c62281b118aa06845ac822f1e6e572463981b904621b9ca188c7694271304288883d00b631dc0e2864514253606a078d4780b65bb462a4c59a85a5bd2625d503103e294c260819d053e311cb89866b0cc6356c3128d5e988f294c260829f10fa148c6b38c411a56311c28b8d4b08b24d842538d190ebe0eecb8a4c47833a193c6ad86e710fa148ca07805b1b7e216444a87ed08c9310623985111881310e9b084a7285931066a5862300b52c464a98c4f142a312a557d2af18862d646204a23988e2d6462c49ff8a2a4e8c3858aae82970214325814a92eb13142698eb092c30704267943492870f1403544b9820e12e2009c1c90025088e10584a7044516e651194ce8b2f048c9834547858a488a184c461061112263228eec861334342dc84890e9a0c2463d431d81ce1cac2e1949912c10c2624485b90e62244c1848edf0a8e2ffc18e8d631de238dc0de81032a821a944a98ee712465e04af48ed6863b0c2476f84890b72151c5ff88a50e6212f446288c30f4a244c278831d0406358c77881bd0d4a3b9cbc08ed7128639aa2a3c731097a244c130959f0a8e165c5888ed71dce541c71b89ff12ae25d46b14b119de2369c7734ab7808e16ea2dcc48912f616e24f6c9531246051a2dcceaf18f616e4244830913da5c446b181bd17fe3b7c77884e10b062c424f6c7310a8e3b9a2dcceaf18f6351c244873106123b7c3958dab17fe27b42dc8ef093db191c07385c30e565c946c0894113da1a542f284a1156d360681f8d809b57122410fc731043d369e4138e369b4b12ac30b45b9913616e26c9c87d2a9116e62dc8d629a8f08141058d468913343463d848906123b7c6c987ff17fe3bb4c3f8a2b1cd64d044258b189b270c2476f8eed1ac61154102805b1cd6066c425806b1afe08926b0d72b0ce51c6638b8719093112266868eaf18f6358422a84889b1356f402d4d6198f23ab46d28c7906123b7c3958d6108aa3a44a78894f0ebe4f647344d838e0e1a9e38b88c289bb1a9caab86f28613174c18484dd121a3bb226ecc7b1a1a360c6c9959917fe4bf42e983091dae02140d884dd033636247ef4da588aa293c7488eef2ade39a20dbd341036d364e6c192fd1dae360c5ba8d8304c22ffc12c8c7b1dce24646b14d91820a15d4325951e9b1f116405d4d8988be02ea6c1c5d306123bb25c4c21d28160532442d83b2a010c266868009910a2e246c180091dbe016c21e806b08ce204c39b889f2a06520cb158e371cd612fc18483e91186614c9354d858dd6093c2318db501360a848c14b899712221622d888497133b7c0048d8310261cdc2338745113e1ebc52984bf1186145c5c496a09b0711844424d819ac654fc71b4d7d815a5c126bdc9af26f1343e02380b4954f082c5534885910a35ec63d8813113e0a1c735881314a613046874d7b88aa221644280088913122402d4885910a016a6b8d4f1061261644a7488598f61226ade8e6a8013343475788850012204c9db8d6280133b7c004888509125dec4094d65896612c46e7448988b61224250820500d6016c4098a5309823b2447e83b71c6d) (q (ReplayFast.packedGroup 6 0x24dc9a089a30ebe272c21a84371eae087434683eb0f7e019410480e3078e4d2c1544a13899e0fd434381b10e621d0445282130a1202540358f3f0e3a284c50ac9a9078a1d7c4e4868c94272e949b28dbf126e21643af88bf043a17a40758bf8933b02041fa97130c82320c7398c050962277402d84591b760f1c04180f1171115e65d2862317cd15de62a85791a690fd60d0819d18a9026e04683f50136213c4728d670aee39ba427cd6b0aee39ca04dc3f50136239473781a11426239473784b112fa01ac60080e5078a08743af89c905b21a36267852c81370fd43948e73034212c43468eb71b8e25044a2845b1346267402d83e90136130c2188423058a213a346cef30a46004c4be806b0202048c60280e5078a23a410e864d2c450fd61fa847711ca359c4958c7e88ef320c6b588791ce50fd634381b10e52148c50a83f511ca31fc7598e6f25d60674368820b113613249ec8767125e25043af805b0d5a26bc4dc89c90a1e1c3c46a84770a5a446440f8307076608dc1d643f5942a1ca42918ef3190639cc75b86cd27b22c24ade963b125e1a34a0e875f00b621640dc858f145222043878edb0e2a1c6c3739431121223a41fa8ee4942b1a1c0d885230e1a142435c81b90d8e074c035805b142a239443b84cf18fe39bc0ce93651b7e119449a88591346225421a82f9082e44aa50ac4b303a6016c36381b90d72148c7798c8312e64d946df8937269e21643af8641112a087423282ff060603740728c05022a05e22aacc831ad6155475b4a139d6639bc3b382d893ff31947278d990d5e078e041820303b2078c12649dd833a4d946bf89a88137129c04d49c19c9239ec1058f56935b129c2588e4e927f5fa407d4899840a1ca4110894526823c12430c7372005213e2318dba8ff302b49b047a383b6050402443fd8e5e1e8a0a5d4090295061642786d10e7a1ca433c89dd10c2226453188d5127e1fe41fe8185142d26a604a89999ae601aa4c1c085151d2606091801292e7068451e49718e221832387c50f0e1d21e610286d1096221e2475c8eb2ae904b643b873d2a420714096493d83824e42386c2130a121c32141c3e90505242639b8dc88507082c258828292030814974857114dd239e36797a0913b194c07396fa90f323346bf8f56851f09b414740a981520c123fac72927c624f406347c1b1160c8a2ffc15d0bfd1da688b91c90d12474a3aed0f9205649723a8c79d260e29da2ffd4c10a1a1b1ca54431d8c8e0c7225cc2051b210976571806a84a71d7cb7a423184162d62046c231011a0b6412e8253097221f444f88db103e294c26092e92dda254c70a898302064bdc58044b9840a21f444f88db2ef64abc41e805b2dda393473384a706da364473292fd1cc1094e43e889f11b6207c52984c104ba1a1c12986eb1a6a068425885ff1a560efc29689c7139227dc3af821d01ce3574b1b92fd1abe12e46ad45ff95f22bdc0f5425d8d0e094c43e889f11b6207c16c86cb0ea209742ff959f0d064ba4b7689531cca399c50a8e608d0734d46ae8d5f1ab6068431245d5864226521bdd43903d721f437582db0e625c4c4c588db0e8a5a845438901117e1a0c23181eb0b5a2eea16dd6610e6221ac45f42ab907a019c54342538dd621f43a281c91e96094c4ff8d4d2746621432f87050e161b2412285a114d235a2046c2310a4602342ea837b0556294ca8194390982144441e805b0d961d7423182da8ebb5bb4b3f8e668d972ee4b768bdc85570dec15544d1a08654021bdd3b706f61b342689483276e1b2c529851300b6130443e85230e521d744e389c9139e26bc3af87e3145e553458786410c9a194c3b481a114e2087434c8eab1d5203742a785c916891da60e486eb1cc2399c732846328624c1c1f1823d1ea11d76268948314261b2e1e383bf08c635da268c72917ba06842588a5329064edc2898bd517ce016c2688463178d17560468231180239bc25885d51c721b2c6b382051ece572a365c5d5157638e473784b1276e3acc10584c51445175673794830b9f359c2bbd6ed05b10c9eb7a80ad898a50b204dc20b0986288a046c231011a026c22d8a530982540c15585230e52016c28b883d071e0e9423182db040a4ba40e296ed129e52cc7268e670ebe190432482231cc20374056817885b7016c3948d4b1a6a479c68c820b094e068416d96f485b3116c02d42abaef6503c02d809514a61304375887d08c60aac97496ed207e38546c389c727e90aae6958d351a3206841dd93f50542271c4e489cb13461f8c4b88431055655ea04dc6eb08c60c9c7a98b1314a6540c26085130136207c02d82d906f7129c2588e4c85b3093c0e482d906f615dc4a0875f134626bc4e4852d27ea361c1f4843106a611c22bbc20b049e072451b87291eae371c59d8d87032e0eec15082012302025c0ac987686f7082c3948d771c2a0684b7a83e905b7288c4a08945134626744e0843085b3365c7138e4d07764fd41508a23138e080c4c0824502020dea046c13104621bac0eb887d11961ca45c98b8f0b9e38e42ea8eb30416129c2628e6f0342294ca81881f0d96118c28997611b6e016c47382a1084a0fa45428a8310b2216c42e84310fea242444a89a9135a22743eb897313061da416d82d906f621e43e0803900be15dc04646cb8a4650e22eacf531ace) (ReplayFast.packedGroup 6 0x19fc36e873510da508cb33805707fe15e4231824f08b6082411a871b1b9115e6a11966700ae21b439a86dd0cfe06b40c48579110222543cf859d27d915e6a1181971906173c2bc805a8b9f1c9449b875f1b8e3ada2bcc6d52aed15de5c387471dde2e5c77194230e56065c1ff8eb5094e371c4a0875f134627242b481c908c6093c73881a908b636e451b8a61012e3a6478184c107d214b421882cb1fe115a6771872b2846065c6e38945268225044d1966700ae21b439a86dd0cfe320473895f10ad2062474c8881112a1e7c2ce856c87ff21b439a867f0e8e084c45284d307fe22fa2b4c4c312bd159e21b80650a46132c5298513276e016ca41887d1dda38dc7358eaf2b7a0fa463d86eb049e3614203985330ce1dbc3bb8d7d112915562588e4a8997227c43e87470cfe1b7439a886d2846599c43888950a924fb42ce81c90995131631c8066886f01943e985d30e8e148c26284370cfe1b74549873310da599cc0a8b870ace134c484871b0a3a118c127823508b6082228ec8a3284621b436e867f2be25f4c0c4943d266a1f1444a44d38e8e084c45280a4898b148c43e94c108961312265d7d3113e0a1c43e94c11e06236c36e867f0e8e2254af8903b08ca083c40344c58fa6174c0048eec88ef118c6d9444d84f209ec1d342098e8e148c28c82092eaa043c8c38b4f165a0a84583444b90da1cdc44f8dc8886f002477743eb8e5223aa1ddc50f22a50c9e469852c8547039c0564209841239ec2628e1e85070f1c1df8d788413132c2618e28840f0d3483541e381ce4b6a0dfc3c7077e35d20c2c40129fe1792071c651010e58e2056cb550439026e2538c58811b223c4604065811a038c032820900ca038cb89898b0e621b8c04d808d0d0e148c2dc82630cd6198c05685550a3a078c02d88810ad20faa056d7130a46262c1318663108a05cc0af86e30cd61cc42dc87410d0e06c41fa847703c6016c4408569015a0fac0c28f3d21ae4534225844d06ee43b20c2c3b700d502b66228e1510f234aa032c0e3013602343949401010202b41fa818500ca134c10384b105060efc0df8c5918c506fe25887290a5a27244e5875f0fc64d049b08f57043a100406393e303b22d740df42838962134c3948be7174a082c44d96f50da20eea103c08d0136038c05694010102061403284d318aa393457f8c4280cb1ca46228bd51c4e3854032820b094e016c35784591aed0616071940107ea1a1c0d8808d013602b404087312e261b8c3a08523114a084c0dd805b040e0614141932f086e2e920c2cc5516722cf40c24207988a27745ea41bb842622040e9850527b6035c3648f3f0a520a8a056c0811c7a30141df808128025c4c320872912e606ec4d685770af202b41038c65098a50ba103c72912e60c9c4d685cf0a5a27244e5875f0fc64d049b0821d1eae100406393e303b22d940dfc20710ba06fc4c145cf83a626b426084c508b227fa056c9ad1cf602b44e04579935a315c3fc8e4e864f26b45ef832717d115de4b986870362148c21584cb0a320f848a341bba80225cc34381b101025c4c39886e30e82148c452821303760a8c5f284378e8201ac1f080e51e7a24fc82c42a38426148c44081d327b6035c3648f3d08b20f8a0ddc973099606ec258852d1392272c3af934126ca26a45d341bb98ae27745ef40e38136023407181bb11ca038c046809b054639bc2e7845b1cde06ec02d84370ece3aca21bc05b086e39bc0dd887709620684269852d1446271c4e486ff13721d7c46a821d104e3ba428180f11801140e08b91e0886f118cbb042a381c631fc151891b1acd0a8e63f86d1033a038c046809b0376134c39486871cde06c4258828300b60a8c759820b11364d841ddc92f12821d7c35689af1372272457888d48547148c4c6850527b609b40ae84592ec2451a141c4b1033a134c43b9365038217ba0c2c4d310ee4d946df81c10c4624d449b93410fea268c4dc87e30f2e10dc21a82a3030906ee0dd884f08ed06ee73981bb08b612c40d0805b0eca0a0c75b83bb180a0efc29689c90ebe26621ddc05b0a46093c23191e11b7638b41dd82a107ba46020ddce730962068434381b1190606ec02d85031d6e4d84262875f139215dc29645038e8e3bcc291898d0a0a4f6c136811702ba057c42288e90a06451c2bbc459077636ea281c5291e7a45248a684590c920dd476d91310dce003a0ddc76526ca4d044e581bb1c19038e04d808d1c7a239471c409b811a026c071940104134ce442782d90d9608240d082318962285403542098e5234d4480806a81c7262c39897130dc61a1c29183f501c6098c2dc84770cd6198c0f1805b110215a410484b107d6140c1188205113231cc5ac8c748463352c6ad82311ab90fae10484b107ea1a1c0d883eb09aa22648af97bd18e50fae6ad8d5d0d061544469915e841331544958d3483c715dcb768c251ab624f46ae40e387ea1a1c0d897130c821cc437187410e52148c040899d01c6016c440850f08b2074c104857903c6129c1f541e398c639346cb84b10d5e0f1c0f1457987ea1a1c0d8852317ba2f9c25883eb899212fc8a9420983a6143c109966d23c60f948a38f3d11a61b248a687cd2641038e1a88a130af2019603287670c463152032c4cf10ee1cf41fa8c6316ba2d8472686d126ca070488d84b1126a)))) (q (q (ReplayFast.packedGroup 6 0x1cb433f86e30e82026c291820913165c4c43694232cce06ec2dc82630cc6057c0b98b35032e015c232866b02de00840c5856d298a4db4052876b060a225c4529321012a0b0428d8ad3075a0c1c02d8be10eb21cac75442098352019439687410136148c43694230b722cd40dd818b014a229402d8c251a6a35acab78d4a80cb06a404d806504461b8c22d87310a4608242dc8d63040a31ec7358ed7037a066c2588dc0844706a404d806504464ce45ff8d6300b63594b8986410dc622b476f96371dce1fdc702422383521cc404d80650a4616e46b1805b18f63b5c26686d72f6a39aa10ad4bb2a0d082638f872b0ea61d3ca128ede83cf476c8b88417237906a604d80650352079c104845b0a460854a118197044608c4258867d128a4d0454488e5190508c64728e728447148c10a88e51ad508260f3845b1ace148c10a8c7f1de639bc26a84b12f6a0824c1c421590da1b74a079503113e60d4225887114ed079e2918eed0e4a358c73588130962294c260983908b631ea0d4c065013606a4a1181970376079c472805b1ad631c473941e78376508c2918d672ec6079c10a851b0446016c737867b1d65088e7818e711d323ad41f481f1237908560dd9763040a21b439a88a511861284035805b11fa0f042318db6841f31fc2b38ef283cf508c0dd81971ace5d8c10281e700b631fc3ac958104131cac36b8ee1302a3b620f3c4b3096237420ddd6670a92508c43687350dba19fc3a2887d14a6540c44f98350f3e225446187fd119206ec42b87852fa6118c0f3859d177506ee23c8f028353148c0d488131dd906a652995030982207c0d48eed0012358c735805b09620714974895112a640fc4d389fd138e118c6da93f51c6e5dec41e8eaf1dce4b94244977283533bb46b18e6b186a31ea0c4c6552fc9052624a82150935035e15595148137019429181a90136035c0c483ff2cce21b4a008b490e625c4c3a3888103a64cac3cf81490b362d6a0c4c3ff2846599c02b854f032e148ca00818910da2d24b8986410e621b8c3a3814928ce225443981bb0412250c04a820f0446132429689c9296231d2111c20f099214b44e4805b296255bc732420f80b6133c29689c929623aa2104cc830c82016c75b8ee51ce60704a5889a525c906ee0dd8ba517ce2f740f1d56f00b506ee5f48ba717ca2f7c5fd81c125ca1cac12989a4829321b428940d7ae2650045ff8149041e51040dd8437046a39ac77880d718f6066c29689c913963abc3af934104161a540ec8edf010a078a06bc97501ad06ee4529401041e06c40a487310dc61d1c10481ba841f088c0a48bff2e2650044c58747041e21f458b8a532a06227c260823b047208f40d88231046a31ec21b87312e261b8c291819b0a5a27244e5875f268208740ec80e70266021476f8f2d0cca2424364931d16ee12ea11ac3bf1c6d08c621b8bff18a2392c7218aff0416070429689c913961d7c9a08695270e3b7c3328e5e844750049db8ef11cd631ec5ff819b0462016a0a4c14929062ffca0097130dc61d1c107888103a6116428781b11de23abc2648c7b1cd636d40cd80831e7e50fc7f1420f9de231ec757805b2ade39aa0f1c6651dad05265ff97130c82500403583c501ca078c9ed81010292247c3af89a90413160c63d41e3a9062ffca008ef118f6016c735819b046106fe4d7894c8313520c396867f0e8e21f4994889f14a6236c11c823b263a18bc38e4129afee1b2206bc4c91c45026e0d4806503c60824472809b05b2026c6008b7f11961d1c291826d037e19fc36e873510da508caf88b1f2fa600841078189039e0914111851902522204364858101ae1e7ca1e42238a1e016a0dfd2eb1d5a39a402d8c79036213240cd91190a1e11646d981bf01061ee204dcc0125d6088c11a8eb32846065c737809b08c65e1211ac42b0ace31fa111d2eb1d5a39a4ab7894d18f226c44e4868d078e11da104c1e300ca129a0f1c1a900ca148c104822309960a0c11a82d90e4a508c0cb980d1d6e371c2618941128e1d7c4d789f314522974b33854f1ce63b6c9bc98150df6078c77242358a46088c2658283135a508c0cb8eb5180639c422d8e99046a026e261852d0136271c3788d7a8507148c26594232cce015c0cb886d0e6a1b74136851d0e4a15542bb89ad2be260cc0e784c11d6e371c3af89c9145214b4299870f08b20a0a299cc610a6661fc74645778a46132c64185699d6e56f473945558a46132cc09451d8a46132cb33854910da1cd43a38eb50ad2144e549851d1211132e22584ca84473bc45ff8a530a26016c77687250012039c3298eaf044625043af89a314521d2c35186a125ca39aa299c7252042403c0cb8e89162a371a218c20b0d5d082603283ff041108d61e384631b7108269db8ef0835302041048065046a14cc47284312846599c43683ff0a4631fc231824f03524d5422d84051c8a12fc506443191ca508c1ff842b1e06133cb33854918fe0724231824f03524d5451b8eb31b6e39bc5c8894d07d2025c4d9916d1fe2269c16384308a670194104855511ca075c11a86dd0cfe1d1c39a886d2846599c29980572be260cc0c4856711021e7c44a851d0b3a02922b3c05b1cde55bc759455580ca0824253c3ff046910de2538554846b23947764209810210dc3a380650a46159c5c385772c1a) (q (ReplayFast.packedGroup 6 0x4a6494d92950fe6017c500808b0122545c59980532fc64a4c2c78d0081234a643f98995072a07dc91f408ba5364a5487c813b0115023e047879f00d5023e01d8a01132a01ac049808f244e488c3f98ca305da47cc1af81c9198a07dc875408f932a2804020803b00d6024c2e9803906824b0c0a2809101e6328c176925300c210741af804512da331495e890b2fe6023c68585870c920a4ca318d10812300ec0358341258605145d7408b8eb25fc4b5d403b8076280402085eb0bf64a6c2e9920b25321fcc02f809121f21e541dc923f01165a3a1dcc03b14021d944ca8a01008200ec2e9920b25324a6c3f98795019e30a41e491450772258c9ce881087735f34c468415253a4a2c21d9394834b4c8c46f8cc681234a643f98fa11f46265450080cf02aa069491f81f726465b6c38e8a030936084cb91405f8f2a4d4c40a403b808228042fd85eb0bee174c02f806b07721e7c0489225244200ec875409186821d64963803b2579017e0208a010bf617ac2fb85d300d61e7c1dc805f244e48843f987930fee47cc20e808b92ce287c408405f80d628042fb85d300720d043ac92bd00be04e43cd809124a61074af1896712da275c485855b01161a1c0eb819f03624562048ca0100d60d043bb813901210ee6035879f1b1619044ca8a01019e05541dc8f7b244e06943f991f303ee11243098b32877301ac3cf8d8b132a2804067803906823eec7de8fb9257a1e6c0d29253083a11244b3861313ae155c2c58591166610744b589c306be04040358a01019e0e640fb96430fe217144108529064a525c23389fb09da13ac0e2842f125106963c896750ec2084c9d7409185da2eaa020ca01132a024403580410c6e024c94a920b25324a6c94b859500721e54b488a43148e275c48581a52526014cb0281311a4a023c399805f077243e2049c6370f3e024c913922524461fcc3c487b30b2a5a445208a432732286c4eb841d034a1ccc9108053077243ac1b2861910550ee613d87912cea292403993bd101610ec2208498812700e41a092c3258e05142ca878f2d223494523873312162bd43ac8791149210ec220882c808328043ad806b132a28043cf8041244a1cfc875803b2442014c6969604808301ac500899506824b1c020910700764af402987772c0900ee2c9803a80831e3c1a081552c0a013c0299159257a164cb488a43148e0104510890b00c2024c39983c507722a441ca845f1c651d861ca95e08123265450080cf0ec21fe450087610f7e01ac030879f083a25b4485809106821fcc91181c9100e43aa048d2c3244e051401c808f0b0e163c04892bc900f0d7c03589950fe607dc66247f9a52a4a6407e8d0700a6175c94947f785da328a3e9c1450272440a3dcc2ed06251e7e965834124511d863b0875a83ef1ef41a883992d3607dcb2147618f3e01ac1a087b8889301ac4ca87d3259610741af844912de1fc44e283230ec20e6446996428fa70d0491487f308911efe651806b05da1cce39991f2877f2ebc66283bf19f51ee669680fa8f3f03ec3bbc169239d1d960b491aa8eb729d48d54759a1f20d04883473f82aa03ea399d23f0682494a38fd60513291c6e3fe83850e1f5d0c45282168dff2e8c24340458f36011416380610b1e613cb4446fb88c202ea088c5b102211bc61d08b428b5f07e413645a18b4a4db201dc03b0f1a2bd4adf96908193122c05b85a10b5e0322277c5d709dd1b2e4c98bf888931074be0844885f71ea44ed41118f860bec08846bf8f4e535a356c6191a151a8e446989a8d432ebc680808518311a567418e3105423682346c6d111991a0e023974c8cd31cc4b9f46659d6a3a6426b8e3a8c5f18bc5e9810302122fba317cbb71aa6041c694462396363a8a30ec19f0da255f22c1c5c30b0517fe829906f0d1241da2f7d113221a0d0488e45cf930e179a2e5cc2d17320ca45d0459d800a4472261c0850dae279c9a084c28b071cfc4f0894f13f253d22bcc005239d15de2e5934d0b3e1c622b3d1590aee0d041a3832f0e6e44a42b398228aef45641a08347065e44a4c11913d00a22f2c06792fb2e3515b6835833f22dd081e8e7820722dd01fe03f86d90e5a518c283866b02d205cc28d4567ac3e44f224dc0f5019e033424d45559ca6154472845339d7a1544760451da452431c199927c8a3743ecac6960b26cd146629e898a8a27596c835418b910221b40c544cb9d8a209c71944c3a94224b225dc8271ccd12de8e8836b233106a6169916e8227172432e8113035112ce0ab83ae8403059c0b18200896304fc81744a7a03e04cc87c42a985525f0441444898bfe01f223bc7290e563b7a226c5cd0c19112e1db875a83df011c0f744498f7a299221bc03b096d08c627e823087f71afc1fd43c78c8e5262183c87b10ad0b060a78a448507143c46340c78e52031a0d2c03b0349094e0399824848b0c2467c409d80a6027211ec5d310a9038601a80e0846b113441a4041808227a2118c44914a1088e30e88c084131ecca5641c98c320ddc574407fa8be01fa0d4c0bd02f106560ca81c9049e28dc55a409b8a96153461e4095914e4e4a032c09b03520194104809483170a74b8180570dc6062a104c45b10da22043718523053a5c0c02b818b8a0e518c44a82630cd2519a04ac1a900ca4e2c04a40a5899a23f204ac1a900ca) (ReplayFast.packedGroup 6 0x1a8c3e78611086e53f4ba5974128aa341c1ae804b033e0f0460c84610c9d10e6460886d1a1a335c433886b1a222b6c42c871f08725cfc55c87371a16341c32294f708c6306221ccd111a26239421c41fb994a32720f4c1fb03d21b2238fc27704f62652356c6f513291a8e13d88091a91193e662979119f50ab641e806704f60e6c1564649932a20242ea40b9803e005c05c46138bba424a1e0c397073a587c1378ae702720f021e1c4ef0785184630882c5059a4892308d1f305a649421fed2fd108a2b5432d946307f917ee26d84e71a9517ae960924f25721e344f245c58dce0bdcc3843c1878240344ef90348aa71d1c2a945b38af201aa2c8d47f0499156e55886108a2304aca60841e86af0d5c87a835321dd0d5e1ab8c3689df051409f90c089db1f4c819813d1fb106960d290e2896347cc875922515f648aa13fc5930961000627685d304fe4a6494d87f3000209dc56d8737118221ac43388c5086e228ca1e82c30fd61ec494b87890fb652acb1f44ed84fe4a646838001118221b4a7e92930bba2f2c85544eb91ca540c68944b18386407a24dcb73173a23945ca448180965b92224c59325250fbe2ee85db2526168494a42a98f7a0aa213fc00104fe0fbc22f8437a6aa1cdc46088c52e96532a1f7ccfb07de3444371866b12862eba1f7c8e51a261cdcb9f429380a20164307427f8002107413f8001086e0a4c683844911825154ba0805919ae0d74230886d07de3062224cd0719f62304436950328aa53f46868d1319ae0d74472819f1a224ce460c4293886e023413f8ae519462ebc1de8139198a0e54149443788be10dc6838cfb118221b4a8188591a1a344c66b872711ca118c22c8d1118320204ad394b8888f1444ba3443784fe2b945d78cfb077e04e42948399096242f2217d3bf112910a67608ec91d7a193c766441d838623021f7c19f06110d768ac905b0bba4552047c08f24aa0d7488443cd9f9a40dc2ee903087873f340a18294827304e47e681351fb10f06b6a8fcc827304e409f904e8773048c13540b7816e02ec37591dc84ff00040288d0706b20004460885904fe335c43684631a1a3064368842886b35d04460429384de40d4166900c84df0b5c165925083ef1ad444a41a582723fca079c7c911261a8a049cd2306b20d5c8844091a4f20d64964400180020b0c048809301e609bc0fb923f2c8e4a5c2d981a5252a4dbc5d78d110caa193468097e31a1506962d881a5017509be0498091000628020fbc09300da2804023809100020b0c05981a583f246aa079c093012228040018a0103ee024e048929b2416000416189951402033c80f82c705aa48fc94b804106264a4487c88d306f209bc04981a523565fcc0b486ad2529024e000809124164a6c4ca901f058e48fc16a929700824a4446982c31f461f241fd83131f422804067809301e603d2137c091203e024494d899524160004163923f05aa4a5c020929111a60b0c18990f9140209bc8d58169252a344c30c88ff1a1509be048929b132a482c00082c7247e0b5494b80412522234c1618fa30f920fec1898fa11402033c04980f701e70054b5b84472e8e16b45d880871a05024e87c929b252a04ec30c8c0511fe2ff2048c001140201ac04880930e660b140648a01008e16a44ca4093800201ac048809307821e7c1618a01132a2a44c47816501e65fc41378d0b21d618649114093940201ec1e0879f05862654049816122de0b1413780f30e6509be1698341258d03ce500816105de1f24b5483932c86150cba388d31d9d0246000806b07820ed43cf82c3132a280406780910076017c1688a9121d60104b2188d301e609bc0d297f305261ab4911429382d2150c67d426f80d60004086c3c3175d03ce035879f132a000401d809105a20b0c54890eb244e280406780fb22de05a49118437291e4882064c16122dd022e036804702ca032202fc05f20020b5c912405f85a60b4481a403b94aa0b44162900c800300ec000929b203e03cc086929500be022a086ca010eaa2652079ca01008e2654b02800382c246aa000c03b01e60004001806b0f3e0434911805f2fe21ab4875410d80d61e7c01d80f30002000c1a092c300be5fc4356875880bf0b045004003812201aa000c03b132a28040008093012205848b78341239d0006079803b1402265400092272452488c80087f32766053c8758ca303920bac8f9400181e62804000810d00064b2c962910900be05848e8405f827a2f1c5fc85d7257e596496489df05d64952001c0f30002043413781311a0e328c0578d0105d60c0c047805f079a26244c288f71436000c929968d220d000e04787f30006190c415426f940207de023871e80071e54047924f2206018c1f7826f25725964001410dacd22802001d2c113ca493a000c0f3007640cc81b903903ee3f641b2813d0c320f344c4898526a224542408001000604320fbc03b140207dc0a88ff283ef00ec0799033206e40e40fb900d140226543dc90350526581c81842938b1a13ba0fbc7950fe60d7c1f784810002217cb4440f3940200ec4ca806b01e61d5480040f3940226541a08755206d024e0359605008e02468008341206d023e1af836521dd017e3d987bd24a101061c98aa480772804020803b011e4a5494d805f23560544045d0f92fe21ab202fc5d32416))) (q (ReplayFast.packedGroup 6 0x3f32064c3cd01920b321abcdb700ca368c460882f10da540c42c8d87061236ec0d0957b140a283c4d7894b0cfa34641ab82550ffe28e46cb894d00b50d5e6db80651b460c243668725205a1cdc65c963b1b2d0a2e1ab828a83d33e8c7d081e8859b00040328da3118221b422a88591b6a016c2308dbf18550aa63f988d306ea0aa2064c3cd059a032491f841d059a5b1c1e680c91f123e1c1668a0123e6011c49780b681930b341e680c90916107620e861089174a5c20e964681930b3420e82cd079a2804b55804709160b147bd80c9016d122e5008995019e24e205bc88d1126122c9fe80b69273011c00180f4859b0f34166923f201a023413742cd879a0234165c949059a0b2c81a492f82c244ba0f4c1e923551ab601d86ad24152266025887d08c2226453547698ed20c221e6c6f5079922b6a2b86c88edb22b403543cd80d61db41e64873953221141528faf10e50dce1ba8373157a3ebc3ed476d8eda22b62a082068e1308ec13346db90fa54041c788dc8b431c24a65405980b21684a7e936d0db629aa1e6c8ad0eda23043d6843726aa0a6c02583cc923f1e8462443cd923e223c1e688fe9257019460c491f9202341a48dcee51d822394770491582e60b1a456c8ad11fe230444788c89203019476048c98f2220460b688108edb2324c498901122a054c0b5816702c60f5caad8a990eda18ecb6b82c71aee36dc6d7882d120e19146d6491591922404484c0fb120f1cdc65c8d0492030f941ee816702c6238421c82c691ff368c0328ca2919316cc46448fd9d9a23de0328d1091d714d452948db8a822042456c8db07c6238404688ac91b70f8c46d88e183f6237ea81838f14a507ee0fd80651b45236e046879091930f942bcc57900d50df629a837c8f6703ec2e982c12a2e1e4440580530f65231e3c888ad8b5e204243cc87900d5229e7188065198520163e7963d100a0af244cc6e70175201600f940f108d10bec37842f29d913ee3e783a32d5e0af427d888700f2237438b8805217122160b180472e5921ee2a082c690ab215481942c7a30a3fcc163916e90f315044f548738f9a18e2293c5530a4d218e5c88b7111ca2e6a42fd25524520b1c81c48298b9259c22c6c58d10511ece41087b307de209c37fc7b70b261bfa42bd0eb058e43ba42ad223058e493a427d229066a49f241ad0331f9a04dc7ec482d83de493a415d00d206e40e47ec902f0fe6234c03182a887df0fbc95e48298b2a40c22c6c58d0b1e40d2413c7890f1e489a410c79f258d20468b79185059247322d9c1670b65202e8009037066a4052403d2c924f20dc488247f9a4e6487c19a92b48c1f183c849476185760ae43b589968c27431c849836b21350f363b083cd0c26494a3fbc3fd0dc31c7c56484b68baf175c96186e121890f363b083cd059e4b1c2ee90c28fe31bac2324379a45243ac1bc921e8f231e4448345398fa614e410347dba20e413c1a690ea8fa7487c95a834d21791efe15c82bb003e5b8a327c60f0c9e0d349658377220d1ef6c0888848f73111c1c38b79057d1ece00792528f3f489419a92788f231e4416482cf200115e62a085788f3743ac19a90f48f2b405481c83711fb11e469129035058e49423bbc67f16951d8695d9031059e493225bc4b723091c7e3b0871f24aa0d9c93e4761a4e64adc1b5924a8d6f120c3a2974711c21adcbaa471f86ea0dbc91b46e18bb24af2327d22906ee43aa324d093069a47ca307d0c706ee413a2fbd223069a43022ebd7790bb6175c85f4591a49e403409d90ee87fb0ff492a923706e243ba1fec3fd13aa0dac88443fda4fa0ddc87a43efa4420cd493a427fa4ee0cd491141efa58a0ddc881400fa3e60cd491b4001801e07bc00081fd8dc619aa000c1fd00021c7c0078731118a07bc49c8791252e227c1fe882f1f423e8c38b88c107de1eb4a5b883b1a164bf46808baf0c964a5413f860f00b221b4a85427f8bee09fc94943ef801e1cc446288a5000207f438f81ef12721e44677889f1a260ff441789951402033c1ce839b0ec2164494841ef800207f40078731118a228444f88c125321c7c32487ad07de4a5c68381ef28d234049b692930bae164c2ee9295203e059485541ef83fa00040078731118a230432487ad0e3e4a6444f88a107de4a5c6838baf03de1b84bc080df108a03ec8558ae50bba0e7494990f92cde193a0f7cd071a024db494985510b261774686901f2156141c36c81ef10c50fbe9be802b159a1ddc1f790aa8c9300040fe800f0e62231444f88a5105e1c7c4ca8a010c92033c1ce839b25221ddc3c88d1319de1d842c8c4e10b22324a3c8c8a12aca4df23bbc01d154203da3b2c46319451d8602383f9060a5e2a3adc39b01291cfe1a88397247e591c39f47598db22b72007c1fd1f423e8c38f875b15b6230443696a11a1a33143ac845b0dd6016c231800f2866328a3adc1fd1a22344c460886d11ca091467d84610eb3335c60c81b1033e45123aac26723551cfe03189e48e67591c4f246ad858e407a253c4a72155193e099901e88735d2c46043c1827643e20fec71f0002230404683c10e821cc44628713100a2294435886d0dc6262c56d8cef19ae34346a493350f9e1f3436481fd28ae30640d8819f226a455c5a082cd08b2328a1e0c08d1182000456d886d19ae343421c8ca30d5a) (q (ReplayFast.packedGroup 6 0x114c0ff975c801f25fc00a8bf48003000400782df0dea000601b8a01132a033c09c800f00025c9448988470411000609c845f001e00dc4ca82a500020d5c03b83930082010c02f40418082265203bc0370002003c4ca82a506ae280409c80770a860584046805e8273003c15e82df027221f401b800f05c22b9413f829928e10b8621c82bd827200dc000806516e6003c4ca82090f9e1a8a104c87d132a51c4a80982f072622a42ea4139806e00040328ecd001e230443688591d9239640d0957b141e252c09c97d515ca0a9415e82c305c60b842318c6d036253dc8a2915922b63f8482d91570ace176c2ca8208857b00dc00080651d9a23044368ec91cb2068442c957b141e252c09c97d5086e51549aa835d123504e6bea8a0080ef00dc007807715ca280409c82bd06260b7c13f97392fc22932189c1392e4a0af601b80771402003c16f82bc85e709b428991aa857b00dc000806517e204e443e807715ca003c13f8493053360bc1c98441149909fe1cb8804827300dc03b8a01001e0b7c01b8001001e01dc15e8a01027211543b04139806e0004007807715ca0af4500827f08aa118421b88c106b24d54240813911220054c30427f872a0e4c064854300da0a6203bc00f00ee0b7c13f8037001e0fe44ca42bd80ca0af45f842a58f9e0e5c152427f80ee003c16f827e8127024c3ae427f806e26544848077001e0b7c01b800100ca2fc415e827f0f7a265215ec06505e63b3213fc27f08be01da13fc00f00ee00dc000806517e2124c1c9848e80ef003c03b87cf04fe063415e427f801e01dc01b83970872265203bc439006e000400784a700ee09fc27682af80da0abca22427f80ee00dc4ca800f04f21f2418996a5013609fc7bb4077894e00dc4ca80cf0002003c1ca83930136150c03b84eb09db017c1ab44eb83f2555202fc05f2416407c16a9296894f00dc4ca800100ca003c5f88493072611043df449380ca3b34a3882f391820bcc436891b049b396434d8ec880ef09e422a888d08c2224c00896b704ca005403b824d0e2a154a247c2df132900e62768039203d121e136892f1fe50fbe4178834806f00dc172800e806f003c01b837f07de003c01b935f06fe2a4403583dd0f7e5f8424387db157a5ab429c4487801e00dc1bf83dd144a033c48380fc87df1f3c1f3d8432ac50946b3b8a6a806f003c01b8ad105ba09443d688c0878315044974251a68a2b4201bc037102a0942157c4532d4d0a1644387e084a3003c1728439001e21e4128427f8e6e2b82128c18d07c20abc1f282b1147d00de00783e7006e1f3c1c5825107b205ac15e8d270f9e0af427d8829108909460078037071609fa01bc5b3001e00dc16e8438806f003c04683e704f201ac07d884f006e202cb35806d05ce221416083df2fc6026c3cd838704a21ee41e0403780d61e7c01b827f85ca0f7a01bc06b109e1fcc07d85d306a20e1c1c487f904fe0a1401b8a5907de276424343db87b63fca20ed0e30276472a1f3c00f05ca16cc1f243db964647321e0c3db0ff109fe427879b04fe5fc409d96ba831b00540c641398cee2fe49b685d6819304e4253400f801e117c0644373819e55a21a7c71d14060364423400f801e000447e834f05e70bcc460434f91fa003c000806501923b0416680eb00d50bce42c806510da1cdc4628ec91cb22294366963b1d490b36032846308b231b402d8e591096066cb1842a98516122a0f7c13521c50696231826c80730f0494a4035834a46aa007c0c9006a494c0358039019207bc03583d9006a494c484800e840f164c48b848683df00d492980c903de00e403541ef806a24f401a918504da118c064403985e21922007c2f1001d00d617980c9055201ac0f7803502ba0bc4103403581920aa417981ef07aa0f64098893905e2122c03582c3069e193c1b98809273658bc3e9801701b2123c17e882700d63c2c54c80391f76431481b8217006a34942c385950b264b0c1f392bc8073209c0358f0b15320b3401c834d006a3dec69282170b0e16542c985f707ce488201cc82700d63c2c54c8f192102085c01c8d250b0e16542c985f7217e0f9e2f98c090ad507be1ea83d90916058c0a9816b02ce624c0f78ff3083a438a179c0c9055216cc49f42a981920bcc154890905e21db2154c2f305520e0c1f042a987c20f9c47e83cd05e60e1403582a9218a03942758cfa855303241798381070a0d4449c82c305521e2417e80c9058620ac03089e48553441403182a887cf0bcc49c80c90586624c06785a907c255a4023835107060e04415806109264b1c154d2c905524aca179c0c9127e24e417980cb2ad21ecc03542f3927203241f391070af20b0c93d92c70f6e4cec4b389d710420bcc81b80fb0ba6121c95e8037258604ec1e64821a4f64b1c1b480630927209c410848a87cf03241f382f110f10f9e06482f11272032416183e700c2124c3c483e110430b0c1a889e48927208493c9105092648921f3c2c312861edc17e880b202a0f9c7ec494385fa40d21bbc37713c924fe1788ad0927b059c8c2493985fe032240ac167239d124e2498959102924be835813321c520be41790c10266440a417c1410276413a245ccc500ca38ca20ec13b083a0d441bb83e102ce474220ec41d07a60f645ea441d82160f541e6cbaf00ca2fc2166d001069a) (ReplayFast.packedGroup 6 0x5c465b8a99263e1824436966483d3008c1658097000202fc04d879d10060c040f2c27b04461e143f286fa826b050c09a91028143200c2cf89bb0966150a04bc2cb00021e74011806b06ea1f9c3f2887f0f8e07ec04b96ab01420d6425382e30dd607b43e240a1a3c607a405d40978002008c3ce83750fce1f1c43f87e51006207439b82cb04f602fcaa183e52fe2058c1cc80a107b2079404b942312e10f667e08fb5087e3cd204bc6eb01421f1c43f87e50ef21cdc0f287c52846071c22680968733000405c848f0bcd0b8e1ab815704ce02e44dd85e70a120eba165c3d908be0f64171803b0002008c221845309260e640af8537075e0b2c6bb43998076008c2a18175073219bc6bb44b79b6e361ca7b8c2a894f3dec7d0833f1e31124e0008bc70886032406a879d100620742f38737091f229429244539b6e09445e3817f02f2096c12a81011856328c68c8205291a253c3af867d0b32065ca118db488871e744018933114a207420dc7370a490f6601180010f3a0b8c01d81fb0fce0dd21e1c7a116410dd6401827b103a088c24d92ec85c700043ce8023100609ec05f83f301361cdc11187850fd61f943e382e306ea17a431f867507ae32dc447931e86eb000401188030e6e0d7c1eb955b196e2a644dd9821168a005c2b7435f817e5fc41ef887b07020b145e38fb3258a440c95883ef11a624cc2f88db12e1a346a171c02304f600044018223017e026c3f583e507ba07ec03b885f05c610fc48a885485c7215c7ec42cb811e0a6691f929b06ea4a42128c25105324a542779032853305040a1901e84a342ac2778fcc8423200c7c0859f01aa0322011c02308be0f0a0d2d6150001061e582933480a3012c12840238002008c02882f72c8101460008023053254eca8181a5048207ec231805105c601ac0c3835f0215014601181a52a06000414c953b059609040fd846305c61ea413b82231a5e517c00e8051103207dc976826d266a22443ea98710b020842165c23706d50146a818b5129da4cb402842418596090491f429980460be41e1405180a209dc1b5849b046e4bb433b405180a20a621afc1150eaa099c47a906a834b0d7c0d283c380025854011438d8e6e1a9c5a2435f80460bc41f2429984ee032c07c85fd0c6e4bb2120c2cb048109be7d18fa1034d0906137900c846f0f0c80f90ab02824a520c3c2990c260cb40c3408d92aa0002020c69d0ed1008e020808d136a008c22f82e30393054403a4187a46e0d7c93e4127a082317c20d40759a2a01aa011c075011a26d40008023046e07242f885fd024e0a2c38f80cb0a02061a093c001136a17f431b944f1032206c594938e804701d42418745011a26d400082e3019651c444f944f0d86072440c881b034e5fac0118241024d08de27f83a880eb010422f81c9011a0b8c4da8041000217f440c881b044618dc43193350f0a1fac3ea83050afa01d42318d0e83930c4c046c041011a0f640d2c3d503490236020808d08be06963fb810a811b06941c69471034a0e34020806b07a6000411181c90a3a0fdc20e88d3011a421422185e907620bfc13487370e8e048c11b80670e3a22c443181f6888719cc09183b108c609aa046c36b1de6023432a864d1db65f8c47441c98082069400080cb039217f4339867730de03e431587ed00a62ada0e4c041088601041a88001039203ec2e9860305fa3fcc8c291c90c02473221cc6012581072631b8223087200020d2c04107a606940e441f79032206c976933503ee1f521fbc03d16a63c621b5d8131801072603581c9076103fe6b0836b0e0e03fa0e4c00107ee072207fc71701fd07260e4804108870f4c0d244398fce0af20e4c041058647448c291990392472a1d5c0432376604c5ed422390ce088a1b5c81d1002358215ed00925da03ea05bc7d5102d010605b836b136a10e402082bd1aed010621c836b016e01041d583a9022a13fc27b84f108c208ce6db8d191b76016c6cb8d8718561b54119443986d602dc5e389b5000201ac07d89b50bfa14846db86552d025f8c6d443299ef63e84194803c86d702dc020836b07ae1fdc6bb436b86d6010403584378a820ec220ed21f24e60ccc85e43fd8bfa53b21b5c00106d60fde2fe83f686d702dc1ef8041058a0b1e2a091ca858b36dc5be8bc72d021954c048da883931fec0e490e2816f0b1c4da803b06b20b1c4da803b008e04e4b5582c9016e3e1c1628f7a858f0dac020806b0a820b1c0b183b192ee41aa1b5c04111b6010443d8541111e118405d85ab2cce0d760d8876886b305841abd12f22dd0c4e07d89b480830104a8181fa808301044da82e30076053c17042e385160eac08542e18076011c8f182c9827200ecb558fa1016d0af61458151096d0a6691f925d06d64a6a13fd2950a8e493a09cc611247e591c94b403b8d5a00ec91f4041808204e4370810a82732384020813907c9082604688fc83ff205ca4d413982ba0564163408d8ca6246a020c3fd021600041d888e1008243bc875885705923f64882888d0f3a168c7998f3511261b240f6844308c9010602088fd00ca239446f8d12808301043c88811118d01061f2804110be48a493e8163163a431a020c00107ca01dc0358041011a550c48a408d90aa058c84240778f3a5fccbaf96c4808710747f940418c323b1201bc06d03da))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc68c8d871b5a30ac65187230daa1d2c0cd956c854f21b49d2427f814207ec0fb80ef026201bc011800100d629dc2e981f10c8219742fe85f5108a05d48fd966706a2096c18480f901b60cfc8f990eb15f612da06dc0db0892407a0f8c1fb000205e40be860304b60954b33830908aa016c6dd8d191b0e30ac65184e71edd02860fb806f01420002088c0670cda4cd458840ef80de000407796dd02222f1cb2080c88223000407787a903ee01bc0f640ef83ee04440378001004604e45e380f703e203ba137d5f50e39061e0c38895160a205a0f8c7fd044659144da81f103ca0c8a0f8c4550736150c230964f0bce2294afa849917061022077c06f03ee2f1c08880f701de023a07bc001019200d401c85fd29da4e94029942303e22c7c07b42098bfa0bd4a7641f78002008c3fe87c3107e1d445dd411180de00040fd80a106d601bc011800103ee5b740648111011d07de00080230ffa1f0c41f8bbb260e0dac0fd806f00762134104827e80df000403780bf03ee05740a99615076201aa0fbc02300de0e441ef406f8002008c3fe81f700de0f5c42288410b0208469f48b5080df01bc00081f70046585403583df070a10da09ad0150666400207cd09321863f3430090be80df000409a81f72c2a236c5e383df058a03e4230806e81f3008c00083df06a203e453b87a729da0b1a07cc5d30c0617f495c903308721642037d64f008e03e430185fd00dd07de09a80012c2a0f9446481fa826b000401187fd0f3a30cc3e18bbb107e602453b40a182725904120408f814204d404741ed827207a6b59824080c7494495d92a922ae09c403198410a8a00fc0c1934a81b347ecac6813901b2347c14c878b0e7e43e2077c04703ca03d2037c0bb288a1b9c03785b481b7090491f90ab252e0a9c80f40d982720c048fd40d59f123df47db8f3500c61e3c39940b78a96153426240a181b6413a04cc1611a29008ea818022811f43e409b9294804700040118b8d011d008e047845f0045025e401870e8047025c06c8139011e00040118803013202dc06a80a10b3e150c0af815108a502de04b80d9027202640478001004609ec4018b0508c2361c111806b016e0bcc40e93350f0a07dc3ea886d01de15f40f640ef88aa016c2308c2b038236ec6db845302ea190412a8537194634641d7819b269e386411740b7add23e041d7409981b2023c00080231006118461584551b0e088c6dd8bc7013203542cf85e70a862294c1095f51b6a12640cf92d3195e454a04cc8030132593c2cf83af137502660648211075e5ba2047c09701b20004011880304f6126c05b80ef0586118c04787a92cae0bdc9d5945f0ba6005c4dd85e70e1a099c7f991cd040e4722047c023012e036400080ef060a023c231806b013203540ab814f1376179c47881e88133088c0358023012e0364000827b1006126c077808f060a028c04c82c304de5b3425391fb05e620741ba93350e6e07dc3ea85811162299c10b93bd06a21c742f4835f06ee43ac19f90f886ef0ddc19f9229087e488a1bbd23f2416018c597435fa18e413c21f90c085e747ec3c387a51a3e0b2c14c923f253643e4031837685330cfc258426f8146026413d800112665ba40678165114a4ef4aee868519525fcc1ec81a6811f000404b80d901de118c1b5808f2a760bdc179408f8002008c13d8803012e036424d80ef08c602dc182808f01aa000403589bb0bce0b042d7870d03d1036e855813d2181023e1b58023012e0364000880301de0b0c035826f2dd2042c54c97432d9a129c8fd808f0c1e0a6406d8a030bf20d62137c22300d6008c04b80d9000209ec401849b01de0c141b5846305860ebc13796cd094e47ec1ac873703ee22c4533850904d607a21acc06b103a246c3d280e906030b2c68f426f92664ecc4528509091a17f4135826f23960b8e09e90e281df07ec09c869104810366077802300020b8c1eb89bb2e86009c06c88a504460df2171c0ef0046000405f809b012e200c13d822312aa23240fd83d505fa1164aad810b153226ecba18017004e036445284090932147c1ff80b728fa05cc416863b11d223f4322891b0e6e5c3430686bb28f502de36380b681df0b8c0118001017e026c04b827b01de595c111845f11e607da077c2e308be0b8c0118001017e026c04b880304f603bc111854108c20c0405d835910364bb499a973486b3207407f901c86031e445e383c11fe503be000802305c602fc04d8097100609ec49980fb103617f439b931f06be4cd440b973501dd0b8e0118001017e025c401827b07ca0dac17882fd05c6088c04d800107de03fc40d85f503ee4bb499a889130e21f542c0867485c70f9417e800100460f9404b846304460f841c080bf0136200c13d8933019e229407d881b0bfa4bb499a97f10faa02dc1ec86bb2952069c135849107920eaa00fc01f1bb507be0f791aa859742ac8498afb209d07b605c80a0816f1ae436280b7112907a62b6875483cb1184b2740978002025c17c961481b7023c416813721f1025e165830300021e740118803103a07a4165809703da01ac25396cd04f60b8c0f280a101b60364a5b87e508c202e20f2c0010f3a008c401881d05c60b2c0f2809685c71de403397e30fdd07b60678047014203d20f4c09705960004011880307e61cdcc4881e907ae) (ReplayFast.packedGroup 6 0x35614596e902f502d60008fcf004502a600380010046117c2088fcf027236dc6d6872308c230ac5298a4f098234646c398391945028e3a288d7069d01660008411004500d605080070002008c3fe8913006a118422f8059014617d42fe80a9108619d43b586e730e207b444c81e5108e303a054c5fd0ffa18b498380bb048203245de83210515028e230887d0e8a00043fe867330de56ec41b8a4f278e2254b30830b03da02d440b405988be001c01a846112260284000802300b217f433381a50272303c20f8847017254f40ba405988be001c01a891310fa02843a2800100461ff405188430cda1dac3e6809f0dce227c52988b710da54f40f680590152055420f8c0e815302a40b28c0f153e3d641a740a98b764e940ba40598dce01640e198708147117c01a80230c5a19840118007106e118448980a100024f1c051813901521dbc3d2962b051626d40938d6e8153001ca9e80a1027202d4230800100461ff40c386dd11225e0c1ae40a3906e1ff43d480a8806b001c48980a10002008c3fe879d0f86210c31680a308be2ed42d885a514a6293c9e39667098202a401d953d08c200d45cf8bff17822f145df97dd176502d613d828b15f902a613b829b003200742029527102e40ea051c02300021ff405087c31086198422f8bba81435c94003409f90fa2c4200fc7fd04ee1ea45a140078002008c3fe800701de007c05080b508c60444051884510821f3405482f7013e1724498806b10e618e4555958c81532114182953b02fe05e408b82668147001c07780a1022202d424d886308c6007c00080230ffa045405780a305ee056c054881b0e6e4cd40ff87cd00d201ac39b835101aa26d425380d907362244458886d0d92299c30694570e31056e1ce814f136902a605a8001000e03bc00f80a108c6044408a80af01510456182953b02fe05e408a82668223001c23180b50142007c07782c30002008c3fe8111015e028c17b815b108a210432e8b5082b705944da827b02de056c098839b01521974033806b021e47ec3aa918521c62ab43cc40a993a202a2088c0b50142007c0778007004600041828111108a519432e815facae0aa2088c001000e028407783052a7616fc23180b5003e008c1a88111073a04540af8a770ba617d407c806b11ea1d52088c3510002001c05080ef060a54ec22c8463016a007c09882c300461ff40ba81110ba6197439b85f501f220fc03582231a5e1e043d880170032102403180db065a07a445881f70736179c24c821304cd07de91b92750c0240520f4c06b118622947b1923721ea2bec63e41118142001c0779601060a00042df801f00461ff40f4944d0dce20fc088987110da53f20f4c0ef000e02841828463016a4db4054d667015102d622f80068143001c22f800100461f0c3ce80ef000e028417c8375136902a647e80a900bb019402e40a9878610a2050c00700d3037447e82cd19f601764728d12803f001c22f80ef0046017400f946500d2001c050836a803f001c22f80690046000402e884501de001c1b580c908c60bdc4da80a9260e007c4dd40a98002008c02e809f95aa29da034c02300021ff402e88410f961f343bd877918665a1c07780072dd2027c14580cb2a76118c1828069008e2bbc05a86e70a4d027e22f848a80bb001c22f80ef000e0004011836b00ba0e7404f89b505ee1ff411b862d2b7620fc33a85f50f861b9cc38409f80ba008c1ce80ef000e00043fe806b08c654ec189881b0c0617f404f80470606530c37385b50f9a07da04fc39d060a1f0c68a83b9107d0176077836b00ba023c06480070002008c3fe806b06060bdc4da84a72d9a09ec1198737103617a40f4877910761f2c33a80a9013e1b9c44a88b10e3a4ef4533423381de001c1b580c90002008c17b806b060647ec16187fd06b107de431849b286d017600096450002008c00380ef06d607dc02383030446118c1a882c3016e218c108860325da1f3441d88e900ba1b9cb08405d816a01742f598190c963b62108ca77203a527a0fbc5bf007217f453b40ef800e000407780bf03ee05740a9820980d60bc41d841f7800e117c011897901df001c22f802300021ff407788410f9a211410883e081df001c1e983d506d603bc17e8463090d07a624d81fe81df001c1e983d506d6008c00080ef05fa118c104826d008503be11180010f863f3c2fe80b705790306a2f8b4514ed028612882f703d101eea9d830480df09bc5334063a52e441406080632209001e000961500f6001c03780230002028409c80ef03d33ebc4da40ef858200040f4815502a22c0c8e680ef195a36a4219858d239507a60008bc72d2e00046db8b0301de32b46d484330caa4b048198593257103be3fe86e7203a51ec3e6818681431ff461987c3074a20fc2a181190246212203dc00700de008c00081fb00f61ea40f480012dba1ff461987c3107e0464316836b2d8e094203dc1fb0ffa04e461987c3073a20fc4da811905c1001e0009615014207ec077806f0002008c0fb807b000e26d4119816f0a860e6c4228ad50cba29da119c17b1b6e361c12d82551856328c68c86d503361be2003c0a103f603bc037800102c2150c23084551f020a2c6bb800709e208ca0fbc0a103f607dc0378023000209fc3b787a515aa206c035845508c203640938d86858b)) (q (ReplayFast.packedGroup 6 0xd402c8063013e294c44f80230f3a027403a814f074a02849d28053014501d6011800100b21f0c3ce80632dba00d43fe809d016e088c3c2827b160601d401d409d97765b7406e880f0bfa059404e86610076599c65180651b3636846ce92411b3d028e91e8a0680c7016401a8063000e027e46f83dc80c7016400380230002027c05c80010046001c02c809f14a621f403180a30ed61ea43d29661136a360c35a986f07364c92031c059000e008c000809f00c602e67d780b5961629da031c0010046001c02c809f00c61ff40bc817b1f9e028c3d487a5203a26d403580d903f202e419140a38002008c0038059013e29da031c059000e00040118063013f227c3a287fd10361bd44da80c101b5018e0008023006a01640318a770f5201ee09c88fe80c71e745dd866714ed016601a802300b2018c03d815312f101ee0008023000e00d402c8063013e227c05b807b02c6028a03dc0010046001c01a805900c6027c05b889f00f6028e1f08839071e237444182bc80f70004011805900c6624c1ea8167016a174c301807b014502d6000802314ee23e43d28d832c9202be35a86c32cc1027e0b585fd0ce620f41f0406380b200d403183e100b2000404f80bf02ba082204fc06300b200d41f0805905fa027c02c807b00c6001c44f87450046000443e80af0e6e230c43680b50e364e6c54c86b10d76005c2de860c816b001c44f800100460164031809f10fa02bc39b88c314a605dc03580350e8a1ff4178846311220fdc133823904764f4c09440af94ee23e43d296611b065f1204fc00700460004031809f00b223e439b81730e8a02bc7ac871a815f01ec02c817102e6008c0008063013e23e42e985f50147438c8e69199230a3fcc8e483690c01027e02c817302e21974003807b00d6000402c802314ee1ea444f87a511861cd43d382c307624e6c5f191cd230a3fcc8e491d3222e1edc5e1407b85fe0162031c05911be001a02cc007006a0004011805900c61f0c41b88392dd2122c145807b029e61ea031c059000254ec03196e9013e0c1416080b4813f028c003889f0835018e00080592a76027c18282c100b2000401187fd006a001ca9d809f060a018c051881b018220f40338737074e01d40578a9b03fd027e0038023013e0e94529409f81461cdc02c80070e8a227c000806b004654ec40d80c1065203440d383a70a16145409380a300b2000401a953b00c6027a060c83d00ce09ec3ad409f8002206c003802329060ab404f807582c201d205ac035055101c6038888f11260c5c46140a38146000402c953b016a016418280630182008a057c515015e2a0413540c18002118c10840afa3960b8c8d540a3800200d402c953b00c6028c05a830502c2053c06a848a81470004011800700b254ec031883d016a0c1405781610156472a04fc0f902f9018e02c80070002008c3fe85fd2caa018c3e188372d260c12031c00100b217f400380230ffa018c33995bb0cee20f4b74828b165621f4c3787ed2cc22ca4a1b40638002008c3fe80590bfa59540b28fcf060901660038035004603bc031809f00b226d406088370f96144405140c180b226d40118faf0002008c3fe80ef108601644da827b000e1d1444f80db013e02dc43e88171b0618e435a966114ed016604f806301de001c44f80350002008c3fe82770f520164033938f11ba028c43a848b079a28d48d540a3811e0f3202cc0010f52027c01180590b92030204fc06301de001c44f87450002008c3fe8111136a036c3398677106e189c13d8a530fda027c45b822b0145044603180ef0002008c3fe82770f5229dc2fa8111108619d43e185c48223001c44f8023000229dc39b88c30e8a1ff441b862d0456085c1458b2b04462ae2055cedd1db23b843218ee880c703bc003889f0e8a000401187fd0156018c4218b5101b726d439b806b094e085a031c0ab136a09ec03180070002008c3fe88371f5e21f405b8179102e360c31c86b52cc20c0ca1b40ab80c6001c01a80ab14a60bdc06d817e81f3118c13340db88c606ca055c2f702f1018e0038a5301de227c3a2800100461ff403189b50156210c3e18305015e19b439b85e9069e129c03540ab80c626d407782c3006a001c0008023106e1974316862901b602ac0358a771f9e58ac3d291fb093e347c3aa82990595036e529887d0e8a0c140ba84691126118c38486c880c7001c529887d026203bc44f82c30e8a000401187fd0222210c3d887c30f9a10442e987370bea230c03595871a5e005400b80190096116444893951376018c09782430d923e8401e832d1e31018e14580f900c6036c19681f68223000401a80230cba18b40af40ef8046001c0008a53073626d413b87a904460aaa054c26702f500d600388eb006902863fe87c31776210c31a85b6806b044405480350142001c3a2800100461ff444f8a4f12261cdc412806b022a03bc4da8329034e0344093cc29043103be3fe88251036293cb6e80ee822b001c054800100d6008c3fe8825149e044401a80a1022a206cb6e9355053621840258f1b02f10446003800100461ff4412806b022a00d40508007149e0444054802300021ff4412881b2a7603be077812b0c660302088c00100d6008c3fe8007104a044408ad53d1a29044601a800700020bdca9e953b02fd03be145808f17a9) (q (ReplayFast.packedGroup 6 0x1c60078027000600045e3961500bd00d6b6e805f00690136013800f000600d607b8bc6804f001c175845f0006000401a950306d600e401380c8806b001c1d0845f001e000c529802381ee0daa007c01f0006003c1f28007004611541774023800e003c1c587c9003e00043ce87ef000609e404d822325da03fc98286f500d60dfc07d83ef210a1b2c600400f8002007c00387c90f3a1fbc0018279001e00d404d84d106d6008c013803900da0bbc22d9444806b1f243ce87ef0dce09e43fe840f2d1601c41d08b4309364cd41fd9430801f000400f80070f921e743f7827908aa0044b5b82ef002a009401a85b7247a50f400782a7118500d60038001003e000c22a96b7001e17f47bb400fad6e00943ce809d001e26d2013c5fd01fd007e1768006800700040038027003e000c0b58163006a0c3c0b383dd00f21154b7496dd00220aec2198b510ba60f6c6bb88070f2a081c03a4035803e000c0b381630002009cb6e83d711c20f6c000801f00060f5c003838b070e51c40b58167004e01dc8e591d1087e438a001c027000e000c01a8063006a009c003827314a500d600f800100065ba401396dd000e2a8c02c8093021635dc359805f08aa5a9a001c003006a540a001c007004e007c02680012dba000c0038027003e013404f80012dba08c422a801101323e04230854302c205a402f947b0c7a07c46db8edd058902660038027003e01ac026809f08aa016c11880012dba0eb427880a30132017a051cdbb1b2e34646c3889b0f6a328a04fc0070f9e00043fe883f0742007c1fc8027009a5b74111809f03f6017c036804702ca5ae4b3b80b71102598411a409f874211542a196b902d23502026c00104f21f243ce8223009a026c3c292ed10060eb42208d272d6d01363e487fd009a20fa001c1fb00be000c0b0807b83524732026c7430f9e09e41fd807a808350f4183401f803e009c0038041009a51c41c38062809b0104013804d07ba0134020801f004e001c1c3837f00d61bd428e841d11a6023e76780651a2501360208027000e00041eb854100d61154b0a87bf0761010600f8027000e01340208063850a513a020c001004e013400f80410216024c04788030136001c13c81fb00c61f243ce96d12b1e50f421d8306809b007c0138007009a51c42238393136a4d5ca2780150fa20afa026c041003e026c013800704f200040fd809f0146200cb0a805f00d6088c25396cd01520ad444088170f0a4bb4b308d83015e1b9c31f866d009902a6232800d80da1bac00640a3804e028637a89b4813f09e43e4879d0fde2234447943d11861c0c382870b07f603cc2d6828308b602a2026c09f0c7a02aa020c01f004e001c020804d0d6e5f8429b8d38809b0104013804d000d023e40187a90f81018e02f96a708820de403190f905a64412026c45508c20aecb6896a7057234e43b5801504aa0a6c050805a8083007c02084ff28e1010600f809b004e001c000804100d6023cb0a84a72d9a0e4c2a1825b0002206c04e87372c2a08c440c827908aa4cd40ff801100b60adc05080a30bda0134b3b88950d9222c40ea818f0e39028e0b787372c4e0e342e68891115a15da050c17900be19046dd8db71946346461584e71709023e4da83ad26ae14dc5e74041804e001c00080412cae0e4c2a1825504b602843b5956508aa5ac404740a180824d9c000409fa52a488c16992c0811f05e402f808e813b200c13c87c908d211540ff870301e5010600f8027000226d41d687a90a6e5d5c0bd81752cde070c020408f8c820b1200fc0070f9e00043fe8027003e0e2c420838b2d5e221c1398a4a80f31f3c3fe838b10824f1cb57401f800e009c04e87cf00021ff413c89b50f52007c03c808f00e2126c39b81fe811f1f3c42196a9300d01e604e80b4803f001c013809d136a1f3c00087fd00f2023c2a1801f260e096c32e8aa902f102763e7839707cd023e05a800080f72eec207888d112650c203cc7cf03ba0e849d84027800e0b940134075a57e44041b89274807704d47e64027804e00eca8140718f9e09e441e86f08077001c01380350ab6001c16f80010ffa1f3c0138035108626d417582df05da227cb2987cf00021ff43a2827910fa294ca26846308b20a44010802500f2044c40b87770d7e360ca25863902d247248e9916f239a3fcc88b84210fbd00d600383a114a5009e0008007006a2a8c02c80272dd2024c22f810a804f000400380351546016422f848b0126200c01d832113760acc5a888a5002e009c39b88c3272a55e4b6480da80c7018c94d96ad2521018e1b28361256d016613c87fd0f9e2b545c08784806b001c00082b1006a117c034803b84f2026c11192ed05be26d44018375102e1fac3d380af1b060bac31f81790c0e19b201ac45f0936001c15880010ffa20fc13c82a505be26d4111806b102e1e146c180af0c7205a468a4023811e16c40644007814201d40008007006a0164031809f14a621f444f874500461ff43e18bbb00f6210c2bd803b019601c201dd6e92dba0274145803b30da011c164407b8002008c003803500b2018c04f807500f65b74a4188ff15820d5a03dd6dd0bfa56ec339884d107a00ec04e40758002001c01a805900c6027cb6e807500f5028601a80590002018cb6e8007013e01ea04ed6e9051635da03ac001000e) (ReplayFast.packedGroup 6 0x22604486f32aae0782045cd13011633ea051c19728461e82045c3cd01463064a008c9309aa02649c58d0d0e4e500464997130c82128403580e9078a022c32f8d010aa2158c5e48ca308ae016c29680a513921bf4b9d40a3813212fc66b898b03ae098c03483ff01f601ac0d88d0d01d20f140cf905907c20f94284845920ba133c02d409f820a600448e80e92ff102764fa85e2811b1b5c046409980d2341a04ac20507d5024e3438065033a247a048c57520090236393819f0aa24f84466407b8cbe355c1b68ec480f3081453e407790e22d6a034c72f00d2620448683cd00ee01e403486e52c6e1cbc9d1890d25fa227c0328d571d7a3b1443e84b880ef01e4032872f00d21b94b1b890d31024bf403b807b00862fbc5f9857527162ffc33c86cf025a2c9a03dc07900ca01a43729637121a3b1403b8079040a0194034890d25fa3b3c75e845b00b624ec367938b1d9101de03b807980d21cbc4869881079a024404680690dca58dc033872f2746243403d8acf00f101ee03d8091011a4bf46808cef10fa083444f8d9081231cbc034890d31020f3403486e52c6e342c046807b0e5e01a4372874f0c824bf408288ab281e340402d887d038a364437e94bc811b01a44868cfb00f61cbc03486e50e9e1904b1b890d3102128403583cd01170f146898d0b09aa60049fc407b80d21cbc9d18c9280f3227c1bd8a5280ef0194034872f274624346ab406983fa1cbc37195f900d101b6a7788d3300101a6034872f0dc61d4c13193b7097d01a603a806d00d101c636b88950fae4faa036c06525fa0f340368ebc80d333ec25092fd1a2601a40388cb480d3335c97e86a10dc658dc68583cd0e5e1d4c131874f0c821d040e9807719de132403c850f077e01a424540799102335c35080791a1a19fc4368585089d01e6343819f0362363c7f14077a5fa340437196371a16134c9ed806b1a1a04041e2819f029501d660c807380ca31b2038c3cd19f6340468986a100b60f1436b896080db021403284a11bda3964072847480d3041c56240638da206740ed405f96d2019456540599aaa01946484051976e01945d4404d9a9e0194645404397d601945d6404191c64714210916c80773eb456f8f2880733fbc8d982d522d500de6aa84e11d4100d60e7811a804f0674b1893e2803f157c2db401180ca13542678c86801f315469a94d91c99003609e81431f85001e0a0904c80073f1c7e883351f9100060038003001a00040ac838905ce0f7a000c0110002001c001800d0712181400783a307c6018c0ae83db03f50046003800d0006003c1c4803a801f003417280068003001c006800105ba5852006c007001e000c1d1801f00c600040088027006a01ccb528e2d03f6003422d89b5266e00dc0ab85ae806f263403d8754806b4d243e880732d4a0142013d3491c5a01cc01b815701a612741578537087626d4adc9336803f00440038003001e0e5400f89b5001b053c341845b029e1a0c13c8aef2cf20032008c007001e000c1d1803500c601ccb528011004e017c0fd4027800e003c00183a3006a018c03996a500220004586825303f6042c80b802724ba4a441b7929a806b00d444080070006003c1d18447056a000401c96dd002209e40fd805f1e021e743f786e7008610ec222928500820af2021c001001e00e4b6e800700060e540e440358002003c01c96dd000e000c1cf801100e609e4bd696b70ed61de402f809503f50046000800f008600e4b6e8007000600d4039845508c20044bd696b70fa2017c5e38c2b1b6e0134a3d81891b5101361fe85fd085e508c9d24043800e000c007803b88aa38b201cc00700060e5400f89b4806b001c001800f006e054401a403785d2150a01ac0070006003c00f89b508aa4b52013c2d70121007e0d2800f800e000c22c822705be540c007845f00d1003e52489b48007001c00f802705ce003c00183de804f001c00f806d001e000c00080272d4e116cb2094452c9e26ec4da4027800e0bac00f4023837252e200fc00f0006001c0008027003e0f8c0118aa309160dac02c80c92dd2024a011ca5304e6018a00fc027001e000c1f0801f004e000c01c83cc803f009c01a801f0006001c13c80010bfa53b433985490f4e4e9443482e51572008a01ac00705ca009c0078003000e09e400080c906d6540c3fe87cf1086088c2ad89b50f522a7455c4027801e000c22f83df0002001c001800f004e117c3598034804f000c007845f07be001c007845f08aa1bd43df89b4801f003c003802700060b941f2400f804e003c00183d30076010c00388852cd61ba400080fb0c0617f42da86bb0d8200da021c007004e00ec00082fb00d60dfc21b403b8002009c1e9803b000e003c00180710a82115402685fd008501c6b6e8bc70a820f6a026cb511eee0afa01dd725004e01ac003838b06fe0e1c001808d0076107428e88d307823012013c0070006003c013804d00ea01b40008071008e5114b96967708b6004415f87d1112a21b49d285b52d2a17f404587111ac101c60038003004e013403880752a060dac2d781ef20d501d603683972d72116ca228481136901c6003804d00da009c00780030002115415f87d103ca118402880bb288a02cc4da86e700320e4c44a8543272a22c4afb85e6809b009c007800100e20324b6e805f0099)))) (q (q (ReplayFast.packedGroup 6 0x4260008107896a01aa081ca4f18c6040c62a874909560f2c000410398c6315418480f388aa037e64180a98ece016a044c089276e037c05480f30112227c14380ff80ca362475240f380ca037c63640a98152037e5278088816b12d400040898e4a1d2439c8065011203cc36a8ecf01be040c07f8e85016a24d49a081c110ee1c341ff8a2b0d721b1440994590cf21fd43208a110a9e162475e961108c9040e06f808900ca39643a498490205037e079808900ca39640cd8ecf0daa04c439287390916041c07f8e85016a24d449b9341038221dc27283ff134626e43af87e3145610d440980c70802516420986790f2e08749ff8a11007e176406f8589092d041e044848b01e6019472c819b1d9e041c1ff93db0a0a26340d8811702ba2114265914d22c60d6c1aa91392282116454841078e920194081cea5095612fc00040ff80ca396407cd56700b503ce03a808981ee03cc22a87ff00b615a422a80f30ffe016c36a80892ace56f449a8e2713461bcc22f8d968113016c43b81c10daa09543928e4d1c2a30c4105889b01f2045c22f8d8701121bcc73089a72ebe29ecc0b40f99136385436a8739108a399c25d8f692a6629e453d8a7f13c224a4517861528b103ce07980f788be08c2079c4550ffe3154641805b188a318c255820b11362cda077c45f1855037e43b84e529d5036e256806a81b3033409340d5aea2169a049c0650125034e396875880ff009c03f40cb91420c1a064c0271a390306013823c817f128c21240b9859e3492059c8af106502beac58c2e815b56342f390fa812b12b400040919d060194670408b992a01946ac40738afe179c1b140698ebe3caa02fd14b25421a2495240598d9a1b4a01bca49023d009e28c8059006e01a4250802701024ce4048847714a6130403280a900e660e46ab402780b200dc44f80690942009ca00805f015a06ea02fc0590e821cc401b889f094201a4013940101161ebc52984c12a020194057805f0a2e20f40f58b6d15da0db454a408b894201a401b8059004e1b8c44f887d05b65404529873100d611ec07d808b14ee2b8c2318d4280bf227c0328b6b00be35440f58094815f1284034803700b2116c013c98b113e098c9db8287037602bc03283cd18da016c0138ec8815f11dc0328e5318d239fc76f8e9f0da2559c6bf93d8815b19fc37280df0c821cc4c4080650e82221c95793cf2ed20734260881f0ae618a43e686710c5e210c2cd931d2d82080c0cb80ad0e5608844a0903f13ee095ca108d52815b2fb46a8972f1d7d02a60328e58812b01947298bed1c563b7c08182051eae15c412b408b91be0f8202cc08b043e022c01b889f00d21cc4c4094692a025c4c040881f0cc6016467a8ccd014633cc67b8625048a02460c581ba80b3022cb8986630c8200dc44f9501103e02043989469310201a405681bb00b2304c6088c17182a1544a8386cf0e4e024202cc06901161cc4c409469010200dc44f9501103e5c4c33180ad03761904059805914a6130404a80a9015e34246758cff042a5b2a057c69f015d02a6674869f1dbd0256034808b0e626204a348081006e227ca80881f2e26198c05681bb0c8202cc02c8a53098221f437182db094201acbbd809514ee14b445f89c710b240fc05489bf035633040848d0880b33234603804d191e156402c40b399a2302c6678cd319aa1c9c36b85512a0e024604889f9101e1f8ca6688be815b503c0c580ac815f023467340ad99de335c6498c190d3e3432054cc87199230344df8cde811701ac28c808a8133191c685408b879a33ec04c80e900d200dc25f873116c602c4320940f0942024c054808b2f2614b44e697971989022e074850b01164bfc40f976f1a1502a601b84bf00d21cc45b18c92812315443938090812b0edc2454093878a2eba045c50b2bf501ee0de86d7040a1cac39e85c30aea5d6c38088d112ae567201bc519006d009e0e080e7004d01e6730956f1d4d01de07d8d6d00d500de03b8037008701947674037ae261904398807700d202a403d80433102198c48080372cce21b4a11818b00ae549445f88a5016900de3958065094201e40458c6b00b2395401b983881171cac03280931aae08141f58c671d3a185c72840798e56019425088a51bda03ac0568ec8808702a44c58263271601dc054807b015e0194250807900a22f645ff8043040a2d5a03cc077015201ec057898b04c601a4250845b00ca022c04a81a11c8201e4698409581ce019410e82a3012a2504a398d4e815f262c131806500d212846a8938b040a3b7c7298f57128240fc22d95211cfd01ee05480770e6251a41e684a100d25c4c032807b120102b60328093015a08746338eb9128a251c2e1896513e60612054c0a907fe12fa054c081079a02a403b9401036201a423b80651d92039c04094012e2619042508093043a25144a3896513e602bc05980b580ca396463681e31d4902ce22c80651cb231b475284311b4502be07394010e6201940348741114a084c07d8f070e3a17042f28c6d101e278c20040a980ee01a4480409580ca34ec04a8e7c8117019402c8bff1dbe01e474040779a2633ec04586e301024ce4398946900d202a46838c1919ae324c02d8d010cf602346778d0d114a21b403b40a980d2062c6838c1919ae324c680808d1a1902960cb94231a19) (q (ReplayFast.packedGroup 6 0x743b893ab0efe1dc40348117003a2074037853d0d021534b86802b01ea01ac2a080ac80df01a43bf8771023a045c4bd85c7003a00bc2a49667035e019c40e85970d021534b868123016e190427e802b01ea1e0c3bc81070496103435c86c7275601bc1e987ef112a14ec42c926d237602240624117803a00ac07a806b0ee204941e9812a80d3049c00e802b01ea01ac3b88069022e0494090812a822f01a4093801d005603d4035811d0a921dfc3c1802f0ee22074b3381170e6e0c240d7826500de048414d813909e204ba09cc0670e8615242a68681005e00ac10c87af291622c44bb85fe825f12f422a88a5029101be035801d0ee24eac2bf4069803a00ac07a806b023a019c3a1854d0efe1a040178771004a167cb708069026a04bc40e84bd114a1cdc2a1811700dd04d600e8771275504be00e802b01ea046c013826506c504ae14d811b025314fc5a641279226019c6c9887d023a1d0c340802f0056293c44f93c704322a2c50e986f06150496035801d0ee24eac571412187a600c206cc0d915b504762308114823701ac3bf802b15a243ec0348322822f019c2a4854d0631045656d806516e5044e2fe936e82170704aae410783a613e4125410396e203e60328ad881e733ec66b84a319dd03c67898f7281db0a04c1e40e38a76321206fccef0952335a04dc3b5241a47e41b391ee80d30e141c1809a80b301a402c8cda81b7104caac8a8880ef01dc67284d9192902260448c0b199254ac64b40c5818a2eba06cc00f172903160008bdd09562f9a024c0492a9902a664080891835029e63f8089183101f6373807c80f3199426d84df1c3501de27084db190d01a602c8cbb09be339202cc05909ae13946784059997a136c66340498ca6341a01fc2610a8500e601c803f1fd20b5c8bb40438106051a01fc03905a60b447fb4031824a2a8a007c461061200c401f81a1001e12f4098801f0e9209940d88107222d00fe2308049001e244c01881310612007c3a4826508aa00fc27881b10086446402d806b09ce03946558c5680870fd4184403f801e00c422a804912260c2402d803f18ae385c2718042801f118403480592e4a003c22a8031061203c465580df18c501a602c97250612003c00f806908b635ac0548d4a80d30c2400780592e4a068400f872508aa01a407c96f51a9501a66138c1f0ece307202cc00f08c20c240d080310262007c3a4826503623ce479b8131003e1d2403b806b01ca12d4829800101b25b6c2ce85f12915003e23080592e4a00c418480491c9a003c26c8b1880b300c4184804900b2294c26081f50087081436681bd0086506a02cc461061201240188e4d001e1154598400f9ce60814366801f18aa003c0de804380862e12024c01f1a69010e0ce894f12a21d7c9a087a28063010c0188749097a00040838bdc8087010c0858030808711843a48031097a000422a891300b6007c69a8309036200fc62b8a3d2c96385c1eb806b08be32ac37a834319b100fe00f8d35040a548462a83f5129e57243f18e652b8e1002018c03f00620c2452984c1008639347b7886e808700fc00f8d4a807f1184018889f28da0c2452984c107ea016c01f81c501b608ba01fc01f1a6a56f461240318062393475b8461003e352c1848c631ede11542fd805a80630c24392803f006239cc0d096f511b22502018c461007e1c940188da501e500c63a480950062315201fc01f1a6a35ac230801f184a55bc58c403189c2226c10586cd0cf21c9439c819d29b206f45c2894f12a257243af87e313c24d0402480c7018a076c01f858f01da24444ec84010f2e155a009c0130112010a00fc0130112019408b93b71d9d004e009808902060ffc0184013814e004c04480650499004e0048013014e232c081808900f21d240328ea516e22dcc48d8213114a007c6f688e91cb21934034811480270224053811b00ca0164a7d8a290fc627bc51389f70ca6045c03c811d01c638bc00989810202044a071c08900ca029c08d805929f628a44f787e300f2047475d8a33124e038c2318d9e823b039c2e980650d3639442aa8ac7145a4b6c42c880f0dfa2304250889c8237029c00480890e920194bfa954d145237b43af81151cb1045e08180890061029e4658089014e604a08ac1a10221029e03c808902061d24018850308c6116c4be91e11c5a01946f684cb108a122c02d81fb07ba0a841da924480630194752401f8af61cdc32c930727a6048408e86850062029c00f411380ca3b0c00494771d75040e3a4808908ce12fc21e800081c70ef4071403589fa00d207fc4b51c990226230807880fb21fca284079822a040c3a4808900f209b408b811300fa03fa08bc1150e92022403c828e822b040c089819b0e92022403c8117022a0daa08bc11302061d24044807904da1c94032898d06d63a9410584ab0d5e11640fd411380f201d2081c0651cb201e6527874900f212f4000810700f21154081808917ba608418481b1033a13cc10984bd114a1264035822301ca263c2048019185234bc2a0831a80f3040c03c819b08aa0224089811581f2044403540f98daa25149a080f8822736245f340798112040c22a8bdd00b6117c73986d50e4a361c04194490ec6137432a864d1cca385403c85971ccd025618f8094822312d46b9410398aa040c085c749097a) (ReplayFast.packedGroup 6 0x3ec39b801b006a011c0e78297149e01ac18f8027116a17c44d0883f047e1f0c4448a3b019b328c2308073803e36346dc80731b2902b625e853d00be01e414b8b6e813712f402f823101f614f403c829700d62064071407980365b6c0d180cf006a08c43ba83c9002a033408f405f8a7612f4035831f00f24d54b0a934526ae5efc479895b0d3a1dbc00c8309081602b402f8053006e34dc20c832d187101e625e853d013601e2066ca91020e0afa04dc06b06c6173c27e974280f314f45eb405985722dec02c809b003e01e4712404f9852013c1e49517035a033437b401d803a065201ac01d006903ae00e84d0817b007405e40e9803a4cd206cc01d1571035600e810e818b0074b5040c1803a549a05bc01d102d02be00e938e815700749764055896a0222007cd5100ca3232005c45f0156003ca2f97bf0d3a015400782972f7e14ec055945f001601ac18480ad097a256a056c0ad187200fc3448c3a815b0cbc19d8924815723b400740a9865e0cec7e54055801e23b4665800f001601ac02a84bd0a76115422f933d12b60a5c02980371a6e1064699928880ab12f400780550a7a002c03580a901fa5c6c29d882281532f8c36f8b1e80a74a3c85d832d24dd00de4db913e801f332c25e800e805b10548e0400f805a003c62f8455080900b6007802d08aa1df2016c00b00d604a4571400f801e002c035853b0a7a3212007c00f0a5e00dc016853d0a76002c0358f9b2052033c0d196db269a03ec62f8ca901fa014c05480f7043102a669380fb11761dd429e853b004e1c7422f86bb111e115430382bf075e055408c80ab1ec100b629d802c806f14f429d800b006e01aa03bcf7515be3c22016c00b00d614f41b1400f801614f40168735117e3d8c29d800e805b00b423081b0805b002c29d853d00d600b439a88bf006f07447b1402d88aa01ac29d852f14a614f40078f63117e1c2c184802d006e0922016c5ef034201da007c1d100d5002e230869708aa117c005800f0a7a01ac18f88b9097a100c203802719c6585429781e68017117c20184bd08aa101c25e800f004e3acc056806b001e585401680eb149e1d1c18f88bd116a009c02d83e900e602a46dc819b0502449c7bc800b20fd01ce013956f18fd00b60138d10801f2e3400e800f097a100c22a84070a7a01ac18f88b9003600b440197430bce209400b80350a5e01da016c0af00e6003c25e840308aa101c45c846100d60c7c22a853d036214ec297845f1a7e00b454b8a531946106420b805900ee4494118810c815f01cc184800f097a100c22a84070a7a01ac18f88b901f63484297845f14a6118403b823100b23064651819f050244aa03bccef00ee079a039c461117a22e405784bd0a7a32cc658806b0a7601ca007c45500b622f445c800f015e02b425e840308aa101c29e806b063e14bc00f800f00d6294c06083e92b7a02dcac18197271a3092060c01f1d6e17ec0f340b7803e082c1f482252b0625040df8d6a815f1e04be840ad9632341c035831f117212f401384a11dc23aa4007801f2b7a357463a81c509b229cc9c6409d88da26f204cc027179902569198347211d00fe930909e805f007403e8816805b02bcac9921680530b3c7fe401b81f22dc4017802700d609ec13b801b005209f429d852f14a600b469f92352436329c07a8603007e2afc5929667001d00fe13d8279012900b601784bd00d60c7c013802d003600fc23081ad172211545619423001d00fe1f48b5e805f00fc044853500d609ec13b958d06721dcc017810915b100fe01f827b04fa12545af403f811201ac13d827704fa12a401f8099013a426490c833508d61dcc000802f803600a4017409d8132022403584a904ee00b400d846f243e150420a8001036a454a04cc08900d612a413d8277005a006c13e926b23fa105489e8541036a000201fc06b04f609dc00d80292b1a03d40358089095200fc0004095ad3a04641d340898112026462a80951a6a01a4737802700d60964283874d1c9a335c0d88865095a445a04cc0951a6a01a4a008e6e812b02240378e7300d239bc66b8205012a31540de809917ba02b4396809d1cc25e0497e8e670d4a399204ec0ad00d239bc05b8197053a5b043d5854f19ae518c32086d90e5a23bc0358205012a315404c8bdd01ca06f401385870dae02140628e672c6e399407d80d50182146c7e383b3069602740a640c5820a27b4ba440b780d239bc05686d919ae081404a8c5501322f7405b8df91cca4bf4b1b8e611232399a05bc1bd00d239bc4a08945207e4d04116952d125a0404733930b1cc102b666b806b040a025462a809917ba03946558e6a8133335c03580691cde1cec13084e91cd62194acc8e610da239942a880eb14d9025603496351cdd01be0348e6f19ae0194b888e5880d302240348e4d00d61d2404a8cd680d301bc72c982100d1022672c806f80ca335a034c00f19ad019e452983a80872464680403180d603a464981bd041a342c04c8a8d020a54b4354895112a6269c49180432e66328c662972508a201dc02d899119ad00be30d80f480571cc4bc0401d822a00742a4966701b1007600e80670cc65c4a012c19f03b1007608a85492cce049c00e803112f6036200ec01d005603d42a6877f0d0200bc3b8802500d201bcb7081352e1a12f440e811a80df))) (q (ReplayFast.packedGroup 6 0x8e22f804e8027023c0118cfb1cb200ac752889b004a1c940098d570f6a369402d845b18d900ae0118e5919f6023c452802f00b621dc01580131aae08140e292dd09ce253c4a8875f134e010c76486cd121e57347ab40438e6a508c43681971186128452d402f8056008c67d845b0026355c6368cfb0daa1c9472c819b00d612d45a34023811e008c472805e8047023c4728023015900ae0188025815a017c011c023011e009467d82290262009c058864100563b0432d8ec500da2504502802f0132230445285f51d4a01acb818aa70e520162017d2fd1d7a00bc4368058805f216467d87290d9e1a3c0d08088805704c4011822901621904398808f004a33ec102802701ce1cac017885910da016433c8043101e231444b85831d8a197c0158ebc8087039c320831d0d165e1c762402f826208a40588cfb040a009c460880f063a3b1432f8cfb01ce3af402b80590057548c0444025845204c403284d51316015c13180590056341c012808880575c4c320806525fa196c6808d0b020a600448e954f0ec90096b8986410e62019401380251a020b642a8872700ca19ec67788a51186231442c880f158e2814505903f13e64b7437e85de804b5c4c32084d500ca197c685809f00d5008e08180270e82018c032873100865c4c02b80750c820164012807125fa00ac6838d0b0e4e170c044819f00f627c42f2880f118a230438988a310b2008c017407b8da201949a081b72aee328c22c805a80e30094047806300ae0164032804300ea324c68080711a0e1a4c044407180ca3404b89864100ae009c32d8d0b0aea022402c867900ea1b440328131033e06c4318807f077e14a429583bb00b50096047806300ae0164032804300ea1b44b8986410e6204c4013807111862164044819f00f634043508693004a341c49a89372682196c4fb87e31396342c035868f0aea024c25786ef064e187a03dc06300ca010c03a80270e6201c4461808910b2015c02c97130c824bf40158d071a161c9c30e85c32972281450786ab13ee240c3108133004901c6098807125fa020a038c0dd00ae01d40328131004e3404350807b00e2020e04e806a80e322c403288a519de2284451810300ae0164b8986410dc6009c32d881b0bea02ac68580e900d601c444a8093094a065c3f383e515d501ee03281310d423404452805900ea230404481b101e61a4c0cf8fe11a0e168499894c880c7355c031940118d9018e3718cfb00f61ca433c808f0e7a1b440ce80851d7a4bf4760802b1d8a191c2e180830fda116402d88770382021c9a089651252018ca6380c6810f039c013894513e237e42f2820b101e3a9439894e08107191c67d819d026223fc04181b71242478cb1c4085833a1b8c3948587010a3b14b1b8ec10a66039c473865109861bf44f885e0810b02140ce86d10cf2192c2ba807f00b622040388859141101fe39e887703824b64496407b80b2015ea31872d004e508c43696670132230402b88a30bea1584a92405f806202b402f83cd00f602046ab407b80ca0204649405f811e0f34371866b00be016433c822926721cc4b8980750b72198c044807f00ca3dbc75e8ec11d8a233c03d407f9a0e0234680405f80fe01aa02ccd0d00ca3b22021d401192500c605680870062087c021805f00b21cc407d802700d60274835805f0112066c82d80cd0361021e018805500d5017e12f806b00aa03ec04e802720d5016610f804301f601ac04e8031004e320c5d28c7500be0c243988059184a09643a694cf18c631ccbac84ad17a1016663a806b040a016463b802b18e60fd4473405f98ea2e94035872d0a0e518c12c8641184a016463b978118e6035481f952100b6114461580bb01a6021c02f8fc681ab03540354059878e0c741b68105123a0d149fb40438062087c02c8c0529ca09645dc820525fa2fdc5ba8bfd0aea24345d286d7008601ac04484b501c608843768455025a016a071cba517ee1b5cbd440598e5e524432094e504b22dd497e890d006201ac0728059190630946398c7700da035648e8bc901dd016601892fd16ea539412c872f2922190403580e5008601640428089096a11d202cc06b1db6356c76a806d01122504088404383360222018c21f1a261b8c5d780272c6a1cc44c5897b2e26306464980890c82010c68380590056342c018806d19de281498f982110b21874184405981f601ac683808918321a84680845f00b215043ab851b1a19010e4bd8c932c6a30645ba92fd0086342a066c6d911de150428d40ad80d6022468884b5000223f429788fd00d6022468884b514a6000425e804f08ba1144107409b895e14b203cc35b030101ce67683e919c1017e140808880b31bd4027c4bd0a7a14ec027802700d60c7c25e845508c200d402c8db71856016c65195bd1b2d016629e84bd00d60c7c140805b0a5e294c8b885fb1ad6136475b404f80d6585414b895b1045011e0029178806b14ec25e805f00161cdc01a853d00f20a5c527801b00d60c7c0138455008e14bc0e78405017a013c02c88b9062a180c18480ed004e033202cc5312436172c20a8058808f006c29e8015031a14bc06a403580d60c7c25e853d149e017c04d853b003600d40238015052e115423096b70072009c0398ca2813714ec05684bd0a7a017c03c84fd074e048c1d4809b0462) (q (ReplayFast.packedGroup 6 0xa66d0806519410056b6d806708f611fc2428034801f00bc6d04003801e000c02e833b005247b2007d1f7245e0b3c8034003a10e41e41678002801b003c00680152e4a117c1ef4015802a237c0064015801a003c1f0400d807e01ac371887d2cc2032400d80270e8a227c398898b14a6540cb8980c510ce29dc05581130f9a005404b800d0066129c1a183491ee9005605089b508b2118c6978015003200c403486c904720752007c6e30cd6032442c87312e22015cb898081267216e43319503103e294c260800f00ca00da007c0890086016401589bf033e323c312800e8087013467f89bf182100fe0138668806f355c015829f00b100c601e80311e320cac78a4031866e0cb47d04017802e54ec01f40179e86005c0448af3097e017c79b847f084200147b688b91ec9005e7a18031002e3d6401e833d006e3d4200bc0171eb100c6018803f86e600147b2403781f617f433f93a50ba61c5438987110e0a5ba4067838506a20dfca018ef91ec23d7c7a18f6b008a3d22019c4a71e2a0cf478440319eca3d0c1a58f58802f0cc47a1400d9376005cabc4007800e0a5400680751fad001e0218006805f007c64e400d801a2e2c14a402591da23cc17c82df012622e403f82c32b0a012c01980171796561c3d688b31176023c01780252296490c138803114be11ec947929f085a060c0464031806223ca012c8f3004a00c6018845926f500963d6958717965614019804b11e60b0c03f88b901260b7c17c88ed116622ec047802f007e009401b403f80c22f2c45c87ad2b0e5614019804b11e60b0c03f809305be0be447688b31176023c017804928be009401f85dd040d009604987ad04ee0092030c7ad2b0e2f2cac28033009623cc161807f1172024c16f82f911da22cc45d808f005e09dc81380a900c20094809402fa8be022413b802f08f601b403c8347004a025203cd03d01323f9a036d45f005e11ec13b806d00f204fc043809b06b602745189399130a14a41e8409d811202648b2409b811244dc04cc529014501e686690cf212a43443c685930f6e0d6c2b2406d813201e438e802580da009203cc3471e4a3c8478680791e3902661a38f1f1e1e3c8c03c8f26811f22ec45988ed11e6024c45c807f2b0a005c04480270f5a09dc42c83f100620c94a30934d0eea0a4c32b8c3f01d6116404740959dea3bdc38e408f805602b402d81c130c652e440940619dfe3bf438e403f9f4e3e9201bcfa91f561c72018c8ed11e60be416f88b905865614025803328be2f2c01780490062498401b833b012a1e4c2ee92650dfe404a01bc8b928be2f2c02492610a8a09d447982f905be0b0cac2804b00660224ac3803724ce409c92192a30306030c2c980610f6e1e3404688fb01c20fb4518830d143100be0178347065a023c09f901a805f00bc8528fd1219e425486883530b261e343db8564805f0cbc04a803f21463f240c08a35005d01b6406934d00da2a62049c46311e500365c5800c811f0cb49309287247600bc80d408d91e60b0cac2804b28be2f2c02490272542490c951806128ba1e342c980e080ff1c2ca2f88f32b0e2164b7c846308be12fc109807e810f40f496692cf005e495a042c86b10ce22ec459804915c63c5478b801b010a2024074962d042e035c0094085aa06004a024d45f215e42d43c9958500963f2cac39059006623cc161808905f20b7c85990910b2601840248a43148e275c485982c8107294c009407f894201fc015805919f6214c6ab407f80ca0154649407d8fe2225203dc0af305d01d609e81371f95010e09d8042800f41440a2800680e3515c42881930332091a020c04122864482037c6b111722252004c06500123b1a036c0af08e501a62fc937280bf3d0c79b84151ea9017602e9203069a428a02ec3350676421a02ac05d08b6015402f84c700ca0224015869f014a4112031c027114d017e02f845b00bb017402d405f80be0194677405f80ba016ca07802480bb01ac291828d00ba294c23c80cb003601a4a81842b037621f444f86eb00aa022426680650942018c02f83b70896026c68589cf106220dc0608a2f016e598444a93f30fd2341c9cf8d0080d31284044828d099a148c01580690d1a4d044e5852d076e017c01240698856018c0dd802480c70194686405faef6122a02ec05d00ab009c47b4053a81e06ea024c7890f6e0b3c3ee40439716414409990b0806b02cc10b4031a4b6014c19d90a8805f1e342c980b8805700bc612802b190601d482480a6805f00ac641806f005e016c4958c6d00d6244cb928a5318c6311426084a907d235c2017c02b19064f1c03a402b9196004e0098461004b009466b80130062115402d80251832070401583090e421b3468988770e921ce40cf8035097a00bc0008c9309ce036c9e84035833e070433c887715ae01ac67780df07d2136c44d899112d200044d289ab134e217442d800b133626c43f183cf120a29ec2e9842308e21a640ef88d505120c442c587bb0c1500be3a38c19033e115402d81c10e421b3456c84f3042612f43ff95b904462ebcc0584092afe042c4ae81911a024d0442c807d1456230405580488057009400980310056324c3a4806b3042037c22f8035000100ae01280130062115402d80691a2601ac559982119dd00960358055002600c43a480010026) (ReplayFast.packedGroup 5 0x9800d00d6001404180132e2213d40018001000e33bc07f806a800f000c000806b095212b466b40058006000404480b5095e33ea001c013002a000c5c6889f00220054001806b004a4fcc005400380d6004400a8025000e12fc0048089004e000c04193b7002e099c23c8004800f0054003947113a6292a003c4bf002a1ea43a2801b0a16143423e8007090600fc03d40078e8a22e444f80152af20064007903b0436012c3d4953b0022006c53b80c11e36001c00e8068801f5c1c0078479149500160028036802314ec00984bf281e00541788010803b1af403740158026294c2978015002f000c25f805303610056035801514a614bc00180090112009c25f93b708f200bc13388b9008100560358a530a5e227c36d83e1000600240448027097e122423c805304ce06c40028041117200b2008c00308c9003eb83987311b900260048023097d002623d80828007116c00a800f0086118c375808930a61f649ca980b08fe11e40108019038e1574ba0886d1172013c00b806b0012223c1008b6701e20044bae8d170502000c0b6804680130224013825d0a62172c62f80110ba601140d08008802b00540078043049e01c200ac4630086003c00a845b002f013c45c9853272a11fc1f28c2904b90056ba0801908b64e52007c043012601ac0078461004e005425f8269276e004a00ac0431172118c230800f07ca0d8c02188b908c6118400783e5003a0054021846308c2003c1f2888f0071005600b8043117222ec2318461001e0f9400d8027190a3e6c00a80c503f500760e89402802f118c230800f07ca010c00b88b900ee00ec1a683410109003e009804310ce21ac436888f1116116c230885908c61bac00d80890e8a540c52980c501b209cc0198517003a065ca2a81f30052003c00f8cef167e402c0188058803f0224013809100c601cc150802a801f009c032801f001e00d4015d00b23e100a60138029003e00aa019c8b3117222ec00d847d08f601ac47983dd04ba486c019871d231603440e581c7017a1742019c25d011200f457985cb082a00ca021c04308c6013c22d821b00fa21f4009401180aa0044045404599fa33742738c888087118c02788ff0086116c044806b0502118c027801300b61574a81977b04e60f74b10848a8087118c02784be807f22f49c04037a382447420c91e880070a0400140358112009c31140339efe0cbc7ba402f84ce3212007c00f0d2a007c017403181121284213899f2af5001e0bc800700a201545f8402f99ba0a8465f402d8b3a00b4023402b8112009c0148c99193a326c64f8721017d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39955 : (runProg 6 (evenMask 217) (s39955,get4 s39955 0) p39955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2713 113),Z6784,(R u1 Z3 1)⟩,⟨Z613,Z3690,Z7417,Z613⟩,⟨Z1292,(R (R Z4894 u56 56) u120 120),Z1292,Z1292⟩,⟨Z1987,(R Z5493 u86 86),Z1987,Z1987⟩⟩,⟨⟨Z152,(R u124 (R u107 Z3035 107) 124),Z6937,Z152⟩,⟨Z894,Z3886,Z7608,Z894⟩,⟨Z1498,Z5050,Z1498,Z1498⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5666,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z300,Z3328,Z7138,Z300⟩,⟨Z1034,Z4296,Z1034,Z1034⟩,⟨Z1608,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1608,Z1608⟩,⟨(R u45 Z2312 45),Z5996,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z406,Z3536,(R Z7308 u16 16),Z406⟩,⟨Z1176,Z4632,Z1176,Z1176⟩,⟨(R u107 Z1827 107),(R Z5343 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z6336,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2801,Z6821,(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z3739,Z7454,(R Z694 u16 16)⟩,⟨Z1327,Z4929,Z1327,Z1327⟩,⟨Z2018,Z5534,Z2018,Z2018⟩⟩,⟨⟨Z178,(R u126 (R u109 Z3137 109) 126),Z6965,Z178⟩,⟨Z941,(R Z4052 u78 78),Z7669,Z941⟩,⟨Z1519,(R Z5083 u78 78),Z1519,Z1519⟩,⟨(R u43 Z2213 43),Z5711,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z344,Z3394,(R Z7186 u16 16),Z344⟩,⟨(R Z1090 u86 86),Z4376,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1624,(R Z5216 u86 86),Z1624,Z1624⟩,⟨(R u45 Z2330 45),Z6074,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z478,Z3570,(R Z7327 u16 16),Z478⟩,⟨Z1192,(R Z4736 u86 86),Z1192,Z1192⟩,⟨Z1870,Z5377,Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z6458,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2835 u120 120),Z6863,(R u1 Z43 1)⟩,⟨Z764,Z3793,Z7507,Z764⟩,⟨(R u92 Z1391 92),(R Z4966 u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2049,(R Z5588 u90 90),Z2049,Z2049⟩⟩,⟨⟨(R u1 Z195 1),(R (R u126 Z3206 126) u128 128),Z7003,(R u1 Z195 1)⟩,⟨Z988,(R (R Z4140 u78 78) u90 90),Z7782,Z988⟩,⟨Z1572,(R Z5109 u78 78),Z1572,Z1572⟩,⟨(R u107 Z2235 107),(R (R Z5764 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z366,Z3451,Z7224,Z366⟩,⟨Z1108,(R Z4468 u90 90),Z1108,Z1108⟩,⟨(R u92 Z1668 92),(R (R Z5254 u56 56) u120 120),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6233 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u43 Z522 43),Z3609,(R Z7349 u16 16),(R u43 Z522 43)⟩,⟨Z1212,Z4788,Z1212,Z1212⟩,⟨Z1890,(R Z5423 u86 86),Z1890,Z1890⟩,⟨Z2600,Z6592,Z2600,Z2600⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2968 u60 60) u62 62),Z6913,(R u1 Z91 1)⟩,⟨Z823,Z3830,Z7571,Z823⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5001,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2082,(R (R (R Z5621 u56 56) u90 90) u120 120),Z2082,Z2082⟩⟩,⟨⟨Z251,(R Z3262 u128 128),(R Z7057 u16 16),Z251⟩,⟨Z1018,(R Z4194 u86 86),Z1018,Z1018⟩,⟨Z1588,(R Z5133 u78 78),Z1588,Z1588⟩,⟨(R u107 Z2273 107),(R (R Z5828 u56 56) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z390,Z3495,Z7268,Z390⟩,⟨Z1156,(R (R Z4539 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1771,Z5298,Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z6270 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3649,(R Z7380 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1251 u86 86) u120 120),Z4839,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1965,(R Z5453 u86 86),Z1965,Z1965⟩,⟨(R (R Z2653 u56 56) u60 60),Z6755,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2720 113),Z6794,(R u1 Z8 1)⟩,⟨(R u45 Z627 45),Z3710,Z7423,(R u45 Z627 45)⟩,⟨(R Z1304 u90 90),(R (R Z4906 u78 78) u86 86),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1991,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1991,Z1991⟩⟩,⟨⟨Z161,(R u107 Z3045 107),Z6942,Z161⟩,⟨Z900,Z3976,Z7628,Z900⟩,⟨Z1503,(R Z5063 u78 78),Z1503,Z1503⟩,⟨Z2175,Z5679,Z2175,Z2175⟩⟩,⟨⟨Z320,Z3353,Z7142,Z320⟩,⟨Z1044,(R (R Z4318 u86 86) u90 90),Z1044,Z1044⟩,⟨Z1612,(R Z5172 u78 78),Z1612,Z1612⟩,⟨(R u109 Z2316 109),Z6042,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3547,(R Z7313 u16 16),(R u65 Z434 65)⟩,⟨Z1180,(R (R Z4678 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1838,Z5352,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2809 u56 56),Z6826,(R u65 Z29 65)⟩,⟨Z724,Z3759,Z7458,Z724⟩,⟨(R Z1333 u28 28),Z4946,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2028,Z5541,Z2028,Z2028⟩⟩,⟨⟨Z183,(R u109 Z3145 109),Z6971,Z183⟩,⟨Z959,(R Z4064 u86 86),Z7700,Z959⟩,⟨Z1524,(R (R Z5090 u78 78) u86 86),Z1524,Z1524⟩,⟨(R u43 Z2222 43),(R (R Z5728 u56 56) u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z349,Z3401,Z7193,Z349⟩,⟨Z1096,(R (R Z4406 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u64 Z1634 64),Z5225,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 Z2336 45),Z6086,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z489,Z3577,(R Z7332 u16 16),Z489⟩,⟨Z1196,(R Z4751 u78 78),Z1196,Z1196⟩,⟨Z1877,(R (R Z5386 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2555 113),Z6474,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2839,Z6872,(R u65 Z63 65)⟩,⟨Z774,Z3800,Z7517,Z774⟩,⟨Z1397,(R Z4981 u90 90),Z1397,Z1397⟩,⟨Z2054,(R Z5597 u90 90),Z2054,Z2054⟩⟩,⟨⟨(R u1 Z206 1),(R (R u126 Z3210 126) u128 128),Z7007,(R u1 Z206 1)⟩,⟨Z993,(R Z4152 u78 78),Z7788,Z993⟩,⟨Z1576,(R (R Z5115 u78 78) u90 90),Z1576,Z1576⟩,⟨(R u107 Z2241 107),(R (R Z5775 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z377 u16 16),Z3456,Z7232,(R Z377 u16 16)⟩,⟨Z1112,(R (R Z4498 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5263,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R Z6238 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u107 Z545 107),Z3615,(R Z7363 u16 16),(R u107 Z545 107)⟩,⟨Z1222,(R (R Z4800 u86 86) u90 90),Z1222,Z1222⟩,⟨(R u109 Z1918 109),(R (R Z5434 u86 86) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z6718,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z2978 126),(R Z6920 u16 16),(R u65 Z115 65)⟩,⟨(R Z827 u78 78),Z3849,Z7576,(R Z827 u78 78)⟩,⟨Z1467,Z5013,Z1467,Z1467⟩,⟨Z2090,(R Z5638 u90 90),Z2090,Z2090⟩⟩,⟨⟨Z263,(R u64 (R (R (R Z3286 u56 56) u60 60) u62 62) 64),(R Z7065 u16 16),Z263⟩,⟨Z1022,Z4206,Z1022,Z1022⟩,⟨Z1592,(R Z5140 u78 78),Z1592,Z1592⟩,⟨(R u107 Z2277 107),(R (R Z5843 u56 56) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z394,Z3501,(R Z7294 u16 16),Z394⟩,⟨Z1160,Z4558,Z1160,Z1160⟩,⟨Z1778,Z5306,Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R Z6281 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z596,Z3656,(R Z7393 u16 16),Z596⟩,⟨Z1255,Z4858,Z1255,Z1255⟩,⟨Z1972,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1972,Z1972⟩,⟨(R u124 Z2668 124),(R Z6764 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2755 u56 56) u62 62),Z6801,(R u1 Z16 1)⟩,⟨(R u109 Z659 109),Z3716,Z7429,(R u109 Z659 109)⟩,⟨Z1313,(R Z4912 u78 78),Z1313,Z1313⟩,⟨Z1995,(R Z5510 u90 90),Z1995,Z1995⟩⟩,⟨⟨Z165,(R u124 (R u92 Z3094 92) 124),Z6947,Z165⟩,⟨Z907,Z4004,Z7652,Z907⟩,⟨Z1509,(R Z5067 u78 78),Z1509,Z1509⟩,⟨Z2199,Z5693,Z2199,Z2199⟩⟩,⟨⟨Z331,Z3375,(R Z7175 u16 16),Z331⟩,⟨Z1051,(R Z4326 u86 86),Z1051,Z1051⟩,⟨Z1616,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1616,Z1616⟩,⟨(R u109 Z2322 109),Z6050,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3557,(R Z7317 u16 16),(R u65 Z446 65)⟩,⟨Z1184,(R (R Z4694 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1852,Z5362,Z1852,Z1852⟩,⟨(R u49 Z2527 49),Z6418,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2827,Z6849,(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z3763,Z7483,(R Z748 u16 16)⟩,⟨(R Z1381 u28 28),(R Z4954 u86 86),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2035,Z5546,Z2035,Z2035⟩⟩,⟨⟨Z187,(R u126 Z3189 126),Z6976,Z187⟩,⟨Z969,Z4092,Z7770,Z969⟩,⟨Z1531,(R (R Z5096 u78 78) u86 86),Z1531,Z1531⟩,⟨(R u107 Z2226 107),Z5742,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z353,Z3417,Z7203,Z353⟩,⟨Z1100,(R Z4424 u90 90),Z1100,Z1100⟩,⟨Z1653,(R Z5237 u90 90),Z1653,Z1653⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6118,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3591,(R Z7337 u16 16),(R (R Z508 u78 78) u90 90)⟩,⟨Z1200,(R Z4767 u78 78),Z1200,Z1200⟩,⟨Z1882,Z5402,Z1882,Z1882⟩,⟨Z2575,Z6498,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2928 113),Z6895,(R u65 Z67 65)⟩,⟨Z809,Z3816,Z7534,Z809⟩,⟨(R u92 Z1444 92),(R Z4985 u90 90),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2062,(R Z5608 u90 90),Z2062,Z2062⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3218 64),Z7027,(R u65 Z227 65)⟩,⟨Z1001,(R Z4166 u78 78),Z1001,Z1001⟩,⟨Z1580,(R (R Z5119 u78 78) u90 90),Z1580,Z1580⟩,⟨(R u43 Z2246 43),Z5790,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z381,Z3463,Z7246,Z381⟩,⟨Z1148,Z4512,Z1148,Z1148⟩,⟨Z1742,Z5269,Z1742,Z1742⟩,⟨Z2483,(R Z6246 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u107 Z556 107),Z3619,(R Z7367 u16 16),(R u107 Z556 107)⟩,⟨(R Z1226 u56 56),(R Z4812 u86 86),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1939,(R (R Z5438 u86 86) u90 90),Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z6727,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2989 126),(R Z6927 u16 16),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3868,Z7585,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1487,Z5023,Z1487,Z1487⟩,⟨(R Z2098 u120 120),(R Z5646 u90 90),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z277,Z3319,Z7090,Z277⟩,⟨(R u92 Z1026 92),Z4224,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1600,(R Z5147 u78 78),Z1600,Z1600⟩,⟨(R u45 Z2300 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z398,Z3510,(R Z7299 u16 16),Z398⟩,⟨Z1164,(R (R Z4574 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1782,Z5328,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6298,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3674,Z7400,(R u92 Z603 92)⟩,⟨Z1261,(R (R Z4864 u56 56) u120 120),Z1261,Z1261⟩,⟨Z1979,(R Z5475 u86 86),Z1979,Z1979⟩,⟨Z2681,(R Z6768 u16 16),Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2768 126),Z6812,(R u65 Z21 65)⟩,⟨(R Z665 u78 78),Z3724,Z7435,(R Z665 u78 78)⟩,⟨Z1317,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1317,Z1317⟩,⟨Z2006,Z5526,Z2006,Z2006⟩⟩,⟨⟨Z173,(R u45 Z3119 45),Z6960,Z173⟩,⟨(R (R Z931 u86 86) u90 90),Z4032,Z7656,(R (R Z931 u86 86) u90 90)⟩,⟨Z1515,(R Z5076 u78 78),Z1515,Z1515⟩,⟨Z2204,Z5701,Z2204,Z2204⟩⟩,⟨⟨Z336,Z3388,(R Z7180 u16 16),Z336⟩,⟨Z1067,(R (R (R Z4356 u56 56) u86 86) u120 120),Z1067,Z1067⟩,⟨Z1620,(R (R Z5204 u56 56) u120 120),Z1620,Z1620⟩,⟨(R u109 Z2326 109),Z6066,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z463,Z3563,(R Z7323 u16 16),Z463⟩,⟨Z1188,Z4708,Z1188,Z1188⟩,⟨Z1862,Z5372,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2831,Z6853,(R u1 Z38 1)⟩,⟨Z753,Z3769,Z7493,Z753⟩,⟨(R u92 Z1387 92),(R Z4960 u86 86),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2044,(R (R Z5577 u56 56) u120 120),Z2044,Z2044⟩⟩,⟨⟨Z191,(R u126 Z3202 126),Z6983,Z191⟩,⟨Z983,Z4120,Z7776,Z983⟩,⟨(R Z1541 u62 62),(R (R Z5102 u78 78) u90 90),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2230 107),Z5754,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z359,Z3434,Z7212,Z359⟩,⟨Z1104,(R (R (R Z4453 u56 56) u90 90) u120 120),Z1104,Z1104⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6172 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z512,Z3598,(R Z7341 u16 16),Z512⟩,⟨Z1204,(R (R Z4780 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1886,Z5411,Z1886,Z1886⟩,⟨(R u49 Z2586 49),Z6585,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2946,Z6905,(R u65 Z71 65)⟩,⟨Z813,Z3821,Z7543,Z813⟩,⟨(R u124 (R u92 Z1448 92) 124),Z4993,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨Z2076,(R (R (R Z5613 u56 56) u90 90) u120 120),Z2076,Z2076⟩⟩,⟨⟨(R u65 Z237 65),Z3255,(R Z7053 u16 16),(R u65 Z237 65)⟩,⟨(R Z1011 u28 28),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1584,(R (R Z5126 u78 78) u90 90),Z1584,Z1584⟩,⟨(R u107 Z2269 107),(R (R Z5807 u56 56) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z385,Z3488,Z7261,Z385⟩,⟨Z1152,Z4532,Z1152,Z1152⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6258 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3635,(R Z7374 u16 16),(R (R Z586 u16 16) u28 28)⟩,⟨Z1244,(R Z4828 u90 90),Z1244,Z1244⟩,⟨Z1956,(R Z5446 u86 86),Z1956,Z1956⟩,⟨(R (R Z2649 u56 56) u60 60),Z6739,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u43 Z3019 43),Z6932,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3882,Z7600,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1493,Z5042,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5659 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R Z296 u86 86),Z3324,Z7109,(R Z296 u86 86)⟩,⟨(R u92 Z1030 92),(R (R Z4240 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1604,(R Z5151 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R Z5966 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z402,Z3521,(R Z7303 u16 16),Z402⟩,⟨Z1168,Z4604,Z1168,Z1168⟩,⟨Z1807,Z5339,Z1807,Z1807⟩,⟨(R u113 Z2513 113),Z6306,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3682,Z7411,(R u92 Z608 92)⟩,⟨Z1276,(R (R Z4879 u56 56) u120 120),Z1276,Z1276⟩,⟨Z1983,(R Z5483 u86 86),Z1983,Z1983⟩,⟨(R u49 Z2693 49),(R Z6775 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2714 113),Z6787,(R u1 Z4 1)⟩,⟨Z618,Z3691,Z7418,Z618⟩,⟨Z1299,Z4897,Z1299,Z1299⟩,⟨Z1988,(R Z5494 u86 86),Z1988,Z1988⟩⟩,⟨⟨Z158,(R u107 Z3037 107),Z6938,Z158⟩,⟨Z895,Z3887,Z7609,Z895⟩,⟨Z1499,(R (R Z5053 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5667,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z308,Z3339,Z7139,Z308⟩,⟨(R u92 Z1035 92),(R (R Z4298 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1609,(R Z5164 u78 78),Z1609,Z1609⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3540,(R Z7309 u16 16),(R u1 Z414 1)⟩,⟨Z1177,(R (R Z4636 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u107 Z1828 107),(R Z5344 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2803,Z6823,(R u65 Z26 65)⟩,⟨(R Z695 u16 16),Z3741,Z7455,(R Z695 u16 16)⟩,⟨(R Z1328 u28 28),Z4932,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2020,Z5536,Z2020,Z2020⟩⟩,⟨⟨Z179,(R u126 (R u109 Z3139 109) 126),Z6966,Z179⟩,⟨Z954,Z4056,Z7678,Z954⟩,⟨Z1520,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1520,Z1520⟩,⟨(R u43 Z2214 43),Z5712,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z346,Z3395,Z7189,Z346⟩,⟨(R Z1091 u86 86),Z4380,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1625,(R Z5217 u86 86),Z1625,Z1625⟩,⟨(R u45 Z2331 45),Z6076,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z480,Z3572,(R Z7328 u16 16),Z480⟩,⟨Z1193,Z4745,Z1193,Z1193⟩,⟨Z1873,(R (R Z5378 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6460,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2836 u120 120),Z6869,(R u1 Z44 1)⟩,⟨Z767,Z3794,Z7508,Z767⟩,⟨(R u92 Z1392 92),Z4970,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2050,(R Z5592 u90 90),Z2050,Z2050⟩⟩,⟨⟨(R u1 Z200 1),(R (R u126 Z3207 126) u128 128),Z7004,(R u1 Z200 1)⟩,⟨Z989,(R Z4142 u78 78),Z7783,Z989⟩,⟨Z1573,(R Z5110 u78 78),Z1573,Z1573⟩,⟨(R u107 Z2238 107),Z5768,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z369,Z3452,Z7227,Z369⟩,⟨Z1109,Z4476,Z1109,Z1109⟩,⟨(R Z1675 u128 128),Z5257,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u43 Z530 43),Z3610,(R Z7350 u16 16),(R u43 Z530 43)⟩,⟨Z1213,Z4793,Z1213,Z1213⟩,⟨(R u45 Z1892 45),(R (R (R Z5427 u56 56) u86 86) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z6713,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2970 u60 60),(R Z6917 u16 16),(R u1 Z100 1)⟩,⟨(R Z824 u78 78),Z3842,Z7572,(R Z824 u78 78)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5008 u56 56) u120 120),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2084,(R Z5626 u90 90),Z2084,Z2084⟩⟩,⟨⟨Z258,Z3263,(R Z7059 u16 16),Z258⟩,⟨Z1019,(R Z4196 u86 86),Z1019,Z1019⟩,⟨Z1589,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1589,Z1589⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5831,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z391,Z3496,Z7269,Z391⟩,⟨Z1157,(R (R Z4540 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1772,(R (R Z5299 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z6272 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3652,(R Z7386 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1252 u120 120),(R (R Z4845 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1966,(R Z5455 u86 86),Z1966,Z1966⟩,⟨(R (R Z2654 u56 56) u60 60),Z6756,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2725 113),Z6795,(R u1 Z9 1)⟩,⟨(R u45 Z628 45),Z3712,Z7425,(R u45 Z628 45)⟩,⟨(R Z1305 u90 90),(R (R Z4908 u78 78) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1992,(R Z5502 u86 86),Z1992,Z1992⟩⟩,⟨⟨Z162,(R u124 (R u92 Z3082 92) 124),Z6943,Z162⟩,⟨Z904,(R Z3980 u78 78),Z7634,Z904⟩,⟨Z1504,(R Z5064 u78 78),Z1504,Z1504⟩,⟨Z2176,(R (R Z5683 u56 56) u120 120),Z2176,Z2176⟩⟩,⟨⟨Z321,Z3357,Z7149,Z321⟩,⟨Z1045,(R (R Z4320 u86 86) u90 90),Z1045,Z1045⟩,⟨Z1613,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1613,Z1613⟩,⟨(R u109 Z2317 109),Z6044,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3548,(R Z7314 u16 16),(R u65 Z437 65)⟩,⟨Z1181,(R (R Z4680 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1841,Z5353,Z1841,Z1841⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2810 u56 56),Z6833,(R u65 Z30 65)⟩,⟨Z741,Z3760,Z7459,Z741⟩,⟨Z1360,(R (R Z4948 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2029,Z5543,Z2029,Z2029⟩⟩,⟨⟨Z184,(R u109 Z3147 109),Z6973,Z184⟩,⟨Z960,(R Z4072 u90 90),Z7701,Z960⟩,⟨Z1525,(R (R Z5091 u78 78) u86 86),Z1525,Z1525⟩,⟨(R u43 Z2223 43),(R (R Z5734 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z350,Z3403,Z7194,Z350⟩,⟨Z1097,(R (R Z4408 u56 56) u120 120),Z1097,Z1097⟩,⟨(R u64 Z1640 64),(R (R Z5231 u56 56) u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 Z2338 45),Z6088,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z500,Z3578,(R Z7334 u16 16),Z500⟩,⟨Z1197,(R Z4752 u78 78),Z1197,Z1197⟩,⟨Z1879,Z5391,Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z6476,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2893,(R Z6885 u16 16),(R u65 Z64 65)⟩,⟨Z775,Z3810,Z7531,Z775⟩,⟨Z1403,(R Z4982 u90 90),Z1403,Z1403⟩,⟨Z2056,(R Z5602 u90 90),Z2056,Z2056⟩⟩,⟨⟨(R u65 Z221 65),Z3211,Z7010,(R u65 Z221 65)⟩,⟨Z995,(R Z4158 u78 78),Z7791,Z995⟩,⟨Z1577,(R (R Z5116 u78 78) u90 90),Z1577,Z1577⟩,⟨Z2242,Z5778,Z2242,Z2242⟩⟩,⟨⟨(R Z378 u16 16),Z3458,Z7234,(R Z378 u16 16)⟩,⟨Z1113,(R (R Z4499 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5264 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6240 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u107 Z547 107),Z3616,(R Z7364 u16 16),(R u107 Z547 107)⟩,⟨(R Z1223 u56 56),(R Z4801 u86 86),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z1924 109),(R (R Z5435 u86 86) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),Z6719,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u124 Z2983 124) 126),(R Z6923 u16 16),(R u65 Z116 65)⟩,⟨Z828,Z3854,Z7579,Z828⟩,⟨Z1468,Z5015,Z1468,Z1468⟩,⟨Z2093,(R (R (R Z5639 u56 56) u90 90) u120 120),Z2093,Z2093⟩⟩,⟨⟨Z267,(R u64 (R (R Z3289 u56 56) u60 60) 64),Z7073,Z267⟩,⟨(R u92 Z1023 92),Z4208,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1594,(R Z5142 u78 78),Z1594,Z1594⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5849 u56 56) u120 120),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z395,Z3503,(R Z7295 u16 16),Z395⟩,⟨Z1161,Z4560,Z1161,Z1161⟩,⟨Z1779,(R (R Z5309 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z6282 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u92 Z597 92),Z3660,(R Z7395 u16 16),(R u92 Z597 92)⟩,⟨Z1257,Z4859,Z1257,Z1257⟩,⟨Z1973,(R Z5463 u86 86),Z1973,Z1973⟩,⟨(R u124 Z2669 124),(R Z6765 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2756 u56 56) u62 62),Z6806,(R u1 Z18 1)⟩,⟨(R u109 Z660 109),Z3719,Z7430,(R u109 Z660 109)⟩,⟨Z1314,(R Z4913 u78 78),Z1314,Z1314⟩,⟨Z1996,(R Z5515 u90 90),Z1996,Z1996⟩⟩,⟨⟨Z166,(R u124 (R u92 Z3098 92) 124),Z6950,Z166⟩,⟨Z908,Z4008,Z7653,Z908⟩,⟨Z1510,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1510,Z1510⟩,⟨Z2201,(R (R Z5694 u56 56) u120 120),Z2201,Z2201⟩⟩,⟨⟨Z333,Z3378,(R Z7176 u16 16),Z333⟩,⟨Z1063,(R Z4328 u86 86),Z1063,Z1063⟩,⟨Z1617,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1617,Z1617⟩,⟨(R u109 Z2323 109),Z6052,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z449 65),Z3559,(R Z7318 u16 16),(R u65 Z449 65)⟩,⟨Z1185,(R (R Z4695 u56 56) u120 120),Z1185,Z1185⟩,⟨Z1853,Z5364,Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z6422,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨Z35,Z2828,Z6850,Z35⟩,⟨(R Z749 u16 16),Z3764,Z7489,(R Z749 u16 16)⟩,⟨(R Z1382 u28 28),(R Z4955 u86 86),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2038,(R (R Z5547 u56 56) u120 120),Z2038,Z2038⟩⟩,⟨⟨Z188,(R u126 Z3191 126),Z6977,Z188⟩,⟨Z971,Z4100,Z7771,Z971⟩,⟨Z1533,(R (R Z5097 u78 78) u86 86),Z1533,Z1533⟩,⟨(R u107 Z2227 107),(R (R Z5743 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z354,Z3418,Z7204,Z354⟩,⟨Z1101,(R Z4432 u90 90),Z1101,Z1101⟩,⟨Z1654,(R Z5241 u90 90),Z1654,Z1654⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z509 u90 90),Z3593,(R Z7338 u16 16),(R Z509 u90 90)⟩,⟨Z1201,Z4768,Z1201,Z1201⟩,⟨Z1883,Z5403,Z1883,Z1883⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2934 113),(R Z6901 u16 16),(R u65 Z68 65)⟩,⟨Z810,Z3817,Z7535,Z810⟩,⟨(R u92 Z1445 92),(R Z4986 u90 90),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2064,(R Z5609 u90 90),Z2064,Z2064⟩⟩,⟨⟨(R u65 Z231 65),(R u64 Z3220 64),Z7032,(R u65 Z231 65)⟩,⟨Z1002,(R Z4168 u78 78),Z1002,Z1002⟩,⟨Z1581,(R (R Z5120 u78 78) u90 90),Z1581,Z1581⟩,⟨(R u43 Z2247 43),(R (R Z5792 u56 56) u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z382,Z3464,Z7257,Z382⟩,⟨Z1149,Z4516,Z1149,Z1149⟩,⟨Z1746,Z5270,Z1746,Z1746⟩,⟨(R Z2484 u128 128),(R Z6248 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z3620,(R Z7368 u16 16),(R u107 Z557 107)⟩,⟨Z1232,Z4816,Z1232,Z1232⟩,⟨Z1943,(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6732 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2999,(R Z6928 u16 16),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3875,Z7597,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1488,(R (R Z5025 u56 56) u120 120),Z1488,Z1488⟩,⟨(R Z2099 u120 120),(R (R (R Z5649 u56 56) u90 90) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z286,Z3320,Z7092,Z286⟩,⟨Z1027,Z4232,Z1027,Z1027⟩,⟨Z1601,(R Z5148 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2301 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z399,Z3512,(R Z7300 u16 16),Z399⟩,⟨Z1165,(R (R Z4576 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1784,Z5329,Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z6300,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3675,Z7402,(R u92 Z605 92)⟩,⟨Z1266,Z4867,Z1266,Z1266⟩,⟨Z1980,(R Z5476 u86 86),Z1980,Z1980⟩,⟨(R u49 Z2682 49),(R Z6770 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2777 126),Z6814,(R u65 Z22 65)⟩,⟨Z688,Z3733,Z7440,Z688⟩,⟨Z1324,(R Z4920 u78 78),Z1324,Z1324⟩,⟨Z2008,Z5527,Z2008,Z2008⟩⟩,⟨⟨Z174,(R u45 Z3121 45),Z6962,Z174⟩,⟨(R Z932 u86 86),(R (R Z4034 u56 56) u120 120),Z7657,(R Z932 u86 86)⟩,⟨Z1516,(R Z5077 u78 78),Z1516,Z1516⟩,⟨Z2205,(R (R Z5704 u56 56) u120 120),Z2205,Z2205⟩⟩,⟨⟨Z340,Z3390,(R Z7182 u16 16),Z340⟩,⟨Z1068,(R Z4366 u86 86),Z1068,Z1068⟩,⟨Z1621,Z5207,Z1621,Z1621⟩,⟨(R u109 Z2327 109),Z6068,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z471,Z3564,(R Z7324 u16 16),Z471⟩,⟨Z1189,(R (R Z4718 u56 56) u120 120),Z1189,Z1189⟩,⟨Z1864,Z5374,Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2832,Z6857,(R u1 Z39 1)⟩,⟨Z756,Z3773,Z7497,Z756⟩,⟨(R u92 Z1388 92),(R Z4961 u86 86),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2046,Z5580,Z2046,Z2046⟩⟩,⟨⟨Z192,(R u126 Z3203 126),Z6988,Z192⟩,⟨Z984,(R Z4124 u78 78),Z7777,Z984⟩,⟨(R Z1544 u62 62),(R Z5103 u78 78),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u107 Z2232 107),Z5755,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z360,Z3436,Z7215,Z360⟩,⟨Z1105,(R (R (R Z4454 u56 56) u90 90) u120 120),Z1105,Z1105⟩,⟨(R u92 Z1662 92),Z5248,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6182,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u43 Z516 43),Z3599,(R Z7344 u16 16),(R u43 Z516 43)⟩,⟨Z1206,(R Z4784 u86 86),Z1206,Z1206⟩,⟨Z1887,(R (R Z5414 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨Z87,Z2956,Z6908,Z87⟩,⟨Z820,Z3822,Z7567,Z820⟩,⟨(R u124 (R u92 Z1449 92) 124),Z4994,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2077,(R Z5616 u90 90),Z2077,Z2077⟩⟩,⟨⟨(R u65 Z239 65),(R Z3258 u128 128),(R Z7054 u16 16),(R u65 Z239 65)⟩,⟨(R Z1014 u28 28),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1585,(R Z5127 u78 78),Z1585,Z1585⟩,⟨(R u107 Z2270 107),(R (R Z5813 u56 56) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z386,Z3489,Z7262,Z386⟩,⟨Z1153,Z4536,Z1153,Z1153⟩,⟨Z1756,(R (R Z5281 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z6262 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3637,(R Z7375 u16 16),(R Z587 u16 16)⟩,⟨(R Z1248 u86 86),(R Z4833 u90 90),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z1959,(R Z5447 u86 86),Z1959,Z1959⟩,⟨(R (R Z2650 u56 56) u60 60),Z6742,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z141,(R u124 (R u107 Z3028 107) 124),Z6933,Z141⟩,⟨(R u113 (R u65 Z875 65) 113),Z3883,Z7601,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1494,(R (R Z5043 u56 56) u120 120),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5662,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3325,Z7112,(R (R Z297 u78 78) u86 86)⟩,⟨Z1031,Z4252,Z1031,Z1031⟩,⟨Z1605,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1605,Z1605⟩,⟨(R u45 Z2309 45),Z5978,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z403,Z3522,(R Z7304 u16 16),Z403⟩,⟨Z1173,(R (R Z4608 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u107 Z1815 107),(R Z5340 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),Z6314,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z609,Z3683,Z7412,Z609⟩,⟨Z1278,Z4882,Z1278,Z1278⟩,⟨Z1984,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1984,Z1984⟩,⟨(R u49 Z2694 49),Z6779,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2718 113),Z6788,(R u1 Z5 1)⟩,⟨(R u45 Z622 45),Z3707,Z7419,(R u45 Z622 45)⟩,⟨(R Z1301 u90 90),(R (R Z4900 u56 56) u120 120),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1989,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1989,Z1989⟩⟩,⟨⟨Z159,(R u107 Z3042 107),Z6940,Z159⟩,⟨Z896,Z3889,Z7614,Z896⟩,⟨Z1500,(R (R Z5058 u78 78) u86 86),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5668 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z309,Z3345,Z7140,Z309⟩,⟨Z1038,(R (R Z4300 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1610,(R Z5166 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z423 1),Z3545,(R Z7311 u16 16),(R u1 Z423 1)⟩,⟨Z1178,(R (R Z4660 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1833,(R Z5346 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6354,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2806,Z6824,(R u65 Z27 65)⟩,⟨Z696,Z3756,Z7456,Z696⟩,⟨(R Z1330 u28 28),(R (R Z4933 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2021,Z5537,Z2021,Z2021⟩⟩,⟨⟨Z180,(R u126 (R u109 Z3141 109) 126),Z6967,Z180⟩,⟨Z957,Z4060,Z7683,Z957⟩,⟨Z1521,(R Z5087 u78 78),Z1521,Z1521⟩,⟨(R u43 Z2216 43),(R (R Z5713 u56 56) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z347,Z3397,Z7190,Z347⟩,⟨(R Z1093 u86 86),Z4402,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1627,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1627,Z1627⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z483,Z3574,(R Z7329 u16 16),Z483⟩,⟨Z1194,(R (R Z4747 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1875,Z5381,Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6466,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2837 u120 120),Z6870,(R u1 Z45 1)⟩,⟨Z772,Z3795,Z7509,Z772⟩,⟨(R u92 Z1394 92),(R (R Z4975 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2051,(R Z5593 u90 90),Z2051,Z2051⟩⟩,⟨⟨(R u1 Z201 1),(R (R u126 Z3208 126) u128 128),Z7005,(R u1 Z201 1)⟩,⟨Z990,(R Z4144 u78 78),Z7784,Z990⟩,⟨Z1574,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1574,Z1574⟩,⟨(R u107 Z2239 107),(R (R Z5770 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z372,Z3454,Z7229,Z372⟩,⟨Z1110,Z4496,Z1110,Z1110⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5260,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6235 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3613,(R Z7351 u16 16),(R u43 Z531 43)⟩,⟨Z1215,Z4794,Z1215,Z1215⟩,⟨(R u45 Z1904 45),(R (R Z5431 u86 86) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),(R Z6715 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2971 u62 62),(R Z6918 u16 16),(R u1 Z104 1)⟩,⟨(R Z825 u78 78),Z3845,Z7573,(R Z825 u78 78)⟩,⟨(R u92 (R Z1460 u90 90) 92),Z5011,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨Z2086,(R (R (R Z5628 u56 56) u90 90) u120 120),Z2086,Z2086⟩⟩,⟨⟨Z261,(R u64 Z3274 64),(R Z7060 u16 16),Z261⟩,⟨(R u92 Z1020 92),Z4200,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1590,(R Z5137 u78 78),Z1590,Z1590⟩,⟨(R u107 Z2275 107),(R (R Z5834 u56 56) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z392,Z3498,Z7283,Z392⟩,⟨Z1158,Z4549,Z1158,Z1158⟩,⟨Z1774,Z5302,Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R Z6278 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z593,Z3653,(R Z7388 u16 16),Z593⟩,⟨(R (R Z1253 u86 86) u120 120),Z4848,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z1967,(R Z5458 u86 86),Z1967,Z1967⟩,⟨(R u124 Z2662 124),Z6758,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u113 Z2726 113),Z6797,(R u1 Z12 1)⟩,⟨(R u45 Z634 45),Z3713,Z7426,(R u45 Z634 45)⟩,⟨Z1306,(R Z4909 u78 78),Z1306,Z1306⟩,⟨Z1993,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1993,Z1993⟩⟩,⟨⟨Z163,(R u124 (R u92 Z3087 92) 124),Z6944,Z163⟩,⟨Z905,Z3984,Z7635,Z905⟩,⟨Z1506,(R Z5065 u78 78),Z1506,Z1506⟩,⟨Z2177,Z5686,Z2177,Z2177⟩⟩,⟨⟨Z323,Z3359,(R Z7173 u16 16),Z323⟩,⟨Z1046,(R Z4322 u86 86),Z1046,Z1046⟩,⟨Z1614,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2320 109),Z6046,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3553,(R Z7315 u16 16),(R u65 Z440 65)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨Z1849,Z5358,Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6406,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2811 u56 56),Z6834,(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z3761,Z7464,(R Z746 u16 16)⟩,⟨Z1371,(R Z4952 u86 86),Z1371,Z1371⟩,⟨Z2032,Z5544,Z2032,Z2032⟩⟩,⟨⟨Z185,(R u109 Z3150 109),Z6974,Z185⟩,⟨Z962,Z4076,Z7703,Z962⟩,⟨Z1527,(R (R Z5092 u78 78) u86 86),Z1527,Z1527⟩,⟨(R u43 Z2224 43),Z5738,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z351,Z3412,Z7198,Z351⟩,⟨Z1098,Z4418,Z1098,Z1098⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5235 u90 90),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2356 109),Z6102,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3579,(R Z7335 u16 16),(R (R Z506 u78 78) u90 90)⟩,⟨Z1198,(R Z4759 u78 78),Z1198,Z1198⟩,⟨Z1880,(R (R Z5393 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2557 113),Z6478,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2898 49),Z6889,(R u65 Z65 65)⟩,⟨Z776,Z3811,Z7532,Z776⟩,⟨Z1404,(R Z4983 u90 90),Z1404,Z1404⟩,⟨Z2058,(R (R (R Z5604 u56 56) u90 90) u120 120),Z2058,Z2058⟩⟩,⟨⟨(R u65 Z225 65),(R u64 Z3213 64),Z7012,(R u65 Z225 65)⟩,⟨Z996,(R Z4160 u78 78),Z7799,Z996⟩,⟨Z1578,(R (R Z5117 u78 78) u90 90),Z1578,Z1578⟩,⟨(R u43 Z2243 43),(R (R Z5779 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z379 u16 16),Z3460,Z7235,(R Z379 u16 16)⟩,⟨Z1114,(R (R Z4500 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5267,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2476,(R Z6242 u16 16),Z2476,Z2476⟩⟩,⟨⟨(R u107 Z548 107),Z3617,(R Z7365 u16 16),(R u107 Z548 107)⟩,⟨(R Z1224 u56 56),(R Z4803 u86 86),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z1925 109),(R (R Z5436 u86 86) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z6722,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 (R u124 Z2984 124) 126),(R Z6924 u16 16),(R u65 Z117 65)⟩,⟨(R Z829 u78 78),Z3861,Z7580,(R Z829 u78 78)⟩,⟨Z1471,(R (R Z5017 u56 56) u120 120),Z1471,Z1471⟩,⟨(R Z2096 u120 120),(R Z5642 u90 90),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z270,Z3317,Z7083,Z270⟩,⟨(R u92 Z1024 92),Z4214,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1596,(R Z5143 u78 78),Z1596,Z1596⟩,⟨(R u45 Z2298 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z396,Z3505,(R Z7296 u16 16),Z396⟩,⟨Z1162,Z4562,Z1162,Z1162⟩,⟨Z1780,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6286 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3671,Z7398,(R u92 Z599 92)⟩,⟨Z1258,Z4860,Z1258,Z1258⟩,⟨Z1975,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1975,Z1975⟩,⟨(R u124 Z2674 124),(R Z6766 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2757 u56 56),Z6809,(R u65 Z19 65)⟩,⟨(R u109 Z663 109),Z3721,Z7431,(R u109 Z663 109)⟩,⟨Z1315,(R Z4914 u78 78),Z1315,Z1315⟩,⟨Z1997,(R (R (R Z5517 u56 56) u90 90) u120 120),Z1997,Z1997⟩⟩,⟨⟨Z167,(R (R u124 Z3099 124) u128 128),Z6955,Z167⟩,⟨Z925,Z4010,Z7654,Z925⟩,⟨Z1513,(R Z5072 u78 78),Z1513,Z1513⟩,⟨Z2202,Z5697,Z2202,Z2202⟩⟩,⟨⟨Z334,Z3382,(R Z7177 u16 16),Z334⟩,⟨Z1064,(R Z4352 u86 86),Z1064,Z1064⟩,⟨Z1618,(R Z5195 u90 90),Z1618,Z1618⟩,⟨(R u109 Z2324 109),Z6054,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z455,Z3560,(R Z7320 u16 16),Z455⟩,⟨Z1186,(R (R Z4696 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1856,Z5368,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2829,Z6851,(R u1 Z36 1)⟩,⟨Z750,Z3765,Z7490,Z750⟩,⟨(R Z1383 u28 28),(R Z4957 u86 86),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2041,Z5551,Z2041,Z2041⟩⟩,⟨⟨Z189,(R u126 Z3193 126),Z6978,Z189⟩,⟨Z980,Z4104,Z7772,Z980⟩,⟨Z1536,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1536,Z1536⟩,⟨(R u107 Z2228 107),Z5746,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z356,Z3432,Z7206,Z356⟩,⟨Z1102,(R Z4448 u90 90),Z1102,Z1102⟩,⟨(R u92 Z1656 92),(R (R (R Z5243 u56 56) u90 90) u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6136,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3595,(R Z7339 u16 16),(R (R Z510 u78 78) u90 90)⟩,⟨Z1202,(R Z4769 u86 86),Z1202,Z1202⟩,⟨Z1884,(R (R Z5404 u56 56) u120 120),Z1884,Z1884⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2937 113),Z6902,(R u65 Z69 65)⟩,⟨Z811,Z3818,Z7536,Z811⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R (R Z4987 u56 56) u90 90) u120 120),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2067,(R Z5611 u90 90),Z2067,Z2067⟩⟩,⟨⟨(R u65 Z232 65),Z3237,(R Z7037 u16 16),(R u65 Z232 65)⟩,⟨Z1005,(R Z4172 u78 78),Z1005,Z1005⟩,⟨Z1582,(R (R Z5121 u78 78) u90 90),Z1582,Z1582⟩,⟨(R u43 Z2249 43),(R (R Z5798 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z383,Z3465,Z7258,Z383⟩,⟨Z1150,Z4520,Z1150,Z1150⟩,⟨Z1749,Z5271,Z1749,Z1749⟩,⟨(R Z2485 u128 128),(R Z6250 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z559,Z3632,(R Z7371 u16 16),Z559⟩,⟨Z1233,(R (R Z4822 u56 56) u120 120),Z1233,Z1233⟩,⟨Z1949,(R (R Z5442 u86 86) u90 90),Z1949,Z1949⟩,⟨Z2626,Z6734,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u43 Z3015 43),(R Z6929 u16 16),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3880,Z7598,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1489,(R (R Z5032 u56 56) u120 120),Z1489,Z1489⟩,⟨(R Z2100 u120 120),Z5655,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3321,Z7098,(R (R Z294 u78 78) u86 86)⟩,⟨Z1028,Z4236,Z1028,Z1028⟩,⟨Z1602,(R Z5149 u78 78),Z1602,Z1602⟩,⟨(R u45 Z2305 45),Z5954,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z400,Z3517,(R Z7301 u16 16),Z400⟩,⟨Z1166,Z4588,Z1166,Z1166⟩,⟨(R u43 Z1789 43),Z5335,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z6302,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z606,Z3679,Z7406,Z606⟩,⟨Z1270,Z4870,Z1270,Z1270⟩,⟨Z1981,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z6773 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2783 u86 86) u120 120),Z6815,(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z3735,Z7442,(R Z692 u16 16)⟩,⟨Z1325,Z4925,Z1325,Z1325⟩,⟨Z2015,(R (R Z5528 u56 56) u120 120),Z2015,Z2015⟩⟩,⟨⟨Z176,(R u45 Z3125 45),Z6963,Z176⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z4036 u56 56) u120 120),Z7658,(R (R Z934 u86 86) u90 90)⟩,⟨Z1517,(R Z5078 u78 78),Z1517,Z1517⟩,⟨Z2206,Z5708,Z2206,Z2206⟩⟩,⟨⟨Z341,Z3392,(R Z7184 u16 16),Z341⟩,⟨Z1083,(R Z4368 u86 86),Z1083,Z1083⟩,⟨Z1622,(R (R Z5209 u86 86) u90 90),Z1622,Z1622⟩,⟨(R u109 Z2328 109),Z6070,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z472,Z3566,(R Z7325 u16 16),Z472⟩,⟨Z1190,(R (R Z4720 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1866,Z5375,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6438,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2833,Z6859,(R u1 Z41 1)⟩,⟨Z758,Z3774,Z7501,Z758⟩,⟨(R u92 Z1389 92),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2047,(R (R Z5583 u56 56) u120 120),Z2047,Z2047⟩⟩,⟨⟨Z193,(R u126 Z3204 126),Z7001,Z193⟩,⟨Z985,(R Z4128 u78 78),Z7778,Z985⟩,⟨(R u126 Z1549 126),(R Z5104 u78 78),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2233 107),(R (R Z5757 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z363,Z3437,Z7218,Z363⟩,⟨Z1106,(R (R (R Z4455 u56 56) u90 90) u120 120),Z1106,Z1106⟩,⟨(R u92 Z1663 92),Z5250,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6186,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u43 Z519 43),Z3601,(R Z7345 u16 16),(R u43 Z519 43)⟩,⟨Z1207,Z4785,Z1207,Z1207⟩,⟨Z1888,(R (R Z5418 u86 86) u90 90),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6587,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨Z88,Z2966,Z6909,Z88⟩,⟨Z821,Z3823,Z7569,Z821⟩,⟨(R u92 Z1456 92),Z4997,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨Z2079,(R Z5617 u90 90),Z2079,Z2079⟩⟩,⟨⟨Z247,(R Z3260 u128 128),(R Z7055 u16 16),Z247⟩,⟨Z1016,(R Z4188 u78 78),Z1016,Z1016⟩,⟨Z1586,(R Z5128 u78 78),Z1586,Z1586⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5819 u56 56) u120 120),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z387,Z3491,Z7263,Z387⟩,⟨Z1154,(R (R Z4537 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1768,(R (R Z5288 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2492 49),(R Z6264 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3639,(R Z7377 u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R (R Z4834 u56 56) u90 90) u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1962,(R Z5449 u86 86),Z1962,Z1962⟩,⟨(R Z2651 u56 56),Z6743,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨Z146,(R u124 (R u107 Z3031 107) 124),Z6934,Z146⟩,⟨(R u113 (R u65 Z876 65) 113),Z3884,Z7602,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1495,Z5046,Z1495,Z1495⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5663,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3326,Z7115,(R (R Z298 u78 78) u86 86)⟩,⟨(R u92 Z1032 92),Z4258,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1606,(R Z5156 u78 78),Z1606,Z1606⟩,⟨(R u45 Z2310 45),Z5982,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z404,Z3524,(R Z7305 u16 16),Z404⟩,⟨Z1174,Z4626,Z1174,Z1174⟩,⟨(R u107 Z1818 107),(R Z5341 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),Z6316,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u92 Z610 92),Z3684,Z7414,(R u92 Z610 92)⟩,⟨Z1279,(R (R Z4885 u56 56) u120 120),Z1279,Z1279⟩,⟨Z1985,(R Z5487 u86 86),Z1985,Z1985⟩,⟨(R u113 Z2708 113),Z6780,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2719 113),Z6789,(R u1 Z7 1)⟩,⟨(R u45 Z625 45),Z3708,Z7421,(R u45 Z625 45)⟩,⟨(R Z1302 u90 90),(R Z4904 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1990,(R Z5498 u86 86),Z1990,Z1990⟩⟩,⟨⟨Z160,(R u107 Z3044 107),Z6941,Z160⟩,⟨Z898,Z3890,Z7623,Z898⟩,⟨Z1501,(R Z5061 u78 78),Z1501,Z1501⟩,⟨Z2155,(R (R Z5676 u56 56) u120 120),Z2155,Z2155⟩⟩,⟨⟨Z310,Z3351,Z7141,Z310⟩,⟨Z1042,Z4310,Z1042,Z1042⟩,⟨Z1611,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z429,Z3546,(R Z7312 u16 16),Z429⟩,⟨Z1179,Z4676,Z1179,Z1179⟩,⟨Z1837,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1837,Z1837⟩,⟨Z2522,Z6366,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2807,Z6825,(R u65 Z28 65)⟩,⟨(R Z697 u16 16),Z3758,Z7457,(R Z697 u16 16)⟩,⟨Z1332,Z4936,Z1332,Z1332⟩,⟨Z2025,(R (R Z5538 u56 56) u120 120),Z2025,Z2025⟩⟩,⟨⟨Z182,(R u109 Z3143 109),Z6969,Z182⟩,⟨Z958,(R Z4062 u86 86),Z7697,Z958⟩,⟨Z1522,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1522,Z1522⟩,⟨(R u43 Z2218 43),(R (R Z5721 u56 56) u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z348,Z3399,Z7191,Z348⟩,⟨Z1094,Z4404,Z1094,Z1094⟩,⟨(R u64 Z1629 64),(R Z5221 u86 86),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z484,Z3575,(R Z7330 u16 16),Z484⟩,⟨Z1195,Z4750,Z1195,Z1195⟩,⟨Z1876,Z5384,Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z6468,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2838 u120 120),Z6871,(R u65 Z62 65)⟩,⟨Z773,Z3799,Z7514,Z773⟩,⟨(R u92 Z1395 92),(R Z4979 u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2053,(R (R (R Z5594 u56 56) u90 90) u120 120),Z2053,Z2053⟩⟩,⟨⟨(R u1 Z205 1),(R u126 Z3209 126),Z7006,(R u1 Z205 1)⟩,⟨Z992,(R Z4148 u78 78),Z7787,Z992⟩,⟨Z1575,(R Z5114 u78 78),Z1575,Z1575⟩,⟨(R u107 Z2240 107),Z5774,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z375 u16 16),Z3455,Z7230,(R Z375 u16 16)⟩,⟨Z1111,(R (R Z4497 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5262,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u107 Z542 107),Z3614,(R Z7362 u16 16),(R u107 Z542 107)⟩,⟨Z1218,(R (R Z4795 u56 56) u120 120),Z1218,Z1218⟩,⟨(R u45 Z1905 45),(R (R Z5433 u86 86) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),Z6716,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨Z113,(R u126 (R u124 Z2973 124) 126),(R Z6919 u16 16),Z113⟩,⟨(R Z826 u78 78),Z3847,Z7574,(R Z826 u78 78)⟩,⟨Z1466,Z5012,Z1466,Z1466⟩,⟨Z2088,(R (R (R Z5634 u56 56) u90 90) u120 120),Z2088,Z2088⟩⟩,⟨⟨Z262,(R u64 (R (R (R Z3285 u56 56) u60 60) u62 62) 64),(R Z7064 u16 16),Z262⟩,⟨Z1021,(R Z4204 u90 90),Z1021,Z1021⟩,⟨Z1591,(R Z5139 u78 78),Z1591,Z1591⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5839 u56 56) u120 120),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z393,Z3500,(R Z7293 u16 16),Z393⟩,⟨Z1159,Z4552,Z1159,Z1159⟩,⟨Z1775,(R (R Z5303 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2503 49),(R Z6280 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u92 Z594 92),Z3654,(R Z7392 u16 16),(R u92 Z594 92)⟩,⟨Z1254,(R (R Z4855 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1969,(R Z5459 u86 86),Z1969,Z1969⟩,⟨(R u124 Z2663 124),Z6760,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2734,Z6800,(R u1 Z14 1)⟩,⟨(R u109 Z657 109),Z3715,Z7428,(R u109 Z657 109)⟩,⟨Z1312,(R Z4911 u78 78),Z1312,Z1312⟩,⟨Z1994,(R Z5509 u90 90),Z1994,Z1994⟩⟩,⟨⟨Z164,(R u124 (R u92 Z3093 92) 124),Z6946,Z164⟩,⟨Z906,(R Z4000 u90 90),Z7639,Z906⟩,⟨Z1507,(R Z5066 u78 78),Z1507,Z1507⟩,⟨Z2178,(R (R Z5689 u56 56) u120 120),Z2178,Z2178⟩⟩,⟨⟨Z328,Z3372,(R Z7174 u16 16),Z328⟩,⟨Z1050,(R Z4324 u86 86),Z1050,Z1050⟩,⟨Z1615,(R Z5182 u78 78),Z1615,Z1615⟩,⟨(R u109 Z2321 109),Z6048,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z443 65),Z3555,(R Z7316 u16 16),(R u65 Z443 65)⟩,⟨Z1183,(R (R Z4693 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1850,(R (R Z5359 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2812 u56 56),Z6848,(R u65 Z32 65)⟩,⟨(R Z747 u16 16),Z3762,Z7479,(R Z747 u16 16)⟩,⟨Z1378,(R (R Z4953 u86 86) u90 90),Z1378,Z1378⟩,⟨Z2034,Z5545,Z2034,Z2034⟩⟩,⟨⟨Z186,(R u109 Z3151 109),Z6975,Z186⟩,⟨Z967,Z4080,Z7708,Z967⟩,⟨Z1530,(R (R Z5095 u78 78) u86 86),Z1530,Z1530⟩,⟨(R u43 Z2225 43),(R (R Z5739 u56 56) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z352,Z3415,Z7200,Z352⟩,⟨Z1099,Z4420,Z1099,Z1099⟩,⟨(R u92 Z1652 92),(R Z5236 u90 90),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u109 Z2357 109),(R Z6108 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z507 u78 78),Z3589,(R Z7336 u16 16),(R Z507 u78 78)⟩,⟨Z1199,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1199,Z1199⟩,⟨Z1881,(R (R Z5399 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2558 113),Z6480,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2902 49),Z6892,(R u65 Z66 65)⟩,⟨Z808,Z3813,Z7533,Z808⟩,⟨Z1412,(R Z4984 u90 90),Z1412,Z1412⟩,⟨Z2060,(R Z5607 u90 90),Z2060,Z2060⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3215 64),Z7018,(R u65 Z226 65)⟩,⟨Z999,(R Z4162 u78 78),Z7808,Z999⟩,⟨Z1579,(R (R Z5118 u78 78) u90 90),Z1579,Z1579⟩,⟨(R u43 Z2244 43),(R (R Z5785 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z380,Z3462,Z7239,Z380⟩,⟨Z1115,Z4510,Z1115,Z1115⟩,⟨Z1731,Z5268,Z1731,Z1731⟩,⟨(R Z2482 u128 128),(R Z6244 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z3618,(R Z7366 u16 16),(R u107 Z551 107)⟩,⟨(R Z1225 u56 56),(R (R (R Z4809 u56 56) u86 86) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z1931 109),(R (R Z5437 u86 86) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z2986 124),(R Z6925 u16 16),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3866,Z7584,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1477,Z5022,Z1477,Z1477⟩,⟨Z2097,(R (R (R Z5643 u56 56) u90 90) u120 120),Z2097,Z2097⟩⟩,⟨⟨Z272,Z3318,Z7086,Z272⟩,⟨Z1025,Z4216,Z1025,Z1025⟩,⟨Z1597,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1597,Z1597⟩,⟨(R u45 Z2299 45),Z5856,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z397,Z3506,(R Z7298 u16 16),Z397⟩,⟨Z1163,Z4572,Z1163,Z1163⟩,⟨Z1781,(R Z5327 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z6288 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z602,Z3672,Z7399,Z602⟩,⟨Z1260,Z4861,Z1260,Z1260⟩,⟨Z1976,(R Z5473 u86 86),Z1976,Z1976⟩,⟨(R Z2677 u120 120),(R Z6767 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2759 u62 62),Z6810,(R u65 Z20 65)⟩,⟨(R u109 Z664 109),Z3722,Z7432,(R u109 Z664 109)⟩,⟨Z1316,(R Z4915 u78 78),Z1316,Z1316⟩,⟨Z2003,(R Z5520 u90 90),Z2003,Z2003⟩⟩,⟨⟨Z172,Z3105,Z6959,Z172⟩,⟨(R (R Z930 u86 86) u90 90),Z4020,Z7655,(R (R Z930 u86 86) u90 90)⟩,⟨Z1514,(R (R Z5075 u78 78) u90 90),Z1514,Z1514⟩,⟨Z2203,(R (R Z5698 u56 56) u120 120),Z2203,Z2203⟩⟩,⟨⟨Z335,Z3385,(R Z7179 u16 16),Z335⟩,⟨Z1065,(R (R (R Z4354 u56 56) u86 86) u120 120),Z1065,Z1065⟩,⟨Z1619,Z5198,Z1619,Z1619⟩,⟨(R u109 Z2325 109),Z6056,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z459,Z3561,(R Z7321 u16 16),Z459⟩,⟨Z1187,Z4706,Z1187,Z1187⟩,⟨Z1859,(R (R Z5369 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2830,Z6852,(R u1 Z37 1)⟩,⟨Z752,Z3767,Z7492,Z752⟩,⟨(R Z1385 u28 28),(R Z4959 u86 86),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2043,(R (R Z5573 u56 56) u120 120),Z2043,Z2043⟩⟩,⟨⟨Z190,(R u126 Z3201 126),Z6980,Z190⟩,⟨Z981,(R (R Z4108 u56 56) u120 120),Z7773,Z981⟩,⟨Z1540,(R (R Z5101 u78 78) u86 86),Z1540,Z1540⟩,⟨(R u107 Z2229 107),(R (R Z5749 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z357,Z3433,Z7211,Z357⟩,⟨Z1103,(R Z4452 u90 90),Z1103,Z1103⟩,⟨(R u92 Z1657 92),(R Z5246 u90 90),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6170 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3596,(R Z7340 u16 16),(R (R Z511 u78 78) u90 90)⟩,⟨Z1203,Z4774,Z1203,Z1203⟩,⟨Z1885,(R (R Z5408 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2942,Z6904,(R u65 Z70 65)⟩,⟨Z812,Z3820,Z7542,Z812⟩,⟨(R u92 Z1447 92),(R Z4990 u90 90),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R Z2072 u56 56),(R Z5612 u90 90),(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3252,Z7041,(R u65 Z233 65)⟩,⟨Z1008,(R (R (R Z4173 u56 56) u78 78) u120 120),Z1008,Z1008⟩,⟨Z1583,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z1583,Z1583⟩,⟨(R u43 Z2251 43),(R (R Z5803 u56 56) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z384,Z3467,Z7260,Z384⟩,⟨Z1151,Z4524,Z1151,Z1151⟩,⟨Z1754,(R (R Z5273 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2486 u128 128),(R Z6252 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z565,Z3633,(R Z7373 u16 16),Z565⟩,⟨Z1235,(R Z4826 u90 90),Z1235,Z1235⟩,⟨Z1955,(R Z5445 u86 86),Z1955,Z1955⟩,⟨Z2628,Z6736,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u43 Z3018 43),(R Z6930 u16 16),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3881,Z7599,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1490,(R (R Z5038 u56 56) u120 120),Z1490,Z1490⟩,⟨(R Z2101 u120 120),Z5658,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3322,Z7104,(R Z295 u78 78)⟩,⟨(R u92 Z1029 92),(R (R Z4238 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1603,(R Z5150 u78 78),Z1603,Z1603⟩,⟨(R u45 Z2306 45),Z5956,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z401,Z3519,(R Z7302 u16 16),Z401⟩,⟨Z1167,Z4598,Z1167,Z1167⟩,⟨(R u43 Z1792 43),(R (R Z5336 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),Z6304,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u92 Z607 92),Z3680,Z7407,(R u92 Z607 92)⟩,⟨Z1275,(R (R Z4872 u56 56) u120 120),Z1275,Z1275⟩,⟨Z1982,(R Z5480 u86 86),Z1982,Z1982⟩,⟨(R u49 Z2692 49),(R Z6774 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2787,Z6820,(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z3737,Z7453,(R Z693 u16 16)⟩,⟨Z1326,Z4926,Z1326,Z1326⟩,⟨Z2017,Z5531,Z2017,Z2017⟩⟩,⟨⟨Z177,(R u126 (R u109 Z3134 109) 126),Z6964,Z177⟩,⟨Z936,Z4048,Z7663,Z936⟩,⟨Z1518,(R Z5082 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2212 43),Z5709,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z343,Z3393,(R Z7185 u16 16),Z343⟩,⟨(R Z1089 u86 86),(R Z4372 u90 90),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1623,(R Z5213 u86 86),Z1623,Z1623⟩,⟨Z2329,Z6072,Z2329,Z2329⟩⟩,⟨⟨Z475,Z3569,(R Z7326 u16 16),Z475⟩,⟨Z1191,Z4735,Z1191,Z1191⟩,⟨Z1869,Z5376,Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6442,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2834 u120 120),Z6860,(R u1 Z42 1)⟩,⟨Z761,Z3792,Z7503,Z761⟩,⟨(R u92 Z1390 92),(R Z4965 u86 86),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2048,(R Z5587 u90 90),Z2048,Z2048⟩⟩,⟨⟨Z194,(R (R u126 Z3205 126) u128 128),Z7002,Z194⟩,⟨Z986,(R Z4134 u78 78),Z7779,Z986⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5105 u78 78),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u107 Z2234 107),Z5761,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z365,Z3439,Z7223,Z365⟩,⟨Z1107,(R (R (R Z4456 u56 56) u90 90) u120 120),Z1107,Z1107⟩,⟨Z1665,Z5253,Z1665,Z1665⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6202,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u43 Z521 43),Z3606,(R Z7348 u16 16),(R u43 Z521 43)⟩,⟨Z1209,(R Z4786 u90 90),Z1209,Z1209⟩,⟨Z1889,(R Z5419 u86 86),Z1889,Z1889⟩,⟨(R u49 Z2591 49),Z6588,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2967 u60 60) u62 62),Z6911,(R u1 Z89 1)⟩,⟨Z822,Z3825,Z7570,Z822⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z4998 u56 56) u120 120),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨Z2080,(R Z5619 u90 90),Z2080,Z2080⟩⟩,⟨⟨Z249,(R Z3261 u128 128),(R Z7056 u16 16),Z249⟩,⟨(R u92 Z1017 92),Z4192,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1587,(R Z5132 u78 78),Z1587,Z1587⟩,⟨(R u107 Z2272 107),(R (R Z5824 u56 56) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z388,Z3493,Z7265,Z388⟩,⟨Z1155,(R (R Z4538 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1770,(R (R Z5294 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2493 49),(R Z6266 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z589 u28 28),Z3641,(R Z7379 u16 16),(R Z589 u28 28)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z4837 u90 90),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z1964,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1964,Z1964⟩,⟨(R Z2652 u60 60),(R Z6748 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨Z148,(R u124 (R u107 Z3033 107) 124),Z6935,Z148⟩,⟨Z883,Z3885,Z7603,Z883⟩,⟨Z1497,(R (R Z5047 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5664,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3327,Z7125,(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 Z1033 92),(R Z4264 u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1607,(R Z5159 u78 78),Z1607,Z1607⟩,⟨(R u45 Z2311 45),Z5984,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z405,Z3525,(R Z7307 u16 16),Z405⟩,⟨Z1175,Z4628,Z1175,Z1175⟩,⟨(R u107 Z1819 107),(R Z5342 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),Z6334,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u92 Z611 92),Z3688,Z7415,(R u92 Z611 92)⟩,⟨Z1280,(R (R Z4890 u56 56) u120 120),Z1280,Z1280⟩,⟨Z1986,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2712 113),Z6781,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39955 ok39955)
