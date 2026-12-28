import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s29605 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217441) (lf 8175030041076784) (lf 3589)) (node (lf 14914706987) (lf 32260022326) (lf 14914706987) (lf 14914706987)) (node (lf 5948486421909898250) (lf 8953345766645800) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 122479) (lf 15971283161130) (lf 122479) (lf 122479))) (node (node (lf 11279883) (lf 61507) (lf 9023993147353156) (lf 11279883)) (node (lf 30700069) (lf 6766277536267288) (lf 30700069) (lf 30700069)) (node (lf 15421268400328) (lf 8950872670771246) (lf 15421268400328) (lf 15421268400328)) (node (lf 9023792384942256) (lf 6697143594672136) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 16530959) (lf 13770118172736) (lf 16530959) (lf 16530959)) (node (lf 49112747) (lf 7473126079240216) (lf 49112747) (lf 49112747)) (node (lf 42571) (lf 8458293068470330) (lf 42571) (lf 42571)) (node (lf 13378874294458460) (lf 12255702310932) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 22726658697) (lf 32252157976) (lf 22726658697) (lf 22726658697)) (node (lf 67470009) (lf 8457052359783454) (lf 67470009) (lf 67470009)) (node (lf 62245541) (lf 8458845508642894) (lf 62245541) (lf 62245541)) (node (lf 197931) (lf 8175440747327524) (lf 197931) (lf 197931)))) (node (node (node (lf 99987) (lf 214393) (lf 8389847126954032) (lf 99987)) (node (lf 32123997839) (lf 27699223616) (lf 32123997839) (lf 32123997839)) (node (lf 53843653) (lf 8458016311513132) (lf 53843653) (lf 53843653)) (node (lf 34288293583) (lf 16246163167282) (lf 34288293583) (lf 34288293583))) (node (node (lf 10611334663) (lf 26212366360) (lf 10611334663) (lf 10611334663)) (node (lf 33200369331) (lf 7259820821862424) (lf 33200369331) (lf 33200369331)) (node (lf 16796599297220) (lf 17478134067246) (lf 16796599297220) (lf 16796599297220)) (node (lf 32827989) (lf 11289062549518) (lf 32827989) (lf 32827989))) (node (node (lf 87715) (lf 26894725192) (lf 87715) (lf 87715)) (node (lf 8740695583) (lf 15413596438552) (lf 8740695583) (lf 8740695583)) (node (lf 49759) (lf 17479744682042) (lf 49759) (lf 49759)) (node (lf 131713) (lf 14318368223252) (lf 131713) (lf 131713))) (node (node (lf 6486041818646664) (lf 41480222) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 30791799493) (lf 13765133242398) (lf 30791799493) (lf 30791799493)) (node (lf 8671741968485542) (lf 16522770702432) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 212283) (lf 8601226628356132) (lf 212283) (lf 212283)))) (node (node (node (lf 10228231) (lf 213375) (lf 8390122273298482) (lf 10228231)) (node (lf 10703754299202600) (lf 28507678796) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 28105870991) (lf 17477865631788) (lf 28105870991) (lf 28105870991)) (node (lf 17343765097) (lf 17624968783955) (lf 17343765097) (lf 17343765097))) (node (node (lf 22293011) (lf 26216560680) (lf 22293011) (lf 22293011)) (node (lf 14970393) (lf 6767926803721240) (lf 14970393) (lf 14970393)) (node (lf 108231) (lf 13768354467894) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 8385994272825358) (lf 64874167) (lf 64874167))) (node (node (lf 24607806119) (lf 28505337940) (lf 24607806119) (lf 24607806119)) (node (lf 25954186911) (lf 6415396690745374) (lf 25954186911) (lf 25954186911)) (node (lf 52837) (lf 14594331420736) (lf 52837) (lf 52837)) (node (lf 17346904641) (lf 5992772710976548) (lf 17346904641) (lf 17346904641))) (node (node (lf 14642600491) (lf 23398997036) (lf 14642600491) (lf 14642600491)) (node (lf 102985) (lf 8951420279105566) (lf 102985) (lf 102985)) (node (lf 32407655081) (lf 29976715284) (lf 32407655081) (lf 32407655081)) (node (lf 213321) (lf 9023989120821286) (lf 213321) (lf 213321)))) (node (node (node (lf 9291426234108932) (lf 48842298) (lf 9023166903013432) (lf 9291426234108932)) (node (lf 30174771) (lf 34146942036) (lf 30174771) (lf 30174771)) (node (lf 15187877449) (lf 12805209093166) (lf 15187877449) (lf 15187877449)) (node (lf 32409244337) (lf 6274106492733448) (lf 32409244337) (lf 32409244337))) (node (node (lf 78361) (lf 15417633194038) (lf 78361) (lf 78361)) (node (lf 24878338713) (lf 8949632767390744) (lf 24878338713) (lf 24878338713)) (node (lf 31769177) (lf 8953347645694006) (lf 31769177) (lf 31769177)) (node (lf 32831091) (lf 15964957591572) (lf 32831091) (lf 32831091))) (node (node (lf 14105727527) (lf 42793080) (lf 14105727527) (lf 14105727527)) (node (lf 34275679903) (lf 6556821374921758) (lf 34275679903) (lf 34275679903)) (node (lf 100003) (lf 14595404113992) (lf 100003) (lf 100003)) (node (lf 222127) (lf 6274934884556836) (lf 222127) (lf 222127))) (node (node (lf 121517) (lf 26889195566) (lf 121517) (lf 121517)) (node (lf 31325523593) (lf 7894103744345128) (lf 31325523593) (lf 31325523593)) (node (lf 65918635) (lf 15349182394404) (lf 65918635) (lf 65918635)) (node (lf 214357) (lf 8316591358901290) (lf 214357) (lf 214357))))) (node (node (node (node (lf 71301) (lf 207203) (lf 9019454977500208) (lf 71301)) (node (lf 23802500751) (lf 25818595386) (lf 23802500751) (lf 23802500751)) (node (lf 54367883) (lf 7893279647489068) (lf 54367883) (lf 54367883)) (node (lf 15195741743) (lf 16797527500842) (lf 15195741743) (lf 15195741743))) (node (node (lf 104075) (lf 66668158) (lf 9023997979191400) (lf 104075)) (node (lf 21181182796820) (lf 7892177451498520) (lf 21181182796820) (lf 21181182796820)) (node (lf 16522794080456) (lf 8458841213675566) (lf 16522794080456) (lf 16522794080456)) (node (lf 64349875) (lf 8597237140579336) (lf 64349875) (lf 64349875))) (node (node (lf 29846224526) (lf 14594751899712) (lf 29846224526) (lf 29846224526)) (node (lf 33737762475) (lf 8950869717981208) (lf 33737762475) (lf 33737762475)) (node (lf 6237280849675981850) (lf 14593525065786) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6886012574026480702) (lf 16241447165972) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 24874667657) (lf 22590017566) (lf 24874667657) (lf 24874667657)) (node (lf 35395) (lf 7050089782607902) (lf 35395) (lf 35395)) (node (lf 8601235784829092) (lf 17482429034574) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 207153) (lf 9019865683750948) (lf 207153) (lf 207153)))) (node (node (node (lf 18092549) (lf 221561) (lf 8601365677923376) (lf 18092549)) (node (lf 8386960926004366) (lf 50393152) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 62233285) (lf 8458291189422124) (lf 62233285) (lf 62233285)) (node (lf 34288279215) (lf 15972897443896) (lf 34288279215) (lf 34288279215))) (node (node (lf 27829018251) (lf 21918969886) (lf 27829018251) (lf 27829018251)) (node (lf 25683650215) (lf 6415533324393496) (lf 25683650215) (lf 25683650215)) (node (lf 48729) (lf 7894105623393334) (lf 48729) (lf 48729)) (node (lf 32946899156) (lf 6203738553337870) (lf 32946899156) (lf 32946899156))) (node (node (lf 5263725831013024772) (lf 14595952257100) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723103) (lf 8953343619162136) (lf 17062723103) (lf 17062723103)) (node (lf 115423) (lf 13769697693760) (lf 115423) (lf 115423)) (node (lf 17347443265) (lf 15968447265812) (lf 17347443265) (lf 17347443265))) (node (node (lf 8175442375035016) (lf 23397948456) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8036632798268098) (lf 7895339352758302) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16270021161) (lf 17484844953696) (lf 16270021161) (lf 16270021161)) (node (lf 209815) (lf 8596691411293222) (lf 209815) (lf 209815)))) (node (node (node (lf 39654023) (lf 221567) (lf 8175855748545592) (lf 39654023)) (node (lf 32392961705) (lf 53540940) (lf 32392961705) (lf 32392961705)) (node (lf 32132404879) (lf 7471617203530798) (lf 32132404879) (lf 32132404879)) (node (lf 17343762993) (lf 5991119685426184) (lf 17343762993) (lf 17343762993))) (node (node (lf 8139287) (lf 26217609260) (lf 8139287) (lf 8139287)) (node (lf 16255315497) (lf 12527377345560) (lf 16255315497) (lf 16255315497)) (node (lf 126687) (lf 7895480012938294) (lf 126687) (lf 126687)) (node (lf 17487962426550) (lf 8598062579612686) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 6415535501558918) (lf 17483252431956) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34276212407) (lf 8456090287101982) (lf 34276212407) (lf 34276212407)) (node (lf 124645) (lf 15418965147712) (lf 124645) (lf 124645)) (node (lf 17343758913) (lf 8174203796737060) (lf 17343758913) (lf 17343758913))) (node (node (lf 46488235) (lf 26888671276) (lf 46488235) (lf 46488235)) (node (lf 14114132549) (lf 16513912332318) (lf 14114132549) (lf 14114132549)) (node (lf 16524007542952) (lf 31733897236) (lf 16524007542952) (lf 16524007542952)) (node (lf 206155) (lf 8597104265027626) (lf 206155) (lf 206155)))) (node (node (node (lf 9293627408781828) (lf 52528712) (lf 9023991536740408) (lf 9293627408781828)) (node (lf 12806297306258) (lf 34150087776) (lf 12806297306258) (lf 12806297306258)) (node (lf 15192072781) (lf 13217524908078) (lf 15192072781) (lf 15192072781)) (node (lf 34557254377) (lf 9018487536109576) (lf 34557254377) (lf 34557254377))) (node (node (lf 14955017) (lf 24470417462) (lf 14955017) (lf 14955017)) (node (lf 24878076056) (lf 13214572118040) (lf 24878076056) (lf 24878076056)) (node (lf 59093717) (lf 7050093540704314) (lf 59093717) (lf 59093717)) (node (lf 66975475) (lf 12254360128532) (lf 66975475) (lf 66975475))) (node (node (lf 7663276581) (lf 21246262296) (lf 7663276581) (lf 7663276581)) (node (lf 8950050334530718) (lf 7260508821941278) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 30724709) (lf 16519549476936) (lf 30724709) (lf 30724709)) (node (lf 211225) (lf 8315628480913444) (lf 211225) (lf 211225))) (node (node (lf 6589011471) (lf 30110433326) (lf 6589011471) (lf 6589011471)) (node (lf 31329723081) (lf 7191378370007080) (lf 31329723081) (lf 31329723081)) (node (lf 16806894187) (lf 16797525927972) (lf 16806894187) (lf 16806894187)) (node (lf 210263) (lf 8598478654572586) (lf 210263) (lf 210263))))) (node (node (node (node (lf 71303) (lf 207209) (lf 8316179847344176) (lf 71303)) (node (lf 32124526247) (lf 28502960186) (lf 32124526247) (lf 32124526247)) (node (lf 14649955909) (lf 12530061700140) (lf 14649955909) (lf 14649955909)) (node (lf 34288819947) (lf 14525357128752) (lf 34288819947) (lf 34288819947))) (node (node (lf 88715) (lf 13426107645976) (lf 88715) (lf 88715)) (node (lf 8470160935) (lf 8947708622027800) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 8459665847402542) (lf 124627) (lf 124627)) (node (lf 125557) (lf 8597649457442824) (lf 125557) (lf 125557))) (node (node (lf 25461279) (lf 25812594752) (lf 25461279) (lf 25461279)) (node (lf 98989) (lf 8951007156935704) (lf 98989) (lf 98989)) (node (lf 128715) (lf 15418158792762) (lf 128715) (lf 128715)) (node (lf 34560929471) (lf 12668289180692) (lf 34560929471) (lf 34560929471))) (node (node (lf 31319216805) (lf 25005945886) (lf 31319216805) (lf 31319216805)) (node (lf 104131) (lf 8457464676646942) (lf 104131) (lf 104131)) (node (lf 62771943) (lf 15421649502292) (lf 62771943) (lf 62771943)) (node (lf 219445) (lf 8176265381054500) (lf 219445) (lf 219445)))) (node (node (node (lf 70277) (lf 212349) (lf 8175442626375730) (lf 70277)) (node (lf 8737021485) (lf 27701320776) (lf 8737021485) (lf 8737021485)) (node (lf 6020685853485732934) (lf 8458840945240108) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8953355324464302) (lf 16797531170872) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 27829026447) (lf 12529536101416) (lf 27829026447) (lf 27829026447)) (node (lf 8668436978558118) (lf 7259958260816920) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 60999) (lf 7472305472045110) (lf 60999) (lf 60999)) (node (lf 31780467) (lf 9018625780370446) (lf 31780467) (lf 31780467))) (node (node (lf 8033879178167428) (lf 27431596108) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471207455) (lf 6555859302240286) (lf 8471207455) (lf 8471207455)) (node (lf 115297) (lf 8458293873776704) (lf 115297) (lf 115297)) (node (lf 17347437153) (lf 17620136927252) (lf 17347437153) (lf 17347437153))) (node (node (lf 5372023466279846922) (lf 27424495656) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036632797480068) (lf 7473264323501086) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 6489131342348980264) (lf 17486992439408) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 217409) (lf 8174891259944998) (lf 217409) (lf 217409)))) (node (node (node (lf 52240007) (lf 51199006) (lf 9020693001832504) (lf 52240007)) (node (lf 32397157033) (lf 32266313806) (lf 32397157033) (lf 32397157033)) (node (lf 8389164252632206) (lf 8949360842271790) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6633810031208865840) (lf 11700575676424) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 41759383) (lf 15416559452206) (lf 41759383) (lf 41759383)) (node (lf 31752761) (lf 7049676660438040) (lf 31752761) (lf 31752761)) (node (lf 126615) (lf 14592988194870) (lf 126615) (lf 126615)) (node (lf 6777925770117435480) (lf 11429454825492) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 8104935922943110) (lf 30115950688) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25684700831) (lf 6415534129699870) (lf 25684700831) (lf 25684700831)) (node (lf 124647) (lf 8953348987871296) (lf 124647) (lf 124647)) (node (lf 34557248193) (lf 6204153822991396) (lf 34557248193) (lf 34557248193))) (node (node (lf 62216875) (lf 30109909036) (lf 62216875) (lf 62216875)) (node (lf 5912387943877872708) (lf 17475986583582) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29152811) (lf 34418262036) (lf 29152811) (lf 29152811)) (node (lf 218445) (lf 8175029235770410) (lf 218445) (lf 218445)))) (node (node (node (lf 27017941637) (lf 58803808) (lf 8390123883911230) (lf 27017941637)) (node (lf 8527424342803602) (lf 63608) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883085) (lf 8458016579948590) (lf 30253883085) (lf 30253883085)) (node (lf 34557252305) (lf 9018624975064072) (lf 34557252305) (lf 34557252305))) (node (node (lf 24736246920) (lf 14044994508858) (lf 24736246920) (lf 24736246920)) (node (lf 8471205403) (lf 7261744967225368) (lf 8471205403) (lf 8471205403)) (node (lf 59093657) (lf 8457468434743354) (lf 59093657) (lf 59093657)) (node (lf 65918651) (lf 12254897001492) (lf 65918651) (lf 65918651))) (node (node (lf 14107824677) (lf 24467500056) (lf 14107824677) (lf 14107824677)) (node (lf 33849919) (lf 12528182651934) (lf 33849919) (lf 33849919)) (node (lf 28625445) (lf 14595940984908) (lf 28625445) (lf 28625445)) (node (lf 210207) (lf 6697284791723044) (lf 210207) (lf 210207))) (node (node (lf 14911036967) (lf 34136980526) (lf 14911036967) (lf 14911036967)) (node (lf 8177095005538440) (lf 14041354377256) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16805829165) (lf 15348109172774) (lf 16805829165) (lf 16805829165)) (node (lf 210267) (lf 8600952555753514) (lf 210267) (lf 210267))))) (node (node (node (node (lf 75403) (lf 218023) (lf 8175854674803760) (lf 75403)) (node (lf 32123999911) (lf 48822330) (lf 32123999911) (lf 32123999911)) (node (lf 11688645606021706) (lf 7894104281216044) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32409243311) (lf 16791205101104) (lf 32409243311) (lf 32409243311))) (node (node (lf 105133) (lf 20432569880) (lf 105133) (lf 105133)) (node (lf 5588619561984085014) (lf 11565305712664) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 16516059815982) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32830069) (lf 8600947992350728) (lf 32830069) (lf 32830069))) (node (node (lf 22051) (lf 14045667956808) (lf 22051) (lf 22051)) (node (lf 8740697647) (lf 14588962711576) (lf 8740697647) (lf 8740697647)) (node (lf 32817757) (lf 16517671477306) (lf 32817757) (lf 32817757)) (node (lf 9024756340341950) (lf 16791473513492) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 24876765833) (lf 27690310686) (lf 24876765833) (lf 24876765833)) (node (lf 11427678725) (lf 7191377027829790) (lf 11427678725) (lf 11427678725)) (node (lf 62770887) (lf 8953351672225876) (lf 62770887) (lf 62770887)) (node (lf 214327) (lf 9021514951204900) (lf 214327) (lf 214327)))) (node (node (node (lf 100997) (lf 219517) (lf 8598067411450930) (lf 100997)) (node (lf 8737020457) (lf 52490312) (lf 8737020457) (lf 8737020457)) (node (lf 6020685853350202382) (lf 8952246791880748) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 15195757161) (lf 16799258171475) (lf 15195757161) (lf 15195757161))) (node (node (lf 14179607584394) (lf 16518890971176) (lf 14179607584394) (lf 14179607584394)) (node (lf 8668436843023510) (lf 11977621527576) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114393) (lf 8950049110786102) (lf 114393) (lf 114393)) (node (lf 31254071) (lf 6274931931766798) (lf 31254071) (lf 31254071))) (node (node (lf 7394316839) (lf 15421668114516) (lf 7394316839) (lf 7394316839)) (node (lf 17062194735) (lf 7470652983365662) (lf 17062194735) (lf 17062194735)) (node (lf 30257295568) (lf 14182013508672) (lf 30257295568) (lf 30257295568)) (node (lf 17346916961) (lf 16386939738132) (lf 17346916961) (lf 17346916961))) (node (node (lf 8245948021818506) (lf 32256352296) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 52792967) (lf 7895889108576286) (lf 52792967) (lf 52792967)) (node (lf 32407670441) (lf 28362950676) (lf 32407670441) (lf 32407670441)) (node (lf 200005) (lf 8175441015762982) (lf 200005) (lf 200005)))) (node (node (node (lf 70153) (lf 47737891) (lf 9021517635559480) (lf 70153)) (node (lf 16518490709160) (lf 30120394836) (lf 16518490709160) (lf 16518490709160)) (node (lf 10892384841) (lf 7471892081439790) (lf 10892384841) (lf 10892384841)) (node (lf 32409246417) (lf 16785836353544) (lf 32409246417) (lf 32409246417))) (node (node (lf 48049811) (lf 13426115510326) (lf 48049811) (lf 48049811)) (node (lf 16257413673) (lf 7894101596861464) (lf 16257413673) (lf 16257413673)) (node (lf 23374409) (lf 15417621921846) (lf 23374409) (lf 23374409)) (node (lf 6777925770114281528) (lf 12666410125332) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 5513169417) (lf 32263434352) (lf 5513169417) (lf 5513169417)) (node (lf 34275686047) (lf 7471065300229150) (lf 34275686047) (lf 34275686047)) (node (lf 120515) (lf 8458294947518536) (lf 120515) (lf 120515)) (node (lf 17695059853504) (lf 8174478674646052) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 90797) (lf 34136456236) (lf 90797) (lf 90797)) (node (lf 28104298181) (lf 6556272961281064) (lf 28104298181) (lf 28104298181)) (node (lf 62248619) (lf 15348108648484) (lf 62248619) (lf 62248619)) (node (lf 216399) (lf 6908804147998762) (lf 216399) (lf 216399)))) (node (node (node (lf 13766479907972) (lf 62971971) (lf 9023992342046782) (lf 13766479907972)) (node (lf 13388309) (lf 6062590089247768) (lf 13388309) (lf 13388309)) (node (lf 32405562063) (lf 7473129032030254) (lf 32405562063) (lf 32405562063)) (node (lf 9023792654438576) (lf 8385581150655496) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 14868143221896) (lf 16518895689786) (lf 14868143221896) (lf 14868143221896)) (node (lf 11056284949042202) (lf 13764327936024) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 47699) (lf 7472855764734010) (lf 47699) (lf 47699)) (node (lf 13378874296035436) (lf 15965762901012) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 14105727497) (lf 27420301336) (lf 14105727497) (lf 14105727497)) (node (lf 67470015) (lf 7049677465744414) (lf 67470015) (lf 67470015)) (node (lf 61196997) (lf 8952251086848076) (lf 61196997) (lf 61196997)) (node (lf 207141) (lf 9019453366887460) (lf 207141) (lf 207141))) (node (node (lf 8468059687) (lf 27428165686) (lf 8468059687) (lf 8468059687)) (node (lf 104011) (lf 15415743922216) (lf 104011) (lf 104011)) (node (lf 16524545476780) (lf 14523744937002) (lf 16524545476780) (lf 16524545476780)) (node (lf 207763) (lf 8601364872617002) (lf 207763) (lf 207763)))))) (node (node (node (node (node (lf 5639) (lf 218465) (lf 8315767530480688) (lf 5639)) (node (lf 14910510607) (lf 47771702) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 22581145640) (lf 54368971) (lf 54368971)) (node (lf 15195754063) (lf 16246161070122) (lf 15195754063) (lf 15195754063))) (node (node (lf 19668491) (lf 99960) (lf 8319482677219408) (lf 19668491)) (node (lf 30700053) (lf 7047752515075096) (lf 30700053) (lf 30700053)) (node (lf 16520780028104) (lf 7473266470984750) (lf 16520780028104) (lf 16520780028104)) (node (lf 30729779) (lf 8174887233413128) (lf 30729779) (lf 30729779))) (node (node (lf 5155429569463331854) (lf 14044585826368) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 65894067) (lf 8458288505067544) (lf 65894067) (lf 65894067)) (node (lf 63059) (lf 14043769247802) (lf 63059) (lf 63059)) (node (lf 130687) (lf 12668020744212) (lf 130687) (lf 130687))) (node (node (lf 24876765863) (lf 39907352) (lf 24876765863) (lf 24876765863)) (node (lf 67470001) (lf 12803060560926) (lf 67470001) (lf 67470001)) (node (lf 64342725) (lf 14596210468942) (lf 64342725) (lf 64342725)) (node (lf 208171) (lf 8316178236731428) (lf 208171) (lf 208171)))) (node (node (node (lf 6836920372497540) (lf 215971) (lf 8600953361059888) (lf 6836920372497540)) (node (lf 6697148857535630) (lf 28504533056) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 62233291) (lf 13767012290604) (lf 62233291) (lf 62233291)) (node (lf 34288293551) (lf 16795918985266) (lf 34288293551) (lf 34288293551))) (node (node (lf 10615537167) (lf 13770109259806) (lf 10615537167) (lf 10615537167)) (node (lf 25684176551) (lf 8456089481795608) (lf 25684176551) (lf 25684176551)) (node (lf 29046973636) (lf 17478134069294) (lf 29046973636) (lf 29046973636)) (node (lf 32946899156) (lf 11701380982798) (lf 32946899156) (lf 32946899156))) (node (node (lf 91811) (lf 26886338632) (lf 91811) (lf 91811)) (node (lf 17062723127) (lf 8952244107526168) (lf 17062723127) (lf 17062723127)) (node (lf 48719) (lf 7191381591232576) (lf 48719) (lf 48719)) (node (lf 17347443321) (lf 16242520911892) (lf 17347443321) (lf 17347443321))) (node (node (lf 8175442375036068) (lf 41482270) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 28641168005) (lf 13765134290974) (lf 28641168005) (lf 28641168005)) (node (lf 119401) (lf 16522771751008) (lf 119401) (lf 119401)) (node (lf 215355) (lf 9023439096567844) (lf 215355) (lf 215355)))) (node (node (node (lf 10231303) (lf 215423) (lf 8601228507404338) (lf 10231303)) (node (lf 23802501801) (lf 30118297676) (lf 23802501801) (lf 23802501801)) (node (lf 32132931215) (lf 6556823522405422) (lf 32132931215) (lf 32132931215)) (node (lf 15195230801) (lf 17624990548084) (lf 15195230801) (lf 15195230801))) (node (node (lf 22295061) (lf 17477338463272) (lf 22295061) (lf 22295061)) (node (lf 31748663) (lf 7471614250740760) (lf 31748663) (lf 31748663)) (node (lf 126675) (lf 8950598866604086) (lf 126675) (lf 126675)) (node (lf 66973415) (lf 8597100506931214) (lf 66973415) (lf 66973415))) (node (node (lf 23532490375) (lf 28496951380) (lf 23532490375) (lf 23532490375)) (node (lf 34276212411) (lf 7189452882466846) (lf 34276212411) (lf 34276212411)) (node (lf 6381115388755739682) (lf 8951424842508352) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17345864289) (lf 6203878945082404) (lf 17345864289) (lf 17345864289))) (node (node (lf 14641550885) (lf 24472742956) (lf 14641550885) (lf 14641550885)) (node (lf 14112034373) (lf 15414400696350) (lf 14112034373) (lf 14112034373)) (node (lf 16524007557320) (lf 28368203796) (lf 16524007557320) (lf 16524007557320)) (node (lf 214345) (lf 6274935689863210) (lf 214345) (lf 214345)))) (node (node (node (lf 9293627404848132) (lf 51213370) (lf 8390123078604856) (lf 9293627404848132)) (node (lf 15492627) (lf 32271032416) (lf 15492627) (lf 15492627)) (node (lf 15192072783) (lf 8949635720180782) (lf 15192072783) (lf 15192072783)) (node (lf 34557255377) (lf 6485212726839304) (lf 34557255377) (lf 34557255377))) (node (node (lf 6564361) (lf 15419383005238) (lf 6564361) (lf 6564361)) (node (lf 25952604825) (lf 7190826466705432) (lf 25952604825) (lf 25952604825)) (node (lf 31765065) (lf 24460193846) (lf 31765065) (lf 31765065)) (node (lf 32831083) (lf 16239836547092) (lf 32831083) (lf 32831083))) (node (node (lf 7661178377) (lf 51181688) (lf 7661178377) (lf 7661178377)) (node (lf 6768549873409182) (lf 6767927609027614) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 8530729332999330) (lf 14595405162568) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198921) (lf 6486041118662692) (lf 198921) (lf 198921))) (node (node (lf 89647) (lf 27426068526) (lf 89647) (lf 89647)) (node (lf 31327621829) (lf 8949634914874408) (lf 31327621829) (lf 31327621829)) (node (lf 61707947) (lf 15972892200996) (lf 61707947) (lf 61707947)) (node (lf 217429) (lf 8598066337709098) (lf 217429) (lf 217429))))) (node (node (node (node (lf 75397) (lf 209251) (lf 6697698719199280) (lf 75397)) (node (lf 32124526251) (lf 26892341306) (lf 32124526251) (lf 32124526251)) (node (lf 8247326714725514) (lf 7190141956287532) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074804271) (lf 17622161227818) (lf 17074804271) (lf 17074804271))) (node (node (lf 44899979) (lf 66684542) (lf 8601373730987116) (lf 44899979)) (node (lf 21181182789652) (lf 8455127409114136) (lf 21181182789652) (lf 21181182789652)) (node (lf 43603) (lf 14591914453038) (lf 43603) (lf 43603)) (node (lf 64874163) (lf 9019449608791048) (lf 64874163) (lf 64874163))) (node (node (lf 15281266961550) (lf 15419385626688) (lf 15281266961550) (lf 15281266961550)) (node (lf 17205419664554) (lf 7473263518194712) (lf 17205419664554) (lf 17205419664554)) (node (lf 114379) (lf 14593526114362) (lf 114379) (lf 114379)) (node (lf 6886012573489609790) (lf 16378886643732) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 31321313959) (lf 23126890526) (lf 31321313959) (lf 31321313959)) (node (lf 38467) (lf 7190827272011806) (lf 38467) (lf 38467)) (node (lf 29151847) (lf 17482429036622) (lf 29151847) (lf 29151847)) (node (lf 211253) (lf 8316590553594916) (lf 211253) (lf 211253)))) (node (node (node (lf 9710085) (lf 199555) (lf 9023990462998576) (lf 9710085)) (node (lf 8386960926002318) (lf 50395200) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 16245767640260) (lf 14041890199596) (lf 16245767640260) (lf 16245767640260)) (node (lf 8953355324476622) (lf 16247775352888) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 23529856647) (lf 21918971934) (lf 23529856647) (lf 23529856647)) (node (lf 25683650199) (lf 6556270813797400) (lf 25683650199) (lf 25683650199)) (node (lf 61017) (lf 12806281786422) (lf 61017) (lf 61017)) (node (lf 32946899156) (lf 7329638468569102) (lf 32946899156) (lf 32946899156))) (node (node (lf 30781297317) (lf 14595960645708) (lf 30781297317) (lf 30781297317)) (node (lf 8471211567) (lf 20433661976) (lf 8471211567) (lf 8471211567)) (node (lf 114383) (lf 8950600208781376) (lf 114383) (lf 114383)) (node (lf 17347441265) (lf 16793084132372) (lf 17347441265) (lf 17347441265))) (node (node (lf 87595) (lf 25008567336) (lf 87595) (lf 87595)) (node (lf 7473132551373956) (lf 8458289310373918) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 15194165801) (lf 17484844955744) (lf 15194165801) (lf 15194165801)) (node (lf 211265) (lf 9018903879504934) (lf 211265) (lf 211265)))) (node (node (node (lf 43848327) (lf 42807320) (lf 8316593237949496) (lf 43848327)) (node (lf 32397157039) (lf 34144844876) (lf 32397157039) (lf 32397157039)) (node (lf 32132402831) (lf 7893829671742510) (lf 32132402831) (lf 32132402831)) (node (lf 15194169905) (lf 6202225919532040) (lf 15194169905) (lf 15194169905))) (node (node (lf 14430743) (lf 13424771230766) (lf 14430743) (lf 14430743)) (node (lf 16255315481) (lf 12527378394136) (lf 16255315481) (lf 16255315481)) (node (lf 114327) (lf 14180671331382) (lf 114327) (lf 114327)) (node (lf 17345867369) (lf 8600948797657102) (lf 17345867369) (lf 17345867369))) (node (node (lf 8104935923207842) (lf 16522781974624) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25954180767) (lf 11840987879454) (lf 25954180767) (lf 25954180767)) (node (lf 117443) (lf 8952249476235328) (lf 117443) (lf 117443)) (node (lf 34560926433) (lf 8314941286140964) (lf 34560926433) (lf 34560926433))) (node (node (lf 45438629) (lf 27425544236) (lf 45438629) (lf 45438629)) (node (lf 10890807817) (lf 16513913380894) (lf 10890807817) (lf 10890807817)) (node (lf 16524007018664) (lf 32779582996) (lf 16524007018664) (lf 16524007018664)) (node (lf 211277) (lf 9019316733239338) (lf 211277) (lf 211277)))) (node (node (node (lf 22722974343) (lf 53577292) (lf 8319480261300286) (lf 22722974343)) (node (lf 16655125669538) (lf 62976112) (lf 16655125669538) (lf 16655125669538)) (node (lf 15192072777) (lf 13217525956654) (lf 15192072777) (lf 15192072777)) (node (lf 32408720049) (lf 6203875186985992) (lf 32408720049) (lf 32408720049))) (node (node (lf 5047131659050690568) (lf 24470419510) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25818386584) (lf 13214573166616) (lf 25818386584) (lf 25818386584)) (node (lf 56994505) (lf 7190831030108218) (lf 56994505) (lf 56994505)) (node (lf 66975467) (lf 16789862894612) (lf 66975467) (lf 66975467))) (node (node (lf 6587435529) (lf 22588444696) (lf 6587435529) (lf 6587435529)) (node (lf 8950050333482142) (lf 7471615056047134) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 27576901) (lf 16519550525512) (lf 27576901) (lf 27576901)) (node (lf 213273) (lf 8597103459721252) (lf 213273) (lf 213273))) (node (node (lf 14911036971) (lf 32257925166) (lf 14911036971) (lf 14911036971)) (node (lf 31327621769) (lf 7895065817026600) (lf 31327621769) (lf 31327621769)) (node (lf 16806894157) (lf 17620549042212) (lf 16806894157) (lf 16806894157)) (node (lf 214359) (lf 9020691122784298) (lf 214359) (lf 214359))))) (node (node (node (node (lf 75399) (lf 209257) (lf 8386548592046128) (lf 75399)) (node (lf 25682075279) (lf 30113579066) (lf 25682075279) (lf 25682075279)) (node (lf 14651005509) (lf 8949360573836332) (lf 14651005509) (lf 14651005509)) (node (lf 32409245359) (lf 15972895346736) (lf 32409245359) (lf 32409245359))) (node (node (lf 105099) (lf 13770107686936) (lf 105099) (lf 105099)) (node (lf 5586648824694721558) (lf 6766964731039768) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108179) (lf 15416548180014) (lf 108179) (lf 108179)) (node (lf 16807945813) (lf 9019861925654536) (lf 16807945813) (lf 16807945813))) (node (node (lf 25461273) (lf 26222850112) (lf 25461273) (lf 25461273)) (node (lf 50427052) (lf 7895888303269912) (lf 50427052) (lf 50427052)) (node (lf 33612735690) (lf 15418159841338) (lf 33612735690) (lf 33612735690)) (node (lf 34560925375) (lf 13080607613972) (lf 34560925375) (lf 34560925375))) (node (node (lf 24874666633) (lf 25811255326) (lf 24874666633) (lf 24874666633)) (node (lf 100933) (lf 13215377424414) (lf 100933) (lf 100933)) (node (lf 64869095) (lf 8952252160589908) (lf 64869095) (lf 64869095)) (node (lf 220469) (lf 8598477849266212) (lf 220469) (lf 220469)))) (node (node (node (lf 43324037) (lf 213919) (lf 8316180115779634) (lf 43324037)) (node (lf 15179472429) (lf 28506630216) (lf 15179472429) (lf 15179472429)) (node (lf 6020121941324106766) (lf 14591646017580) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8953355323415726) (lf 17622164897848) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 11978432910470) (lf 12804414010408) (lf 11978432910470) (lf 11978432910470)) (node (lf 8668436978558102) (lf 7471064494922776) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 60951) (lf 7894517940256822) (lf 60951) (lf 60951)) (node (lf 33354359) (lf 6204150870201358) (lf 33354359) (lf 33354359))) (node (node (lf 15690632610948) (lf 27423209548) (lf 15690632610948) (lf 15690632610948)) (node (lf 17062196783) (lf 6766965536346142) (lf 17062196783) (lf 17062196783)) (node (lf 33866321) (lf 14044574554176) (lf 33866321) (lf 33866321)) (node (lf 17347437121) (lf 16248963387412) (lf 17347437121) (lf 17347437121))) (node (node (lf 6556273527833738) (lf 27692932136) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 101959) (lf 7895476791712798) (lf 101959) (lf 101959)) (node (lf 6489412817325690920) (lf 34124396664) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 219457) (lf 8597103728156710) (lf 219457) (lf 219457)))) (node (node (node (lf 43855495) (lf 44123688) (lf 8177092699136056) (lf 43855495)) (node (lf 13217941772456) (lf 54063182) (lf 13217941772456) (lf 13217941772456)) (node (lf 8389164252630158) (lf 7049679613228078) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6633810030940430384) (lf 12250333587464) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 40185479) (lf 16516071088174) (lf 40185479) (lf 40185479)) (node (lf 14963225) (lf 7190414149841944) (lf 14963225) (lf 14963225)) (node (lf 8670640303869078) (lf 14592989243446) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777925770117435448) (lf 11704333781012) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 86569) (lf 30107564128) (lf 86569) (lf 86569)) (node (lf 34275686071) (lf 6556271619103774) (lf 34275686071) (lf 34275686071)) (node (lf 118467) (lf 25802371136) (lf 118467) (lf 118467)) (node (lf 34560663776) (lf 6274522567693348) (lf 34560663776) (lf 34560663776))) (node (node (lf 62216875) (lf 32257400876) (lf 62216875) (lf 62216875)) (node (lf 5911824443228325896) (lf 17475986585630) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28087851) (lf 15346766466084) (lf 28087851) (lf 28087851)) (node (lf 210255) (lf 8315766725174314) (lf 210255) (lf 210255)))) (node (node (node (lf 27022144137) (lf 58769475) (lf 8601230118017086) (lf 27022144137)) (node (lf 14968357) (lf 66649208) (lf 14968357) (lf 14968357)) (node (lf 32401366733) (lf 13767280726062) (lf 32401366733) (lf 32401366733)) (node (lf 34557252273) (lf 6204150064894984) (lf 34557252273) (lf 34557252273))) (node (node (lf 29031214216) (lf 14594750326842) (lf 29031214216) (lf 29031214216)) (node (lf 11052161375425562) (lf 7472851201331224) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 56988313) (lf 13219135520826) (lf 56988313) (lf 56988313)) (node (lf 17488499299514) (lf 12667215434772) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14103628297) (lf 25004373016) (lf 14103628297) (lf 14103628297)) (node (lf 11267803901882416) (lf 12528183700510) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 26511909) (lf 14595942033484) (lf 26511909) (lf 26511909)) (node (lf 217375) (lf 7330603494040612) (lf 217375) (lf 217375))) (node (node (lf 8468585999) (lf 25012237366) (lf 8468585999) (lf 8468585999)) (node (lf 8177644761352328) (lf 14591109146664) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32408721101) (lf 15349182918694) (lf 32408721101) (lf 32408721101)) (node (lf 212315) (lf 9023165023965226) (lf 212315) (lf 212315))))) (node (node (node (node (lf 83595) (lf 203659) (lf 8316592164207664) (lf 83595)) (node (lf 25681548943) (lf 34140126266) (lf 25681548943) (lf 25681548943)) (node (lf 11688645606021700) (lf 8457054238831660) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34288819919) (lf 16797529073712) (lf 34288819919) (lf 34288819919))) (node (node (lf 27425576068) (lf 21917397016) (lf 27425576068) (lf 27425576068)) (node (lf 25684176563) (lf 6556133374842904) (lf 25684176563) (lf 25684176563)) (node (lf 6128138514200037396) (lf 16516060864558) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779413) (lf 9023160460562440) (lf 31779413) (lf 31779413))) (node (node (lf 26147) (lf 14595423774792) (lf 26147) (lf 26147)) (node (lf 8740697631) (lf 8951419473799192) (lf 8740697631) (lf 8740697631)) (node (lf 24422989) (lf 8953348182564922) (lf 24422989) (lf 24422989)) (node (lf 9024756338244798) (lf 17616110380052) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 31321318057) (lf 28495620126) (lf 31321318057) (lf 31321318057)) (node (lf 5840188786643076100) (lf 7261745772531742) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770855) (lf 28486725716) (lf 62770855) (lf 62770855)) (node (lf 219447) (lf 8319476771639332) (lf 219447) (lf 219447)))) (node (node (node (lf 51726981) (lf 221565) (lf 8599304362041394) (lf 51726981)) (node (lf 15179471401) (lf 52492360) (lf 15179471401) (lf 15179471401)) (node (lf 32132931275) (lf 16515791380524) (lf 32132931275) (lf 32132931275)) (node (lf 15195757105) (lf 16799283079276) (lf 15195757105) (lf 15195757105))) (node (node (lf 14179607584390) (lf 22591369256) (lf 14179607584390) (lf 14179607584390)) (node (lf 94777) (lf 11977622576152) (lf 94777) (lf 94777)) (node (lf 111303) (lf 7472855227863094) (lf 111303) (lf 111303)) (node (lf 33353271) (lf 6697144399978510) (lf 33353271) (lf 33353271))) (node (node (lf 13838868007) (lf 16521179750484) (lf 13838868007) (lf 13838868007)) (node (lf 17062194719) (lf 8455815409192990) (lf 17062194719) (lf 17062194719)) (node (lf 34418834648) (lf 14182014557248) (lf 34418834648) (lf 34418834648)) (node (lf 17346916929) (lf 16799258171412) (lf 17346916929) (lf 17346916929))) (node (node (lf 8245948290253962) (lf 44101672) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 60661447) (lf 8458839066191902) (lf 60661447) (lf 60661447)) (node (lf 32407669449) (lf 29973563412) (lf 32407669449) (lf 32407669449)) (node (lf 206149) (lf 9019865952186406) (lf 206149) (lf 206149)))) (node (node (node (lf 9804452359) (lf 47793718) (lf 8319479455993912) (lf 9804452359)) (node (lf 16518490708136) (lf 32267886676) (lf 16518490708136) (lf 16518490708136)) (node (lf 13040393805) (lf 7894104549651502) (lf 13040393805) (lf 13040393805)) (node (lf 32409246385) (lf 17610473220104) (lf 32409246385) (lf 32409246385))) (node (node (lf 41758343) (lf 13770115551286) (lf 41758343) (lf 41758343)) (node (lf 16257413657) (lf 8457051554477080) (lf 16257413657) (lf 16257413657)) (node (lf 31765077) (lf 15417622970422) (lf 31765077) (lf 31765077)) (node (lf 6777925769845846072) (lf 13078728558612) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14103629349) (lf 32255047792) (lf 14103629349) (lf 14103629349)) (node (lf 25683648159) (lf 7893277768440862) (lf 25683648159) (lf 25683648159)) (node (lf 120483) (lf 14045649344584) (lf 120483) (lf 120483)) (node (lf 34556985536) (lf 8315216164049956) (lf 34556985536) (lf 34556985536))) (node (node (lf 62218925) (lf 24473267246) (lf 62218925) (lf 62218925)) (node (lf 27030030985) (lf 8948810281147432) (lf 27030030985) (lf 27030030985)) (node (lf 65920747) (lf 14523743364132) (lf 65920747) (lf 65920747)) (node (lf 201041) (lf 8316179042037802) (lf 201041) (lf 201041)))) (node (node (node (lf 7048439726935172) (lf 63014512) (lf 8319481066606660) (lf 7048439726935172)) (node (lf 30696997) (lf 6132958833949720) (lf 30696997) (lf 30696997)) (node (lf 30253882057) (lf 7895341500241966) (lf 30253882057) (lf 30253882057)) (node (lf 8495820645179568) (lf 8596687384761352) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 29039342216) (lf 26221279290) (lf 29039342216) (lf 29039342216)) (node (lf 50165427) (lf 13764328984600) (lf 50165427) (lf 50165427)) (node (lf 47691) (lf 8458018190561338) (lf 47691) (lf 47691)) (node (lf 13378874296035420) (lf 16240641856532) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 14107824649) (lf 27688737816) (lf 14107824649) (lf 14107824649)) (node (lf 34544647865) (lf 7190414955148318) (lf 34544647865) (lf 34544647865)) (node (lf 61196965) (lf 16520087396428) (lf 61196965) (lf 61196965)) (node (lf 197927) (lf 6697697108586532) (lf 197927) (lf 197927))) (node (node (lf 6319525391) (lf 27696602166) (lf 6319525391) (lf 6319525391)) (node (lf 20748875) (lf 8952246255009832) (lf 20748875) (lf 20748875)) (node (lf 16524545464492) (lf 14524550246442) (lf 16524545464492) (lf 16524545464492)) (node (lf 211297) (lf 9023989657692202) (lf 211297) (lf 211297)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 220075) (lf 8386136275182640) (lf 4650039322884967428)) (node (lf 23802500775) (lf 47773750) (lf 23802500775) (lf 23802500775)) (node (lf 61709003) (lf 17477328760872) (lf 61709003) (lf 61709003)) (node (lf 17075330639) (lf 16383600024618) (lf 17075330639) (lf 17075330639))) (node (node (lf 73355) (lf 83580) (lf 9023994757965904) (lf 73355)) (node (lf 30689813) (lf 7188490004479000) (lf 30689813) (lf 30689813)) (node (lf 16522794081484) (lf 14179597589550) (lf 16522794081484) (lf 16522794081484)) (node (lf 64875251) (lf 8597099701624840) (lf 64875251) (lf 64875251))) (node (node (lf 29838093454) (lf 14044996081728) (lf 29838093454) (lf 29838093454)) (node (lf 65894059) (lf 14039205845016) (lf 65894059) (lf 65894059)) (node (lf 63051) (lf 14043770296378) (lf 63051) (lf 63051)) (node (lf 6886012574028586078) (lf 13080339177492) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 23800925833) (lf 39909400) (lf 23800925833) (lf 23800925833)) (node (lf 34544644785) (lf 12803061609502) (lf 34544644785) (lf 34544644785)) (node (lf 64342693) (lf 8951426721556558) (lf 64342693) (lf 64342693)) (node (lf 216365) (lf 8386546981433380) (lf 216365) (lf 216365)))) (node (node (node (lf 5509637) (lf 217465) (lf 8601228238968880) (lf 5509637)) (node (lf 8386960926004390) (lf 30115151936) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 54893253) (lf 13767013339180) (lf 54893253) (lf 54893253)) (node (lf 34288291535) (lf 17620552712242) (lf 34288291535) (lf 34288291535))) (node (node (lf 23529856651) (lf 15419376713758) (lf 23529856651) (lf 23529856651)) (node (lf 25684176535) (lf 11840182573080) (lf 25684176535) (lf 25684176535)) (node (lf 32805858002) (lf 6768205708162102) (lf 32805858002) (lf 32805858002)) (node (lf 64349412) (lf 12113699416078) (lf 64349412) (lf 64349412))) (node (node (lf 11817509) (lf 26894727240) (lf 11817509) (lf 11817509)) (node (lf 8740691487) (lf 16513107025944) (lf 8740691487) (lf 8740691487)) (node (lf 65119) (lf 7472856570040384) (lf 65119) (lf 65119)) (node (lf 17347443313) (lf 16792278822932) (lf 17347443313) (lf 17347443313))) (node (node (lf 8175441434724488) (lf 34132786206) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 30791801541) (lf 8950595645378590) (lf 30791801541) (lf 30791801541)) (node (lf 16270021223) (lf 8953353282838624) (lf 16270021223) (lf 16270021223)) (node (lf 219451) (lf 9023988852385828) (lf 219451) (lf 219451)))) (node (node (node (lf 18632199) (lf 217471) (lf 9023440975616050) (lf 18632199)) (node (lf 32392961709) (lf 32265789516) (lf 32392961709) (lf 32392961709)) (node (lf 32132404935) (lf 7190142224722990) (lf 32132404935) (lf 32132404935)) (node (lf 15195230769) (lf 17624993693812) (lf 15195230769) (lf 15195230769))) (node (node (lf 22292997) (lf 14044990838828) (lf 22292997) (lf 22292997)) (node (lf 8739122713) (lf 7893826718952472) (lf 8739122713) (lf 8739122713)) (node (lf 108183) (lf 14043232376886) (lf 108183) (lf 108183)) (node (lf 66973367) (lf 8597650262749198) (lf 66973367) (lf 66973367))) (node (node (lf 24607805063) (lf 28505339988) (lf 24607805063) (lf 24607805063)) (node (lf 25954184879) (lf 7259821627168798) (lf 25954184879) (lf 25954184879)) (node (lf 118501) (lf 8459668263321664) (lf 118501) (lf 118501)) (node (lf 17345864257) (lf 6274247689784356) (lf 17345864257) (lf 17345864257))) (node (node (lf 14642600485) (lf 25009615916) (lf 14642600485) (lf 14642600485)) (node (lf 9816541705) (lf 15414401744926) (lf 9816541705) (lf 9816541705)) (node (lf 16524007557288) (lf 29978816532) (lf 16524007557288) (lf 16524007557288)) (node (lf 216393) (lf 6486041923969066) (lf 216393) (lf 216393)))) (node (node (node (lf 4758337233296296964) (lf 50415168) (lf 8601229312710712) (lf 4758337233296296964)) (node (lf 30176819) (lf 58781792) (lf 30176819) (lf 30176819)) (node (lf 13040392777) (lf 7050091930091566) (lf 13040392777) (lf 13040392777)) (node (lf 34557255345) (lf 8174062599686152) (lf 34557255345) (lf 34557255345))) (node (node (lf 14955029) (lf 16517144830006) (lf 14955029) (lf 14955029)) (node (lf 25818393768) (lf 7472301445513240) (lf 25818393768) (lf 25818393768)) (node (lf 23368217) (lf 17479207809078) (lf 23368217) (lf 23368217)) (node (lf 32831035) (lf 16789594458132) (lf 32831035) (lf 32831035))) (node (node (lf 14107824679) (lf 34142485624) (lf 14107824679) (lf 14107824679)) (node (lf 8950050334534830) (lf 7049402587835422) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 117349) (lf 8951425916250184) (lf 117349) (lf 117349)) (node (lf 206089) (lf 6697147352768548) (lf 206089) (lf 206089))) (node (node (lf 6589011495) (lf 27694505006) (lf 6589011495) (lf 6589011495)) (node (lf 28104297097) (lf 7190828614189096) (lf 28104297097) (lf 28104297097)) (node (lf 8812479994762410) (lf 16247770109988) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 218453) (lf 9020278805920810) (lf 218453) (lf 218453))))) (node (node (node (node (lf 83589) (lf 201065) (lf 7331017421516848) (lf 83589)) (node (lf 25682075303) (lf 27429214266) (lf 25682075303) (lf 25682075303)) (node (lf 105037) (lf 7260510700989484) (lf 105037) (lf 105037)) (node (lf 17074802223) (lf 14523746509872) (lf 17074802223) (lf 17074802223))) (node (node (lf 53288587) (lf 13424765463576) (lf 9023998516062316) (lf 53288587)) (node (lf 93751) (lf 10878109891608) (lf 93751) (lf 93751)) (node (lf 109267) (lf 14591915501614) (lf 109267) (lf 109267)) (node (lf 65922739) (lf 8175436989231112) (lf 65922739) (lf 65922739))) (node (node (lf 17055257) (lf 16518487007296) (lf 17055257) (lf 17055257)) (node (lf 99003) (lf 8458425944022040) (lf 99003) (lf 99003)) (node (lf 108235) (lf 8951424037201978) (lf 108235) (lf 108235)) (node (lf 34560931567) (lf 16791205077012) (lf 34560931567) (lf 34560931567))) (node (node (lf 24876765861) (lf 23395327006) (lf 24876765861) (lf 24876765861)) (node (lf 101059) (lf 7261196016713758) (lf 101059) (lf 101059)) (node (lf 27577895) (lf 8459670947676244) (lf 27577895) (lf 27577895)) (node (lf 212277) (lf 8598065532402724) (lf 212277) (lf 212277)))) (node (node (node (lf 18098693) (lf 201607) (lf 6697698987634738) (lf 18098693)) (node (lf 90673) (lf 34141699136) (lf 90673) (lf 90673)) (node (lf 106063) (lf 8950872402335788) (lf 106063) (lf 106063)) (node (lf 8953355324476590) (lf 16795920558136) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 27824823943) (lf 26213939230) (lf 27824823943) (lf 27824823943)) (node (lf 33201942195) (lf 6767377047903256) (lf 33201942195) (lf 33201942195)) (node (lf 45591) (lf 8949636793922614) (lf 45591) (lf 45591)) (node (lf 64342228) (lf 8174063404992526) (lf 64342228) (lf 64342228))) (node (node (lf 11842341913732) (lf 15420594372684) (lf 11842341913732) (lf 11842341913732)) (node (lf 8471211551) (lf 17475181277208) (lf 8471211551) (lf 8471211551)) (node (lf 130783) (lf 7473131447949376) (lf 130783) (lf 130783)) (node (lf 17347441249) (lf 17617720998932) (lf 17347441249) (lf 17347441249))) (node (node (lf 7931189803) (lf 25813876776) (lf 7931189803) (lf 7931189803)) (node (lf 8036082504795268) (lf 14040011151390) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267907625) (lf 32244822128) (lf 16267907625) (lf 16267907625)) (node (lf 213313) (lf 6274935152992294) (lf 213313) (lf 213313)))) (node (node (node (lf 52236935) (lf 51195928) (lf 8598068216757304) (lf 52236935)) (node (lf 32392960681) (lf 28508203086) (lf 32392960681) (lf 32392960681)) (node (lf 8389164252632262) (lf 12530330135598) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6633810031209926736) (lf 6694807132445704) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 14433815) (lf 12805219316782) (lf 14433815) (lf 14433815)) (node (lf 17068585) (lf 8949357889481752) (lf 17068585) (lf 17068585)) (node (lf 126663) (lf 7895892329801782) (lf 126663) (lf 126663)) (node (lf 17345866345) (lf 8601223675566094) (lf 17345866345) (lf 17345866345))) (node (node (lf 8104385361822854) (lf 16522790363232) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34276212399) (lf 11840988928030) (lf 34276212399) (lf 34276212399)) (node (lf 117411) (lf 16518475735104) (lf 117411) (lf 117411)) (node (lf 34560926401) (lf 8596416264948772) (lf 34560926401) (lf 34560926401))) (node (node (lf 31855040165) (lf 27693980716) (lf 31855040165) (lf 31855040165)) (node (lf 14112033289) (lf 8953344424468510) (lf 14112033289) (lf 14112033289)) (node (lf 28628555) (lf 32807643156) (lf 28628555) (lf 28628555)) (node (lf 212301) (lf 6486179362923562) (lf 212301) (lf 212301)))) (node (node (node (lf 27022135943) (lf 54101582) (lf 8389849006002238) (lf 27022135943)) (node (lf 16654588003474) (lf 62978160) (lf 16654588003474) (lf 16654588003474)) (node (lf 11829658509416520) (lf 7191379175313454) (lf 11829658509416520) (lf 11829658509416520)) (node (lf 34557254353) (lf 6485350165793800) (lf 34557254353) (lf 34557254353))) (node (node (lf 24870465161) (lf 13426116558906) (lf 24870465161) (lf 24870465161)) (node (lf 95803) (lf 8950045084254232) (lf 95803) (lf 95803)) (node (lf 56994457) (lf 7472306008916026) (lf 56994457) (lf 56994457)) (node (lf 66975419) (lf 17614499761172) (lf 66975419) (lf 66975419))) (node (node (lf 14105727525) (lf 23125317656) (lf 14105727525) (lf 14105727525)) (node (lf 98881) (lf 7893827524258846) (lf 98881) (lf 98881)) (node (lf 27576869) (lf 26876112968) (lf 27576869) (lf 27576869)) (node (lf 217369) (lf 9019315927932964) (lf 217369) (lf 217369))) (node (node (lf 8468586023) (lf 45674542) (lf 8468586023) (lf 8468586023)) (node (lf 8177645701663940) (lf 7473128226723880) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16806894125) (lf 17622159654948) (lf 16806894125) (lf 16806894125)) (node (lf 218455) (lf 8599303288299562) (lf 218455) (lf 218455))))) (node (node (node (node (lf 83591) (lf 215409) (lf 8597654826151984) (lf 83591)) (node (lf 32128197295) (lf 32261070906) (lf 32128197295) (lf 32128197295)) (node (lf 5984586550283113540) (lf 7190416834196524) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288819943) (lf 16791205094960) (lf 34288819943) (lf 34288819943))) (node (node (lf 88709) (lf 15419375140888) (lf 88709) (lf 88709)) (node (lf 5588619561984091174) (lf 7470652178059288) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 109141) (lf 15416549228590) (lf 109141) (lf 109141)) (node (lf 32828019) (lf 8598061774306312) (lf 32828019) (lf 32828019))) (node (node (lf 18979) (lf 26222852160) (lf 18979) (lf 18979)) (node (lf 97855) (lf 8458838260885528) (lf 97855) (lf 97855)) (node (lf 25475669) (lf 8952248670928954) (lf 25475669) (lf 25475669)) (node (lf 34291441343) (lf 14317562913812) (lf 34291441343) (lf 34291441343))) (node (node (lf 31321313957) (lf 26885001246) (lf 31321313957) (lf 31321313957)) (node (lf 11428729413) (lf 13215378472990) (lf 11428729413) (lf 11428729413)) (node (lf 61198023) (lf 16521160089684) (lf 61198023) (lf 61198023)) (node (lf 210231) (lf 9020690317477924) (lf 210231) (lf 210231)))) (node (node (node (lf 51712645) (lf 215421) (lf 8597655094587442) (lf 51712645)) (node (lf 8737021481) (lf 30117249096) (lf 8737021481) (lf 8737021481)) (node (lf 6020685853485732878) (lf 8951422158153772) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8953285932850350) (lf 16795922131006) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14177456166022) (lf 13770111881256) (lf 14177456166022) (lf 14177456166022)) (node (lf 8668024526163094) (lf 7893276963134488) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6165082517612825622) (lf 8457467897872438) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780455) (lf 6274519614903310) (lf 31780455) (lf 31780455))) (node (node (lf 15691169481860) (lf 27431598156) (lf 15691169481860) (lf 15691169481860)) (node (lf 17062196767) (lf 7048440515153950) (lf 17062196767) (lf 17062196767)) (node (lf 6345578553394901072) (lf 14044575602752) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17347428929) (lf 16386402865172) (lf 17347428929) (lf 17347428929))) (node (node (lf 8245948290520738) (lf 28498241576) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 20746823) (lf 8458426749328414) (lf 20746823) (lf 20746823)) (node (lf 6489413298765205544) (lf 14522662278152) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 220481) (lf 6697285060158502) (lf 220481) (lf 220481)))) (node (node (node (lf 52252295) (lf 51206188) (lf 8317830188539960) (lf 52252295)) (node (lf 16516476655784) (lf 54065230) (lf 16516476655784) (lf 16516476655784)) (node (lf 8389164117101710) (lf 7190417102631982) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409246441) (lf 12662652020744) (lf 32409246441) (lf 32409246441))) (node (node (lf 48050839) (lf 16516057695790) (lf 48050839) (lf 48050839)) (node (lf 31748649) (lf 7260782894543896) (lf 31748649) (lf 31748649)) (node (lf 111193) (lf 8951423500331062) (lf 111193) (lf 111193)) (node (lf 6777925770117427256) (lf 12116652214292) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 6587436581) (lf 30115952736) (lf 6587436581) (lf 6587436581)) (node (lf 25684696735) (lf 6767377853209630) (lf 25684696735) (lf 25684696735)) (node (lf 118435) (lf 17480549986368) (lf 118435) (lf 118435)) (node (lf 34560663744) (lf 6485628801799204) (lf 34560663744) (lf 34560663744))) (node (node (lf 46488229) (lf 45150252) (lf 46488229) (lf 46488229)) (node (lf 5912387943877872648) (lf 11842330056744) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65919723) (lf 14522669618212) (lf 65919723) (lf 65919723)) (node (lf 213327) (lf 8597241703982122) (lf 213327) (lf 213327)))) (node (node (node (lf 11565309168772) (lf 58820192) (lf 9023442586228798) (lf 11565309168772)) (node (lf 14968341) (lf 66649212) (lf 14968341) (lf 14968341)) (node (lf 30253883081) (lf 13767281774638) (lf 30253883081) (lf 30253883081)) (node (lf 34557239985) (lf 6696731277808648) (lf 34557239985) (lf 34557239985))) (node (node (lf 29039342230) (lf 15418170064954) (lf 29039342230) (lf 29039342230)) (node (lf 11056284949046314) (lf 7895063669542936) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 15422343712920) (lf 8950049647657018) (lf 15422343712920) (lf 15422343712920)) (node (lf 17346914925) (lf 13079533868052) (lf 17346914925) (lf 17346914925))) (node (node (lf 7663276553) (lf 25809682456) (lf 7663276553) (lf 7663276553)) (node (lf 50691769) (lf 8949358694788126) (lf 50691769) (lf 50691769)) (node (lf 62247653) (lf 8459669873934412) (lf 62247653) (lf 62247653)) (node (lf 218399) (lf 8315765919867940) (lf 218399) (lf 218399))) (node (node (lf 14914708015) (lf 25817546806) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701663880) (lf 8459665042096168) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32408718029) (lf 15972892725286) (lf 32408718029) (lf 32408718029)) (node (lf 215387) (lf 8601227433662506) (lf 215387) (lf 215387))))) (node (node (node (node (lf 99979) (lf 211321) (lf 8386960908909616) (lf 99979)) (node (lf 32128196267) (lf 26893914176) (lf 32128196267) (lf 32128196267)) (node (lf 54893259) (lf 12804939609132) (lf 54893259) (lf 54893259)) (node (lf 34288819887) (lf 17620552187952) (lf 34288819887) (lf 34288819887))) (node (node (lf 73231) (lf 20432586264) (lf 73231) (lf 73231)) (node (lf 24878343847) (lf 7048714587756568) (lf 24878343847) (lf 24878343847)) (node (lf 6128983214411523092) (lf 8953346571952174) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16807938645) (lf 8601222870259720) (lf 16807938645) (lf 16807938645))) (node (node (lf 84643) (lf 15420057501768) (lf 84643) (lf 84643)) (node (lf 17062723131) (lf 8459662894612504) (lf 17062723131) (lf 17062723131)) (node (lf 32815701) (lf 24997064762) (lf 32815701) (lf 32815701)) (node (lf 9024755801373886) (lf 13081412923412) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 31319216777) (lf 30106239006) (lf 31319216777) (lf 31319216777)) (node (lf 5840189336398889988) (lf 7895064474849310) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868007) (lf 17483234340948) (lf 64868007) (lf 64868007)) (node (lf 220471) (lf 8600951750447140) (lf 220471) (lf 220471)))) (node (node (node (lf 69127) (lf 210303) (lf 8319478650687538) (lf 69127)) (node (lf 15183667757) (lf 34143796296) (lf 15183667757) (lf 15183667757)) (node (lf 28105873039) (lf 16515792429100) (lf 28105873039) (lf 28105873039)) (node (lf 15195755057) (lf 16799258171487) (lf 15195755057) (lf 15195755057))) (node (node (lf 47001235) (lf 26216558632) (lf 47001235) (lf 47001235)) (node (lf 17068599) (lf 8948808133663768) (lf 17068599) (lf 17068599)) (node (lf 126681) (lf 7895067696074806) (lf 126681) (lf 126681)) (node (lf 31247927) (lf 8174888038719502) (lf 31247927) (lf 31247927))) (node (node (lf 5299825134215644166) (lf 28496949332) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062190623) (lf 11566109970462) (lf 17062190623) (lf 17062190623)) (node (lf 34418834640) (lf 7895893671979072) (lf 34418834640) (lf 34418834640)) (node (lf 17346912865) (lf 17623895037972) (lf 17346912865) (lf 17346912865))) (node (node (lf 88621) (lf 44103720) (lf 88621) (lf 88621)) (node (lf 54365831) (lf 14589766969374) (lf 54365831) (lf 54365831)) (node (lf 32407669417) (lf 28364526612) (lf 32407669417) (lf 32407669417)) (node (lf 209221) (lf 8598065800838182) (lf 209221) (lf 209221)))) (node (node (node (lf 9804452357) (lf 47744566) (lf 8389848200695864) (lf 9804452357)) (node (lf 91699) (lf 55636052) (lf 91699) (lf 91699)) (node (lf 15187877453) (lf 8457054507267118) (lf 15187877453) (lf 15187877453)) (node (lf 34557255401) (lf 5851894024521736) (lf 34557255401) (lf 34557255401))) (node (node (lf 48053911) (lf 14043243649078) (lf 48053911) (lf 48053911)) (node (lf 25952612009) (lf 12802255254552) (lf 25952612009) (lf 25952612009)) (node (lf 23374361) (lf 8952248134058038) (lf 23374361) (lf 23374361)) (node (lf 128635) (lf 13491046991892) (lf 128635) (lf 128635))) (node (node (lf 7663276583) (lf 32263436400) (lf 7663276583) (lf 7663276583)) (node (lf 34275684015) (lf 11978426833950) (lf 34275684015) (lf 34275684015)) (node (lf 124611) (lf 8458432386473032) (lf 124611) (lf 124611)) (node (lf 206083) (lf 8596691142857764) (lf 206083) (lf 206083))) (node (node (lf 88741) (lf 25010140206) (lf 88741) (lf 88741)) (node (lf 31327621831) (lf 6556822717099048) (lf 31327621831) (lf 31327621831)) (node (lf 62772939) (lf 15348377084964) (lf 62772939) (lf 62772939)) (node (lf 211285) (lf 8597654020845610) (lf 211285) (lf 211285)))) (node (node (node (lf 13766483841670) (lf 61475) (lf 8600956045414468) (lf 13766483841670)) (node (lf 30696981) (lf 6414433812757528) (lf 30696981) (lf 30696981)) (node (lf 32405562061) (lf 8458291457857582) (lf 32405562061) (lf 32405562061)) (node (lf 9023792654426288) (lf 9018899852973064) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 15482395) (lf 17480968371258) (lf 15482395) (lf 15482395)) (node (lf 50165419) (lf 8950594840072216) (lf 50165419) (lf 50165419)) (node (lf 63069) (lf 13768892387386) (lf 63069) (lf 63069)) (node (lf 13378874296031324) (lf 16790399767572) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 23800925861) (lf 28494047256) (lf 23800925861) (lf 23800925861)) (node (lf 34544647857) (lf 7471889933956126) (lf 34544647857) (lf 34544647857)) (node (lf 64346853) (lf 27412983884) (lf 64346853) (lf 64346853)) (node (lf 200999) (lf 6908803342692388) (lf 200999) (lf 200999))) (node (node (lf 14910510631) (lf 28501911606) (lf 14910510631) (lf 14910510631)) (node (lf 28089931) (lf 16515254509608) (lf 28089931) (lf 28089931)) (node (lf 16317982808236) (lf 14526160865322) (lf 16317982808236) (lf 16317982808236)) (node (lf 213345) (lf 6486180168229936) (lf 213345) (lf 213345)))))) (node (node (node (node (node (lf 69253) (lf 200035) (lf 8597242509288496) (lf 69253)) (node (lf 25682075307) (lf 34139077686) (lf 25682075307) (lf 25682075307)) (node (lf 61710027) (lf 17477328762920) (lf 61710027) (lf 61710027)) (node (lf 17075330607) (lf 16795916888106) (lf 17075330607) (lf 17075330607))) (node (node (lf 87691) (lf 99964) (lf 8601235755161704) (lf 87691)) (node (lf 21181182796836) (lf 7469964983286808) (lf 21181182796836) (lf 21181182796836)) (node (lf 16522794081480) (lf 7895891256059950) (lf 16522794081480) (lf 16522794081480)) (node (lf 65923827) (lf 9019312169836552) (lf 65923827) (lf 65923827))) (node (node (lf 29846224534) (lf 14594341644352) (lf 29846224534) (lf 29846224534)) (node (lf 25684698795) (lf 14039206893592) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 8458842824288314) (lf 63003) (lf 63003)) (node (lf 6886012574028577854) (lf 15966568210452) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 31319216807) (lf 34131213336) (lf 31319216807) (lf 31319216807)) (node (lf 17618139967664) (lf 8949633572697118) (lf 17618139967664) (lf 17618139967664)) (node (lf 60132005) (lf 27681419342) (lf 60132005) (lf 60132005)) (node (lf 203057) (lf 8597653215539236) (lf 203057) (lf 203057)))) (node (node (node (lf 9703941) (lf 219513) (lf 9023440707180592) (lf 9703941)) (node (lf 8385998717799566) (lf 32262643776) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 62235341) (lf 7895341231806508) (lf 62235341) (lf 62235341)) (node (lf 34288291503) (lf 17622163324978) (lf 34288291503) (lf 34288291503))) (node (node (lf 27824823947) (lf 16518888349726) (lf 27824823947) (lf 27824823947)) (node (lf 33200369319) (lf 8948670694709272) (lf 33200369319) (lf 33200369319)) (node (lf 32805070020) (lf 7471893155181622) (lf 32805070020) (lf 32805070020)) (node (lf 64349396) (lf 5851894829828110) (lf 64349396) (lf 64349396))) (node (node (lf 11815429) (lf 17481641819208) (lf 11815429) (lf 11815429)) (node (lf 17062723119) (lf 16513108074520) (lf 17062723119) (lf 17062723119)) (node (lf 48671) (lf 13769696645184) (lf 48671) (lf 48671)) (node (lf 17347443297) (lf 17616915689492) (lf 17347443297) (lf 17347443297))) (node (node (lf 8175442375036040) (lf 23129511976) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 28642216581) (lf 7473126884546590) (lf 28642216581) (lf 28642216581)) (node (lf 16270021193) (lf 30097338464) (lf 16270021193) (lf 16270021193)) (node (lf 220475) (lf 6274522836128806) (lf 220475) (lf 220475)))) (node (node (node (lf 37556871) (lf 219519) (lf 9023990731434034) (lf 37556871)) (node (lf 25950510761) (lf 53538892) (lf 25950510761) (lf 25950510761)) (node (lf 27836386959) (lf 7260510969424942) (lf 27836386959) (lf 27836386959)) (node (lf 15195218481) (lf 5780013451320328) (lf 15195218481) (lf 15195218481))) (node (node (lf 77335) (lf 16518892019756) (lf 77335) (lf 77335)) (node (lf 16257413687) (lf 8456776676568088) (lf 16257413687) (lf 16257413687)) (node (lf 114375) (lf 14043233425462) (lf 114375) (lf 114375)) (node (lf 64868023) (lf 9019862730960910) (lf 64868023) (lf 64868023))) (node (node (lf 31052353159) (lf 17483244043348) (lf 31052353159) (lf 31052353159)) (node (lf 25954184863) (lf 7470927861274654) (lf 25954184863) (lf 25954184863)) (node (lf 120549) (lf 15418964099136) (lf 120549) (lf 120549)) (node (lf 17345856065) (lf 6485353923890212) (lf 17345856065) (lf 17345856065))) (node (node (lf 20630351141412) (lf 25814925356) (lf 20630351141412) (lf 20630351141412)) (node (lf 14112034313) (lf 8952244912832542) (lf 14112034313) (lf 14112034313)) (node (lf 16042568028328) (lf 31730751508) (lf 16042568028328) (lf 16042568028328)) (node (lf 218441) (lf 6697148158074922) (lf 218441) (lf 218441)))) (node (node (node (lf 9293627408781830) (lf 51216448) (lf 9023441780922424) (lf 9293627408781830)) (node (lf 32664022707) (lf 58783840) (lf 32664022707) (lf 32664022707)) (node (lf 15187876425) (lf 7894516866514990) (lf 15187876425) (lf 15187876425)) (node (lf 32409232049) (lf 8596275067897864) (lf 32409232049) (lf 32409232049))) (node (node (lf 7656974857) (lf 16518894641206) (lf 7656974857) (lf 7656974857)) (node (lf 25818393752) (lf 7894513913724952) (lf 25818393752) (lf 25818393752)) (node (lf 31765017) (lf 17479207811126) (lf 31765017) (lf 31765017)) (node (lf 33355323) (lf 17614231324692) (lf 33355323) (lf 33355323))) (node (node (lf 14103629321) (lf 34142485628) (lf 14103629321) (lf 14103629321)) (node (lf 8950050334534814) (lf 7190140077239326) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 28627557) (lf 15420038889544) (lf 28627557) (lf 28627557)) (node (lf 208137) (lf 8174890991509540) (lf 208137) (lf 208137))) (node (node (lf 8468586027) (lf 28499814446) (lf 8468586027) (lf 8468586027)) (node (lf 31325522569) (lf 13216719601704) (lf 31325522569) (lf 31325522569)) (node (lf 121453) (lf 16795915315236) (lf 121453) (lf 121453)) (node (lf 221525) (lf 8176266186360874) (lf 221525) (lf 221525))))) (node (node (node (node (lf 99973) (lf 202089) (lf 8175442357940272) (lf 99973)) (node (lf 23802498703) (lf 27697650746) (lf 23802498703) (lf 23802498703)) (node (lf 10891859525) (lf 7893829403307052) (lf 10891859525) (lf 10891859525)) (node (lf 17074789935) (lf 15349185540144) (lf 17074789935) (lf 17074789935))) (node (node (lf 53302923) (lf 13425302336536) (lf 9023998784497774) (lf 53302923)) (node (lf 7664854567) (lf 10878110940184) (lf 7664854567) (lf 7664854567)) (node (lf 108227) (lf 8951422426589230) (lf 108227) (lf 108227)) (node (lf 8813030826419378) (lf 8316174478635016) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25443865) (lf 16518897262656) (lf 25443865) (lf 25443865)) (node (lf 95917) (lf 14176645848088) (lf 95917) (lf 95917)) (node (lf 128723) (lf 8459667458015290) (lf 128723) (lf 128723)) (node (lf 34560931519) (lf 17615841943572) (lf 34560931519) (lf 34560931519))) (node (node (lf 23800924809) (lf 24469072926) (lf 23800924809) (lf 23800924809)) (node (lf 102083) (lf 7472302250819614) (lf 102083) (lf 102083)) (node (lf 27037223) (lf 15421648453716) (lf 27037223) (lf 27037223)) (node (lf 214325) (lf 9020278000614436) (lf 214325) (lf 214325)))) (node (node (node (lf 18106885) (lf 211325) (lf 7331017689952306) (lf 18106885)) (node (lf 6589012521) (lf 27432884296) (lf 6589012521) (lf 6589012521)) (node (lf 14919441935) (lf 14179329154092) (lf 14919441935) (lf 14919441935)) (node (lf 8460704723606702) (lf 16792278842936) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 27829018247) (lf 11979780283432) (lf 27829018247) (lf 27829018247)) (node (lf 6697699689188502) (lf 7189589516114968) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 61011) (lf 7190830493237302) (lf 61011) (lf 61011)) (node (lf 126583) (lf 9018488341415950) (lf 126583) (lf 126583))) (node (node (lf 15691170269858) (lf 16520106008652) (lf 15691170269858) (lf 15691170269858)) (node (lf 17062196791) (lf 17475181279256) (lf 17062196791) (lf 17062196791)) (node (lf 114335) (lf 7895343916161088) (lf 114335) (lf 114335)) (node (lf 17347441217) (lf 16795500060692) (lf 17347441217) (lf 17347441217))) (node (node (lf 5372024291182269986) (lf 26887622696) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632260609156) (lf 14040012199966) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298765219880) (lf 17486992437360) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 215361) (lf 6486041387098150) (lf 215361) (lf 215361)))) (node (node (node (lf 43851399) (lf 42810398) (lf 8598480533620792) (lf 43851399)) (node (lf 32397157037) (lf 30118821966) (lf 32397157037) (lf 32397157037)) (node (lf 7825252091006094) (lf 12530331184174) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6633810031209914416) (lf 11288257243144) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 40185491) (lf 13426113413166) (lf 40185491) (lf 40185491)) (node (lf 17068569) (lf 6768201681630232) (lf 17068569) (lf 17068569)) (node (lf 102039) (lf 8458842287417398) (lf 102039) (lf 102039)) (node (lf 16271069753) (lf 9023985899595790) (lf 16271069753) (lf 16271069753))) (node (node (lf 8104935117636742) (lf 30107562080) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212383) (lf 8948671500015646) (lf 34276212383) (lf 34276212383)) (node (lf 120551) (lf 16518476783680) (lf 120551) (lf 120551)) (node (lf 34560918209) (lf 9018628733160484) (lf 34560918209) (lf 34560918209))) (node (node (lf 88747) (lf 28499290156) (lf 88747) (lf 88747)) (node (lf 14114132489) (lf 21238968350) (lf 14114132489) (lf 14114132489)) (node (lf 28628523) (lf 34415116308) (lf 28628523) (lf 28628523)) (node (lf 216397) (lf 6697285597029418) (lf 216397) (lf 216397)))) (node (node (node (lf 22722974341) (lf 58769443) (lf 8600955240108094) (lf 22722974341)) (node (lf 16655124874386) (lf 34154282096) (lf 16655124874386) (lf 16655124874386)) (node (lf 28105874121) (lf 7895066622332974) (lf 28105874121) (lf 28105874121)) (node (lf 32408707761) (lf 8174200038640648) (lf 32408707761) (lf 32408707761))) (node (node (lf 29173822089) (lf 13770116599866) (lf 29173822089) (lf 29173822089)) (node (lf 8471209515) (lf 7191376222523416) (lf 8471209515) (lf 8471209515)) (node (lf 59093705) (lf 7894518477127738) (lf 59093705) (lf 59093705)) (node (lf 65922747) (lf 12117457523732) (lf 65922747) (lf 65922747))) (node (node (lf 7661177353) (lf 23393754136) (lf 7661177353) (lf 7661177353)) (node (lf 17071665) (lf 8456777481874462) (lf 17071665) (lf 17071665)) (node (lf 28625477) (lf 17481623730248) (lf 28625477) (lf 28625477)) (node (lf 220441) (lf 6486178557617188) (lf 220441) (lf 220441))) (node (node (lf 6589009423) (lf 45676590) (lf 6589009423) (lf 6589009423)) (node (lf 7614145052117128) (lf 8458290652551208) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15195216429) (lf 14522670142502) (lf 15195216429) (lf 15195216429)) (node (lf 221527) (lf 9021515756511274) (lf 221527) (lf 221527))))) (node (node (node (node (lf 99975) (lf 216433) (lf 9019867294363696) (lf 99975)) (node (lf 32124526223) (lf 48820282) (lf 32124526223) (lf 32124526223)) (node (lf 11687544482993220) (lf 7260785578898476) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32409243343) (lf 16795918460976) (lf 32409243343) (lf 32409243343))) (node (node (lf 105093) (lf 16518886776856) (lf 105093) (lf 105093)) (node (lf 5588619561984091158) (lf 8455814603886616) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15725791765) (lf 8952247060316206) (lf 15725791765) (lf 15725791765)) (node (lf 16808995413) (lf 8598474091169800) (lf 16808995413) (lf 16808995413))) (node (node (lf 20003) (lf 17480969944128) (lf 20003) (lf 20003)) (node (lf 8740697655) (lf 14588961663000) (lf 8740697655) (lf 8740697655)) (node (lf 25475661) (lf 16517670428730) (lf 25475661) (lf 25475661)) (node (lf 9024756340350174) (lf 16241715602452) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 31317117577) (lf 27421874206) (lf 31317117577) (lf 31317117577)) (node (lf 13578310213) (lf 8950045889560606) (lf 13578310213) (lf 13578310213)) (node (lf 61197991) (lf 16521161138260) (lf 61197991) (lf 61197991)) (node (lf 213303) (lf 8599302482993188) (lf 213303) (lf 213303)))) (node (node (node (lf 84613) (lf 217469) (lf 9019867562799154) (lf 84613)) (node (lf 15183667759) (lf 32264740936) (lf 15183667759) (lf 15183667759)) (node (lf 6020685853485730830) (lf 8459665578967084) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 123505) (lf 16798746208360) (lf 123505) (lf 123505))) (node (node (lf 14179603649670) (lf 15415754145832) (lf 14179603649670) (lf 14179603649670)) (node (lf 8668436978551958) (lf 8456226920750104) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111315) (lf 13218598649910) (lf 111315) (lf 111315)) (node (lf 31780407) (lf 8596688190067726) (lf 31780407) (lf 31780407))) (node (node (lf 85543) (lf 17482178690124) (lf 85543) (lf 85543)) (node (lf 8470158879) (lf 7189178004557854) (lf 8470158879) (lf 8470158879)) (node (lf 17622443339984) (lf 8950875086690368) (lf 17622443339984) (lf 17622443339984)) (node (lf 17346916977) (lf 16798721298452) (lf 17346916977) (lf 17346916977))) (node (node (lf 8245123388097674) (lf 30108860456) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 54366919) (lf 8951007962242078) (lf 54366919) (lf 54366919)) (node (lf 6489413298764681256) (lf 14523469160462) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 222127) (lf 8597241167111206) (lf 222127) (lf 222127)))) (node (node (node (lf 6977933276680327) (lf 51207214) (lf 8599305167347768) (lf 6977933276680327)) (node (lf 16518490709164) (lf 34145369166) (lf 16518490709164) (lf 16518490709164)) (node (lf 107089) (lf 7260785847333934) (lf 107089) (lf 107089)) (node (lf 34557255405) (lf 16236078442504) (lf 34557255405) (lf 34557255405))) (node (node (lf 41758355) (lf 13425310200886) (lf 41758355) (lf 41758355)) (node (lf 31748633) (lf 7471889128649752) (lf 31748633) (lf 31748633)) (node (lf 25473621) (lf 8459666921144374) (lf 25473621) (lf 25473621)) (node (lf 6777679273082794040) (lf 12254091692052) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7661178405) (lf 17484863044704) (lf 7661178405) (lf 7661178405)) (node (lf 34275686063) (lf 7048852832017438) (lf 34275686063) (lf 34275686063)) (node (lf 124651) (lf 17480549988416) (lf 124651) (lf 124651)) (node (lf 34560655552) (lf 6696735035905060) (lf 34560655552) (lf 34560655552))) (node (node (lf 46488229) (lf 45152300) (lf 46488229) (lf 46488229)) (node (lf 5912387943877871624) (lf 6415535471877160) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248651) (lf 14523474927652) (lf 62248651) (lf 62248651)) (node (lf 215375) (lf 9019454172193834) (lf 215375) (lf 215375)))) (node (node (node (lf 13764332424324) (lf 62971939) (lf 8601367556971582) (lf 13764332424324)) (node (lf 30700083) (lf 5921852599843864) (lf 30700083) (lf 30700083)) (node (lf 32401366729) (lf 8950597792862254) (lf 32401366729) (lf 32401366729)) (node (lf 9023792654438608) (lf 8174474916549640) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 14868143221896) (lf 15419384053818) (lf 14868143221896) (lf 14868143221896)) (node (lf 11056284949046298) (lf 8458013627158552) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 48733) (lf 7261749530628154) (lf 48733) (lf 48733)) (node (lf 6849983639570143324) (lf 13491852301332) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 14107828777) (lf 26883428376) (lf 14107828777) (lf 14107828777)) (node (lf 50691761) (lf 6768202486936606) (lf 50691761) (lf 50691761)) (node (lf 64344805) (lf 15420575760460) (lf 64344805) (lf 64344805)) (node (lf 198949) (lf 8597240898675748) (lf 198949) (lf 198949))) (node (node (lf 14911036943) (lf 26891292726) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701662856) (lf 15415742873640) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524545476812) (lf 14523476500522) (lf 16524545476812) (lf 16524545476812)) (node (lf 218459) (lf 9023439901874218) (lf 218459) (lf 218459))))) (node (node (node (node (lf 83603) (lf 213369) (lf 8598067143015472) (lf 83603)) (node (lf 25681546895) (lf 27430787136) (lf 25681546895) (lf 25681546895)) (node (lf 31863445189) (lf 8949635451745324) (lf 31863445189) (lf 31863445189)) (node (lf 32409231023) (lf 14524552343602) (lf 32409231023) (lf 32409231023))) (node (node (lf 10611334667) (lf 21917399064) (lf 10611334667) (lf 10611334667)) (node (lf 24878343831) (lf 7189452077160472) (lf 24878343831) (lf 24878343831)) (node (lf 6128982939130169364) (lf 23386452014) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32828005) (lf 9023985094289416) (lf 32828005) (lf 32828005))) (node (node (lf 85667) (lf 16519569137736) (lf 85667) (lf 85667)) (node (lf 8740695599) (lf 15413595389976) (lf 8740695599) (lf 8740695599)) (node (lf 32815693) (lf 17479744679994) (lf 32815693) (lf 32815693)) (node (lf 8989227831901374) (lf 13493731356692) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 31321313929) (lf 32253730846) (lf 31321313929) (lf 31321313929)) (node (lf 28642218693) (lf 8458014432464926) (lf 28642218693) (lf 28642218693)) (node (lf 60657319) (lf 17483234342996) (lf 60657319) (lf 60657319)) (node (lf 210235) (lf 9023164218658852) (lf 210235) (lf 210235)))) (node (node (node (lf 3936775) (lf 211867) (lf 8389847395389490) (lf 3936775)) (node (lf 15183667753) (lf 27702369356) (lf 15183667753) (lf 15183667753)) (node (lf 32132931271) (lf 8953346303516716) (lf 32132931271) (lf 32132931271)) (node (lf 17343766065) (lf 16799286225004) (lf 17343766065) (lf 17343766065))) (node (node (lf 28232461459) (lf 22591371304) (lf 28232461459) (lf 28232461459)) (node (lf 14970409) (lf 6556820569615384) (lf 14970409) (lf 14970409)) (node (lf 111255) (lf 8458017653690422) (lf 111255) (lf 111255)) (node (lf 66973427) (lf 8315625528123406) (lf 66973427) (lf 66973427))) (node (node (lf 5299825683971458054) (lf 28485658691) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25954186927) (lf 11566111019038) (lf 25954186927) (lf 25954186927)) (node (lf 17622443339984) (lf 14594330372160) (lf 17622443339984) (lf 17622443339984)) (node (lf 17346912833) (lf 17624968783892) (lf 17346912833) (lf 17346912833))) (node (node (lf 6588487205) (lf 34135407656) (lf 6588487205) (lf 6588487205)) (node (lf 8106588688450694) (lf 14589768017950) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31332864681) (lf 28366102548) (lf 31332864681) (lf 31332864681)) (node (lf 211273) (lf 8601364335746086) (lf 211273) (lf 211273)))) (node (node (node (lf 9808654857) (lf 51211318) (lf 8600954434801720) (lf 9808654857)) (node (lf 15494707) (lf 55638100) (lf 15494707) (lf 15494707)) (node (lf 13040393801) (lf 12805208044590) (lf 13040393801) (lf 13040393801)) (node (lf 32409244369) (lf 6203737748031496) (lf 32409244369) (lf 32409244369))) (node (node (lf 48049799) (lf 14594749278262) (lf 48049799) (lf 48049799)) (node (lf 25952611993) (lf 12802256303128) (lf 25952611993) (lf 25952611993)) (node (lf 25473609) (lf 16517134606390) (lf 25473609) (lf 25473609)) (node (lf 33356411) (lf 14315683858452) (lf 33356411) (lf 33356411))) (node (node (lf 6587436553) (lf 17487010528368) (lf 6587436553) (lf 6587436553)) (node (lf 34275683999) (lf 11978427882526) (lf 34275683999) (lf 34275683999)) (node (lf 124579) (lf 7895894745720904) (lf 124579) (lf 124579)) (node (lf 209815) (lf 9018903611069476) (lf 209815) (lf 209815))) (node (node (lf 62216869) (lf 25815449646) (lf 62216869) (lf 62216869)) (node (lf 28104298121) (lf 8949360036965416) (lf 28104298121) (lf 28104298121)) (node (lf 62772907) (lf 14524548673572) (lf 62772907) (lf 62772907)) (node (lf 212309) (lf 9019866489057322) (lf 212309) (lf 212309)))) (node (node (node (lf 13766483841668) (lf 83576) (lf 8601230923323460) (lf 13766483841668)) (node (lf 14961173) (lf 6555171302161432) (lf 14961173) (lf 14961173)) (node (lf 32405562057) (lf 14042158635054) (lf 32405562057) (lf 32405562057)) (node (lf 9023792653377712) (lf 6486037360566280) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 81439) (lf 13769707917376) (lf 81439) (lf 81439)) (node (lf 65896123) (lf 7262019845134360) (lf 65896123) (lf 65896123)) (node (lf 47643) (lf 8950599403475002) (lf 47643) (lf 47643)) (node (lf 13378667733375068) (lf 17615036634132) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 24874667685) (lf 30104666136) (lf 24874667685) (lf 24874667685)) (node (lf 50688689) (lf 7894102402167838) (lf 50688689) (lf 50688689)) (node (lf 62245573) (lf 17482160601164) (lf 62245573) (lf 62245573)) (node (lf 208167) (lf 7331015810904100) (lf 208167) (lf 208167))) (node (node (lf 8468059663) (lf 30112530486) (lf 8468059663) (lf 8468059663)) (node (lf 20747787) (lf 16515255558184) (lf 20747787) (lf 20747787)) (node (lf 16524543891628) (lf 14527771484202) (lf 16524543891628) (lf 16524543891628)) (node (lf 215393) (lf 6697286402335792) (lf 215393) (lf 215393)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x734636707881e606a85c98a8c76e8a8636326781e53b6cf8a3b663538d490493f2d00a3f2635f29489e229d635b41f8fa58d5c47e4e96283090a281250c91a250505724690558d4cca240bd03240b634f1ac8a5a88b634b297a22d8d1ca5e0834c677d882f6319506336a856315890618d0e32e8cfe2663d6633b8c58da98cdc806289633330e8eb5158d06640f455f15789a2158632f372a32b34c8df58ade2b6368632706a89da07a63232458d2e24e631f1de80f1895ca5e895616f1a9a16d8c6c88605c63172da903d8c4c5a28c3cd3636a630b359a24d8c1c1fa8bf618b246a1898c0c9e607a62ff14ba2fb17ba2f73cb8f434198f418bcc9161ca89318bbcdbe89c62eb01881353cad07e3ca62e712fa0598b8ca5e06889e208386f229d4c47311a2d58b7cdaa8758f298b6e27a40e4fd341f8fd225a62d735f8d862b162d3296a29e1a789a238c4a6f29488fe2778a6d3dacf6e3da62cf4228fb340c8fb18b2cd3236a612f35b858684b62c729786b208362c32718b4e36c62bf26f88d629a62bb09480458adc9621ea62b3297a2b1264c992268a2b31a0820d8abc52e3ccd0463cc62ab2f5a11988fe23e41e62a73d586e58a8cc36226629f296869e083629b3758dd22b14d1f2488dd234762972968dda1ac8e3d252c91a25249431cf89418a4caea2fc628f2468941401d00a40140ff29686c230e8e3903ec0fa00380fd313cc463138ac58a2cdca37d4c233088c2a2b16287160852d894ca5e1a3a2513cecf6e3ce62832ec836d89fcff689ed07e41e62772928d761918e0d89cca4a35d8676383626f35d8646893626b1db87e9899d0664184fc33f08df64119069898c4be14447af1eba25f3ef8f834198f81896d0463f062571a8a25306e820d893ca4a36f8e5288d8e0e892d0624199081891c1a207a614f85390613bad00a3ba6243401900a413623f41f8f5588ec1aa362856588dce5288ccdbe37d622f068820d73aca5273a622b2758945415c73e2514ef70318b3f3bd90563b14b3b2cf8b3a269616f3768d8a38c454f08f8b3e85b40ab08f85ca15389a62cf80a9889caee2e262232efa1ef090810e87b621f2a88d49886caae35261eb2ec810e87a62172be8bf9860c10e86061932cd8bbe86482a12e8caae2fc455b2c98d161568e2236441032e8840604083610c3c41e2cb830e86e44d309184d102ac0aa0a662130438135883c24634484d93ddcff23dd620b2a48aae2fe62072118a25880cafa35261ff2bb8d4987ec84228947731dc804587dc71224b873987cc24600984d987bc39e0dc61eb0e98371879caee87061e327589a585bc0aa0a750370428165407c55285b4f0f3c3903640761df32b8bf1876caf686961d741f9039874c6da1734edf0dea1a51d8c71a214876120fc83e2894ec33b08edd099c23a2bd8265873cb0208e8265872c71a1d8425b08e806e0ee825986ec09e0a661732c2825f08e825d740c23a85c501708e9d013c1d0563bd4ebf08e837a86e4b0f08e80762c382650d7c35e2e78f062a18ebe40548971c780a22258b321df435f2e7835d871cbaa2eb8a250a3cac6011828e2b1804636381be15b426b08e8b0a344826a00584d9870cd1235261bf08ea1bb01b825986dc23a004826986ccb0a86961af08e826986acb0a0eba1a708e806e09a61a310984ad85bc23a85b619f1c680762c38759866c71a01d8b0e1d7619708e8af60974f034158f01864c0220db618f25f856d862c9d6252618734484dd860c40e0d9617f08e825985ec23a01d8b0e09861772f1811e0dc61732c28d12137801609a616f17d9d0313484d60058a9209a5ceb2748a712ffc3c22fdcbf62a38bfd09ec23202183f609e4ee341f8ee105dcaf22e1417305c802205d4d9b73a8d9a23388b25285ceb366946e22e9461726d4ba725cd425384d9b51f948a230945d320cd9a32058470208b1a09e57ab5ea8b566114c833208dea6d65c9325c896e5d0c11e28943d35d09c9273a83d27265c930f983ce72457437409c960ff9ce559ad0424118f5d2e5cb9659a97422d4973d85ad04a3e2d0323e2616754195162d395192e5cb9659e8b4e59d4b972d58b5a5e44b932e58a8a2e4616333a84b172cca5224689d22694de30b082aa7324ddf3779cb213c9ccd377c4fa13d9c9d227ca5223888062274c8f3778c96323a0b5377e01e321a0211fbcde23778ac51f8c7ee25d87e1857c23a2c38269856cbba2ed8a25855c80e2898bb622a615327981f12dbcffa2dad0663ef4a832db8a822da614f4198ff9852c7f620b61473768e35850ca5223d8a6d84fc8062154fb73768d1a1374c677359cfe0b29d05318cc662a78c612dfc36e2f081f72f18a25078c1f625f81e1236c7961cd88da3dc905a3ed42570958b7e0d1613b11082a184dcaee2e1613315e862e84bc4be14b612b06581860756127273859636a612351494ca0889341254c91625489ee24e5593564859e160996d564d5d215e9591094c112289422b08a8251) (ReplayFast.packedGroup 6 0x860651700480ed900c9b2900651305888a90dbcbbe10c836d3b9cee621b650f13a85ed942c10e0db6507025a3b1940c032005813593fc722289646734ca46593ecc3a85147871e18dad93dcc3622664f325d889993bcd428a264eb1a68c5238e64e71998c0d938cd6636a64df12382820d164db36f8d6637b8da231c8e09935c6928a68e31312c2d680b4c433128c422b164d30538209933c13692d8251932c77e26964c74178ded8ffc9328ff8835852ca36852a3fe24c64a73e8908d3f5cdca3f747ab3fa8f863f58db21ea818e15da4a5930cf9241361372bba21e84d64bf17ba4bb3d3907592dcd0e35264b306980f192bc58636a64ab3768e3d929c0b207c64a31db8899927c1aa07c649b03581a607964972d485aa36d64432f5a44220a649330d8e2d923c7f63f7648b25e89a2079648701c87551d7c0722c1875d8fcc76a84a415728a89ae232872a8fc414b0528156011613f239a13d920c576078647f35da3e5902cf863faa40991ec1a2082647706881f18f1c1a68f1647389ea35a36f8c0a382896221b646f025834591ac726348a28d266c99a22a646716b8da9918c91a289894601c884290547af1ca8a361eb8935917e33a24e645b01c8759915e39e37b6453292819635d8f924238e098b3c8628b38e09913c10a04d644b04e81ba0824b9b2e68009911c832910ca0a37b643f28e8186350893990ecd8a1af8e3d90dc08e03b643339b8dbe907cd66907642f1aca42b3768e31909d0860658fd53b9cfb23b94c0f3038e11908c96636a641f3028e09906ca0a38264170948135904cdbe3598e09897e25e24c489385688922056377165a3753f9c76a2194c173058b5f2d78fe6406640f01a8755902cd2e2d3a2b5901cafa2fc435f06f835d2dbcb6e24c64031ca893620aa3ff3e78fc58fecf2a84b63f721ba2ce38463578d582098fcc9362da8ffa29a4fbf28d872a3ef89358fbc1ae01163eb359a3e736f8e0d8f8c97e08263df2c187598c5e31624c4d5b2018899353cd5a2a48d4d8f6cd6e26e891634b8a3a849903a40f8fd22da878a24c63d71da87f621963d306b817d8f3cfd23ee638f8568c5d8d5c13a219400b0028a858a8cdce38361933628e31860cc020a08455857c28215b613b84e8da1855ce7234ba12584ec9621e8612b1fd8861611cc0e19c8e1541fc28215750671db87d9416c06a251504706f809a26948db2f38ded0d7c1b2011423308c835d1c4c712236504328ca38d2dfc2422df5033295a155409c06e857501326ea129403c8ee8a8447311ca355402c3928604ff3090a191378c2be3784fef0b398453dbc23e84e436308c83611cdc7121cd473b1c4873924fc91624f4867291886524ec91624e4933245893129aca4229a4e0f2928e0d081ca4e0814e132928e11382ca4a3824873291887121bca4621b4863291886121aca4621a4f4f3db8f4d3c9cf6e3c94fe34028fe13e4d00a3e44f8f4028f8d3f9d05a3f94f734168f713e7d0323e74f0b40c8f093f5d0463f54feb41190413c7d0463c74fdb4198fd93e6d0663e64f1b4198f193f7d07e3f74f3f41f8f3d3d4cf524094f7b3d48f79200cff22004ecb3fc8ec92a1d0122a14fe74038a85284cfea2844fe33fb8a113f7cfe22844fdb3f98a1125acfde25a4fd73f589693e4cfda25a48033e4880109fc22e09f62bf290a2bd183c60e0da8aae0d9a3cb00c84dd14fcd1205e853e13649432758941385ca4a385612735ba12588ac91a88a410308c810186ec23e86e6187091a185851ca5a8514fb70918fb51d4c71a1d4475f1c6875d05fc92605f426308e82610a7c23e0a742a308f82a10d9c2420d94a7b2948a7929cca5229c429b08f82990a5c23e0a5429308f8291253c91a25349472468945205c72220547571c687551d6c71a1d64a7f2948a7d1dfc71e1df437709083750dac2420da437309083710dbc2420db48a329588a1226ca5622648a729588a522aca5622a4e3f2968e3d38bca5a38b4e372968e35137c24613744e309184e1136c24613644d709184d5082ca5e0824e332968e3138eca5a38e639b277a399347cd7e34761eb090a1e90c3c23e0c36177090a175850c9de85063c7011819e0794a7729489de29d63c329489de23f8a718efc1ba1ad821729782158eec6aa084ca5e08463b78b68da9083ca5a08363b301880e98ebca3236f8d668e3420f06e86be08363ab26881e98e9ca561db89a58e6ca528e663a341c8fa34028fa18e7cfca41c4f831daa14a1e98f823e64fbf89787a13b5cfbe25990663b581d58e6c8f629c638f2708e728e363971588df58e4c8e2215622f294a22d8e3d06237d638b40f8da159ad66a1b9623f2358ca1875e23e1b94fa78758fa53e1d0463e1638730084498e0cdb240e907b41f8a4a41e8e0d8dfcdce292865e35d8e0d8dec5928ddcd6e36c4f7f8d68f7d24dc91624d63732948a75610cb522d698418dbc76a1ea502b3298ebb410904640a400b0028ff23ae616f296a16d8dac2f6)) (q (ReplayFast.packedGroup 6 0x587818634d808616e85765bc8d4e66d861a6548dca1bf8622786983395b981d5bcd6f258781860218d4e1bf8d3615d9e1a1c09e7e1869a262ca86228b4983236ea56d5bcd61e0618d3616e85da12f8d4e78c84d205e86ea8d1568307e8dca3ef56278d1a07206b84d1587c5c602192fd584cdaa1588e0154ed59612f95bd031cb6203190233b29021264cdda2648e31541c7f621a513b5918e5658e51332888e353f8c1b68fb4f4f3d395bd3efc4be196a2fa3cd4f932fda1193c8c9b627195e53bace9e3ba4f1718aa12d3bae37225fa29d35ee4c236c49ef27b8e4639594d927bd4ea39b94dd25acdca2f58df9144c162084408716e85c63ef808635e8eea26d8d6e5a0857634d84be25a81860658d4e6e585121e18f163c88f2a3f2a12e90f87021968a765d1496b34d8eea26d8d6e5a0861a15d91328dc897a25a8a363f8872a24c8fba2daa25a3ca8f3e40f906a36a89ee3d3d51e3cdc19a96e49ef12f8dca3918dfe1888be253c954e07e865a35c496b8dc897a29e84be26d891635b968215d913a27b8f363b08e6e391896a542961206681fa1968d728bda12d25ae37225e8a7a95388e2545961a5948a4e06681fa196876a35c8f4e25a4f3735b951e5838a4e3cd49ef26d891635b89ee28e951e5838f37066865a238a12e5878f361da8f9144cce423a7913228ea52544ec9b629d95f65778a3a3b0a54e39b95ed3f8cd3635b861a28d913229d95f63f88be2188953944cc9b63908e9e3b0a5253f8c4be57d950637281fa196a4be37f4eeb5a0861a15d8d4e26d891635b8d3650c8fe253f8a4e066913236a903a40fa27a3f48b6a8bb95c23a78a7a29d95a23ba876a23895a944ccd3626d89163908e6e29d95b6568a55e95395aa3ba876a8f34fe334d89b635b81860659b9695587863908a766c996f13baca3a90f8932568872a5694d7b5a093361c0861a5088fbe196819a0218d6e15d84be14b8f324218d7a5308dce89c8ee739194bd35ec1fa196819a35b857612f852e3cb8f428dc897a35cc6ea17b8dba38c408752e85c616e80863ef4b9b3b98205021dc9615d861a5a08086061a5465384087245962644e913256e951a59584be07e865a2938a3a3508dca17b8f463d28f3e3c78f323ba8fe2417a262143852614b820637f818a0608d7235e81060218ae22e64fbf16e94065a08fbe16e93f98ffca3e3b056831c0a5393efc61a3ef54fb28d872a8ff4fbf17185ba35394fa50285ba4f985ba3ef85c616e92e13efc57606187023ef54fb34d85765b996c253e8dca06186fe188968278665c3961999958cc21e58c65bf08795ad24fc5c615d893e15d8d6e34b8a3a24e8fce3c9a55639ca262509493f066a5be6898d36196893d96fca2a0668d3624e8fba3ca821e56fa5bb196a12d5bed77e5dc96fa96dce7228c8ec196ccd6e28e8d2e955893a39c8fce5bf8f26898652f3f890715a0e56e5a05b2735b81922938d321e194153efc1922938d328dc89aa29e88ae29d8a3a90fa25a41a93ee8cb878639b896236594023efa54e4fc5a431779ff567ec93a67e85113c6c4be3c6570b2f88df9404d9fa8984f1b195835a7e74ed38989a213b0cd3294b4b0b15d8b2a3b08e4639c8b0a66e4ec33b099b65909b566c88d364044ec339694e92cacb2a6908e5a6894daf5c295be0879a252cace4639c9a292c2c78e3918e726c9964634ca26267ea43d254cb0a86b478f2708b291e1c9161e18fba3f38b6a3f48ec240f81d61e38dad24fe12e3cb8f1a8984787245895224fa5b20758ed23b08fd2414878596cc78a1e68fd240e8dad89fe27e29a562706681965464b2b26d89ce58947d328d89391eec7d21ee89a52c9cb2a2c989a557ac9ae26e89b257a65af66a84be686507b41e8a690efcb020efa1ad964cd6696465ab669977e19d9b3d969c9b6968cd3628da45d24dc72a24d659f8e7a231966c56288c659728e8a3e6b8659335b940d963e58e58c821e5df658f963821e58da5428ed658f5e0a58b34ca3b736fa3b63836587561821e5b565833598d6e66a657f4018a6995ecdaa8908a6995dcd6635b959995cd3064d0821e532656f34c89b628e893a3f3a25a3c9906a145838a37f656b26ea43e2f8a567896906a37f65631caa149957c8f229e43a70e9a281956c7028dc4f3b3ce9091955c9b6954cd2e28ea45d67ecfca3c850132738e4215d8e5a395901224e8a3667e9a2668c9a0a953c8fa29e59fb12f865e1baa071404ca4a35b819624589ce3ee8fce2da8f2a3f48ec240f901236b878e9529a2668c8a6e67e654b197a12d951c9ba90f8fce3c99406898942d950cd3634c963194fcd3634c94bd94ee3721ba897e8d16537849a2da8df65331c086ea823a0f2177a1ee7fd6527565965659795be35b89b634da52594bd0628cb62af58c99a66cf9b36685819635ba37e19784be8ab908594ae26637d65278eda37d854c0e617081aa85447471d1a229948cc3a38e651f30e8e3541ed07a3fd651b34b8da9860c13a) (ReplayFast.packedGroup 6 0x98aca5a247871e984cd8a98466272768945988e6223a38e6a4b266234898e5a48b661f1c8871e93d661b6109d067b382b27d866170c8a195983e60e39e8ac698292c5984c1aa269660f2b192a2982ce8639b92a9981d20a1ca9211980d26e493872a4a4645726b8a69419ca3a9158939380c8ee4194bb7394a27517ac6ae90a45e717a8a0e1794b232c88bb62b14df337c89fa38065ff2f68c9d97ed39a0519381603c21e4b6580b2968a52977980e6028e725fd4c33003802204d476301c8afe1d84c2730c8c262b165f7087930d97cd436196940d098cb2e0be8af6098800e0a65c536a4972a08795d5603ca5a294a5de6035beb6d09b5a6f9ce4e6d743a704383a52f2cbca2b14fef08b8fed6f1c99625c81e56e9c06e0114ef33bc9ba66f182ae6fa5ba70b282e26e94ef36f99c520ad9bc13b2c10e0d940c33bc8eca03065ef265897207a65cf973972d707c66a6525be397b9c1e6ec82ae6f865ef97b9ba60b49be597bc2ba0aa9bc10d8cb9e0d856bf64a96be087957597ace4664965e70258299978cb2e0a665df9778e4e39197ed977d80639697f1976e52e37f65d7194864618e96c1974c67619796ed973c65a67a65cb2cd8299971c08209f65c33a38e766d565bf042816996ece5a6d14f532d88eff3d48efd96cc08e05a60ef4c49c274db821e4b5452b14a9c5270782da6f0452b14a9c260b89bb114ac2d20bb9bc50fac3ea80f9f92100a0510fac3ea83b83d67f143eb0f383ea7fc452714a896614965af0138229963cf7a3b365873078e1195dc76a22f8865495c21e08895c9494d2564948045939cd663958e098bdc9e207a605f8bd9e427bf84f281763eb13f84ea7b062f78bd9e2a13f9ee58bdc4e613a9dbd82ce0b213f84ea7ba60b37c184f281960a77989f3213fa0b1806ce468fa54fb26c94f97e7c9be22f8a697e1ca3229a5f4f373a4e51f3c06a2bc87ce1d65e3382aa01a322a0a5589cd665895cd740b900172ec24208f824678c9f9e7d383da7e1584361082da0b082f272e584361082e60ad9cd5610e2f672f57ab2efa50909cd9a209c991559dd34e61097aa61d517b4a88b4e48e517354b821e59d516b2d1802e007871a45c917a03a87e62d3916995bd426951d2e6087932194ec0861744fcf804a02e13a9e1d3c9dffa80585de7e245173f38f261455fa70d69fa594cdeba7d083827b5652713d9e7d929c4168fbcbbe0da5e830e09e818bec0de03580458bdc2ce7a15fa71179ea17dac31e85f5f5b8049ef20e2a0897a9dea67d6a0060df9ee97d6c3820e19ec17a9dfa67e1838a7a95e3378c83ce0fc9f5978cdffe0f29f69788de2278c9eee1419dad78cc50213f9e31788e06a788850a7b762ef274a3718a8cd668a862d328b8a698abca9a2af8d4989cca2e2348a69898ca2e2328a69855c15a053804501dc0762515ce72a98ab23175b9728f9b95725ca0a2185b9736f8bd6274a3723909cea22b87f690c90823e6a26620aa46a37b5b271fd8c0a20ca4a63825a43344a20160cc4d63468d1638c56fb3528b06251565b3918dbe589cdaa8b68e09415c9d64154baf2eb8815561c072251557f73981c67774f6f8b58e393d3e34606b897e06d8212251810a01c80450efc06e0ef4f2f042816d311ce323118e3535ccdce41e4b0b288885524fc97e26787e51e3c38a7ab4087186965a5618d3635c818624f821e17180861e38a2a24e8b6a40f86ea16e8d4e3cba1268558e864d18e42795a34606b89a206d82121349e322c284be1488e3a68c9dd630a8f6d3cbcd360618f2e1c09e7d3cbce725024d731c0861a1ba893e561965a34d85c616e8d4e55f8e863968e72593965e56595be54e96fa589a0723d3951e1358f2e07e8d163d08d715bec656196957654796f38d189a203f557f16e85c624f965a021878e561861a35386ea34da0f25bc8d5e35ba57638e957e38c8bb637484d687b9a4282356f328a8d3617185ba15d8daa40e8f2a5bc959654e8f4e82381ae13456f315d85c63b092e558cce5a39c965d561c5c6021965a24f85ba5bc878e15d98321a1869e1e3a5c235b96fa561963160cc5769609b2618a9b3e39c8a323b098326865b27960862a15d8e5a962a2ae60cc68296355af8df8f3a95255879618d6e28c8e721e396fa087958656b8d6e3b056f324f94be28c965a39c85c6021878e16e857618696f29708d6e3b0a5be5be56f31868d4e59694be34c893e39c870279f85768eb85c616e81ae134a08e13ca5ae7d2a2d20c98dd674fa53207195ad596d65a52e41af06ba345596c61a24f8a2a26b85c616e94e23508d4e4c1818690f8fce8968f2641a942e15d8dca898851637f86fe1889e1a0e298213b4ce4e596493f02185c616e893e15d99b258f9b1e26e81866d38d4290f8fce3c9861a3b4493f021893e52c561f2f8961124fd61e06185ba17180865bc98321e3861a5bf893e654583335381861e385da34d85761bf86ea7869e5660c865a96c978960cd9b61888dca60c56f3))) (q (q (ReplayFast.packedGroup 6 0x4a5e2524a58d6e66795ed4a5c92a2708a2e65f8d2e66f51cf89491ce58e99ae27385969d59b1a4a5929a8628f4e6d18d221a78a3e4189b499d5e2529e099ad667c59696851cf4738d3253651cf9df8f15472e2525004f17894958e270861a4728d6e36a903a40f8f2a899a75659392ba4ad9b2e68c81963c58f4d472e25266f91ca473999e8eb8f4e1a799c19dfe2529df964e66fa7831658d6e968677f894958e270940235b8daa40fa2669d5677b51394da9db933e531a77a16fa32634c8d4e28fa7823a9a0d2270a77e85485aa4dc6783270a77a16fa32634c8d4e06a8d8a188a75641c90068b488b62068bf628fa77e4e994a22798be271da3a59dfd4b62db946d9ded4c6270861a34ca74965fd99e2db997d9ddcd6e92b677302580f1208e2662da8a3e26d8d2e24c88220344b6f232872a2db8a699dbe7324cf676b22888aa1db89119d9d05e19aa76389ea0199d7cc52205675718686229d5983634ca75b2f88df19d5ca3e8cb48232088ded9d4e2663e68a3e2f8a4459d3e19e253674b500942a8b7c5868b76747232946d9d0c9da252673f34d89399cecb460d367370d685f1563c5ae161958d35cc66a35c6733531821e4c0672f9b9a72b41681e59c9c47a18793ad9c8cd329c5a71f1588da53d8c46e18c8c121b98ca240b8f61999cb4e2d4935d656c64218d9959975e5d6999970d8cfc6e68cf8df1541cc12541671b0038012059626b27788ea89a4db340a8db14d3c47e11e934d9c5cd322f58df19c4cbde2f89a319c3cd6628f8dbe9c2cd322f58da29c1c56237b67032dc8b7a8a666ff35b8d6665c66fb34c8d366a066f70dc8a8e86b66f31c7891e26966ef51592ea90f94459bacbde327631726da315106c4221068e3d9b9e626276a3de25263c725fa3c59b8c96e26281e594ce5329b7e6de0e2837e7fa66df81283867e4451714587d19b6c19e05f66d725b898a07a63ab25ea3a902bc1a602b66d3359a3398d8c9768d860a38349e4e24ba0a1999c63699966cf276a6899b2c08e8ccc06203c45eb1ab85ea8cca4a99b1c9e607981ea03985c99b0d3fe088931d9abe6ae87866bf533a6bb08893459add33608894b18c3c9b68c366b3279a6261f281e59abc9e698987b607966ab23488ba527625f4208f4217b4fdb8dc8a7223f8ea9034c91628d8fd9033e25e1e8400303380020344da7369895636d47af2338b4e1eb66a730fa4a19a8cd6628fa69f34ca24d9a6d03a89ea6599a5ca3626da69599fcd6e163a35334ba67d67ccd3626d847e2d4a35292559776b199765a099f19a5cb4e1caa3178c58db53f5c1fa3f562df35ba2de3cd66935a093ed419c9b6419615f1ae8d8a06a85c2857496b29393e64fd9402502896a37281fa1fda52d9a3c63619093e59a2e6262528b0656187598cec9c628d872a34da3399a1c6aa8d1518f28f89c229a8ffa8998f9a34b918d9a0cd8a35f84d999fc9b6584667b2f58be25a4667734c906199cca3e1caa655968c9ce061a5a199bca3e34b872a8a2a39e24c666b25d8a7185ac94a9988d221c98db685a87a11adc1ba1ada34524dca3624d666718b863a5ba5e334b482224bf4c8f3239e31596cd6659665d328f89693efc1fa3ef6473392a4711ebc9b21eb6377191a5d1611cd7661149931ac8991200c9ce8dd47171c58801996ce5e996645728aa4552edcdbe2ed65070c2a5057dac0667da4f232738f2190fc9ba90f500f296900d402c2424024ff310c8ff18acc1a28ac66632748945996cdce18e8e0d8bdc5be06aa2f5383cd663834d873618d7e8a68c2238d61e3246a1e1995cd2e8cee33a24c664322f876a218657f28988930468891418cd66418a2318e4c09a1ed877d845c71a2ae8a9699051934648e8239c9225464d22a3a392c5462d18a464926a2f792b9843cd3634c92893f0cd423f060fb95f90713f0cfc224e518f28fa445462d18a2f58be2463518b4978bda462517b2e1917a8435b2742092638998ded48ccbd642ac8ba6c94c572ae8a96352923243da63a2ac8aa642a910e9968bd629d8e9e3159106436911634ca11542ad10e44190aa494e39a43550ab2a58aa62e190f698e8d32435813242a8bda995523343da63a2a98a969978b868e4925249a926234c9231494ca962a9a65e2e1871a99490f699692c6492928a2d3872a34da0f948cce6e1c6a652007804200e802e8e4925248c89b62d3a11283e8e9e9808d66368903a186a27a478866a80663931c687228e452631c687228e49261996c71a99490f698e8bd699692424a0872a350a0fd996cd32996665f27788ea29c665b2a58aa62e190f62f5a63a995e10e2d390d1994c9d28a36117302a115993c71a2ae8a96274a641992ce6e84666471c68aba2a589da990cd4a8a3663f3798a2598eca962ac8bf204c8bed419cd2e4196633039a63198dde22792a61b1399dc9610d0ea087909945ed17a4a64de3610a61a3789e920b59cdd98cc71a1c789e61f95fb798b9fb60e29f8998bc37e0e1a021) (ReplayFast.packedGroup 6 0x683a4ba6cc587f25e897e159506728f8a4e9e990662f8987e60d81fa67050679e990666cc9a0e19a95a959dc1fe05ca0ce7638be297e55a32a3a219290cd0e3798a8e92d483720d8a429ea95a259d5b2797c866a19d93e5666c08e03a55e379d81c674e55ab36f9b25568cbd618695e220686222fd95a21c095a9568cbd65688e9e56acd3284655a334c8bd69e7a11a37c9c7279d86f2417a0c6839820213f9f4256889de9978a7266688ae570a47256a55a32f5881a3c8a19e83fa7b2962a70e2d395a19ecd6361ca95f99e7cd3283256779ea8a4220da79e57896759e8ce9e956c6928645677021881a188a55a1c08d322fd89de8468b922f89676844679f9eaa79e29059c319a987e67098619e7c61a578881a1888d322fda79e3a7a11a79fa0d22f881ca551679f2068bf634c8a3e9e8a79e831de76072a0c94a5cd6e4a55caf07281d272b60b7359a67106cc55e15b81b21375c27808a0b631ea0c5290c6da07f8a422f58836578881a7098d4e1c08f931888d323e45c27186881a57888361b681fe2908bd69eaa7ae4bf8d32709a0c99ebc6222fd67ab20d8d4d709c1fe95b81ca372906652c483720d9c259e9cdca36f9a359e8d5b69a9965120de2ee3a7861a578862220d8bd69e7cbe261fa58a60d4837274894a9988d2220d679b82c9e46771a7971399e2d20dca3e73a88ae1c98df220d90719e4cd8a38e64c73728fd69315b276c9a0190edc3b62fd678f25c8a259d5df4679e84fe83360eb0a0844582acafa2bf894d747de460719d1d709c6da07f8a422f595e2206861a1888bf682a9e7a9d5a0ce1baa0ea95ba5d21968d3241a93fe3fa85ba3698b5270960ab57886221b681fe2908ea61c08a5a4bf881a2fd8bd682aa18a88a89d61d0a78b92da46182ac81a24485ae82a88ce51a675734c84ea13fa11a8229d027d15c838cb9b1b2d3a71d6afdd3e0719e7d578c6da07f8c6e2908ea28bb8d4e8f0a55e1868a7a22b8d3279fa37225e8f2228f862257885761ba8086418a0f203e820274f9d9e0718172948930d578cd4e3c88a3e7209e7e83481ca9d5905e41c8fa23f295e21fd8fd647395353f5ca4e3f555e3585a2f2578599b28f8a4e07e8dca9a98fde1fd9621664c9b62719abd65ecd3228f8a4e6549b1a66681fa372a32e24589b641790723f78fca66489321ca997961cd872418a58a16a97c161cd8725fd824a16a9f0d9e1ca56289677f2ec83699dec5ae3b067673b882059d8cb0286b67079c18da9284e25a284675734ca32e9d69535962ca3e9a95b1b654a6a666e581f607866a19e98b5607da2a198992d5cecd66962518f18a8692654981e62581fa3729b1a8cb4a43290933a4638a4218697399d3e18a9d357672be8d455ced4ce5a0a56d463ca42055a7565b69512463861a5bf518f5e285ae2738a3e34ca32e3b09062417907235789625e3a35a3f286923a6a43e38e97723008c3646397665ce88b284a48373e888359d5ca4205594ce9d593fd92ec66a92e675728f861a188a7561a48e9a3628e3a948a3ee50993a24f4835a1989fc99d5e56e9a994d1951c5ae96856fb5be8949463c9d6862a22a1d0a116463646f2d68a361caa315664c7f21fd900e6644a43290a5464b493461658d6e2708a2e3b0a46d951ca42087930a5a0a52b18692e592bcd6e270a4ad1a1c6868514a4395192d295193469518156290a7562708a2e16b8d3294a932a4d288ca359a57994aca2e1a48e9a3628e3236e932a2328a6a94a8ff99d5c9c228b96ca2328a6a3fea2668cb861a5b06547087930a0558a4208789c228b92ee2328a6a3fea2668cba46f186a54565fe46e0d456eb2708a2e65f4a4329092d229096ea9d5a18a88a871a1d0861a9d89345463d18e35267632708a2e352918e16b934a3598ec295167574d1a7563538e9a34c9e7e06193359d5c5ae4d29336359a5a15bac5ae9d5a18a88a861a1d096c25b98d222708a2e3b0a28a92d8d5e35990725ba900658ea2d222d96d19d5c5ae94e96d60618d363539e499d4c35e8e966a734ca7668a264939d8905d670c822420a01958ece9a9244a4328b963a290a18a88a871a1d0861a087930a3488d4a463a54697da28a19a905e89e99c1463cd822af8aa23a6a4d5290c21e4c289c228b8a42186862234ca5464be92da8a281fa3728916463905e41c8fde2078fca24c5b1b0d69b19863c97a863646f91b80ed92ee01a36fa24a5c25b1b92e85f1670ce0e806821e37395bd66fc66a8a8599f34ba751463cbe2463563b08792e1473cbe220c4f1723ba6a5055e77a3c5944e4728d6e068a29e8aca34a18a81566879b4a6d1858656b895a962415720681a28a791ca35ba34a18a963a9b391ce2708a2e6b59b2e2db8156141a339473cd6e16191cd58ec1a28a7a34a18a89e6891857653691cf2708d3236a903a89ea01a5374f179de944e89491ce3c5963a66b89ce165a25266b8d6e6d18a3e1868ec2687529735999c13c5d4da34c8f162708a2e4a5997f34d8b6d)) (q (ReplayFast.packedGroup 6 0x20c64fb1ab8e9693e65a72f5a5f9962c6ae93e47731c787711dbc21a1db64473e6a26691164bf359a2c992ece968bb597730f8449204c9d2561a7b11dbc5ae51589ce204861e4e3a4ba2f7a58a92f8a3e9c58d324179072584a35a3f28d5e2588d6e37689de43290ce9bb93ea24687461a9876e38f94423009975962c5ae92ea58a968cd32515658b51589ce9c5906a3fa8db62d3943992fc9de3f664bb16b881292e861e92f938d960ce9685b64bf27394565138a3e2f88d323a5961285b8d6e4fa64bb16b8812187938e27394565168a3e2f88dbe3598d329c1646b511a69650e645f3fa8f8636da46a1e8481308688118cccd8a1ae8e3d329cb4e329621f36286ba948619f048835d82dce969485ba32d3a72167ac76a85a59d33a5a55d29fd9da67aa0b667448136e894551dbcd8a294a3a61db88ea0d78a7e2048a26386889981cce9629b5e6f31d8861713c726348a6516e8ca3e2739ba250485ae34ca32e3b0905e41c906a2578fd63f28fea1fda6ee7138db5794c1863f05c4f510a2ee9978e9650e8b4e5135ba328f94129a994596cbcdbe37299e95d0d7422df5acf35b858e36a59ab2ba8b8565ecd2e37d597722ea129653c516512587336285e9618ca260448815541c8ba0519505326cda63ae8c99612cfd641757d72a2a21d5f0c516512906707f821a78c47af275a22a862874284595a2352a4b62af8d0a1d189d62468a26094a752205459392fa289145c516164a35e1c0861a1eb483734c8d366cb47af1eba2f62788a728d781ea078a6d606784d261287ca1f580e29898d4e3a88e9e20686221c186f29eb97c241997d634d88355f5de1a79d8c8a79b57c385f8d4e5f597c1612c7ae27881ea069a3320784d932a98aba364a6f1604caba2ac872298f50332c98b8520dc83652f8bd634ca0e520dc1fe653a5aa66a968268647af20688368bda35e3a889e229c81ea078a6d6267819e02c80de03984d22418ea23a78a5220686221c186f29eb97c22068d4e884a41604d8dba9ef810a86b90323798aa22e198121eb99766188b4e79447af26d8a3634d87ae3f0a532612586365399766cfa5822718b4e28fa709604cd4e5f5de2213a84fa9d757c32949296353881a90581369ef810a86b97c278897d634da61a96957d75f09e2234d84ea76357c36cc9b2e9629a0d419cd4e41997fe6cb9a326d885aa34d866a82656770929ef52aaca9a2aa823e08e8b860d1518f26da45d407c00e04d460f042860d3e4df1a3e3c4f281c4cbf06a856d208ca4e07e8dca208460f0238165164c592145861a3538cbe18385be1ba8f8e6c89a2666d8d36196a0f13e3c6da2068d3283c8f8e186997a1969425183ccbe1648d4e145881a1839b2234da0d216a85865fc99b68549ace1caa1021d580de078460f1b6881a1838f8f0558bd63e4460f14586221868d320789e7e34ca0d216184ea13f997a8239f4a7da80661c3a0569d8868a407860e8469f827fd8be20f2981132fd4ce1bc87021648d4e188861a14586da2068d3232f81569eb8ea62f58df241c906a5098f8e3fa96824ff81aa362856e83285aa07881ea79d80b227984fe6189f420c097d532fcd321458e9a32f918e06a8a3e8ea81e207a856e26a89e602580f20199871463c51634c918d58ec56e1578d82137518f06aa3aa078856e0c08282607a09a79584fe7c64cbf34c997a68a858682645931458592463a626276894a2c18d4a92d8d0a32f86ea38c9ba132fe626276894a2c181ea2658cbd463e626276894a2c18ea62968cbf188a789164d4ce145861a2068cbe6e88a3e20da626276894a2c1862235295a292d8d0a2fe8e3258e869a46386ea59d968216497c16e8c516276881a20da6262528b0618686222908b0e3528d129189ad76f69ba213c9c4d32fce9a276894a18686221c08a4207a8996918483798985c607880e601aa6e5145c8369c3a4ba4c2851631b8cbe29da19e03e8b926b5619f021a7d132fce9e867857632f619f1458e9e31b881a18686229eb86f216b93ae2f7a7c682547531d58752867806a2bc83516b5d37a9f69475145d30a9f585761458cbf53a8d6696894bd145e7d60218e9e29d80fa14597fe2e4a7da6b545173a7a37225e808629d8a7a4de808603e857627386221ba8e3a32f94be9f6984a0928d3606185159f6cb5a02f9d359f5d4da3a8a7d316b8d4e8348d3652f67cf3598dce19aa3819f2c7d62e467c753a866a50c67c327489499efca8e2a48de5036d97e03683519c3e4ba186a70d9eee4b628967b79948d0a3528a8a36467b3274894a8f7a6619eac7ca41687599d7e0ca80a8c8a82f670f274a2ee294894a3a78622290a46197ecbde4eb65f32c1a45992ec836533647304783758c8e1762895d9783782027655a2b68a866a19699b968ada2a19d9951747dcae747594f19a8676653428b0a285718adc9b68c8621b21e8a25763e09a0809d8974ec5ae1619599670ca26856a75d618c9c62d388ce8ad506728f906634b9862) (ReplayFast.packedGroup 6 0x65340d31db85b2034881a20489e2206a62629c894a2c1a7aa1c6891a1d189e20798a5204448232d39505145c5aa92e40d301a8516034944501ac5a216c876e278881a01aa68a208502b51b89c69d2406b01a876e16c89e229c8a5203988222468746989894a9aca6461d0811392d8d4a2af8111208d02a034999e034882240a94b629f93fa52f86422f58d328cf4a7f11e861e4e7406b40a876e145881a1729ba229fa6269b9806a0785ba3145902a172876e16c89e229c8a7e98987ca078599f4fe94be5a094214d9c61e12d502b168881a16c876e27881aa40aa72e20880d252d94be6e8946540ac5a21db85b22788a7206aa6b28548a7f20880d24da94b652f8b529c8482329f876e16c89e229c88fe034881a9a2882136dd4769a4941529fc76e16ca35e2788a7223f8e96034881a9a294c1208c6529a894bd1d4c67670740d3034876e16ca35e1458eaa145875203488229bf876e16c89e229c984a29f48231db85b206a89e236d8822359876e1d480d216c89e229ca35e1458eaa29fca3626d892a22b88fe9be8daa40f8b6a40a872a6948ec26678a7d208c752034851651647531688d361d480d24d988218d4c72a40a482326da352359865236a903a89ea01a208635326da592208a67251e536703485b21db89e21458fd91d4c0d21db85b28d785163aa80d228d89b624a876e16c89e229ca35e23f8cea35388224d9a6723598d321ca892a206a46e4df85c21d4a09d4d9e67651e482353aa6d251d40d303485b21db89e214588224d9984b16193e94d9c5764d7c1aa07a482314585b21dba35e0348e962088a36515944e4fa8bd635ba351208c51624a85b21dba35e034a6fa3a58d8a28d892a24589e229c88ae515944e2f5a46a854a65e4d694422d487f6326a4c6300882250440d334d80d125ac76a35e40d316885b21db89e229c88ae4d7a78a0348a364d98bd625aa67e4fb496b4d793662f580d216c876e8d78e9628d89b624589e229c88ae997984a9c18969612cbd628da67e8d493f6357a7229258c0231ea4aa18aa33d4d9d35e03489b65028d6e190819a36a903a4148f2a3daa12e50ca7261b9535f16c876e8d78e9603494da28d89b69d294029f1a67d034cd3616c876e06a89e20348db715d81e9034c76e16c89e229c88ae612a78a8d780d22f581aa26d8db64d9935e96ac5c207a53671db85b22788a7222b89b6612a35e0348bd636da152997a7ce4d94db711f8b5236d53674d5a5aa4d967cf2f58d8a1a9a4aa3008c9a2d4a4964d9584b168984a1db85b28d780d206aa35e3a589b62788a7222b946e91b872a99c902a2588fc63e287a602c81f21709371612c76e16ca35e0348e9628d891699794a216887f69f3942a612a6a59f3c5b21dba35e3a594a236289e229c88ae1a9a4aa300a4969f1cbe29ecc61e4e9649728da35237c8962417a35a84a40d33a589e229c88ae536a78a51d8d8a26d89e229c88ae293a152997937a52a99f292587f63008c1240f93de1aea33292a8dba50c81fa034678b28d872a2d3a139667d99e9c2c61e4e3502b26d8a3624c4db740a8db59bbc37a905666f2d48155653cd8a208c6a692a45b3145944a5338a3e9bb94b226d8d2e9ec936e16c88224ff8d6e190819a9e29426187961e4e84823145a7b24dba6ee99b994e36294ce52c8d2e5128d4e208942685b86a617a8eb692aa70a4f4482334b89b62458a3e208a28a40f905e9258fd653187f21fd900e52767b3533a6ee52c8d2e26d891628f876e99b89e6145944a29380e685493fe35b858e0668daa995903a1c98fd21d987e62d18b829c894c59e2cd6e16ca28a417906a41d8f2a3fa8f6a14c8da60b086e59bbc76e99b89e6252a6262c194ce6538a5a206a4b69bb93fe5a094269d4c61e91866ef29687ad044ca26044a3c584ec9c684e666f51a8516512876e533a66e4db85b29d494b234ba46d99bd4ce51a89c6145944a653876e9e294b299b94269eca6ee4ff67b353394b234ba15e17086a64f48d4e19285a2826678b1dba753206a6cd9c3c1aa17081ed9c2c64a11a8cca80f670735b96115c2ca3e5c266a728fa28998fc9da06aa72d653d94e533a63e5345b2334c8d366c86697276a72d5f0cfea8c3550735981fa19a8dce9f38e0e42090863d08fea36884ee17b476f14597c21db95064c2661b36286ba82d613b24c8fc62da8f8a40fa13992ecb5236960732f18815541e4ba986876e9c292fa26d8d2e9c192f681c930228f8bd69a9930e96a92e637688ba1688df2584905e2588d6e8d6a12a4b89506300a3324b7607381ca6959c2e4ba1dba7064bd8d321fda3c24c08bd622e8a3e37c90723e8882a1c9a66196ac8ba2f587f628fa5aa8a26707997a4b99bbcd6e163a6713e1cf861e864233faa4219a9c65256a64bb92ea61a1db92ee2d385a29c864bb92e876e4c064bb1dba6ee92e8f224be92ee4bd872a34b88b285264bb92ea6a59bbd9d29a9e61a1dba6974c3a63f194a6a1986c76e4ba65ab41c8fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x52784c22838dc6081813e00243f72608a25050c07e02a8d32168822207f81069b0a6b65318d6e5a089b628e96125098bda18793a1041c07e0868222296806a07f891a5219e32989a7421d2a4b6991407f02a8d3216886da01f8e968bb8d4e834a35e173407f02a8d32168806a2938106278814212c83f68e68db629c902a2718b4e22b88e201f8d6e0669682508876e50744b32788d321688a4e1c5a39a29c88ae23884b201f8d6e190819a1cc89c62d3a2c240f90528998f6a37c86e62f68a7e2458d7a1da861e4e647335198a3a99f8bda187939101fcd3216893fa4fd90ba42c93ee26d8a3a2d3876a8c58da61cc872e40e903e412a35a2daa2663e2a2b691b8df28caa36e06088662188bd2370807e04f8c0600244b31688a4e500946e52884b252d476f1da891635e471752093f25228a3a99f8bda187939517ccda61588df112ccd6e06689c61da8916930a30d050c10627880aa34c85a273a88ae05084b28e688e236d902a2718b4e369a16a40e876a3ca941e3cd93f512cc06a0fdd3f25a09419050ca5a37689e29d4410702a8d32168821a01a810605092e25a092e5050c21a4bca39a3c892e24be930235b8a3a18796122f692d9041c21a01a92f273a88ae27485a20868a4e8e688e24b892ee4c092f635b819a2718b4e1da876e35e906a28189f28ca40ab34c85a2088806a29381fe02a84b20fd8d4e1eba6b650990de439891626d8a3a07e86363728ec28cb8fc22598d6a358905e41c906a06281823b88f3e3f78fca3fa820617c81062e989323698ad60028a8605087151eed66a36947af36286da07f86a617aa4aa30d93d205c949e19287670519d9112cc0aa01a86da3ada16e92583dd0fdc06a02a83de3628a5a246906606a89da269a326989a6ae32685c2079874e8c743df088948502ac3f690880aa1ee8d4e0fda39a34c85a20f789e229c88ae23884b2192876611ba6728cf8f563d68f5e8d6a2663faa46e3698b4e31c946205188691d9c64a16894b650a94a226d8a3a07e81463b0a32e259a76641744b334c85a212c87664ee93ce57f93c11d9c1aa3628d321688a5a1aea15e2e4a666369a0de71b903a40f863608089a68d6a266507876691b886512cd3d651b942a1aea15e18d8b924dc8b5a837447328ea2890f7c0aa1ee83f68e68d32168821a4c092fa4bb95fe4b940ab1ee8d4e0fda39a34c85a229686da07f86a696087ae27881aa29c88ae23884720f1864a05ca09a71a9d9217080aa12c9f7a0f7a03d11cc6a63628dda38f8c0216881fe11c88964f3817267c9d8e1709351225e15e2e4a66683786de92e44731b693d651ba15e1878b924dc93662d6847281147af96086a6353851a08686da1eb864a82685d60a9930211ba03e0cd83320c1a0de74a9f7a2d38b4a0008b3e97147af1a98d8a3768e3e300a5828e6821a4c087ae4b78c5270747bb0fda39a36285a20869cea27488ae23e88e21ee889606a9cb2326e74298997d68e481e5225cd32168821a4bb93024b992f61db86361da8f5e3eb906a1b9a46e79b8df11eedcea22b8d8a34c8dda1a98e3e30087ae1a98d8a3768e3e274891a29681aa72c8b321df904607947af4c0861e32643f734c85a2086806a1eb83f61ee9362225934e854941a522a6723d68f5e8998fea8a2851628e97d94d8ce968d792f14d3cd32168948a99c8f5e3fa8da62d3945d225c5a258095a65818a3a8d0a6711eec5a234c87ae0fd8d4e362821a296806a22589de4bc93c606aa1521aea0b6522941a18d9c6a29c93621ee8b528374897168821a225934e3a5a35d4d3c21a168889634c934e62a98f263e98da57fcdca28e8b4e9c7a3294d3c6ba8578b924d3a0de577d7d26ac8b5a5f7534f18d9419225cd8a34c955e58095de56986ba82d8a3a72096050fdcd4e362821a296806a37686a69608e3e4d383c6192a09a71a83f627792f206a89a68e98b323178bba28943f771a83c61b695fe27881aa17080aa26985727de88961809d920fd9fc557fc6da58195de175846e2d3a03e0cda0dd4d3c6a69608d4e086806a1b6a63e57f92f2854a676187934e12da03d99dc21a4bc86da1b7a1521878bf612d93962f6a04957fc21a98fa5821a995fe826a67655798da1708b4e2e4a0dd99dc6a63628dda38fa5824bca676170861e4d355ff086a63e1a98d8a3768e3e96086de57f93c699de15e2e4a4ba5f4cb522d397d192edd9610ba04557fcc0255795de3148b4e92e95fd98fe58252247af0868a5a01a87ae98f92f199cc64a11b86e599ac8e299a8d59991ca26210c84298965ff2388a7195ec32609664bb36988c21da903a40fa35a899886228289f637d649704c862591bca0a27da32991aca32917c9c295e496b2718a4e52f940a52a891635b819a25a64233a5a54d0a2cd8a0a25c1f4bb88c24bd4c9b4bb92da2d38bda3265ba311ea5fd21fca5a36281aa92a887e269599f40b906d4e7c95a908476f2d389c63faa45e258a2c101ac22201a45b3233a789044cc36) (ReplayFast.packedGroup 6 0x4be645b06ea3456a8c8b68b4a48e3fd59af0fc83da7e458d73768625601e0aa253894a21489d69164bcb24789222868a1e2f24d534be936a02f94652c9cb922bb853e3448b8a2c989d6354454f60199ae6a88e863959a95029c54e0a780a6269519346498d348592aa39d92a1633d8d6634992639d98cd634ce8239c98d1635d93e64a8e8e635646b39ca4699fcce7601a67ef5e1978a391978d9fad6465908e4658f67e79f98e5a39c94e99f9d4d239194cd9f8c02200480e99f7d99a023a34a05a67db394a2dd957cea295745131a585119f5c45a1b967d30238f2d20bcf9a20b64b307aa4b207867ab9d0a6262c189da078a7aa73a50472968d8a41167cf01a93759f1c6ea17343df50f83de4cb67674b6821a4c567539d484fe13ca06d9d4de4e1399e3578cde324ba62b700e801e04d5b4b009803205b58076019b4a3998e926d45b4b6d08e6a6d75aa366b9aa23969a8966bce5e3a28e8e6d258078ad9a8d5ffd9ae66d57fb5fe8e8639c97fd5fed7fa39e98055e8d7a2393979d9cfce729cf674b47b91c64a892aa5a091490ddc1160dd673f34ca46966bce7239b99ad9cbce7a68b658f3a19795000cad61e6800296387359cace723918e6e6d262432708b4e8afa242368672741c9006915426701982659c1c1160d966d3276a7293dccd12135482f1ca882d3becad63fb87363dc8ef99b0c10a03aa6da01166bf2f083719abca5e72066938b29c4999fc9ce16d8da999dc9da5be66733a7a2ed999c5be8c966578d286ea8916647008829998fdec67c082c27a365d776c84fa7c365c71b685a2564453335d853196dcbc20da648f2918a2e9235e7f79fa0d213f9f49960c91a2488d5594ecd8a38f4cfb3a68cf9947cdda38b651b005801218083960dca4ff2ab84dd93dc79a1cd439b0e6a761936c4d213580262a882a1935c9c296d4b9b28c89c23598e6e806907a56a90863218b99930e2da2ed634306f856588fe23e3a0a34192eca3239e995991ce53a1734dc3370a5d5910ce7e97459ab26b99a9664c9c2664493726c89352f1cbc691c47ab27187a91e1c9ca1e1640b391a4d945ac71e45a63f326ca4098f6c1968f64f83362a4d5356c8b23e04713014871133ec69a3568c3a125a5223758cfa2faa2d5266c99a38e638303e9d3d8decc360fd63436a98e6a6d963371aba4a93f0ca3226b8fc18c7c5f615b418b254818a86b62df36f8df98b2c92624884d98aedaa639e9a998addaaa3989a9988fdaaa3939aa585ad4d639e94e184fe13e5948e7a597613f3988e4e5935be784f8e7a6f9613f6d68e626d960df28c8a2a6cd4d5b3a6a51d0fdca5620188e60fd8d596acc9c26ac5f7b0399f797f1c5ae16195817dec9e624f81ed79be32e6755e5319ea019763cd229d0a6f974aca328cb5c83247a4fd317dc8250e4b332cc8c5d720c8d65135c6b28ca231713cc363ad5c1f34da7756acca2a9cf59eb8538df9669cd3234d99a566aca2a24c595b3728bda37e40af0a180ad63ec5a28b258cb04c938d1f6cb821f657df295a3351d3c74e25157db198865a4ed57d305194a9580c0fa2e48de1569c83a289501b3dc9019549cd2e368549f314946320188de92853ef8d49a854d8cd8a1a48e394d3c806239a4f5439cd3616c50df26281a68ae50bb2d4a37942ccd229384d873618e31419c2820d0505316b85aa5494b0f2c3894d40ac9da92689461d380453f6c8ae73a44b319084b13f4cb4e88f4f37359a3813b6c24608f8571371c9b634da2dd370c652656428b06f828936dcb5211f8ca1310cc4238f4d7b0349a691e9c76a22c87a5358cafe2bea28d075c1d63b6a36d2c7c8c21da81462c74ba766a8aea2e94c9b2738596304cd6e35e4c0719e98c92f4cd8a1a98c2292a4ba72a78bf12e6cfea3684b4b28e8fc12cfc6921c34b1f1988c122e645f32d385f12a1ca3a7944a0f3398eb527cc08e011496b26da519225cd2e16c47af28fa4411dbcd2e6b3474b52f94761ca94911cfd3de11b94d91ccc4624f74717212a485130cd2e8a244b31929885062c74a253414323e8a7104fcbda37c40ab20a9c4e37b408b22ca3f101fc28236286ba15b406b07f80aa9af813e02a806a07f822201f808a26d89c69ad948651a873e989407f088807e02a94d104fd06602ac07e1b6813e05080aa060c21a4c2413f02a806a52440ab01f86da02a813e050c9e28d7810629c413f1b6813e8e68f22022821a4c3413f73aa2ee041c8fa3aa40ab01f806a1b680aa2788fda525945e271808902ac21a4bc408b16886525ce407f07f807e9af807e168821a01a808a52494be4c2a39a26d8d36278a35e51d8a723a588ae23894da52a8b4e369896a41281aa3e2a36e02c81e5022dcea8bb89d222b8e9652494da8e688e251d94aa2718b4e67a407f168822201a8a4e07f8d3202a807e05081069b0a6b652190de4398d6e190819a24589b628ea5568c3a656584818a060903a40f87262f38ade3b88f2a3f4a26684f853214b8b1e022a32a)) (q (ReplayFast.packedGroup 6 0x2ae84da8038a5a7209e1a63583ba520c4f27b554673509ae1511d326508c0d250f4b338438b314fec5a215e9405046c11a05b53cf4f3979e35097794f3cd3234d977d18ce7f250496824fa44b312c93ce5b086325a853cf18b863e5a950472968e1a09493fa2894c4380ca03a31ca0352e5c01a00780721f98b12241a29a31041a7069a35e3a789e28d941a78d78e9e278a7fe0698b961ef80e21f2a39a88a8d4e09690462f19c2e1429bad411c25a353a6c6172898a067904629684d23ed861e9055047788a3ea13ca5d52f1ca5a98444b318d84b12e5c06203c89e292ca35e3a78bc61728d4e411928270b41a79ffa35e3a5a7ca27893ce029942201880f2069820a2e59e0d508e7fe1f2a62635388ea8e6a35e3a5a7ca2969b7e7839e1a2ce887e7848c727858e1a85698614f3e7fe9b280e223a936b023810a3cb816a1b0a7dd2e5db7e296a4b203c8b96076809a08089a63889e094a0e53e7264bff9be9aa63509a7d2f1e7fe278a62641687ca212a6e52ccd28235092c521fc8366d68d426ca46c734c8d36646423329681aa36286a6653887e269a15a2cc40a76dba35e3a58e9e9ff89e229680a62ff8252289883a4fe9d824da8bfe2f19d661898b3a75f9b6e296837a0ee812a7548ae208c9d763888d0608281ea07989a61b185c241187be03c4d0706a81a21b1423318a8c0294e8e3e35fa3aa92296fa13585ca0cf8d4e75c9d7a76185de34182312ffdd4a37498d60ee96fa7548d4e1429d852cec84e2ff40a70298dd63768e1e386a1ee11440a76db80a62968252289883a508a3324f340a7296812204c839e04a9422114844e3878e221ae823e72090de2ce81ea079831202950df06790dd508ca5a38699c14f3ca5a18998d60948a2620e93ce4fee15a21d88154f3c6ae115a4aa8eaa48a0c485c94dac61e3768a5a6db8a269ff89e220ea462752a416353806e761850a754533733a84ad4bed3ae9fc931548ce16e96da3ee38b51ab39b99292c5c692362a23a3ed8e311cec04a2b4879a24b873a4068b6508ccc721008b1646a82313efc60a5d043ab0ea9f69382c60213749638d6a27a84a89623824fa728f923121ac86a511861a14b4ee7165a2c1354cea29534767853a2d114bc52e508886a51194ba3b993363548e4252f8d4e34c8e4639b94c252d86929e4a21e30d93ce52681721988765354d4ba3b9933614b94223548fa653099be420a26674a94bd3e9c86a51194ba354821e4be85be07e869288e94be35384ba28c8d328cb859241a86623fa93ce857936a16a85168348e9a52d4d5352e94b23e992fa16b89ce35494c219a973a52f4d5352e92fa16b886a5118e9e52f8d4e34ca0d20218a76354a3813e9d4b221a94463e994c23a7a35d3e9d4b221a9446034a35e5208ea28e694b651989c63ef4ee714b886a894944514bc52e3b99336068886a511a2e28a794b2530a3d63e94ee74fe8ee6508452f508852e4cd93fa3b9d4ba5a094bd14bd3fa4be8196160942212fa25e530865e35d852e3cc90868df8ee652e63d739394bd897d4224fe92fa21a94461608eea52fa80a52c612f12fa25e8df4fa7508886a511a2e2068a25252ca29e4fe94c28df94be4208a32899a32e52e4db3372a735303cdbe303486b52f806a52c886a5308a3236c93ce19394ba359a69d36cc06a9ad886a01a94b252f8e8208992fa06886b69a1a54a508486b21a933652f806a52c820ea0394228d3a48d21cc96221c486b21a94bd01ad4be01a933621ae7f252e406b52ea12e4fe8d6e163a3d652d8e8a01a94668b08fa621a406b8f5a12e294a39a29d94be52e94b63a286da01a8eaa508a2c61ac8dda2628a7f268821295f8e3d21ad4ba8f594b63a2a12e4fe8d6e1638a528b0903a89ea4225308a7e52f806a508a2c61ac8dda25f898a268821238f97de2898a7204e8c0252687f222b886929fd4ba84b93fa8f594b63a2858e35ba2c240fa2662718b4e52088ce52f8e8a9108bd65088a7e36c64233a2864691f94bd8f5d4ba84b93fa163a3c251989c652f8e768f5a42253086465ce64238f094663a5a422674a37229e9482526897e22b876a1fda3558f5d4ba52f8e768f09466271a12e4fe8d6e3eb8fea63e612f52e820e89594c25088d669968e5e4218fea84b92fa27398fa52f612f895942252e820e530a65a4228fb21b6a3d501ae54a4fe94ba163862ea049482910905e41d8f2a3da86e611b806a84b93cda04d3fa52e858e18ba812a0586e5a04cf5e3faa811a05c46e4f3a81295294ba4fe862e40e8f2a01aa12f4cd86c28d292fa065a12da04d3fa52e8d6e163a80e8b0a39a519654b4fe94baa03862e1b694c291f908a01a8fb24cda54a4bea3d7068a35e9ff820a3aa88ae23e88f204ea3c2520949a8f59465952d3fa18b94ba91f90863cc8196952680f4fe94b215ea80b52ea80735ba4d5164cdca164680337284be16467ff2788a719fec57a1b967f71a8a3493efcdce5418fbe2d48b4e4fe94668549369923c226) (ReplayFast.packedGroup 6 0x23d81a69fc81fe015845a8d78e963908a5a0c4943251d80a616886362d3822b4a087b9054ca5a029a35e3908a6203481a6015a7fe3a78e96278863223a8aaa2ce8d4e11688ae39081524cd861e2e58c1206a819e341822a2d484d212c858e3d1831a34c8f913d1cd328264c13079833207a4b97068a2460cc81e52d4c22a1638b51248c9221374b5335b93ce95597765ac8bd618fa33d054cd4e20688ae0408486857822a99e858e1218bf631492229e7831a0cca48a054a36222a8a2238f86ae18941539228c522208152109841e38f8b4204d8dd22e54aab9ff863223aa35e3908a620348e962788e422aa814e5d1977e43997952aad2b649190e64a146338d7a7fe3a58e9e06986322aa851a206a6c62414aab8d78e963a781a618c881a9ff89063d18aaa206a7fe8d78e962418e4229880d20158e9e5b7a1522cec3b212d4aab069806a278a35e3a58e9e01581a618c881a9ff89063908a620348b3a3d188ae3908a5a5b98d8a854a16259f86ba67c8c0238f8a1e2aa4b3b34b8bd628d89b6278a35e3a580560698632206a7fe2418e422968d4e16896120ed8d5e71d8aab26987be8d846339ffa35e3908a6203488ae06881aa18c96d25b596e65b787f628d8bd62ce4633068a7fe8d78e4229880d222b86322aa977e5d88bd628f87f62cec8323e7906e9c54aab35b858e06893461e2ca362f5896a34ba44640f463335b858e5da97765e587f626d8a3634b8ec211f97021878aa908ad6d65b296e65b78d2e9e241a79ff88ae8d78e9e3a58e422968406069a39a23a80a608a9a666a69aa669c9a7e9658bd61fd891611f938e18799e693191a65c9422b29889e28d7a7fe3a58e9e01581a68e688ea10188ae3908d4e18c80d208aa6c6068971a5b187f652c89b65ca8a3e35b858611f8ec24e3861e5bb422b3908a5a06a8d8a85481e6858a7ca1ef810226991fe08a8b5271b46332788d4e069a35e9ff8e963a780568e688ea1018e4269a9a6269689b628e863265781aa85481e6858a7ca5f280e204086ba2d4936a765971518ccd6e9dd85863b0903e675a266304447f9d6a3a247341a7278a35e3a7a7fe22b8e963908a62069890611f814e2ce8632278a35e3908e963a7a7fe22b8b3a298921a2d38406015920e35394b224589b69e29a6a5c58a3a293a13a488878a02ca3f241a9e6e304c13e9c2478b74c81e2079a3669c3878a15d818e304995d488cb920cd833a078521b69180d25c4520f29680a52cec4066999a9a6a99a4e2f594fa9a29a7d069e35e3a781a6514480f07981ea0cc880d101cd229d08bfd069e35e3a58e9e9ff805629681a651384062ce81324cd4b3b857880f04c84b5101dd8e5158e422ce93e9069c9b627180a669240578d78e9e3a58e420158406483880e069847d483c4068d78e9e3908a628e691a6481d44651451ff69880d25c851a70688f47083a6c5203c406015a35e3a78e9639081a62034b3b9dd903e899813e63241a7069944d119cc7637c41a75148b3a6328466069a15e4ef4b3b76381324e3945650e984a6c6813d203c4068d78e9e3a589e29ff890605394528d784063a7943e298a35e3a7840639080d24c9414f296a34a068820a0538e22387a21a056a6f2249804601881e518cdd8e3908a5a69880d25c8a34e8d281a2082820e678a68a387a21a65a84be353a2ca711447f00691fe4889206486a6e6439920d101c0568d78e96390847e11b84068d3a34a08386c218a873e4ed93ba25693d9101c05611f880e8d78e9e3a58e42298840618c92fa4ea463311b8b3a469861e85790463d1932218c9431469c73e9fc9319411d40a9fc931d3d1c62e256934603481325244b3b11b934253893da187a15e50ba68e5018dca07e84be17b8f3e417a44204c948d11fc0568d78e96390847e8d3a34a08386c218a873e500942a535895b3728d3216884be35b8b3a27fa32a3b0905e256a3f92cecd6e17ba2fe4e78f452aad87a61da7f25a4480f015a35e3a5846211e880e8d286c24f5480f015847a11fe35e3a5831108ac22a599440710193128d78e429f3440711f8313535933e9fc94d908ad7ce03497c9069d35a11d944d040c6c28d2405729680a64a08055029e7fe278a626845a74256196fa212a5f22af8d0e437a6b1015c9e235380568d78e9e52681a68d78e9e3a589e229681e292681ea03780e60678aaa437804604898d5015c9e28d78e9e353949a70b81a63a5a7fe2968b3a92694c2411a0520c4a03e38782522898056189a34e17e85f61ab9f929b6816602984064e0a53208e9ba5015ca5a70ba35e38782529ff89e23a58b3a8129e1a069a49a0a9837a0e783ba7e49ed60158ae208a8eee3c08102029887a05b86c205a431370b94c2170948218aa05281285c270b8a5a0948a2638f89a2922a6c603783260cf8312903890604d8b128119f66203887a0e7a2d631c99ae11191a5520de1a3748dda63584d60ee948280354c3296813220e98d628954b369680d25c7549b98a8042))) (q (q (ReplayFast.packedGroup 6 0x1a386961a7862a5a296a61b196b28a898a216196855acc9c242090868998fea74aa77662756a75a29942626a0de645993e8df96a3892a4ed5a3d5522ee868e1a5869e18a989664b992664389b6161992a55dce465ce55531a386961a795ae5a2968e554957a55d95728df969b28c9082899a32d5a3c6961a793e21a593de1a3869618a968e4ed55af1a386961a7989664b992655a992a0658e4656b568f3938f395a2d68a3968e72651568b6508e4e64f5687650a806651566f82c9e45599c65e3cecd763cea37d584d08a3ec808957fcb4e3cd55871da88c23029c9693955470aba01d550d8760349851530ca2620ea4153cecf3a52c4c9b2458c9952cc19612fa285526c9e23a8a371488d3928e6922252694b229880ce8f0987661480d28b8969152ce39a033805699793aa4e593b24eb8fa64e6549b4e49222520e3c21f05297068a685488d2224e45263058a3b9488d2da49892224a5442b10b842a08452972778a7222ba65e8e6938e03393ae4e5a5a64e68a3e4a593b236f8c0a258905e9f652974e3a7664eb8a3e96980ce08393aa4e185b62738d6e34c9611498e3c24e952234e492223baa39a033a2524989856605953e616819618695ae60a5263488a3c299793ae8948eea0338a3e498940261d9296551859618689ce3b09835498ca3e8948eea0338bd64989882608985e36f8d7642a526328fa2523ba80ce498954e60989ce1868d6e1658ec260f526328fa2520338d663e99542526861a2738ec260b4fa73598dbe3e95223277a39a03392225a696868f0a37228fa65e5a5969299e8e9e5a2969e6e5a43236f968e4208d2e49852238e6939629880ce2c3c0d24ea40cf4ea9222033938e4ea8e764eb40cf2c394b20334b0f5208b0e3908a6e4e440cf2c38eea4c58b0e390a35e4e68a4e1da93aa27194822c38e428bb8d524eb92da21a9396064891628d8d2e033a352365a3cd52cd4826748b0d526d81a1659541520d3aa4e98e6e4eb407701d8951033c9b21ca88b21da80cd4e7c4129c141f707d86154dac4be81a4d8f2a88d8e4d9c4de159533760393152c3cb0e4eb52fb35f84d518cc05218c4c2b1a4a79230a8f81404cd42061a43e16090114adc69215b42db7dc82da7d74d5b1ca8d594a1c6963d352671a796f1491c8ee9284b8f2a88b8d488d3b239193ad2c3d2224e8464385c8b0d066cd76066864237384be8c1522339c93a9486c5f6135520f17fa20547fe792362842206c4eff108a5c909ecb1a2d88efe09e51cf01ca1fa90551bb276a28d3d4ccea3ad4efb025a5060a780f206aa3012b7c2ce2c6879a0148ade3be8fee2f78f51469c05a87d4f7b02481da03a4ecf3de8ece03250232bc875b01c875a862a1c92d9cb6640880c9463d5a22fe513334684dd1d5e6e61d550e701880ed41ece8a0344f9f3f889a53e4c5be362856d3d1cc1e8fd4873282887127dce5a27088be27da5768d68fb23fd908a29a89fa38349f72708d6628289f641e4bbb276a6552e5c20a297802e00e8d921ad816d2d4cd2e359a3b52cec08e018a6c12b5c6aa88b4aab7e78c1e3fda35a89ea41a9904a7f8b186b23768a7d266d13226649372718d2e95848f72ee88150fbc08a21983ee18a86e520ce2ee353a0d11f0e35e0158ea9029e74229480a507cc9a61f081f1203c24608f855d18dce5639697e918ccad693d45931b0816238f8a2222a899e085452f28e8d2e8c245175398e4e53244b35128e4e51643138ae8e723a19a9d054cd3616b918d015c0568d78e9e9ff89e2145814e0549341069c7f620c415306984b208c814e015a35e3a78e962788a5a0548312029a742390942e14b863607e8a3aa00940606a880d0c4c1fe116a35e390831250b948e16486362f59376166a33d164c1fe390831250b948e910863607e8bd628f9072164a33e3f285764fe84ea8c9886a854893651c415306984b208c814e015a35e3a78e96278a7fe4d9815218c861e4cd46333768a5a1ab861e8578bf69188d4e4ea94065238be2190a0e5054c0568d78e9e3a5a7fe278815112cc14e5384233348a7424a040a70298d4d053c9e28d7a7fe3a58e9e015814e054c80e26294c1053c22a05480568d78e9e3a58e42278a7fe29684b20539366029a34e5d78d325d58d4e5d389b628e82325b38d6e5848bda187968508cc1aa170807e7168231053c4b229680a605344b316881a5053c4b2053822a05480568d78e9e9ff89e25bd85170408b96858414f08a8152069a35e3a58e429ff89e2145890618ca34a083814e18a895a46e463334c97565d395fe5cc451734c822a054a35e3a58e4218c97565d389b628ea4ee3b0906a35b8fea5b38516854966d18ce35e3a791a512cc22a05481a6015845a8d78e9639089e29ff975e499a34a068820e168814e18a998e24186e635ba6b23d797c26b9422b05481a69fc94920698056116a35e3a78e9629684b204c936612ba15e9fc85a29ff88f607fa35e390831251d90460298b4e190822912ce7fe) (ReplayFast.packedGroup 6 0x138c91e138418f01a85da247818e29490a2138ceea604418f436818e452914e2318e86270915a28c8a6a14c8ff9063c06a89480fe063a1161bd80862ae8a9635185da01084e2007862286b832d1bdc06a1bda29e268869e894878a38e9ce610a85d21c3478b2a58aa62e2806a1bda63a8a7818e1b6871a007802e39080ea24f890e3cc8d9a1e2a10618891891e2d5de99b91691b1c1322fc463718d86c51bdca5e554418f01a803a00b897e08286f68d140ff1ef806b433818e44180fe2e5907a43d8e8a43a89de449a39a29c90be43588ae35b858e993910e1e28069449cfa6428507b43d907a49490e9341c8c643d48ff00e802e29781a28d2820a23f8d9111cc4721304b974338b96326c2264264b9706390ce00e802e27994b2068a34a0828b9623fc6c205b47df34b93811f6c71a007871e00b89de1f688fe1f744731588969063cd0629485da247981203f90ce063924248f8e8a015912649089ce993924a48d821a34b8472451906a0838fea6b391b5063c0fe43390da1da8056291803a00b955e3e9a6ae993955605b86c28d1897e063a3724268e4244190f621a90be2d38c99555c20a084897e387a37103fd0ce341955603f955f015909a08690a103fce9600e802e8dc897a25f80fe3df5557294955317695272479811450c2264504d0743a952600e802e05b90ce176822652c82124268d06082552743390ea549822652c810242655271768ab22ae8de69ab94b308890a11f7c0ea1f74b1f07e8b1d4e0cdf6899a3891f6c71a1c789de23f87d92dbc9ae2db432f0cb9e2213b84f697547bf068803a00b87bd4d4dede7fe837e7e64deb28f89161ca89b23f58f963ee882a37a8931469cd4289b50ab2ac8aba407cde69ab4fa706e803a00b86b63dfc16e0824f3b3738c0a3844f331c687222154ee73768b9b2949c812a1c9ba2a148eb16d8d6625a480327881a22e5432f788a63613a84f27c342670cb82651efe34a08286f71a5816d1a3c68e88f9b511b1d8023a197f51a3e5c26ab8e726a5434f2b4879a469426f0d3826e28c86c61a0868e1a5869e18a86f650098ba64e8e4e3cea47e55b90822eea26693b99111bdc68e1a586f64ed46fb28ca72693b46f71a086964ee869e1a5834e09b8e7a1be92de2ee86f61a396a51bec6821a593ba1a5869e18a8f3a4f8426f0d3826e1b186821a386961a7862a62598b664b992239286fa28e990e2ee8f3a55a46fb18a834e1a7869609b992e1b19922392868e6258d768f99082899868262d995a4e0813297498f51bdc26e1a786c60d3a72a1a0868e1a5862a1bd989662d992e56ba47e2ee90826439b2289984711bdc6821a593ba0d386f61a7869637293e218a8d322e646f709b869e1b1834e9ca86821a3869618a992250098ba64e969a91f45338999d290d3c6964f7426f1a593de3b990aa4078f7e1a386961a7862a3e9a2ee39086f61be94b214c826e55e98a264089ce35b85968ff426f8bb8e4273a88ea0d3826e6229b96623453373a89de29781a291d87be1f2a7b6878434f5579b96558426f80690863cc8fea06589ce165a12620090ba14c8d222d1826e99487ca0d3935152cce421b1868e1a5869e18a940264e8bba3ce956d3e9d01e1b1868e1a5869e18a8fa6500993a6448e4626d8b5216594b13e9cf7e3728ee642a901e1a386961a78e6e3e998a2647990235b89b628e8d2e2f58dee41c906a3f28fea24c896a42e8da2849872615d97b62d19f7a55e4fa74078e6e3df8dca3b990aa1a5862a80690828998fa64f0ca3a65e4fa739b98f23e9a65e6414ee742a901e3b98f7e1b186961a7862a63898ee6368e568a89082899a5d263a50ab3b986968e693c1407cee61a5901e8e698e5407cf7e1b186961a79942407993e64599323929551407c69664f86961b18a3a64c869e1a5994263f8e4a3df8dce3b9868e1a58bd6639989a9978d7642a9909225ce6e2254ee71a5869e4f886c61a58ee640799323919935407cee61a58e4a395993d3b9cee61b1868e1a5862a4079402627989a8068d668b68f3552ce2e255b501f1a593de3dfa37e3df8ee628e96a13cdc9b22d395253b9cf363df86c61a386961a79912624991e4078ee68b89565407ce4a6464ee735da37e4218fea3b999153cdc6961a793e28bb8e423df86c61a3869618a8dce407989e64f99362718b4e1618f35407cf7e8bb8e421b1868e1a5862a554a01a359901e42194023cc8bba52c956d554c68e1a5989a35da37e4218f325548bba55c55531a5868e626862a52c501f8bb8e4280689c63598b4e4218fea3688d229f04f7f1b186821a386961a7862a62198c662e8d763df8e4263098be8f990863fa901e62985868b0501f8e698aa2f58a3e56a8d2e62c9cea6e588ea62b4f7f1a0868e1a598861a798c61b198ba18aa2ee62ca37226a89e255598be39585962d498c11b1c6c63a8a54e1a5a372957897e0828622219c10a4078f2d1e9c76a1ca87f61e98f7e21946c71a086964ee95525a38bba)) (q (ReplayFast.packedGroup 6 0x4489baa0739b7a01282a60be831a0c89bde6fd9c020208b1a07b9bfa1e680ca3b18f0609f851a147826a6fc41ef44890266ea41cf70391226ea81ce6fd831a07ba19670041ef6de91226ea81ce6fd831a85e9bfa24b8ada262896e079898225b8ada2d187e66da9bfa1e6891a07195e5073cada6da9b7a01291226ea891a262896e15d81ce07b82620a982fa0c89bde70080822c68ad2367873a6fea19a1e08b65098cada6da81ce4489baa08e8a1e286891a260898685e9bfa24b952a0b182f66f79c022bd82620c38b2e108841a2f29c0a22a963658a8c0a5854adb4489baa7da91220eb9ba90adcada0ad8b1a2d84bcb3358cc22f2512346791a51c5c91a1c5468f1a3912288f9a8d469dc0e2468d4d467c50a6de51973508d3261947171e0879a1e79bfa1c59bfd27ccaee960491f018891e249810a27c518b25ba78d45acafa960515b2468a25452df8284482ce74f416700b803a059468f1a391223968e466a4514717d832d44ac9b28bc4b4b36f8b49449d45e2349469223ca56260888e28951231a38e6a3978e526d3511f5388e5253942cb0c282c910fc55210fa4d9446d7d24f750db28c89c289f8fa5434cd2e8d443b733583b5256ce762564cfb3bf8cf9000c05200050bf3a1a24142ace56907509b3a69265066c57a06640af03580ad3e4c1aa3e4507b3629231414ce7274a4b6f161a80528bca2e2db4faf14d92193e9ce46904428b1ae8289224ca1a2244f7f0eba615047c11e81c4eff98780690a3c80e0a341d727281d5036c00e0364ee739ba3f136dce7e6e84d9b273a465364ce7663e4d733a28db5341ce4656a4c7f39da329319ce6e9c54c5728da401303c9b67074b9b3939c692e5ca3a93b4b5716890512d4ce7691b47531948751119cc7e11940cb07380c90b2c0963bf42bf13c84fa7d242bb0ae82be31982ee0ba9cdd0afc2ba7369f5e0bc9f710aec2ba0b282be0b09d190b2c2ba73f82ce80742bb0ae82ca0b19d050b6c2da2d4a63e0ae82ca7b342db2d582da0b482e27d84b577a39e860bb9e912d4c2aa0ad95452c5c8b652841170458211097c25e85f8a8e00483712b8c1c67924aab34c9465264df4679e84f282249372b8a5ad200c62224d8116200a6be85d8969038c9e603881e525aca5e8d1898a2894937084880318886963b247db977937d1dbc1ba58e46f75ca971e34b9725164ce7e1938c0d138cc52164414f0538e7239692cd053d2aa39192ad03fc0fe4aa406b1db90ce01a91069fc910d01ad106053806a1f6911e1bd91ee428a6ae36e84e247685b6200820e47da64e46b8e764798d6e28e88ff34ba39625a48031f690aa42844e3428806a1bd87da47b8a5e13847db18687da1bd90a24aa9106053912a273921663485b620091c635b88fe49c818695448ff4aa871a253a6ae3488dda6b3a4c24ab480389590a11f6d0a2895880225f87da8dc8b9a376861a3aa47db23f90da441814e200897e29181421c68aba2a5802e8dc87da8458e423a892023519212448922a46ca6064398d2e8f69d2d23fc14e87491060538ee6200897e23f89361b68aaa3aa89912aac142007803a1878135264caba2a5a2ee351a10e834493739d8e5e4b348ff16d858e4464803428803a00ba6863df414f4288a5e068814e20088fe2788b5523fc802428814e8ac81a21bd8a5e44192164ab8e5e895a34a4718d9218a858e26a89da49c8b524aa4803428a34e053d0a21bd910601a91ee05388011efcfae42195851bdc6f61dbc61a01a90c51bdd0a201a893647686f601a90a224d91da1ef910627090da1c681a2989a34a08291e618a813a28a88fe4779f9e27d8ffe47e8fea08391f61db91ad23fd0a22798fa623f49371ef910643689362648b1648b8d6648a8a32845897e27592022aaa6864674b578958d912c5c9921c6a626326499324d8a623ab8b16433910e2ae8a96351886a28c87be4418d2e26482268958b5646991952d5d2964264b1724d9115264d0da2ac8aa60f18c1e31aa11d24fcc1e1938e1524dcdda9ab48db236a2951efd10601a8e423a387be476a622243e42e236c9a28b147bf4418e7201a91f64418e5a39c92ce39089911e2ca3a469445705a84551bdc22644745db2d5a36d063cdda2969c8101ac06a44140ff34b927101ac06a436818e17680fe1f6a64e3a88d5229e88ae21a90d24438936435469f1a6a0b5176c5da03fc0fe0639841176c0fe315806914cd29234b92cd08ad27634b92b9063c5321c6a62603f806a436822a315818e445422b1c6a626176822a1a781fe176a74a34190f621a910e98286f91a7caba01085be1a484de88e453303f806a01085321bd91163a6869d1bdd0be5a0910d1a7c5be2c5453301a949a1c6a62603f90da063cd6637381fa1c6872243a886a2708a2a396891635c9aa266f88ae435908244388568998d2e23640ff428818e01a85da247803a00b8a5e03f8532125816e084869e604453329785da2479812894a29e1a78e9a25f870e845a471) (ReplayFast.packedGroup 2 0xcb4489baa0739bf6032832a09640cb70080ca6fb9b6a0bc91226ea81ce6fd806e0ee871609683be86b895240982fe7019b7a2b29c0e6fe9bde322834e2c6901a2d841cf4489baa6de806e0ee89521419c0d032d1226ea83ae4489baa073a1722b69b6a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3699591021080585),(2,276136600307031751799606276),(21,66962073),(26,105667),(29,16865318754469),(31,8984683874177686),(33,28504847017),(34,22967089928777),(41,59091609),(42,241265155160072067690461730478666),(43,6978554304994439),(48,10311773024685060),(49,529875341137308364835844),(50,28364574762),(51,45154860),(52,8812358572575),(54,4185826496017936519),(56,27017948293),(62,26887663753),(63,7895894081202784),(64,34271477401),(65,9059868627802816),(68,17555867399863),(69,25546276491),(70,14183504092806),(71,27702433451),(79,13378874294460973),(80,32405565645),(82,3500961729889246852),(83,17484863046265),(84,2310108439505023508),(85,4331345753986341440),(89,26218151055),(92,27694546063),(93,16524007542981),(95,46738579),(96,20433633823),(98,14664808352388),(99,66946747),(102,8736113192479),(105,11688645606022733),(107,49888915),(108,4440069733091471014),(117,491865409691184547768328),(120,48312968),(124,1163855207281271477711510),(125,4511883238770833074),(129,10066995192540174),(130,41757838),(131,66940575),(132,49888910),(133,25543126158),(138,8458844034624112),(140,78453),(148,33612735627),(149,4132381985512706726),(150,86181),(151,12804953034917),(153,61164169),(155,25954172462),(156,3825468013047468583),(158,1034912703362023575055),(162,17548075163271),(163,586227236880787430946968708),(164,12530342776454),(165,15829952975015),(166,15828877659782),(167,15829951401606),(168,15829952974470),(173,12674084645129765),(174,8175442374234153),(175,9023988852352533),(178,32124522121),(182,8175442374248489),(195,31319215759),(196,16518478086720),(203,32797451428),(215,6838365632402564),(216,10492439491008010),(217,12805221734026),(218,16105367754923),(219,16447085301386),(220,16105367230090),(221,16105367754383),(230,31854512772),(233,62217387),(234,46484105),(237,31870785713),(239,121509),(244,3428939867694849544),(247,15420593617996),(250,4403900197238269999),(251,108592257774362076133528995686019119),(253,17212278152909),(257,25809971776),(266,32124526239),(271,13150431563407),(277,1125826666502782163948678),(281,13378666927283761),(284,1182847685961387898424),(287,1182847508251208356909),(300,8952249477036608),(304,6849983639429622331),(308,25012299410),(309,32529542323),(310,32528492178),(311,32529540754),(312,17556538482335),(324,27833753247),(325,17484845742712),(329,10911423485731878),(330,8178123510204457),(331,4477021452534334),(332,8951425245180533),(335,32931931799),(339,17487018164353),(342,17694118477491),(343,13081444705446),(344,195449),(356,13449174318350895),(364,2310108304884669001),(374,3027304756852862243336),(377,21586252686378),(378,8988949989127855),(380,1182847685826773553720),(387,23395376777),(396,22279223282185),(397,4584116886454989352),(400,28633551013),(417,17626474054331),(419,34150121601),(423,8988952279483055),(429,48062111),(433,16524545476813),(445,7472302259470366),(446,4512202603405371),(452,2021137678232226313),(460,11973849014829),(461,11406618723912196),(463,16516060840497),(465,55939717),(466,14595961976901),(467,29046971013),(468,6768205724679711),(469,14045668520580),(470,32808999109),(471,32939020485),(472,62236869),(473,13414054901096525),(475,3429292678999260818),(476,7085755747341444),(479,15833181032070),(481,293118359199224309131521044),(482,8744173077047),(483,1755508912484799240746),(489,813190783305485917192),(490,267108216933409800419405184668230),(491,1797563733255743338486340),(494,1182775451479786942512),(495,14786179920862793),(496,32271335577),(499,31326309001),(500,11970669802986004),(502,17484855968296),(503,605618033333971494940757),(504,15970888681608),(507,8847113526539938),(512,25952867999),(515,25549696675),(516,30254930120),(517,16108059989642),(520,1182883714414269462047),(523,7515246992599323721),(524,9022685866682424),(525,16521160354416),(527,8812409389685445),(528,28642219673),(536,11759150178276422),(537,14183638325391),(538,108628),(539,11759150178274318),(540,11760048774094350),(543,32267889264),(547,33608797839),(548,16453804856975),(549,4406376756714057),(550,16383207118022),(551,15489719176334),(552,16383207117966),(553,16383207115918),(554,16383071587470),(566,34288006815),(570,3470298205888061932057),(573,16451657373322),(575,1182847721355409926712),(579,34426680991),(583,28362481289),(584,28368791186),(588,11970670340647492),(589,10281332988987913),(590,11970670340647444),(591,6886012573481468463),(592,32805067465),(593,56732356),(594,64073941),(595,64072388),(596,32928516740),(598,4406370308224567),(600,3811562971044052508237),(602,33607482527),(612,9023440985063532),(614,9024754719489166),(635,34154283641),(636,64344787),(637,2292092596138572814),(643,17692237070513),(644,6147208857128571930),(651,4511584128113225),(656,34157226682),(666,12393708111573072),(667,34423030473),(668,59093200),(669,67224265),(670,67224272),(671,8987298845783711),(672,12674635349135400),(673,8812902263321),(682,14595942312524),(693,15487026937497),(695,1967268544432590345),(696,8597646757343753),(706,17280318675652),(707,6060520997410847),(709,8458420571382349),(711,2038411621419466262),(712,4530145099213014178),(713,2264057817914350593704),(714,8952248671728186),(716,55674485),(718,6838022843211401),(719,9024748673658544),(722,4512343801244180),(724,26130210133569),(725,13216728019513),(727,290681581417453893118873634),(730,213845),(731,8606200395319),(735,7825385092896394),(739,16730165448872),(740,32273436840),(741,26130613840443),(742,26130479638625),(744,16731107346604),(745,16524545200300),(747,16314218419850),(749,26267918565943),(750,28639051417),(753,8986886527348377),(756,2356327848965063929506),(765,32274487468),(767,28504549952),(769,1848139302702573190687),(771,25855734884919),(772,14867207893654),(773,80644642084224420248501792559138),(776,4602202831495201954),(777,4367980327575576226),(778,2365785408182543543970),(780,53565575),(784,2199422118674351553584),(785,2365785724841891552930),(786,2364504092013674908169),(787,4602202692570930850),(789,1948551218563944980),(791,8458018991940160),(792,17487022103726),(793,26130210153037),(799,13378667734677569),(800,16510019230313),(803,4259575140955775544),(806,26212352577),(809,3396511017660611334704),(815,8668436978551961),(830,4602165374807793314),(833,2292234987869616190),(839,34289608370),(851,125652),(852,32405560001),(854,1660426739395105288),(856,31869743317),(860,6633563740597944873),(862,1885031172169302835231),(865,2365785725739809209506),(867,4168023892954000530),(868,13237930111316033),(870,13238136807418905),(873,13238136269230136),(875,7894102416881722),(876,5660923447027194394),(877,6633704478086300205),(880,8949636802314815),(881,4511926108057119),(887,16789599708680),(888,8174891275718697),(890,610339731838715503605279),(892,26130613856364),(896,8495405637407428),(898,32527701650),(899,13449243308651070),(900,13449243308645438),(901,13449243307596862),(907,17626477227246),(908,17626477227198),(909,17626477223102),(910,17626476174526),(911,17557085609150),(942,193393),(943,44124717),(944,1182847685961388684856),(946,25010198699),(947,5857215542374697988),(948,4581014127587148312),(949,6147102886848636936),(950,16930540701334),(951,59853357),(952,211743),(953,3885295692415298998792),(954,34284602015),(956,8178123507583017),(957,10384342939601924),(958,4149797767585010308),(959,34288804035),(960,199467),(962,217901),(963,185137),(965,16589230019247),(966,3429010225277722157),(967,215861),(968,14595412521561),(969,1755761611263844315184),(970,211767),(971,27694538374),(972,31730014915),(973,3470298135244044544585),(974,6886012572810378299),(975,211771),(976,213819),(977,605636478632801317969422),(979,14663336674463),(980,17691025178801),(984,605507027165111508561967),(986,222017),(987,2365785303046307806370),(988,32932195507),(989,207685),(990,12735691428484),(991,61170341),(992,2365785021154450566818),(993,7587727005259697220),(994,217929),(995,4402210514662869525),(996,8985303291088025),(998,213837),(999,595841864647958121852769412),(1000,219981),(1001,26267918594670),(1003,32530854579),(1004,217935),(1005,34291410578),(1007,7825386838251691),(1008,4512205961996820),(1010,219989),(1011,9019867575418928),(1012,3396511017660884226608),(1013,7444350964144305695),(1014,59091537),(1015,7444245549811274778),(1016,6836922120737924),(1017,11757088458445326),(1018,215929),(1019,20217631100425),(1020,16448427742887),(1025,220001),(1026,25684435627),(1027,17555867407561),(1028,8601358593561),(1029,12806297311397),(1030,185157),(1031,8953492082095263),(1032,32810309829),(1033,51730597),(1034,1968278032948071310474),(1035,217969),(1036,2217814681019461767318),(1037,23395376774),(1040,2256100638004920888),(1041,12528182919734),(1044,26130210144827),(1045,55941833),(1046,29046936197),(1048,1182883855705276723256),(1049,3321100183997335688),(1054,9024747328854187),(1055,6697699689193129),(1062,17555863723679),(1066,13449173917819471),(1068,6782042823897428024),(1070,6777925769438981673),(1071,2183901962205182025),(1076,11971292707461705),(1078,2310320030672798288),(1079,4511423911336160900),(1081,26883461766),(1094,14179598614031),(1095,34125180993),(1096,28364526629),(1097,7895344994361928),(1098,11970670339856969),(1100,33737500306),(1102,2347067844765442949144),(1104,13420731613761),(1105,16793237024932),(1106,2365586928871181183017),(1110,33612737226),(1114,64346835),(1116,4329377494894428712),(1118,302638770583028512721722202208),(1122,65647306),(1123,16868141275308),(1124,30115987585),(1125,14591647345196),(1130,4041356227949936686),(1134,32805062809),(1138,16518620176438),(1139,17209720670892),(1151,1211282145666303700853423),(1153,7190827285659712),(1155,8353980148448955),(1160,30244114476),(1169,16593392080073),(1173,7472301448931359),(1176,27832180383),(1184,108661),(1185,7507628783387807),(1197,4602340263054888086),(1214,17556667198643),(1229,11840996295212),(1235,17555867409094),(1236,1700313221869791634477),(1239,29039357593),(1240,17626474054327),(1241,2273315703342833151122),(1242,4401999408429559863),(1248,605618033333973108701272),(1255,12805624387215),(1264,13378874296037973),(1267,28495637022),(1275,823270997242674617246847552),(1278,47743545),(1288,3681701507733946399),(1297,3681703570264342592),(1304,31998188233),(1312,30251778201),(1319,17551303479983),(1324,26213925441),(1328,8811376986642564),(1342,4088820295309897),(1345,2310319753507403295),(1353,34149598906),(1358,6556820586915352),(1360,2217290286664230393887),(1373,4477021453319224),(1375,6204150064895001),(1379,8456776678957113),(1380,13218607067193),(1384,125675),(1385,17209720677069),(1400,8601222870259737),(1402,15420046226005),(1407,605636480077699454630968),(1408,2217218372563725529129),(1412,26334344288841),(1415,310076423789506979108778029),(1417,1182883750152165175352),(1420,8947293216883224),(1430,2292234987870138424),(1433,8813154168345),(1434,13273313110945840),(1435,8316180130486328),(1437,3429220919596309033),(1440,8606190431775),(1442,17478134841902),(1455,7893277783160878),(1466,4511927725496905),(1470,63549653),(1474,13378874296015405),(1488,8811376977467563),(1497,32946903764),(1512,8947705533481502),(1514,32123738283),(1525,125671),(1526,12530315195935),(1527,33609588429),(1534,16515256861224),(1535,4331349465914196022),(1537,64084693),(1538,29974659624),(1543,4583551325958077983),(1548,9024748271529139),(1552,30115967007),(1553,13449243306257967),(1554,13218598912057),(1560,8812203231255756),(1564,8987433864359599),(1567,14937676148402),(1587,15418978271790),(1589,34291417260),(1619,34288006839),(1622,6849983638355867181),(1629,4348766286176408742),(1631,2143431678294022500484),(1636,15421669438041),(1638,11565310743172),(1639,195441),(1641,14592988473910),(1642,23380216818244),(1647,13449243308357151),(1652,34288812751),(1658,12428896249632860),(1662,2092913248069248020),(1674,4583551327031819807),(1680,64346803),(1708,23380887906836),(1711,9023985094289433),(1715,6777925769841639991),(1717,17622163343488),(1736,15421648726624),(1737,17479759330847),(1739,8950049647425088),(1746,27694540431),(1777,58536584),(1784,7858783025449001),(1785,17486993223777),(1786,8953353283629168),(1801,2199422118262034716728),(1811,9059939230260928),(1812,7894514733742144),(1828,33611404939),(1835,16236078461465),(1836,16935246204054),(1838,13080365655087),(1845,189281),(1850,59091664),(1856,16861283309733),(1863,16242528278553),(1870,8949357889516089),(1932,15418974089240),(1940,13449174320438815),(1951,9023991546183796),(1952,1570969414151919914020),(1961,4257672983957496877),(2003,13449243306260015),(2006,2365440914417965360173),(2014,8176613294428825),(2017,12393711870980176),(2023,12393708111568457),(2025,1626381700530844226084),(2029,4257884090161715749),(2033,6767926818668601),(2054,26267918594622),(2071,14318393968720),(2088,4620284498964163128),(2089,9021517645021264),(2090,62245589),(2092,8316180130486293),(2097,8601229312710681),(2103,28485665373),(2106,3429186575054492302),(2107,15415752863784),(2110,13414054902149200),(2117,56732355),(2120,30115183736),(2121,13238136269205017),(2123,2310319816582131226),(2124,10915272985439766),(2125,32946377416),(2127,8953343619940888),(2128,34418825929),(2129,17626474052795),(2130,2092772303757417028),(2131,195425),(2132,27025822361),(2133,3735817413582200452),(2134,32139754706),(2137,4330503394799402008),(2138,32246132833),(2139,34426681015),(2141,27295045803),(2143,23129574020),(2144,3429186575054200335),(2145,32932193938),(2146,64072393),(2147,14937676148390),(2148,17626477198519),(2149,31317905573),(2151,6838367111687812),(2152,8457469122926735),(2153,59857061),(2154,64316069),(2155,30646815364),(2156,64313509),(2157,30646815371),(2158,15828877659791),(2159,45174949),(2160,64342195),(2161,31871319250),(2162,15696548432516),(2163,31853726340),(2165,13484419343478832),(2166,61167781),(2167,9058839452829868),(2168,8670639898856598),(2169,64344755),(2170,62223531),(2171,61437099),(2172,32528492167),(2175,64349417),(2176,64349421),(2177,17211737089229),(2178,32677140652),(2179,32931145362),(2180,27425592964),(2181,16868142848172),(2182,8811376986660495),(2183,17626474835631),(2184,62747819),(2185,16868545252520),(2186,55939780),(2188,13378874565257308),(2189,13378805574973505),(2190,8985096327357593),(2194,196477),(2195,2292234781706977854),(2196,50687647),(2197,49114783),(2198,215893),(2200,12393708110518857),(2201,213885),(2202,15973171958408),(2203,4477020783280695),(2204,12393710260367437),(2205,13449243308622391),(2206,211839),(2208,16309915047562),(2210,13378874294450235),(2211,32805857988),(2212,16524545479340),(2214,8989294401258658),(2215,34276195990),(2216,13449243308358715),(2217,14504766134054960),(2218,2365587066995849880141),(2219,125603),(2220,25953123993),(2221,53577388),(2223,12393710260369481),(2224,6777925770116633144),(2225,34274623126),(2226,55405747),(2227,605636479971939107771462),(2229,8989020060222626),(2230,196473),(2231,13378874565253212),(2232,30249664153),(2233,3429221881669775415),(2234,27425576073),(2235,67224277),(2237,30249676441),(2238,3500750622851404937),(2240,27026076310),(2243,13238136269744696),(2244,6777925770110085697),(2245,1182775451483416856632),(2246,16452052139151),(2247,4438134179905752214),(2248,8811376980613291),(2249,28636704409),(2251,13378874295760955),(2252,17557083483823),(2253,17556546614959),(2254,2310108438563426872),(2255,1182847509348702777392),(2256,8668436978558087),(2257,49888918),(2258,49888921),(2259,34274623129),(2261,6022413736008782918),(2262,211791),(2263,67224217),(2264,52245128),(2265,14869220897416),(2266,2364142396675182580260),(2268,67224280),(2269,6768202503454263),(2270,17557084282573),(2271,26268053304887),(2273,6697148857535599),(2275,4331880542536047790),(2276,15833180768905),(2278,59087561),(2279,195413),(2281,8670227180917398),(2282,64843929),(2283,4477021460677176),(2284,22588494470),(2287,24607800974),(2288,63292105),(2289,3500503713500958852),(2290,32529540747),(2292,46743187),(2295,16863704746628),(2296,56966798),(2297,13449243309435966),(2299,16448965138603),(2305,16868546303148),(2306,925417295729187999923353688),(2307,14595962014345),(2309,8811376985331844),(2313,3534680502528812543513),(2314,17626476149947),(2315,17626476148383),(2317,13764333998724),(2318,17557083483807),(2319,45666839065),(2322,48053775),(2323,27425578628),(2324,605636479688952568639001),(2325,24206461151824),(2326,49901215),(2327,1182775522677467684920),(2328,17209722251948),(2330,2256065247200976952),(2332,28502748312),(2334,41759374),(2335,13449243309407287),(2336,40177721),(2337,28507738309),(2338,64828040),(2340,26199199117886),(2341,53838010),(2342,29035410055),(2343,14868151087752),(2345,16448965925035),(2346,17556546616507),(2347,13238136269226551),(2349,65923812),(2350,13378666520409645),(2351,6777926183375122488),(2354,1163827537165161588665478),(2355,4421564955622463620),(2356,27824827531),(2357,4406377430939192),(2358,12806297312423),(2359,4186143707004490404),(2360,6777926182836940856),(2362,9024755793232559),(2364,16384415342282),(2366,17555872118447),(2367,31590016658),(2368,53565587),(2370,31452649643),(2371,5660817893913539605),(2372,8388132652801695),(2373,13764332950150),(2374,24069884549),(2375,17626476174523),(2376,9024755802143919),(2377,9023984000322068),(2378,25943897112),(2379,6867784797507851290),(2380,4403828865614538797),(2381,2310319755110411801),(2382,17557083487415),(2384,14588961942040),(2385,4511930544069145),(2387,34423030477),(2390,17626477200055),(2391,32405561025),(2393,12006477221910620),(2394,1155123348945786657305),(2395,15418168782906),(2396,30106267768),(2398,48581257),(2399,8812546828638351),(2401,6886012574018337839),(2402,17626474837679),(2403,4329023654552977950),(2404,34139075191),(2406,13273321448990812),(2407,12006684053792860),(2408,25801583168),(2410,14868013200022),(2412,14177456166025),(2413,17273598859435),(2414,4331345823514292848),(2415,27690344070),(2417,24467505721),(2419,2346201817042747686455),(2420,13378874293656123),(2422,591423155223813220242458),(2424,16035036089990),(2425,15828877659785),(2426,4041356228758388782),(2427,58552473),(2428,32936923333),(2429,17475181265439),(2430,11836422675021),(2431,30255718093),(2432,4583130353959238725),(2435,2236279510273802961521),(2437,31319218341),(2438,17555872116399),(2441,55937177),(2443,4257884074858010149),(2444,15969947570841),(2449,15828877659787),(2450,2365587066789154579052),(2451,59091651),(2453,29041704601),(2454,26267917517371),(2455,59088585),(2456,59091652),(2457,28639063705),(2458,32002907853),(2460,34284612289),(2461,63548057),(2463,6777925770117415449),(2464,34290362002),(2465,25144671894),(2468,17620553760818),(2469,14664681468566),(2470,25924320133691),(2472,4477021450437182),(2473,13378874294442555),(2474,15420841304653),(2477,15421658409025),(2478,21238956609),(2479,17273598334602),(2481,13838432416406),(2482,26887659145),(2483,28641955993),(2484,28628561029),(2485,55406745),(2486,46740115),(2487,4403828865601919525),(2488,55390856),(2490,3396510735975717298221),(2491,8811376985311277),(2493,6556135953077380),(2495,8950049109503552),(2496,4602519490029769378),(2497,12805221734031),(2500,8457045773939757),(2502,23395376773),(2503,13414058129674296),(2504,2310249385975388728),(2506,8953353283631737),(2507,4330008817105420858),(2508,16522779090975),(2510,6486041818632297),(2511,4406377430949944),(2512,64072345),(2513,8458008254521933),(2515,32805066917),(2516,17616928833573),(2517,9023441790369900),(2518,13378874294442541),(2519,2254762350483164160568),(2520,31854774916),(2522,4331844943832257678),(2523,16522780684400),(2524,13766487773828),(2526,1182847685961388684825),(2527,16311526185131),(2528,4511926112775705),(2529,33609588426),(2533,8315758390299156),(2534,16242539317356),(2536,17557080081079),(2537,8953348182308464),(2538,15490524213401),(2539,32274487489),(2540,32261333036),(2542,16866931745994),(2543,34157218490),(2544,64078549),(2545,25684176024),(2548,27694538377),(2549,11271179612748856),(2551,3717662687751639684),(2552,22588495497),(2553,34150089337),(2554,8952244108312600),(2555,8952244913618974),(2556,16808968735),(2557,25146769049),(2558,11267803901881904),(2559,59089049)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29605,get4 s29605 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29605 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea876a28047ab3598a4a2d387be1da87a9360c9c68b08b4e13b8da1159c9da06aa6762528d8234485655eecd2e2d693815edc8ae33d57b36678df95ebe01213c9ed95d3d74e4ff57633a28e766d1574f509895a533446b4f4846a4db573b0a0a739329c9b634b8939230c8c23294f873e192e559ac58e59a9acd3e1cd6e1638471250dcea22b89d28a38726250a5fe4bb92f62718b4e1da8f861ef4863230876a3f9a182218573318ea6a111cca3a11c518f373918d4adc5a2612470b1c28a0d436ce72436529336292b5130ca3a1304c231c78c21285cdda4a44893285889110bc42e8c6482f28d882d3bec0623be51ff85b91fd07cc9e607c447f28f847d11cce7611c4fbf1878fbd437c9964375613295a219463c65e84b4f3739b8f35130ce7613048eb39188e940ccafa4634c2b3a68c29054c186054495b18b89591fad30a9fc92d11dcc7721fa4edb344a675311c21a5e944231089031309d026998493f307961224f4c232a58aba3094adb36281ba1af8eda30848ab1c7872222a4ac72b68c451ede2ee21a40f31ed80f107dc7ee07d8ac5327cbd632747a726c88b21e9571b16795195c1c63a19497055c0c64619496d9309cc261c8a51201a56f34ec84624f848731938c1e24f88729614e671938e6611b98465bbc57a875493b96789393bdcf2a3cf8ef55b7cd426d356d72f78bda6be56d34f6846a4dd55df3628dda1a98c61138c6c208581ae01a95dd085c6c2138816208543a30e8a77d5b3c6b285156cb90b86b2085c9a208552931ac86151cbc46a4c6419f009819e932400b1cb80093bdc5260f285e5176c8c21764c9f2348c9d056e4d20568045361cdca3bd49532548d851ceca3237287394a3d2924a38045308cb7a9c08c2294e56c30e1a04d22ac8aa01a4a0719a81fa373a12d280ca06280a2cd363e25636356b731ca01d3e5e1369f04f4719e81463d149638b38a0291440ab3028dbe28f8bd61fd89623e5905e02a4def19a8f39176c9ca02f85d9047c60a0478a25260e2ae9f042db2788ded046c0a22608a2622381190aecab62a6a1dd019c2da0ae806687356b31a387e55abde3a7bd84f281656a7781a02a13e9ff95a8e0567d282d674f4b1b2c6a06e7bc8502823569b142a00d47dddce0af9ef1358db726ed84fa6f34c4b6ee9b7613e9bd12e3ca922e342eb0ba9ea52c6cd627c484f683442eb47684ea47d40c70208b1a03142d30b49f127b682ea73442d33129d260b49d0d312c2de312489b1c7872222680695a3c32a865568768a96da5bf865e5e3566f043837144aca3644a4c2730f806a30955e7579981e5ad86665e351f747191f6526d49a76a563b0dfa029589df960e29fed585debe5519ed954ac24a7e951db54a91d9579d81e5bf55df0528211476d1da7b155af01b832d56ac24a11d9ec5561c1aa0a092af8ea856d1e3c78e4ab5567019830285f55635589de67ee84fa7e655635589dfa13a9fa9558c50613b9de1557c50680f55570da83662a3a1b5554d23e946a1ad551c37e0e09f454abd2ae7b2552b7ed9eaa0e09f05526d1c60e09dc551ae79659b47e79d487e677354670e29e794d9e6be28952af80d83867e3529713b9bb547dc3560df91f5499c50a781837e779525379f924349085021419dcd490de4e1429f1148fca8e2a4a3ca0dc52370d6866677a52338269e3a1429ef5486d21a805478f1e39f160df9fc11e3c3821e3522f805a0960e29ef5106d22e1069e2548bc4e613a9db5486e03e13b9ffd485c06685f51fb13584d22ab80320dc51f747684fe77791ef0e19e11476e62e7e251c777d9dde0e29da546cc7f631551af0249cb13e4c6923e451a73748d0a38f519f29d890518dc6364dd429b0a5829a362a341448c5868b941bf06fa191363c1ae06e82161db8d8e86e4fef3fb97ae5ec865e5ed4fef3fb866619597bd3fbd7ba19c97c538ace2a5fe97ed38ad7fa5fc8e6e5fa4a232888e2a22a4f6f3db82de0ba9ecd3dbe01e0b59f013c1ceaa29e4ef736c8bda3cf905e37f49fb27e96253b1c5c68be81e137bc1a2079426f09ba349375cdda1854d9f28e8dbe39485b623fcd6623f4d6313984ee7d24cd73ada145330de3233082260869339330d44a0879325192c64a19386525ab464b63b864a5d24c6338f8cca38c4c4f6bc8e526bb4bcb2968a563184b670208fee1e7804a3bd4b63288a4f229c476739e87652b6cdd23758c4e3db41bf3748dda36281b24d88b360a6802606f93652b4c6565ad4a1b39ba571261c23e0908449254cdd23758c223db492339c95691f9df1213a9ef11d9c8d21d9a5d10b2c6920b293611ced9ea29a471716ea4dd147e0f21c0a09901fc5ba01f451b8538ded10ec5ae0618d3679244373588cf2108caf22bba28d106c4fe7b842cb16f8f921c382ca078434f00580f10c8c9d25be42ff249892109fe1d691f426b10da705098c7ca90341ef10e839617ea3ed073c30297940cb4489baa03280660ee8952703825a0c99b7a1419bf5) (ReplayFast.packedGroup 6 0x24f910350286b64f7498316886264eba2561739102309898247685fa3d3510316891015dfe3c273a977e187983562ac61e9255837359930a50c9282996a2da99f577f73a85a2189a256440cd66292930a51d9282502886a06581861e14f5f3a58e422988f5e440a7fe23e94960349349440cf5e3a591029fc9349440cc465974f5f8f08e422988f5e9ff88fa43ed0fa9fc932e440972f34c8a3e89b510341185a241881aa9a5886943ecd6643e97465d785a28cea6ce5df50fb03494913d7ce4234ec1829fc8dbe359a3c234e9cea23e932e24e861e5cc932134ec5a23c88d3236a903e89993c221a49b340fa26688d493b9fc85a21fa93164cb8d322738a3e58746a326d8d2e28e8939162ce963a88e4233a858a1a8a7fe6a99cea69f9aaa36f8a8657446a31628cea3a58ea239089b29ff9cea638862a2d8a3c21a8849a3499a866ab8a3a1898152895a6fd349c62a29c4c1b35998ea8064a735158a7221a4b6357695d65728a7336fa01a89293c126cccea9ff858a62a8ce63328ea23908a5229889b205ca71a89aa66a3059cea29c8b621a8896e126a415280d72e0349a6d1a8ca021a84c1760d950126cccea1628e963a88e4212489b11a8c5d62d58bfe3539d21162d8aa3328cea3398e963a88e423d794e66328c6e0ec98e210998f65388a7226a9cea12982a663e858a10993da44090fa4ea886a5018a3a1a8942e4e781ca074835a24e9cf273b8d2634e8c1a30558fb109813a538862a11686e63d6a2663d5a27a8d68dbe4f693aa21c970a529a66a52358f79ff930563cc6a297158cb9ff98d93d7ccea3a58e42632a7fe8f09cea3c898e21168f5e53a98ef18a930e21a85b634b86e659a8f5a503a2661a884c250d4f5f9ffa3c273a8f22638862a116886a14b930a16d86e63d78fea4a0a4e1632ccea3a598c9638e34625f8a71632e7fe73a98c9060c1824d158ab33a8e963a88e4262a8492638945263ca7fe515945a63b92e963ce3e229c58ef35993be4c99e5263ad086639cfea36658e333aa7fe3a598e162accea3a598aa9ff98e373a8a7225f820a63298db4c198d30869341632c7ea21a98c708698af4d28d9e4d158ab33a8e423a88e9626ce3c273a89b160bd82e4b4588f83d9f220e19fcd5eee7f24cc506328e8d2e26d906126cd35a5149456516886a50e8d6636f89b228e97b95fac8d250f57632a2976110dc97a10d4b172c594c55d8ca9e2fe518705e84d145cd1725fa439b45f9186393916d004c0120e6563f008a51544ec10e8ba42b75d882b50dbd13a58f40c32cda6460db404f01380c224d51ab46a988d622d8ae62241bf1a481bd1a1cbbe1a1900a62a58af62b9be66d48e4a6d358af3958e8639b9b5562ac68662b57635d88e8639b94cd5d8e16a53251ab46a992639e993d46ace8646a43135d8831262a9a8e39f9b4d62ace8a62a405f1e6805d630ca5e33058bf0278f2d127c4a2127a1bd62ee14696d8e3562ce48a17358af9af8e350d2c5ce0d258a76be9ada6cd87a66c3511f6298e934478e7639794e90dac37a0da43133a48311467d19e29e58ab39b9a913e7ca5e3e7507b3f88209406cd1a13544b312c94552b9d01a2b94ff341e8ff1629d45a6299455626e7e695c58932438cc15d8d8925d89b423a09b59313cc4e62658a739194515d8ce8e5d858a339697a539ad44e5358e765364c4f3138e8239a9afd626da6a69b8e4e69745179f985165384ed33b49655623d88e64d58930c49a89623d92239c99315a2d68a64ba5ea64a588b6faa72a96e9b613b4ced258f588792d8e2d406d01a5388e8e533501b39d8e825324ae7515945239c94490add4c65368e7285a405f2b9805e1cd901a0ad4bbf1058bbe0e4a50961edcd689c5877089944d61bc37a8764f133c484812c5cb16522585f0de9025616c37a9d8545f51788d29d158570de8bf5517d48a235945d5c6c5a25c64c075c48c0669558531588c7d609d8264ce48cf23394c5613c37a04d5127449a659612c06266651274248f6a16886e5288cc362888e2d12dc37a12d48cf52188ce44941474c993be0519441611d3c6051947d609d8265325423508945160dd5c603495d160bd30603492f126ed32a4d08b4e4cf47d306189ba1f458270349485607cd2e9c7581b08698171fa9305604c63a4c856f728fa2dd567c66a567549b525949a5bd863a5c55803523872a51c549b194866a67551ef47b9b4697e9aed47bd80261b8bd66134ba32a48ba12f0cbc237947df3598dbe1f751c752691c60df91ed603cdbe26c983a60d8d662d387dd23fcdbe67688fe67958032f68be26ba57fb36f8a855fdc3ca77657ef48581e15f4e24a91f4077276902601d91b95f3d4aa1ea94755f2d7ca5938be258157cb2f68bde58357c78e790d15f0cd4295096555efd7be2f68bde69a57bf6a78be269854fb2f894f93b6c9da3b68949280d35a02f9439258c1c216b959122ecdbe3729a3d1efc9ca35d87bd02ac8ba02a47bf302876a25847ab3598c0a)) (q (ReplayFast.packedGroup 6 0x48894f254d8dbe1f14943298894260b493b5398eba24e937659d93a93aed69656a967905dcc2673a81769984b530788b5136dc43a357d5be19a951d323d54e57e8bda2d3a0ca2e9a0bd2d4c61a2d4a2528d191863238b8635e4c8f538930621a97fa5394b533538b522e1928214794ea50c866a4d14b8721a90625df930d2d4d4e2353928214793065df942e19a93412cbe2664f049c789984651f1c66a27195fd05dc3520d087c62cb817524ec66a50b48c38dd96c521bcae2748481350ba7f24c847bf36f88122309082422a2663ec995a488939a1da8c0a1ef886e9129385230c63a36f859289d8f3a4fd86b64f2481336f941e4e28c0a2f697b236d46531949811121c4861b6808a3aa862e18981321b6808a1218eaa1f0820e18b8626173881235388c299784e301a820e048812a0ee832e09184d21389b4a41e48c32048d4e1b6808a1218eaa1f0820e971862e18985ce3c1820e0f083b204a83ba0cb82468b284d246184d6138820a2a48aa23749b4a2e1961232348131b6808a1218eaa18b862620487b31d19cea274a64e246a7c25bea662048a2ae35f87b23e74863506948e25693f118bcdda4348a7d121c6da02287c212145db542971a546a1669c84487605893a8e6862e1b6808a3aa8f06390859e2018626634a7f234c932226e932a372895a3698a86411903a40f904a21aa35a8998f8a2749cea2d4a5fe22b93323d885da4c693121ae84862184807167a39a1b68e42187880608693164d089ba4ca933211e8bda34c8da63ae88c124ec62e1b6808a3aa8f063908a6260b81a7167893a634a7f234c93224cb8dca9a98a3e2f58a8641c906a21a8fa23fa9cea36988ae26ea65e069933124ec59e298861e3768b0e11e8bda60698d24cb8d3224e8c668cf8d5e41c906e18a8e3e3f2902e300a43e9ba8fda21a4b0f4e58b0e4c54f071b6808a1f091023c1862e1b6808a3aaa7b2083940254ed42a25694d5306cc1a592536b55096913c1c6da0de862654e808a4408f064da94dd3c1ca7e537480720188e297fa66a3c18e1a462553b1b6808a54e555b1b6953b3818ea950dda0e2819775440c08a424d09250d9515424c21a4c0462f18b86da02287c13f9c13a3f9462f18b94e11cfd4ea50c91024248f6a167873d440df4e8df91011cfc63a1b9873e1ad9666502544789585cd50dc21a4cf4c1b54580d2581462f1b6808a3aa8c1a390862d29fcdda1ac88da25a8892084462f06085a24c28faa2048a522468a7e0838746442940a50c84e235b819684c862e1cf8f2a8a94fab0839492502a78221a4c1b3068faa060936b37690d31ac98e220e89693eac6da9254d7b353940a4a0936a50c4d5b353a54254ea069306c6da2d8c08a3aa496337395fd208d3024b992d220892ed162cfca43442db23e9ce9022c08a3a894520228e963a8945a0228ea2390858a9ff88fa0b694829b38a6223f886a920906123fcd7a5ca458b0228ea2390858a8f08b624ba8d5a18794562048c1a2ff862a9168962165a53623f99d628d99d929cc9ce50f8a725044d5b3908ea2022858a2d892ea4e38d5a359943e2f896f66399069356c08a3a89455349ca363564b6323e98e273a8d2529cca3e9de458b0228ea23908a62511808a3a8932616288fa0228ea23909cea4ef867a29c49cb556867a2d8458b0228ea24c988fa022858a3a58ea2390814273a89ca5154f5f19a9411272c9aa0fb8676272886a16b9061307d59e2d849cb57295824188a3a15d8b565ce87dd258c96241899610fbcc1a2d8408b3a583ee5398f5e0fb8e428f0808a9ff88fa23c82da27889ca187934250b8a0650181aa07949cb9ff88ae20bcdbe20ad472529948e4ea87f628f970a2f890723e8882a1c9872a9898869022d4368f08f5e0fb930656688ae23e88f25239472529808a2048869022c7f61da89ca245882e55e8faa501808a1ad8c1e4f655c32a19ac1566dcea3d78dbe3908a8621a557b2928d769098bb550dc3ee6364f5f0fb94e1364cdbe359985236443ef3d782da0fb4ec321a89b63b049b351d886a8ce949124fc93e21a9436916a59211c493f21a98ee50d96f211c86b696443ef26c893e3d7a3c21628e963a88e42168963622b88fa23c8cda52583ee187a256173881234c8d4e8328be24ec447f1fd847d0fbd49616883ee2738ec328f947a50d94ae8cb8ec21da87f6417a5928d681ba8d543ef28f85a257095fa588895a8cb876a1fd959a41790761ada45a8d68f6a0fb957958dc5a28f09cea6388d323539636187a2561aa85ce5bca02958dc62662a949658d977f21a973350d972f3728a8558dd5c257e96365f18b9526cc93e3d78e425df88fa3599732895a5c65cb89ce60d8a3e34c89b236658374fc864655d572f4bc972e4b857335cc89ce16d983618e957560dcd665068d323668a3e96657334b997324bc577f73a98e218a898314b886924fce9653a8f5e1628d668f08ea2390977e23e88f2336806a260861e4c2947650c949252a9666) (ReplayFast.packedGroup 6 0x1199b322a19651119c46689491ca56390622d49666683446752da7a629890622a1856e30644433a894d5029c43a3a78ea218686f28d280a66d79a365e6968211040a70298ea210e86f28d2861a390846616194361104587418a2f616144673a8843a1bca34a1868e4268b979228184438bd940110ece9e10e94ea11986223a887021c1808a1088466110843a188861a3a88e9e1c086f23908a6234c8d4e4ec8bda16ca7ae8329d3a5dfa25260b45b35dfa39a3538d3215b8c8d119c0a69ff88ae1bca34a110843a188861a3a88e9e1c1808a02c8e4234c8d4e1198bda37c85b2039a39a485a7ae44ea53116cc86a41a8ee667f974a371a2f66614467488983e61a8ee6372906a4f0444310e8e9e539443b188861a3a88e9e1c087061bc808a3908a6211093ae11994e210ea7ae1088d4e16ca2528d198e222591861f585f29d78d5a34d99a65999a1517cc5ae36645b318b94be16b8db624e443b294a39a10e889e52f443b8e6889624a85b2353843916cc9b624aa39a15b85f1119c4421c08e421d3846616ca7aa21a45b39ff88ae278a39a029a5fe6b187aa6c144671d3a7fe22b86f28d284421868ea23a787021c1808a3908a6224a8d4e119a7ae34d85b203987d69d785aa5f880d259f45b334d89b616c80d21e09a0916cd75e16c97451e0c0d25418b4e6ad4467278a39a97f84651d3d4e2110c6221868ea23a787021c186f20228e42110874e1e0842221a478324a906235387de2fd85ae15b474f39086f21c187023a88442188861a02288229eb874e108962e6848782599a252668442329489d273a8c2610887ca251478368498665de8bda19a8781208cea2294a39a1d38822227c9d23098421208c82258b48978d18092439474f39097fa4c14443188861a110874e9eba7aa353886a1f7cdbe26d8a3a34b93c21f7905e2d3a27a4888fa62f68c7a812474f8d289e28e6a5fe02985ee21a44438d28622186874e9eba7aa225844261948978d2861a2f687824d0867619aa2f665547833539282839474f8d2874e02988691d3c9e297f8a3a110942e656905e89e93428df8dee4d79995110ca3a24aa2f61104423416891a03e80ee65f809210845f356f95f6357896117bca3a36f89b64f087de4178b4e89e90aa5cd99be67b43238e689d21d3a7c2998832297f80ee5f5a39234291ad121d7125c988965c7417717c92e904fc8fe6a9408b121813e17b817602287c216b92e917bc13e1219451110d69661992226038a06608413f1bc8176390813e17b8441161c58650045ef16b85ed18bd51e034960d17bc57617b8a62916862e60b45ef9208b85110c08a535808a04fa7ae188817615d844217b878248896d672b40ab5fe80aa21a45ef3a794e6022817615d8706188844216994e239097fa21a93763098f960d44443078930504fc6223a7870618686f205d808a390813e16b8e9e53994e21bc861a3a78622022817615d8706390813e17ba45a110889e73a88ae30988ba8e685a64d0947252993761da8f4641993d9227c8ba39088222a19b39208ce425fe94b917bce4202281761bc861a1c18e9e188813e16b8e4202281761bc861a1c18e9e188813e160940504fc576078a39a15b89d297f8b86916930a4c18b8673a88ae309857604f9516594961a57ba7a616a876a3d1952e419956d04fd3064c392e64b48d6636f8d3207e866a66f90824218f428998fea17b813e360922115be39a2e1a45a2089305110ca5297fa66a25b897625e897e227856e8568b361108c59208d30e3c888212e1cb864c14d9b16195952e1c5864b84a737f1959118bc9e292745f316b9451119d7ce53a417717c8466083805605d8486390945651492ea4fa8d6e18b862604c8a7117cc176121808a513848605d8b86187938e3908a625158bda51492068e68d3217c94392e1c1761218e42298a4964814b6360793c12b8cfe28d14a032809aa9250d45a2509455271d50219d9581250cdbe23042d70b5a5ce65c493b805922e8258c8a876a091230c86a2a192e91d4cf5e4c9446705d8b610b5c75223041770228e4229486f218687061c08e9e078846605d91ca54982d624e89c50b5ce426d79a2e599964905dce4202286f21c187023a78466188861a29489422468c2605d8ae25368d320b595a2290a4068c891da4e942d7748a02a7c382d64dc4ae3390808a1bc87061c08e9e11994d5250ce4202286f21c187023a78466078861a353887e14789422b89b626cc96529e98a852b8dd222b88b53593906258a49c72e194d9250db5e68b866a5e444672d4a64e119893b9f087c78ab8f4d119c61a1888b5205d8c262468a5224e84662718d321f195a2290a4068c891da4ec47c7748a02a7c382d64df446718686222d48c2605d893a35987c627389c634c8d9a250965a40f95a25f5a226300a2669019c2611996b5271d3ae56a9379250c9ce3598d32366a02a59689c640f47c718686220788b52309817624e891a29489425688a42901a32247693ae))) (q (q (ReplayFast.packedGroup 6 0x28e8916528942a51b90ee43c933e16b818690f8a461da8dca06499fa1e18fba3f18a8613284c635a8d963f58f8a07587fe1fe87a202e80b600240bf21a814227b85ee5df402b538934651d943252a94da29381922d385ae061802a2c781d61e194ea4f780be35b937a01f9409065c00e8bb886a8dc897e186a2523baa346082a7c61a59b4a13481960a0942e40494050a0c86a28e89ee9648151065d4e216b8d79050d4da53794d639197f902acbda959405702a945200394560159412372808a2308e6e953944d015c0aa5159452003a14250e92ea0228bfe353817621a8a3a0618056516a16e4fa85ce0658d6e717878502ac0aa4c187ea02a93064c28e76003a1424bb8a7a8dc814223e897e274a3464b9930221a862a3728b4e14b8b624c3858e04fc20e4b840ab0a080aa0608e7663640ab0a0813e02a82d90c8c86a5cb88110b6c182003a14295398da00387b616da7f220489ba0b5cdca2d840ab003a16e02280a90a0c00e29e88fa0a08e6a39f8e8a5384283003a372274813e08380ab353928202a413f04f800e8bb886a08698ae4d0413f0038a7a23e813e8dc89d226a88e222b8e92050873e04c886a28e87be53985b624f419b51d947214b9479050c00e8dc897e8d189d289598f24a085ce20c413f003a372274886a53794d636794d9041ce8a39f965502ce47229ca0d102ac5ce971a0d1029c49233f409337082d5022c00e8bb40573918ca500ac5ae3028e5610e400f003802a029805602a810605080aa9ff809200a80a60228e4229887c252088f22ff80b204f8a0215ba232417907289e8fca0668282034949a80642836999a4e44a9a7d02ccbfe02ca47a8d2813a18a828215b9b2e37d905e41ca27a3f282da0c883ee6aa93ee69543ef806a47e65b432391e86b69f442db69b9a668a899d50a0da826949a761e99a69050c02a029808a02aa7fe0248e4229887c223c8142481419b0c89715050e47a068a6869f440ab024800e00a80a60228e422988c16119844d024c00e00a80a6024805701592e9024c44e003802a029808a3908e9623ea7fe57495d6576819a02482da0fb8c1e27295ca18a828227140930669501003c02a0298e422988092508809211f8142070802a029808a390944e50f9326003a65e51080aa5168452022809207080a629f800e1ec862515bca3a21a409311f81c2029808a3aa8452274905a8e680ee024848735f96f9114c142070802a029808a02c8e42514886a05d89ce28e845111fc1c200a80a60228e42298846648181c23a5802a0298e420b689410a0cdbe41893c215d8b5641784920a0907e89e86028e18fa50c8c6f65c7912a5c4419b8e6800d050c0a6515802b05080560669816066814201598da390808a0508056066847e060802a16d981a06988068e6881226e8dca2d8832221a447f00a819a0508056424419b0508056022820e003a39a29f819a4b9930a4c1895a4b8419b050808a015800e8e6819a0298a7e189820e11f856e50b9406404848515be39a29f820e2188c6641c8fca90f84871ec886911fc1420228056003a39a0298a7e1898e4253887b23ea419b0508056083808a003a39a29f802a500953a00a94d9050c44e00ac19a0298e423a5802a278a7fe520810605088ae23c949611f94ea28f84866869b3a6b29b0a8cba7f21fd905e5e0a35a3f9a479121d4e69fc84865c3974a5f184c1121e7fe22b85a23b0447f3a5802a041886a02280b20668e96029802a52081069ff88f22788142525861e12188ae390856e6209b12350847d15bc08a02c819a3a580a600a9482041a7fe23c89e20509496187848622b8e4234ba7f215b969e11f976d15bc08a00aa7fe23c8ad69f4a479121db666b79b3e1219b15114c18690f8ed6054402b00a84523a5819a4d2a7f263644678f0800d114ce96066965e311802b3a58029113c0a63aa44432f68be25d5419b38180a63aa856e119a7fe278844238180a633a8106161970611386d211496d21519342501819a50b454706aa5a9114cd4e4a0a03d113ce42110856e119a3c29ff88fa23c8e0602294e216188ae20b80a633a8cc616c89e211486ce06a81ea151839e11344530e7845116cc12296c458711084668f0a7fe23e88f25388dbe22b8e42187882915bce060298eaa022846691e808e04ea7fe1108e0602ca3c223e88f215b81063cb86b6161878a21a4587668998a66087a6665456f91e813a9ff808a02ca3c223e88f204198a5119c46611098d9119c08a003a3c255641079ff89e2029808a9d0a62641687ca041a3dd110c466278844238180a63908a623aa948205090f9121c9b634944671108e060298e4234e8ea9024c0920269cb1110ce0602984428d2862a3aa85a22788d66390a3c2050a6ce26089b1110ce0600ac0a6022800e8f08ea9003c00e00b90e5003d0e658f800e00a808e41e443b2738d660548d3627e44231219715029cea210e94da029843a3a78ea2186a7a618887021c186f20228e421108422) (ReplayFast.packedGroup 6 0x19c86b919bd40e4d2866e4f8458b92490510dbc58a0db465b19696fe19698b619b99510abc2ae73445ab16aa4bd1dedf3e83082de74d475327b8752539476b279a7711d4d4e239294d51d3c6761ae473f59f97f20879531055c1566bd46d34c286d2533465b19696da1989895196c65a2b4472b198865a62746f72ca9a211a7c69e66c46a36878e6e688436f1a899b10a5e13e0db42930a582922a8a1f11b4c21e4d146bb4ed867a4c746a316297fd1a7d9ba39199b51a1c6664c6434f009834d194cd6e3cd462f34ba40916dc62e5e98e625e5415f05785b518bce7a393979917cd7a239c98a117be58e5e745db2d19f7916dc77a02b45b316c8e723a19a3116ce72e68e458b5008e7a3a199c5161ca622ca9a3a3939a3d15bc56e39c856e39399c9121c97a121456f6738e5a67144e323b87e1132c57642c44c729896323b4447f1948751119ce863f4445324a97c102ac49602a444f9718a710e4ce46418402b0e4802910cc4323fc443b0028eb5030c432030441f10798bd0b3cac2308419f249819d031c2ce03144371709585108c50249943ef45aa1c50c8c30a3be42db1ae91fd046c98e04640670a980650a0c2ce2d9414b058806a052426339e8c9d075c8ca50e41a79d0a6b5066e2662e64197107a3bd064d30a0899455060d3de05894a902fce7a02f40b307e80b1056d7de8e341431afa349038c1a28f480e20564107089951d02fca3292e88c683e40bb0028cc102dce9a0b240b31988db102acc3a1a689863a68c3a1a6a52210d8ac5022c69a33e8c3a261402b0438685003c6c23148162266400b02d800a0038a628d7802a186862299c8eea353808a2fd80aa4eb80ce465936a8468bd621a953e5cb982902ac02a188800a0228bf602da672353800e8dc897a1868a5202e81062f880be84680aa39b919e93a93da02c942d02acbe2846a37225e8a7a3baa67229da35e29480aa93a93d650a80b302c818102adc7271e856e064814254595b657b80aa586414371c9c7a15b88ae065814283f41935dd9a0e6c08dca07e87f69764143050872a064419709895e1064daba67d87f690f8dca07e8a11050d76a050973d041c00e02d802a186862299c8d4e022800a2fd80ba02f81068dc897a294a4ea50c94da02c93de2f781830d69fe9041c08a002800e46740bf99c928102ec02a188800a0228bf602da6723538eea186800e02e8aaa02f919e99c856e8dc897a93a948a50693c607e866236140bf5d5975a110a64902ec00a52440b325b8b7e96d9c91022c02a02d8eea188800a298808a0338b0d022c02a003a37225e80b61a799d229e88ae99c8d4e3ba861a29da35e0028a6221a928202280b202e92f64b9982e4b480aa4bb40bb02c8be221a8a364a081861f4a25a41a8dfe2828dca315941502cd28202f94e1022c1724bc932e506948e61193c616b9d8a19886ea764402b02280b2514802a02c800e8d798d902cc02a02e800a29880b2041943e515818206680d1060c4225c84107003a35e02d800a0608e769fc909206985d902cc00e29d402b02e800e8d780b6002a37229f8a7a0838a7625b897e1738906082961236e80b2564945229da4868d794e2064964a0418029064c1960649ad239f95c1065d98a681901221a40b300280b629f800e0838a7a02e8a76241a37225b897e082961237484d68d785ce35381962ff8a7202c8d7a066ce6e5134197353800e1688d7a34c8e7683440bb003a35e06680ba636945102ec19a0038a6e02d99d2353a35e002828217381962ff8a7250f945602c81d693e80b9075c1720519d89065c00e8d78a62075819606041d7003a35e00281d50a0c19a0038a6e02d99d2353800a85ba61a05c82822ff8146767943e51580bb50e80ba4c942838d78a62075818239d80d20c892d1075d81a4cb419b02d99d2353800e8d7800a29f820e18985ce13841979718e7635380d24f3a0d1064c1921ca8869064cd4e4a0a09d02ec86a50480aa51040b702e800e00280b644786228bb80ce539a35e5239306538928221a8a3636fa56902ec00e02d94e6538a35e4c197fa1ed40b7002800e02da35e29d862229ea2ee22b80ba03389ee4a0886a95780be39194964c3947a52b8be2050c18646c40bf21a8f22524874a85294a902ec00e8bb861a29da35e002928221a80ba53a97324c340bb35980ba28d80be41886a288c81ca41c858a4bb40bf951930902ed4925fe92f102dd11e003a2ee02d800e8d7800a298982e21a98c625040b7003a37225fa34618a89de00289d2921a35e21a8d4e44789424a0a102066874a1ca852e52540ab1fd88b237a4057348a24d00ad60a8dc89d2277a486353962e57c872a5f0a101002c00e8d7800e8508056354862229ea2ee22b88e2353928200293064bb93024c292da2d38e6e02d400b003a2ee4a0886a8dc89aa25f8622186819600a8a3a00294d650b93aa90f8dca02a400b8bb928221a80be0028e6e16b8a8620c8dba9e8a47102dcbda8448ba6846400b)) (q (ReplayFast.packedGroup 6 0x34c8e728159ff60df9f49048c24208e91ea45b929e0928d320489f19063c622033824208e824622541677fb837e813414f8ab823a1bf82460cb41231779eb903fd13e087915501ac12202d404380b9fbe0e0a0cd00ec61e02d402f9d08869007e37e4208f42197862203384be179835a09b400f003a64e43a800e1c6a62632690ce007800e99390e9007c01e003871a9898a62202401f003a11625f8ab22ae861a8a7901d003c00a01a872203f919243a818e003922a48992124828d2e28b92020078f16403924642b8eae300814d007c0fe003922a489921234b818e48291922ae8a963518ab22fb8eb68aa921d003c01e42b802e443801e42b818e43a847a03f91922ae8a96351806a1c68ab22fb8eb600e92b249d822a49789c29fca102846882629a914e3ff800e1af8fea4af88ea44b403b03f8eb62a5818e2ac8bee44391922ae8d462cca11a2f590d500bd0ea0b394b1007d10e06390d605990ea44189c211e80fe464806a1c88262226924622b8a6a3fda27a0e9801e34c80fe46490ea11e89c222688ae29a8ffe3fa8ffa899a6a66b3802e28b91e665391bd00bd1de65391b5007d0ea03f9192007804200e802e4a3853228b924d0e9c64e8064263059910603f806a30087de30d8d32053c18e43a80fe4648aba2a58d4601a871a840814e84290da23ba601053c71a03f91922ae8a96351a1020f190ea11e882684683a60539ff60f38d06445416711983c62ac8aa60598c5a30080fe3ad8a960638bee43a9106270847a4648aba351806a1c6a7f2098927608a925e453a102846882629aa10a3fe888689996ca13091f1098c9c211b90d661e8261119c16630090ea44189c206380fe46492ba49aa272234846e400902e35c8ca211991822d1924a98c9141059d10e03f919243a847a4418eb62a5818e2ac8bee2ae8d4621a83c622a8166270889a22b8a6a3fea2663fda27a34b84c2846851a49791e216496ce49b451b2f590f5063c18e1fd90ae03f813202d851a11890cd146c06a06388e63cc8b32053418f2ac8a961b1818d11eca2a28c9289063cb3203f8eb64648aba2a58d46846801e2a5813202d847a81584ae1ec9ff60e1a1ae7d2414f03f91922ae8a96351814e204a055053ceae3368efd03fc14e14692a203f86222ae8a96351806a2ac8aa6215818e2fc8f322379179063c06a1c7818d146d2aa18880ce01a871e2f68be24a6925a063d34e201414f188889e443814e033818e3a98ab22a58bf22ae8d4614688b108ac22a4ac451b2f690f5063c6222ac8a962278bf2443814e03388563cc818e22b851a2f692b249d91f29158dca2cb8ff9146ca3222e92b249d91f208aa456372851922ed10628c89c229a8ffa899a4ba43148b32cca119227c62201a801e1c7803a227880701a8a562014857188a2b5053c6220338aba2a5801e2ac8ac200e8aa6983814e22c92c64ae8e5a215813522cc62201a801e1c7803a39c8e4e4ac92ca227d34e04d414f2a98ac22ae8a962aca60e01a87221c792a249c92aa03f929a053900e4d38efe48e925a22b94f9225d1c67a984fa94c486326fa261215c06a1c7934e4b348133378cb6226480b61090a1201c61a54947f701a88e630f88991e9dec27b584fa76a447b43d847a43346bf00780422b0814a91e4237202a1c621540b74ea87f603380b61e993b2218a34a1af93861ac82364e240cf02da25218693ae1fd93864e28b6e4ea40b71fd9316088938e20487f64c593aa1e993b2088938e20180ce4eb8a322dba32e4e1907206a85be02d90064e9a2be8c0939108dcb6e4eb422f08b823614948332768545062c06e86c818a9d34513144806a4a1482f16b8d3241047fb16ba4d51e9c7f61e9821e20b938e0339316894861a1fe93851e9d2da1e9886a20b938e999938620b938e18688324e281fa033918e4e248331e9886a20b938e2ee931520bc7f61b68226088883220b938520cd316895862520bc7f64eb8a3236f8bb6420a26620b8c7e552482f1fd8a321e9886a9d08d2288d47a74eb883220b96961e9938e1fd89ae28a8d9120cd3ae20ca2561e9938e1e2938520cd3aa20c87a64e3a65a420a26613093ad218d38e1fd82264b6483360e87a64e387f626b8a2a36493ad20bc7a64e382221fd482b359a311208cd6637381fa19a99be42090863d08b6a3fa9ab2943a30d18bcffe3fa8ffa8998ff689e862d1e9c7a64b687f603393aa3598151201d3361fd47a720187f618693aa4eb87a64e248131869389201c0ce4c5a2528ac93864e2a37e4218fea30393a91ffc1ae05282111fed6664e247f700293a11facf923a947df7138ead1f5d3464468c3653647d3088909d1f2e25613747bf0e7a5091edc70e0c287a90fcc45e7b29ea20fc9e85066c19a42047b3105841222a47ab06a92ad1e9c66a16247a33fa8c0d1e1c23a8ab832d19cd45e233466f19c866d054ca2a054474f273874d1e0c12a867474f16b95750b7df7673882de7a746bb6c896de6c746731d3931a) (ReplayFast.packedGroup 6 0x188816698581b200280ce47b83460878156894901607484be160a06281b8c8281a415706c800a18880ce1b683a6110979e5d78bde05542bb06c862203386fe05983aa07897c90a5c166188a1b106cc166188a1b29eb81660ae861a0b081b21bf800a18880ce0a59016097836e9d384be021a0868018e2a11d887d0a5c5ba09641b3390800a188870e0a383aa40581e274782969568d8a37481b20be82590b0c61a0ae8622059a7ae00286ea0a390161a498890aec622059a7ae18682c20aea0ce096a1b29d380850b0c622059a1b20b3428f0a382c281984fa83242cf059870218686229eb82ce715a0ca791806e13e813681942cf1c0861a18881669eb82c20e685066e482cd0fcc4823c38a810e6c61a18881669eb9c7e0b3c06e04d42c30a3850613aa0850aec2ba8469d0279e84ea82242bb1419e790a3de7678b84ee791426f1868801091c6221868239059c61a05941d35008bde2f6998d059c622091816694084d1059c1660918622940800e1c186fe006800a137a1862a48aa20a39251059c62203381d209283f2091a7ae00291c613f850a7eda6de1c0a1863448f72009801616f85ba38a8d4e5be89d603d81660e1838a55f97c9074c3f209182fe9eb800a18880ce07482ce47191da1ba87021e396160e682c26f29ed209ba25214e85ba0ae8e2a2e48b2611da18a21f9f4109bc00a134983206b826d0b0c00a18882c247b439b1c086ea00285be60c98890b0c00e006862203397ca0b0821e3d383990b3c1d2091a7ae00286221bf87066f09f0676c9f1247b8a667bf891204d80621d181e20b041d3091a7ae18880ce0b3846e0749dc61419f42940a18511bc57618881e20188135119c50694c41370bf8136905803244c41d3188800a0fc80ce9eb97ca07481ca16b9c9e47180621bba44e084a5710b3c57625c89966f29b7607a82cd0fcc246188a1ee2ab8e0a005a2110b3c1ca5f2428f3e09889097c5b21a89a25091c00e091a7ae006800a18880ce0a38e4209786fe1ba9ea61e391c613c84fa94c82ce3d3988a5f5848638c8d0e8a6a6762bb83a67b49eb67cd85de32485b268743a718880ce47b97ca087839b11085ed0b3c6fe18880ce9eb84fa353a5310b0c62203397ca06188690aeded27cd9e9632482c245c426f09b9685097c2469eb862203382ea9eb82460a3800a18880ce1bb832e0ae825e0e6a0b20b391ee2468a6681789121d1a22a1d0a4cd0e6dda676b9db677185de0d1e7126808bda68242cf353832d0aec2ba13c84fe82c83867e642bb51a838677984e6778428f0a382ba1c187e50aec6220ba80cd0a3c62203386fe1c09ea658584f25199e1d09bc5b6087a13d097dbc26ee84ea6dd424709195a287b424709186ea0cb4247188824609742635e58bde5d7425f3128d6208e42470038622033a7ae091832e1c0801a002824a3b2a1ee2a3875a2b1894e02186367d682be949424700286221bf87064e7a4a62c6988a18880ce4d898ba266848e0db8e2a242818e15f824a7bf4243555848e097423b85d810e4d9418f2c5a6aa06388c6521418f9aa947d048c3ee885403f5f48b99006c01a432812200f90fd048c18e048820e42d403f00f8246090818e0488a164428b6e430418f1f4803d048d11200f910a08a82262af812299d9135048c03e442822a36f8e060488a620068abe08e8a9a0918d5649e8eae063422b28c89c2364418f3508fc20afa08d04cc13202d414f06888429b1a695048c03e3a08e8e4b040ff397912500fc00a43840370afa526773401b0068ab603f87022a68abe1c18622033824208e82463a68bf235291da7a984ee94c401b0038ab600f80fe1c0801a00d8a9a2af86f20a38706188824208e823e091861a0488bf233482ba0d1806611291764598fee4489161048c0fe1c0870618880ce090823a09182e903fc0fe0538abe2a681220218d4a601818d048c122053870d03fc0fe053800a18880ce2af8ab6090823a08f8a9a098826e1ba869a19f8de608a839a092857e6f891da6efa2062fe426f09880fe053800a09b917e45b861a4598b6e45d426f18880ce092824608e800a090861a09b91ea12f83a67a9426f261823e090844618880ce2ad823a00680362a6826e0b3824208e823e1e385227a59e827a143a7261823e09084462ad823a00680362a682cf2fc8caa30fa7de378426f18880ce2ad824208e8a9a09182cd098c0fe053800a18880ce2ad824208e823e2a68246098826e09283f2468861a46684be0b3dea67bc8bfa2138a667b9426f09880fe053915e72e84be1869165098c0fe053862203386ea4298ab6090823a08f8a9a091824a15f9be247693527b19bbe2fe84be117920e466422b08e82461f940ff03f81231ba82461e140ff053800a18880ce03f91c24758abe2a68d4a08a91d103fc14e00286220338abe090823a2a6824620385ba16f8d4a186a25204880fe95c8d328039faa0df9eed048c12203fc0fe4a94123048822a44d821e454422b090823a)))) (q (q (q (ReplayFast.packedGroup 6 0x11ba34656b8c2e1dd89a20c18b41074c5ce451418704281d289584a21248a5e0ce801a0ec800a033812e18a86b217f85f617e861e9f4841e0af8186617884a1cd896e24680ca1dc875e0e18d610afc01a07885220c68eae353868e0af838647d418704b881a12884920ec8bce0d2831a3b7818a2a28a8e2b28c6a061819212c886a4ba859f4c3878a4b844b3002822621a84b25fe9459061c3b222a886a061859e1d1844e6e1459f0618c6e0028cee1f88e4257a859e6a48b4a6a5459f1679caa790871278f48ab002964257388aa56242bf7eb82be77f48df6239df224b9fe1233cdde730442b62292510cec3360ce81e20ec88ca3df833600683b2233818e1bb80ce059418f00683b2002862612b83121aa926210a8cd60338eb206348cf0cd800a33984a2189a25624381d21a387e68839251232c00a33088ca12886d22f6933d232c00a33084a29cc8bda1b448c354382265dc42635ef822209848bb15e85a25b840c36538d8a0308dd515ae31e15a418f063890a82948b327686b91a5e1c62bf8695227c02e4b946db0028ae5088c22222741a71b6800a3308d2235081a522ac00a55a96461188bb639496ed227c6da221a7f207f889b002a121221c00a533488328ea23121fc6f2219c01a0334573348a7424f340c306aa23a15c85c203048572bd8cf520dde1e80484fa815482f0028ead204c90e1a3480f2499b4a22085c50dec37a59b423b0de8239202c37a55446430dea209062c37a06241370de8135048c37a04840b70de8641003c00e02d48070de97ed188c62202d48030de97611fdc37a91347ef0dea1a1030c37a03047eb0de8c311f7c37a44e44330de84311f4c37a47b40770de80751f1c37a8a047b30de92151eac37a5a347870de923d1e0c37a86c477b0de91f91dbc37a8c8476b0de8ec91d6c37a21947470de94c11d0c37a40c47370de91cd1c8c37a635471f0dea6bd1c6c37a90146f70de97411b1c37a9bd46bf0de97a91aec37a91846a30dea1751a7c37a405469b0dea1ad0f0c3c202d43bb0ee80b50e7c39e02d43af0eb80b50ecc3b202d412b04a80b50e5c39602d44a70de84a512ac37a12a43670de836512bc37a12b449b12680b5122c48a02d46970de8bf90dcc37a0dc425709580b5189c37a189467f15b81e919cd33e19c87c23ad4673068a29e8b88ea5193c4fa7a9464b9f885b518dc7aa078876a07a419706b84d21db819636344c7131a7e9003c00e1e0461f003a155038c00e03840ab00380a917bc00e1f145c70038f9d16dc00e41e45b30038ad907dc00e07d45af0038ec5164c00e25445870038c29160c00e3f8456f00390dd14cc00e2ce45230039029146c00e2f444e7003a3c5130c00e9c0435f003835d120c00e2c8447b0038f4d11dc00e8b5446f00387ed011c00e01144533598dbe20b42eb17e85f60ba42e734c93750b8c77a11482e20b99d25114e36a7c442b31bf82b1110c56e1a744230fc952a5a243f316186f50aec2ba71943cf31794490e9c3a66ef9c5a13d9c3d0e9c3a64a59bcd0e9c4e61409c450aedbda1409c890abc00a1ae405b0168237186a1e9016c3be055885221382ba1bc82b21888236901a2922fc8aca82a8059033c12604b82b5016c622033805a0ab9daa7b185067b542af0ab842213f9e190abc42280a405b18880ce0ab805a0df83a61089fb90e9c37e13f842277e405b016839b7cb9dbe1419efd016c15620686da0e6805a32583a5016c05a0e9ddc21419f390e6df0e76c82df24b8869016c7920bb805a7729da676d88360f383f1016c05a14187367c69eba3dd83ce3c442af0ab9dba7c985067be42af0df9fb213f9ded08dc3be0558852211884e0ae86f20ac86222e88baa0b7861a2a3800a25a8d4a0d582360ab80ca708a6d670685de95b43576e09bb21429c350b7cbaa2a383be05588460ac86222e880ce1868d4a0b783460df842270443476dd9bd20bec5066f042df0ab832d0aec6222e8a2020ef82b90b3dc3a0df9bd50b1df4a7ca892e77342b30ef86222e882b25d987060aec29649442b70038ae10acc6222e88156214a20225342af0bf8a250a5c00a0ad426b114962d07bc64a30141d306b85f68f441b30b781b20b182ad06cdd260ac9f11055c622033800a059902606c82960ae91ee0b38156894826207485ba1c3869208797ca989a152622928219c891284241d30968165055c16609681b218880ce07486ea00291ee0a581664098086171a28e5f2897e087a34605541d318880ce06c861a0d181d212f816640582ce00291ee0ae8296409870e18a82fa0d5a176555826a07b85e61a686963d28262401821e5f2a62621aa76a622818e91542fb18880ce8698af655883823f3a00e320a0010b3c1b218880ce0b386f21c0861a0d1800a47b82ba0a581660be9016894826208797ca07895661fa426311082610bed5620e0921a3c985de780850680342cf05986220b08a8e86942c3186a1ed090c62209042bb18682ba07082961bf8706) (ReplayFast.packedGroup 6 0x548866653d479b19aa5f518cc126011455f1b4a56e9dba57292e89c241c90067e140531e686320148ecd0a6c65a579829a15741178d18116160479f2a38edd1dec2129db477700c801661342f70bd9cbd0bcc062078401300487c50bbc2f20bb42630558261030c6a6030423b08e839d1dcce5a2084613397882916ace4616a42f311682f1048c1220f040ff18e80fd022c496022423f3468611027c23e027475f20283951c6c71a0f0475b1d083c117bc5ee353415b2f28159184c6122f0421b4d692d608693111c7cb02215469b1a6985a215409f042809e01147130c987b11b5c87623d46ab182871d106c41a5ab466f19b86aa808a00613a9e111aac6aa1b584ea7858c7278346d78078c7280946ab8028c72800466f19b8c763229e6a81f84ea82e466f709866e13a9e6631e9e7119be07a31ea081185d55e78245af06e9185167cd1a37943e37d483e27fc456b06093ba25693b5154c55293642ef73282ee731446f11b931114fc00a296868e3ab9ad50d2c7a60d29e0213d9e190d2c4f25a6433b0d28339148debe77f850a7fd44db3eb81ae1f284d912cc53e3448fae8d1429314e829112bc9da35344777b69e1e142a055112c44a9a4446f0889359112dbd613d9c850e9c2fe0e9442f2108d4d10ae05e3dc8399107c53a14d84490e6c39a1079e5e1409e41107c4fe142a0ad104d7ae78743cf0068476621430759f9672598972e53b403700d9ef20c1a08d0d2c34a7c684fa7b8434b1428f8d0cede2676d84f679542f30bc8f6d0c7e0f27c7850a79642a70a99f2e7b984fa76f42a70a9a07613c9e5d0c2df32842850a79843071429e350a9c4f61429e2909ec00a188944a22194264bf93fe5348e5259941d7287a2ca185418f05285b5061c1d651240c703780c60f340df51288d251340c703180de51897ea69840df02b944d031d4c6697946202bd44a2319441012c00a5d48222697400300086fe06183b2012831e07888c9012c3b200084a205581861bb86fe1c1861a006800a04988ca16b818e078a6d69b687b6093983210a4003061800a330818e00081e29b5a3aa0c7830a0028cc2037804a0ec405f002933a0889449012c00a8488cc20068626093a7420cb9282180860609e856e15a804a0e184fe7ee404b4ad9f0d000c1860028cc2063833a0ec831a0c183329b8a48a02b834a000824e9d0928209e805e7ce9cce7a6804a0319f2e10b8f52947868e7d2427b77e8386772424f353a6769898d0e1cd405f14284f20ec8386093841e7f89f527ea80c61819fda1d1805e124a719000c34a02b81860028cc20cca48a9b8a36217083060c6818e0ce83b209e83860009d4613c850a75a9d6e0a0ceda35340030ec838600280023d4805e1248cce9478411017c00a3d483b212b831209883c673e9f567f9884a2b79fd5000c3b20e182a6002800201784ae0c483c673e9fde7d59dfe0a09fe5017c3b20e1800a8488bce1248cee01784131b5868e19b9fc9017cc6e0ec83861c88c6228887d61cd81462f88e7601740030ec800a8488cc20708eae3ad872217a8cca1cd88a6989814635380020888be24d1427b0d280ae061800a330a1220cca48a9b8a36217083060c6818e0ce83b2116841211b827a3908eae3ad872231885ea332873618a88a698987e2051999208893ce59a904509ec412002a1220a98bce12c8c6e1248cee09e868e1c88c6228887d639d814509edf327af9e9e7cf9cd21e78ace09e44b312b83120f19f327a79f3e7348282773446f0ec800a3d4846e12b831209883c67a79f3e734884a2b79f2911bcf521248cce94786d61a3866e7c744130029c8e7539d42756804a0319d563d49d5e0c4868e333872238b40c72b3879e32180c50d2c6260ec40032f38386107886a2378d360009fd1063c97206340af061800a3308332922a6e28d885c20c683b2043819202b871e1a8823a462818f2658c1102be6da0638bbe002a4aa3ab868e02b9ad63ef40af043801a0ec849210480ae098812e01141931808779063c5fa40241870ec8186064840e12b834a0ec840e12b801a1ff806e063440f00686ee03381550afc4121038211064c3b206186fe0af800a06494c661d9301064c3b206186fe0af801a0028bda11b80ce06487d111bc1860ec86fe12b834b1aa86250afe34a1fba479061c3b2128818618942a37ac9df213c9fa1074de9a76884fa7a2405f73e9f567f9805e7f541871288492297801a0ec800a895818691e820a084897e262899e268862a1ac85fe1ae8252171812e0a88c4e2f881d10a8c2a22f8886a0af84b216795c50afc00a22a97fa6bc42a300281d306494cd061c4a21248a5e0ce83b20028bce0428186613875a29f8062074a34a9b885fe95f961211b41d30ec810a061984e01b806212487ea89584a20ce81d20af97d60a842bf8958349074c3b212481861d6810a613806e01c8a7e89584a20ce800a2f38b120af81d225a889221e846f3ab8ced107dcf61429ca10afc01a17f8606)) (q (ReplayFast.packedGroup 6 0xe92fe11889c259a40c702c930a4b9895a04f40b302c862260592e902cd2d24b7930a03192e602c8f3e417930a4b9800a4bf90524c140c7605861a4ba40a74c28e72015c00a4bf403f0838cc100bc08e011401f007861a015802e00f92ea5158452514403f015802e089818100bc01e015801a0bb803a029803e00b93469fd81a28d2a47a502a68618a85f617f813a35d857a1cc93de1b98e663d58f66536a35a89e900621c8e1652a8c02038947621883f6524402f00f80a6007805608a802e9fd934100bc05600b803e28ca26e08a940500fc0a6007861a01582ee4c994569fda34a00b93ea18a803d029c01e1868056088945600b80a62e6402f3488d4200b40a7088801e186816219e93be41a8fea41c9006417a27a015801e18682225158a3236f81fe00282ee38194523ab89c23598d3216a8fa67e1938211b8c0222b8b4602980c5058c01e18682225158dbe01582ee5148d320668e0d007c0560bb8a4a06e8232373801e19a81fa463940a28c821e4b882ae41790723b8a27a401a3e63848966255895e30082067e18fde04e885e22b87f222893f5007c1ba00781624b880565028452501416306e801e4c78232015a34a18a940a1629405007c2320bb96668df918e42089fe899801e4b482ae4d1401f08c82ee058801e08c865e0bb966601593061629309007c01e189416318882ee08c966605881830d19309058c62208c82ee8df908e401918e27f865e06e805638181a28d2a47a1b283c6058a6c606094a67e79471060c13a015858a06089f651d423308c92e609e82f64c8427b06e93e619d82790bde34a18a827b50c823206e93e601582ee91f90828998b9a3488d422274233070827a50c41bb06e80fe504805650b822a50c41bb03f80560bd81ba08c8d661fe4233015822651441bb0bd8e0603f800a3ab86260f0805628c82ee0d181aa06e886a353928226b8b961bea11a41c8fca24c882608ca34618a858a04c948d08cc056002847e162a12106ec346015800a06ea32608ca12215da3ad0d1c0564c1822a4ba42f703f945601582f621a89ae538a69a18442f703f82f606e945601582264c241bb27681ba006a47a3b6854614c81e50bdc0fe11f934601582ee0889452270a2a208790864ba8fea9d084ca8c940ff015a25203f94324d194e21dc821e21aa6664c240ff89480fe21aa666015827a0bd866a087858a4c142f701592d2114934109ec0564b9845250b40ff015a2520bb89ae5fe8d42220905e41aa27a3fa80fe09e82f619a86850bdd3224ee9e5250b427b18a827a19a92e650b843616a935509ed2d24d0843616a931103fc05624a8d4e35082ee220905e89e8f3e36f8fc28948622806942e4d081fa02ca50e4f6868a147405700282ee533805603f886a3508882417a27a09e9426189a37e4ffa2524ce99be532427b03f886a00294ce186944a017878a89593fd03fc00a53380fe4bf82f6186944a017a2564ff864609e42f700280fe4bf82ee01594ce509862659993fe894933a19a827b1d394c903fc00a0bb805627680fe186a656509933a281a6664ff40ff276805e1898a5e8d285fe1ae405700294ce38182ee188803a512942618e80fe4ff827a35d878a463886a27f80569d040ff0028622017803a509944a18e94ce1ad94ca14b874e03f886a4bf883211a42ef381800a14542af08ca2890a7db8e71d84fa71040eb0d186fe08d86221d082ae01883461889806021861a19086ea0a782f603a429f006a34a9f882b503ac3460ef82ae601808618898561c080361ba833a002880218680621fa87f603a85be0a79282111865a29982a632c83ea4ee97da4c642af1888642880834618886420d5877618684de20086ea1c0815600287ea0ab83be0d28036188838e0a785d28d282ee96f997640d438f188a25216fa0ee13186d295c845e88789210bbc33a00d829e174844692282ee1968e3a2998cb20a94357021a20260142af1d683460ef98060d581c218883520ab81c673d837e7424357070835277281c6733435391ca25203643471d6861a18886420ef832e0bdc77613742ef10887d90abde1a0df9df909acafa880a4b68818641019c6221c181661c0805a3908e9a334861a01940db4f382ae087a54209a40977ee963a7c34067019a6d6036928235383460cb80962fa8be60bd40db9d0a6262148759019c00a2f386d295c8d3237c906e3c2800a1b4a57234c801a0d18066025812e18c40971d68642137832d019cbce036a0ee09280660e380960bb434700c8016249984e2fa8be60bd832e05f8a42265a2050bde1c2167a2060d583460df9c11059c706188800a1bc870247685663a68166186812e47184fe14184ea94c9ea63448d4e8618f7205ea1fe99d905600982f64398351159c61a1c186221c091da1bc878e00291c613f850613aa5327a9a1863dc817a3448026005a1fe0bd87161998566353466719995e50bdc6368eca0ee0bb82f67b3466795b879a19981ca4d292364c64667) (ReplayFast.packedGroup 6 0x9e86f21868702015801a0cb8d4e568847a87b8165015e1e6015870218682fe07c875e0be823907cc05609e87061c08622879986e08c4057879800a20b805607c860217d8a0e3ad8ce232e8cd292a897a35fa68200596fa1a6928294c41f3189805505ec23a94c40df339833612d40a70028a0d015c0a6037805620b803a0028eb632e817a0bf8a5a078826634581f22e342670bf8a5a13584de36281f20d340a787980569d0928220b800a3ad801a130805632e803a029826690ea47a13582f62ab8375099c00a3ad8b82099800a3ad8cba00e882e00684c20bb805602985520378a0e0bd860e1d78341029c1028cc80ae08893224d180a64c74267015a47a037a1e60028eb632e8ce200e8e42099839a04c81ea25d83de2298206061426709981e10bdc00a3ad8cba00e882e00684c287980562e080de3908b460bd860e07842f70bb85529d0886a18aa43a13480ae92580166d293fa1d5885a827839260040df87980569d0800a3ad8cba00e882e390801a2d185760bd85ca13584d22e083161308aae0bb813218a838e91e81026d2837621680de4a0886a0e494725238a2e532439315a87ba0f883d60f29f7d0e3e74201780ae21a82224ca932e5ba93410bde1e6015a7420028eb632e8a0e20b8a5a14da34a0bd437315c82222ff42f714d803a0bf823a10792820fa82f5015c00a3ad8cba00e882e006805617585ce14d84c20bb4057879882e00e800a3ad8cba05e82fe29680ba083a346082a496134844e1568e1e009902225383724a080568ec886d0dccb822dc89ea02889a50bdd31a08893bd05ec17a46182f63eda53907ac1ea06a91850d5c61680542fb0be9c626f484fe6e642fb0be85021429b890bec2fa6dd4023008802693f83710d1ca9e2a8a3ca0dc427f2338dde744850a729423309f91d9028c0a208c42f715591850bbce3e94e92f9060c1825a9427f11991c509ec702334805908cc88e1df422b45184d60cb40ab02a8d4d060c18214184ea803418378684ee780417706080ae0839325031c0c6060415312980b612d40af00280ae3308ae6060817650486b202b808a51293ea432945235b815211e886905dc1764fa40af514840651294564fa818243292b635b80ae39c89c22dba73e36a941240f8dda899803a9d6943e04ba37a510856e22fa6c650e417751294562db9451037c1ae18a94125129452037820e516858a51540df4fa9452504944a2db945502bd44e02b80de925943d02bc0ae35380ae3488eb6513944a5158a322b989c205da6261c9822a4fa8d6e42f943a415943e5faa2723fe8f9a89987ad05dc0ae3488eb6513944a515808a05d93ea08ae16e060417728c8d6e16590be91a943a41597e902bc0ae21aa74205d40af3ad8ae6968944e512945628c89c208a80ae29a422b3fe8ffe18b8b6a3fa945a24ca16e1c993ea35ba12642e865236a8da2022935a50e857617640af721944e51280ae5fa97de376818105de5a23ad8ae605da0d25118cc1037d4562f58e6e5048c6e08a87c251280de270873908ad4562f58e6e5048c6e02289ce002944a0378739085c06e1fd420704e88b660940534529d3e8408052844413b52a97ba52940b712580b604e818106ee08a13e9e79069dfae77f84fa7fd4183007945904ec496122818204e89a225e849202f81a5058c01e4d240b702d848a125849205880be04e897a26881a700281ea330413b30e848a125a33618940b702d818204e416302d813b0318226007813a4c340c700782224d240b7002849606e8cc206e800a08880b65e3848a1258c3a031a7429898b0635286261ab91a5031c00a08881ba02d978e12284965e1849202f8162166824a5dc8d362018d4e7c340b7125822200281ba058859a122824a124845a081978a39480b65b6970209f40b700282225e28e520698cc202d84ba133850e3c7906a031a67621a40b7002978a33097860e4886a24680b69d0853e0934207125862612241bb060819b002801e534418312284961898c3a236416300284924db816210981828d282260154163060821206086c20584183125849211b4163124813f007937d04ee34a109a479038c72238d40bf30e87228cc85c902cc6e22ff40ab2a496f9029c95a4d0408b02292ea4c29306007930e02c9096605820e1b092e211ea3461638d6e21a89a211c92e600285e9015d30602292ea007930e02c930a4258c3a0158a629fc92d21b0803e11e88da4b88f8621a408b188801e4c380b24c2909602292d23ba8512085909a4bf886a4bd930226b80be94a408b015861a29881fe188801e4c380b24c292e64c189c2029808a21a80aa4c080be1d992f615792f252788d64bb408b4c180a6270930a3728a32188801e4c380b224593c234b905e41c8fd64018fca29a99aa22b881e4bc808a4c080be8af92f652792ed031cd4222040b302c801e4c340b302c930a4c180c64ba8eea4bfa2524b88b6e94a40c74c180b24b780c64c1930a39d8d3208392e218f800a))) (q (q (ReplayFast.packedGroup 6 0x157830272b8049040d7de96fa0ea056a53a04086667094113005887e05540ff00587021bc8706188801a04480fe11e826e0848d4e08c80ce085411b186801503fc1120058e9a1c086f21c18622390813a1e080fe0a38ede0608a8e04640ff18686220a982fe1a786221e0818a3b7825a4f3a7be0508a261fc814605b80fe8319fea71ea0e671c816105bc35680a9e1a70a9c327e481ca058d50e547952253f8b9628e8dbe178a52d03fd3ce18883827ee9dfa07280fe5484147078a3aa0c08cbd050dc1270d838271f413b00587021c186220158e4201981320cb819218082fe08e876a25c852a1c581ea252830504cd5a20b0411b1868379044c0163a68112353816200586f20068479044c01603a86f2219810700587020ef832e019860287a404b006800a0339511005c01601280b9040cc420408c8a31da0d9040c27a83540df00280de088826635081065e240df7148d42037826503cc79e1ef40df4959a79030cebe1e0831a000828d005c04a00585ce002820e3ab401700280163ab405f20f8695005c01610e891a297801a015800a121847a38786c21ac8e26094862692583c204a83b216d858233d811a584a1e2240401700586b210ea2c608488da06d8c3630e8f2d005c43a353804a189805e037820e0f0805616b84d28d1820a009803200586c2389816e666a43623b80c1017c626353805e03740c31268cf5017c5ae18983c210e804a0068056002820e8d1820a13584d21b08e22389a4962a480320059b4a87284e227a880e0bb404b01280560028e423ad8eae296805e8d281a205081028b1862a3878e26189814e0f080c203c811204e813221a413b168886a0f0a34a18a8a2a50282ae1be907622b8f6a9f58cf5044e34a18a93e627085a235b81326858d3291a811259a413335b89c21688d3628a966a917811311697b503cd42e83783c28d2862a03c94e25018dca31b857a12fa7fa3d58f5a3ca8f3e899822e14985e62e5a28a37e82722e7927e6458d3e34a97e609d83fa2d7849a81040f38d2862a1168cf622b80f26cd993e671a45615e84be3bd8ff503cc6fa21a40c3002974e532405f017804a04ea6ba034800a3ab8eb60888056390813200e98721a995de04480c205c860203c931a3538462761a03e0ff9f9104cca320348222002862622685a203c93229ada32e07d86fa41c8fca66a87261e481324ca83de2798e02081413b9ae800a3ab8eb60888e4204ea1224c78b6e4c8413b088931e376803a08888ba03481468de80d208888ba051800a8488a32006a4ae413813a4019f9e04b932a15ba6c5051ca32088800a4d089c235b961e0f7404b0129455034cd229d08371012c2d60028eae3ad80ae03c8d4e2ff804a00e9872577994e04480c232b8602051817275b9d860e09d99012c00a3ab80ae03c8bfe0b58e42189817621a81fa0029a8e034813201241fb1898e425048a3a2458a4e0028dca8a281fa1be905e41c8fde3f299aa20781320f740f306a891a989a3262768bc69b485c2079809a03c42d70028eae2968eb60158e428d2820e8d38e1e389862605382f60ba82d669e42eb00282ea6779a8e6598b961588c0d0bdc3c222b82ef0ec8cf50bac6fa91599e665287a23ff42d769f99da2db9961053c14e4564183060838255840230bf810e0088192888876a08e853614e86b629584550a9c6021d7429f0cc81510a2c28a0a7a08613c9e750a7c50a13d9e2d0a2df4277184fa7ba427f6f1832697b427b31ea0e1099c8c25c74187180876d059d7f677f40bf3b68371029e1c25ac405702f80a6006818692d8d4e0998056276812a19f40570158166029818627c80be92d95a20028eae296801a002812a01a81322898816330a3d218785b5099c166029803a925818635381660028eae07c89da9898eb61f3a3662e0a5f1061c0a600e81660158e420028b4606185763ab8eb6338828a9d0827a4a0886a28a826607d820e172832a0cf8b820a78da68c5903e899a4960a9827e1d2879641494150a7d47228ba496523428b002816606181f23ab427b01580a600281660618eae3478eb615d803a3908b46509805e51288865328dca2568b624ff886a16ca742175426751594120b5945107dc222002a1229ae82d64c841f3002803e173418701580a6037c3ba0cb40bf2bb8af60298166015800a0cb870a3ab8eb60d28ce204c8b762de82a617285d6006800a04a806a083a6da011828a0f7846e06182221cb40a7059805661b80a60cb81f22ba80be037889502fc0a607c8a8e61b80560cb816600287be3ab80be3ad40a761b8166015800a87f89f2029862614f8eae3ad826a32e994e46982ea09385cd07cd86e05980560cb80de61b80560cb8166006800a0d281f62f3838a3588c4a0998eae3ad8d1e32e851a23681f1099c23a05e864e47141f761b80560cb8166006800a189853e3ab8eb63478cba334851a236829e07cc5ca1738b729d081f60dc85fa94c40a705980a502fcb7a02f4167188986e) (ReplayFast.packedGroup 6 0x788d4e17281a600d80430c683be0104047030804300588360238382041402b1288059007c016010801e49487e6344802a0ec806201e803a135a1860098102005800a043803e03b815609580a500ac04201e804600881520008042011802a0059f4613f9e79011c042011402b010801e00480167ef9f120e1802a8334043007801200583ba0ea83be01083ba0ef83aa1e0808e14180a202683aa0059e1d028c3ba0ef83aa1e0808e141801679e409b0ee83be0ea8782023850600480160e09dfd01ec62201e87820ea83be02386220629281023c0120059ff68468382815407b188804600886ee007801618692521f98f728708a8a0c8a18e02a4047007801600ac0f20059251007e57a00786221bf802203a8852005802a0b380460df9bda7739f2a01e98060b79f4901ec26a18840470058476690841100ac01e95e86221bf802200480160329c1609a8521008c012005961601f9625007c022002802a007802f12c8cc1007c00a00a98c295e8062006813a330a3d200b821208285b6152806a094801e02280ae1c8807900ac02295e8062006801607781da00aa49a0a09ad604e817e023804500ac0220a08022172802a07681de95e806200680166b5813a05f808e011809a2f180c5023c24e01a402f018810a00b402b00684b214ca479008e57a018801600d811a00a808e07781da03985c2112801600e806a13584d22a88d1634680a202f9c8a008819e2698a262228e2d028c01a91e80a2171408f95e800a0148cc100ac11a05080623de801695e811a0ec847600d801a07785ca14e8536150831e00a810a247808e9b280468e981ae96c402b0048016084844611b811600a82aa758411b95e80620a7801600d801214884760b3807e0df9bda1898606881a6ed045c012005844600a9d5d043c01a0028cc26668649040e67635340f369087e5035c2b2054409300794e634c810101fc012005961655196c101ec2265344053005803649485ce14da45900ac3e608086de5aa4023005800a1a386ce024a0f1004c39e008802a00486fe186805a12583a1004c02200a8bb21898602182805245a871a02d86f6004853d00ac02a01e802203580b601f82be002801600a85fa105a14615380f2182860204e9ad60468a2610b8cc103ce1aa00840d756887bd01fc61a00ac62600a807e035402b00886260058029035c0221bf82420e9801603583461e1810e02d840a12380f22e282ba3bc9809043c36a0d98aae00c8e0903cc23e06140d700886fe090832d008c022035805218940d73538782008801a18985fa11e860204386aa002853e03540e320e86d5035c8b2330402308d8016002861a043a1ee888876a1aa8a8e2ab95a23b780d609b8e36008819200d833a6c980cd008c016186876a87b8aae5688a8e3b780d61c386a204386aa46296fa16f80220d2828a0e283523128d6205e40d71ba868a08a40cf17ca7ed01ec61a014c11617e801a00280520338cc1014c5fa8d280e20e5985e04591ba180a6da070881a00680160028372096986e01b80f2043804601e80d60a18052078815a1a34117038839604781161f781e1045c60204785fa00695ae04580b9047c0e20e5871217e801a01b810e0ad80ba6f1a6e2180a6da0068fbe047825a01b810e0578045056c01685b98b290a40e30388159044e16e44740e300e816218085fa005800a0c4868e038a58a10c8112633416317e801600283121a380b61af80e1056c6020058035044c33a0d283da0444157188801a002803a04a806a33085b60ad809e10fa3d1051dd1613c9cb5050e7e2188801a002812a61285b6330413b0059c4a6f584f26e74137005821a037824a7d2411b005800a098854e2644113074811214284f27db411377584f6774410700581b9040c01e53a40ff0ad8cc1019caee12040572fa8591012ca5e1a0859e2894017005804a07f8056019407f5688379015c0161c080fe016815601281fe1bc8706188801a015800a390985e1e0811a01b8ede09681262a28a8e2a486c604c82fe1a784de051835e009a7321b48bda040859e3868b0a01f929270988ae15781ce72b92fd03fc04a00586223a6870603f878207f87021bc81061888ede2a3825a1e0861a06292829ef837a050811204cc1820a341133b78a8e0de8a922a2806e0bf869e13781361d1825200997de1c7816a83a8c6903fc01601281fe019c0661c081320cb86020bf82fa091404b00280fe044804a19ca76d012c0fe0468112005870201681561bc8706188800a0128bda04e8782049812e3b7825a1b486c62a48146135818104ec0161c086f21c18056019813a888866d04ec13a188404b03f811a04480161c0805a05586f21c18622015804a019a79a04ec1920bf8622006800a049812e1da82460d7871614a863683b404b03f811a005862205581121c0805a1bc870600680560028e4261787820a3812604b8ede09682a60bf869e2a28a8e2a481460d784de00981021678e1a2c2929270988ae)) (q (ReplayFast.packedGroup 6 0x8813261b8ede3408cf22a28a8e2a4861a0bf869e137a7be1c380321a280e29e18c69008c00a001868e007c00e00087820048016296801e1c8813261b8ede3408cf22a38c36189a16e17d81d65699861007c00e0008782004801604c8b3e000861a1a7400f000800e127800e1bf80020ea8022078801d008c40e003401f001800a00a400f00083ae189800e054831a0ea801600281e2624400300280021458005000c00600086221b64003007800200480161bf86ea18680360098d8a1219832008402700086fe004803618686ea0058e323748026353889694c84d613685be036402700086ea0058e323748e3a001801a002a67611e96fa27580265f5806600a801200086ea1bf80361e3861a001800a30e803a16e865a00f8e725af8dae1ca86565b9403f002a57100ec0021bf86ea00e804203e824a004878e47180020028de20a4a1ba7a9803e01195725ae821e64940477e983d207195b900fc00639c803d010c24a004800a5af9fa636b403f004800a00f98b663785de2d682a100fc24a004800a7e983d207195b100ec00a83b402700480021bf80361ba96fa275801a11ea676186800a225a53225384d6137807216e853a00980f600e85862bc8de20b9873d00ec0021bf8006002960238a403700086ea00580ea006805600bc29600140233538895000c002188801f1b68005000c01e000801200580220e982320cb8626016870e03a8be62118036167802e46281e900dc0ea2968692406a20500bc0ea211805a2f98006002804a626402300b801e0008006004801600286261c380ea008402f001802e45a884e6908afa8178d4a2998d0e0668a5a881402f000801600786261c38006004800a008d1da47184ea0729ea63dc8d121a48102131401f0078006005800a186868e296872222ca3aa353914690a401f1868002004802200791d9008c0060028022296868d008c00200180120078022601914602580b248c4023006800a45a812204b812648380fd007c006005800a1a3a16e11340030078006005800a189802e00881528ea868e00085f690a402f007862600180160028811008c0ba007c6ee001801a005800a008802e0cb8d4e11e848638c8dd2040801e1258029007c0221bb800600b832e35380161218e3237496fa61f8e3a006847a5f5841a186801e002829a299842a33384a900bc02e00880361bb85ee0cb4037186801e1bb8035008c61a00786ee065802200b8037001801200287da5a283f2033824a0d686627ab402f001800a1259889008c6ee005983295681be34682d9007c6ee0018016002848e128861a00780020089832083802b1b48a1a9db40231d48005007c006004801600291aa097988a0b2836e60c8f19000c01e000a799007c01e00a80060028312001800a32d80221a38afa0058a5a0fb83cd008ccb61898006005800a1a39146851401f054801e0018012006801600286ee03a80d632d80b6015968a1f6824a7aa9f0a1009ef5007c006006801600280d605486ee03a80561f6857e169844213182f206a8635003d11e001c006188803a007800e008818a09683be00f808601781e2036a2521a78045008c00e0018622004801649485221bf807e11d80ea601837e21482c621a400f0018622005800e00b86fe00880ea2be916a69088466b5a7b900bc006188803a007801607887e63dca18689480266908036008800200b4037005a75500bc0061bb86220078016002a0ee1b4824a0b881b27d1a5e20c38bda1258779003cd22001803e188400701083ba01083b2010800e014801e005812a01a800600d802e7349dce071808900bc02e014800e010804e001402f010812a01a8052003800600d8016002802e104404f010812a01a8036003801e00680160028cc212c85b68f4818e02781460028cc207f8012005808a071817608981664f44037007801a13984ae07940070f0803a00780120059ff674f9f4a5a880368469abe24d804e3bb80060208f027e0836214e83c6936400f00e8626003403f005878209683be018808d003c03a007801a005800a0ec83ba07882d249487e63dc8cc2003803e916820a10f834204f405300e8626014405f00480167ef850677f405301480160ee9241014cd2202492829d081f1010c62600ec05e353803a01780421868016014a256173844e8288869014c04218680b900ec05e010803a18680161d8985e00880520378136018c002846405f00e8016246805e252894e25c985e00d86061cd405f246804200e861a005800a1e0805e251897209a802233081528958002173844e833405f00e8782246861a2c1a1c292d853e1cd404300e80160108d4e246a62699d80763b68d0e6b58735010c01e078801618680620349c8674f80127fd9c8a00e804217d8606056a0f2289825201e9f4a0df838611da11a21198560178bae0ed80b633784e2840830a1e581ed01ec25a0c683be023404300580360108259018c03a186801e0048016297a34a9fd85f617f814e) (ReplayFast.packedGroup 2 0x4801e1c4a6e2000825a09f806e001800a008a6ed003c012000825a007801600387aa33c8d021c4800600288e60068cc209fa6e256980231c8868d006c1260008ede2a48a8e2a2806e006801613685b68f4814a31a890e189401f0048002096818a021401300380021e08012005801e))))) (ReplayFast.packedGroup 1 0xb80020ef80020ee800a004801e17386260018016044400b0038002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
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
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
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
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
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
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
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
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3668:=zb 36 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  intro h8 h16 h26 h70 h72 h78 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u77 := (R u94 (R u78 (R u70 (zu 13 1 [12,5,29] (by decide)) 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 (zu 13 1 [15,5,29] (by decide)) 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 (zu 13 1 [9,5,29] (by decide)) 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 (zu 13 1 [5,29,45] (by decide)) 70) 78) 94)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29605 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 3 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1163,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨Z1913,(zp true [19,55,62] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2787,(zp false [20,51] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72) u124 124),(zp false [33,57,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1322 26),(zp true [11,14,31] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2097 u72 72),(zp true [22,37,62] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2892,(zp false [3,23,30] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,35] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1497 94),(zp true [11,37,41] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk45.1.2.2.1.1,(zp true [28,37,55] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3184 u30 30),(R (zp false [9,23,24] [] 0 0 (by decide)) u74 74),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z1018,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),Z1018,Z1018⟩,⟨(R u94 Z1664 94),(zp true [14,28,55] [] 0 0 (by decide)),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨bk113.1.2.2.1.2.2,(zp true [38,41,55] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3517,(zp false [17,27,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 59 2 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1193,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1193,Z1193⟩,⟨(R u70 Z1976 70),(zp true [21,35,55] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2827,(zp false [24,53] [40] 1 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z318,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z318,Z318⟩,⟨Z1390,(zp true [11,21,38] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R Z2202 u110 110),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2965 26),(R (zp false [6,9,17] [] 0 0 (by decide)) u74 74),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1578,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3264,(R (zp false [9,27,39] [] 0 0 (by decide)) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1036,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1036,Z1036⟩,⟨Z1771,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨Z2626,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),Z2626,Z2626⟩,⟨Z3591,(zp false [17,53,57] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 1 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R Z1226 u8 8),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2029,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z2029,Z2029⟩,⟨Z2851,(zp false [57,63] [40] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1416 26),(zp true [11,26,31] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,23,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z967,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z967,Z967⟩,⟨Z1601,(zp true [14,21,26] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3280,(zp false [17,18,20] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z1099,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z1099,Z1099⟩,⟨Z1837,(zp true [14,41,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2673,(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),Z2673,Z2673⟩,⟨Z3653,(zp false [18,57,63] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [27,51,63] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨(R u26 Z1258 26),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2055,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z2055,Z2055⟩,⟨Z2873,(zp false [3,17,24] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z565,(zp true [26,47] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1447,(zp true [11,28,62] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.1.2.2.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [9,17,51] [] 0 0 (by decide)) u74 74),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z996,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z996,Z996⟩,⟨Z1618,(zp true [14,26,28] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.1.1.1.1,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3339,(zp false [17,23,24] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z1873,(zp true [19,28,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3710,(zp false [20,30,53] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 48 4 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1177,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1177,Z1177⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,22,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2797,(zp false [20,57] [46] 0 1 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [51,57,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R (R u26 Z1330 26) u30 30),(zp true [11,14,47] [] 0 0 (by decide)),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R Z2101 u72 72),(zp true [22,41,55] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1510,(zp true [11,37,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(R (zp false [9,23,53] [] 0 0 (by decide)) u74 74),Z3235,Z3235⟩⟩,⟨⟨Z1023,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),Z1023,Z1023⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,31,35] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2574,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2574,Z2574⟩,⟨Z3550,(zp false [17,27,63] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 5 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1198,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1198,Z1198⟩,⟨(R u70 Z1988 70),(zp true [21,37,55] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2833,(zp false [27,51] [46] 0 1 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z342,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),Z342,Z342⟩,⟨Z1397,(zp true [11,22,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [6,17,23] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z906,(zp true [37,41] [16] 1 0 (by decide)),Z906,Z906⟩,⟨Z1582,(zp true [11,55,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3268,(R (zp false [9,30,51] [] 0 0 (by decide)) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z1041,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z1041,Z1041⟩,⟨Z1778,(zp true [14,37,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2646,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z2646,Z2646⟩,⟨Z3613,(zp false [18,20,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 5 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1234,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1234,Z1234⟩,⟨Z2038,(zp true [22,26,41] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2858,(zp false [3,6,20] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1422,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,38,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3047 u124 124),(zp false [6,30,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z983,(zp true [41,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1605,(zp true [14,21,55] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3284,(zp false [17,18,51] [] 0 0 (by decide)),Z3284,Z3284⟩⟩,⟨⟨(R u70 Z1124 70),(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1849,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1849,Z1849⟩,⟨(R Z2679 u124 124),(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3668,(zp false [20,23,57] [] 0 0 (by decide)),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,57,63] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨(R Z1301 u90 90),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2063,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2877,(zp false [3,17,63] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.2,(zp true [28,31,35] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,18,24] [] 0 0 (by decide)) u74 74),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1000,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z1000,Z1000⟩,⟨Z1622,(zp true [14,26,38] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk49.1.2.2.1.1,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3432,(zp false [17,23,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z1151,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1151,Z1151⟩,⟨Z1880,(zp true [19,35,37] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2736,(zp false [17,57] [46] 0 1 (by decide)),Z2736,Z2736⟩,⟨Z3716,(zp false [20,33,57] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 4 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1181,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z1949,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1949,Z1949⟩,⟨Z2815,(zp false [23,30] [40] 1 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [11,31] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1371,(zp true [11,14,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [22,47,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2946,(zp false [3,27,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 (R u78 Z1559 78) 94),(zp true [11,38,62] [] 0 0 (by decide)),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨bk109.1.2.1.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3244,(R (zp false [9,24,27] [] 0 0 (by decide)) u74 74),Z3244,Z3244⟩⟩,⟨⟨Z1028,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1028,Z1028⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,31,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3569,(zp false [17,33,51] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 61 1 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1203,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1203,Z1203⟩,⟨Z2017,(zp true [21,41,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2837,(zp false [27,57] [46] 0 1 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z346,(zp true [19,26] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1408,(zp true [11,22,38] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.1.2.1.2.2.2,(zp true [26,31,41] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.1.1,(zp false [6,18,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z932,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z932,Z932⟩,⟨Z1586,(zp true [14,19,28] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨Z2435,(zp true [31,37,55] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3272,(R (zp false [9,39,63] [] 0 0 (by decide)) u74 74),Z3272,Z3272⟩⟩,⟨⟨Z1065,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z1065,Z1065⟩,⟨Z1782,(zp true [14,38,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2651,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2651,Z2651⟩,⟨Z3617,(zp false [18,23,51] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,33,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1245,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),Z1245,Z1245⟩,⟨Z2046,(zp true [22,26,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2865,(R (zp false [3,9,20] [] 0 0 (by decide)) u74 74),Z2865,Z2865⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,47] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1426 26),(zp true [11,28,35] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3073,(R (zp false [9,17,18] [] 0 0 (by decide)) u74 74),Z3073,Z3073⟩⟩,⟨⟨Z988,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z988,Z988⟩,⟨Z1610,(zp true [14,22,26] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.1,(zp true [31,55,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3310,(zp false [17,20,23] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨(R u94 Z1130 94),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1858,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1858,Z1858⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,63] [46] 0 1 (by decide)) u74 74),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3677,(zp false [20,24,51] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z182,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [30,53,54] [] 0 0 (by decide)),Z182⟩,⟨Z1306,(R (R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72) u124 124) u126 126),Z1306,Z1306⟩,⟨Z2077,(zp true [22,35,55] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2883,(zp false [3,18,63] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(zp true [28,37] [32] 0 1 (by decide)),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1480,(zp true [11,35,38] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨bk107.2.1.2.2.1.2,(zp true [28,31,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [9,20,24] [] 0 0 (by decide)) u74 74),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1004,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨(R u16 Z1635 16),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3460,(zp false [17,24,30] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1155,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),Z1155,Z1155⟩,⟨Z1886,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1886,Z1886⟩,⟨Z2754,(zp false [18,23] [46] 0 1 (by decide)),Z2754,Z2754⟩,⟨Z3733,(zp false [20,51,57] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 9 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1187,(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1187,Z1187⟩,⟨(R Z1967 u6 6),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2820,(zp false [23,57] [46] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1385,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨Z2176,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨(R u26 Z2959 26),(zp false [3,51,57] [] 0 0 (by decide)),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1574,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3260,(R (zp false [9,24,57] [] 0 0 (by decide)) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z1032,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z1032,Z1032⟩,⟨Z1746,(zp true [14,35,37] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.2.1.1.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3575,(zp false [17,39,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 61 4 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1212,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1212,Z1212⟩,⟨Z2022,(zp true [21,47,62] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2841,(zp false [53,57] [40] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z350 u72 72),(zp true [19,55] [32] 0 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1412,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.2,(zp true [26,31,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.1.2.2.2,(zp false [6,23,24] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z941,(zp true [41,47] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1590,(zp true [14,19,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3276,(R (zp false [9,53,54] [] 0 0 (by decide)) u74 74),Z3276,Z3276⟩⟩,⟨⟨Z1093,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Z1093,Z1093⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2661,(R (zp false [9,17] [40] 1 0 (by decide)) u74 74),Z2661,Z2661⟩,⟨Z3633,(zp false [18,27,51] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,26] [16] 0 0 (by decide)) u8 8) u72 72),(zp false [27,39,63] [] 0 0 (by decide)),Z141⟩,⟨(R Z1252 u72 72),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2050,(zp true [22,28,41] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2869,(R (zp false [3,9,57] [] 0 0 (by decide)) u74 74),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1431,(zp true [11,28,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3077,(R (zp false [9,17,27] [] 0 0 (by decide)) u74 74),Z3077,Z3077⟩⟩,⟨⟨Z992,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z992,Z992⟩,⟨Z1614,(zp true [14,22,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.2.2.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R Z3314 u126 126),(zp false [17,20,51] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z1864,(zp true [19,22,28] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3684,(zp false [20,27,33] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [30,57,63] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨(R u26 Z1315 26),(zp true [11,14,21] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2083,(zp true [22,37,41] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2888,(zp false [3,20,54] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R Z616 u80 80),(zp true [28,55] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1490 u30 30),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk45.1.2.2.2.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3180 u30 30),(R (zp false [9,20,51] [] 0 0 (by decide)) u74 74),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z1008,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨(R u94 Z1655 94),(zp true [14,28,35] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨bk113.1.2.1.2.2.2,(zp true [37,47,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3495,(zp false [17,24,63] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1159,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨Z1890,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨(R Z2782 u126 126),(zp false [20,24] [40] 1 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3756,(zp false [20,54,57] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 4 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1164,(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2793,(zp false [20,53] [40] 1 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),(zp false [39,51,53] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨(R u26 Z1323 26),(zp true [11,14,35] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2098 u72 72),(zp true [22,38,41] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨bk49.2.2.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z750,(zp true [31,37] [16] 1 0 (by decide)),Z750,Z750⟩,⟨(R u94 Z1499 94),(zp true [11,37,55] [] 0 0 (by decide)),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3211,(R (zp false [9,23,27] [] 0 0 (by decide)) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1020,(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1020,Z1020⟩,⟨(R u94 Z1666 94),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨bk113.2.1.1.1.1,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3525,(zp false [17,27,53] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 8 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1195,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1195,Z1195⟩,⟨(R u70 Z1979 70),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2828,(zp false [24,57] [40] 1 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z320,(zp true [14,35] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1391,(zp true [11,21,55] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R (R Z2203 u74 74) u110 110),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [6,9,20] [] 0 0 (by decide)) u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1579,(zp true [11,47,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [31,35,37] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3265,(R (zp false [9,27,53] [] 0 0 (by decide)) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z1037,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1037,Z1037⟩,⟨Z1772,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨Z2628,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2628,Z2628⟩,⟨Z3593,(zp false [17,53,63] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 2 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1228,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1228,Z1228⟩,⟨Z2032,(zp true [22,26,28] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2852,(zp false [57,63] [40] 1 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u26 Z475 26),(zp true [19,62] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1417 26),(zp true [11,26,41] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,35,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,23,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z968,(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),Z968,Z968⟩,⟨Z1602,(zp true [14,21,37] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u49 Z2505 49),(zp true [31,41,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3281,(zp false [17,18,23] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨Z1102,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z1102,Z1102⟩,⟨Z1840,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨(R Z2675 u124 124),(R (zp false [9,27] [40] 1 0 (by decide)) u74 74),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3654,(zp false [20,23,24] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,53,54] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨(R u26 Z1260 26),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2057,(zp true [22,28,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2874,(zp false [3,17,27] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z576 16),(zp true [26,47] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1456,(zp true [11,31,37] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.1.2.1,(R (zp false [9,17,53] [] 0 0 (by decide)) u74 74),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨Z997,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z997,Z997⟩,⟨Z1619,(zp true [14,26,31] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R u113 Z2521 113),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(zp false [17,23,27] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z1148,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1148,Z1148⟩,⟨Z1875,(zp true [19,28,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3712,(zp false [20,30,57] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 48 5 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1178,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨Z1939,(zp true [21,26,37] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2802,(zp false [20,63] [46] 0 1 (by decide)),Z2802,Z2802⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [53,54,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R (R u26 Z1333 26) u30 30),(zp true [11,14,55] [] 0 0 (by decide)),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,24,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z776 u77 77),(zp true [31,47] [32] 0 1 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1518 u77 77),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨bk109.2.1.1.2.1,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3236,(R (zp false [9,23,54] [] 0 0 (by decide)) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z1024,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),Z1024,Z1024⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [14,31,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3563,(zp false [17,30,53] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 0 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1199,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1199,Z1199⟩,⟨(R Z1990 u110 110),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2834,(zp false [27,53] [46] 0 1 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z343,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z343,Z343⟩,⟨Z1398,(zp true [11,22,28] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.1.1.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [6,17,39] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z922,(zp true [37,41] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1583,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [31,35,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3269,(R (zp false [9,30,57] [] 0 0 (by decide)) u74 74),Z3269,Z3269⟩⟩,⟨⟨Z1042,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Z1042,Z1042⟩,⟨Z1779,(zp true [14,37,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2647,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2647,Z2647⟩,⟨Z3614,(zp false [18,20,63] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [27,30,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1236,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z1236,Z1236⟩,⟨Z2041,(zp true [22,26,47] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2859,(zp false [3,6,23] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,26] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1423,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1423,Z1423⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3057,(zp false [6,51,57] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨Z984,(zp true [47,55] [16] 1 0 (by decide)),Z984,Z984⟩,⟨Z1606,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1606,Z1606⟩,⟨bk113.1.1.1.1.2.2,(zp true [31,47,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3298,(zp false [17,18,53] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨(R u94 Z1126 94),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1850,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨(R Z2680 u124 124),(R (zp false [9,57] [46] 0 0 (by decide)) u74 74),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3671,(zp false [20,23,63] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z175,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [30,51,53] [] 0 0 (by decide)),Z175⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2066,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨Z2879,(zp false [3,18,23] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z589,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z589,Z589⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(zp true [28,31,37] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,18,57] [] 0 0 (by decide)) u74 74),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1001,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨Z1623,(zp true [14,26,41] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3433,(zp false [17,23,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z1152,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),Z1152,Z1152⟩,⟨Z1882,(zp true [19,35,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2748,(zp false [17,63] [40] 1 0 (by decide)),Z2748,Z2748⟩,⟨Z3719,(zp false [20,33,63] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 5 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1182,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1182,Z1182⟩,⟨Z1955,(zp true [21,26,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2817,(zp false [23,51] [46] 0 1 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [11,35] [32] 0 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1381,(zp true [11,19,31] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2952,(zp false [3,27,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(zp true [11,41,47] [] 0 0 (by decide)),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3246,(R (zp false [9,24,30] [] 0 0 (by decide)) u74 74),Z3246,Z3246⟩⟩,⟨⟨Z1029,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1029,Z1029⟩,⟨Z1731,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk113.2.1.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3570,(zp false [17,33,57] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 7 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1205,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1205,Z1205⟩,⟨Z2018,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z2018,Z2018⟩,⟨Z2838,(zp false [27,63] [46] 0 1 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R Z347 u72 72),(zp true [19,28] [16] 1 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,(zp true [11,22,41] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.1.2.1.2,(zp true [26,31,47] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,20,23] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1587,(zp true [14,19,31] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u16 Z2455 16),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3273,(R (zp false [9,51,53] [] 0 0 (by decide)) u74 74),Z3273,Z3273⟩⟩,⟨⟨Z1089,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z1089,Z1089⟩,⟨Z1784,(zp true [14,38,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2652,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z2652,Z2652⟩,⟨Z3618,(zp false [18,23,57] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [27,39,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R Z1248 u72 72),(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2047,(zp true [22,28,35] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2866,(R (zp false [3,9,24] [] 0 0 (by decide)) u74 74),Z2866,Z2866⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [22,55] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1427 26),(zp true [11,28,37] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3074,(R (zp false [9,17,20] [] 0 0 (by decide)) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z989,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z989,Z989⟩,⟨Z1611,(zp true [14,22,28] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R (R Z3311 u124 124) u126 126),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1131 70),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1859,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1859,Z1859⟩,⟨bk49.2.1.2.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3680,(zp false [20,24,53] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z187,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [30,53,57] [] 0 0 (by decide)),Z187⟩,⟨(R u26 Z1309 26),(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z2078,Z2078⟩,⟨Z2884,(zp false [3,20,23] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),(zp true [28,41] [32] 0 1 (by decide)),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R Z1487 u30 30),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [9,20,27] [] 0 0 (by decide)) u74 74),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1005,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1647 u30 30),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3464,(zp false [17,24,39] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z1156,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1156,Z1156⟩,⟨Z1887,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨Z2763,(zp false [18,27] [46] 0 1 (by decide)),Z2763,Z2763⟩,⟨Z3735,(zp false [20,51,63] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 2 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1188,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z1188,Z1188⟩,⟨(R Z1969 u6 6),(zp true [21,28,55] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2821,(zp false [23,57] [46] 0 1 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1387,(zp true [11,21,28] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2177,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨(R u26 Z2962 26),(zp false [3,51,63] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,41] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1575,(zp true [11,41,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.2.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3261,(R (zp false [9,24,63] [] 0 0 (by decide)) u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1033,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z1033,Z1033⟩,⟨Z1754,(zp true [14,35,38] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3578,(zp false [17,51,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 5 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1214,(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1214,Z1214⟩,⟨Z2025,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z2025,Z2025⟩,⟨Z2844,(zp false [53,57] [40] 1 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1413,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,35,41] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z954,(zp true [41,55] [32] 0 1 (by decide)),Z954,Z954⟩,⟨Z1591,(zp true [14,19,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3277,(R (zp false [9,53,57] [] 0 0 (by decide)) u74 74),Z3277,Z3277⟩⟩,⟨⟨Z1094,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1094,Z1094⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2666,(R (zp false [9,17] [46] 0 1 (by decide)) u74 74),Z2666,Z2666⟩,⟨Z3639,(zp false [18,27,63] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z150,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [27,51,53] [] 0 0 (by decide)),Z150⟩,⟨(R Z1253 u72 72),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2051,(zp true [22,28,47] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2870,(R (zp false [3,9,63] [] 0 0 (by decide)) u74 74),Z2870,Z2870⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1432,(zp true [11,28,55] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3078,(R (zp false [9,17,30] [] 0 0 (by decide)) u74 74),Z3078,Z3078⟩⟩,⟨⟨Z993,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z993,Z993⟩,⟨Z1615,(zp true [14,22,47] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R (R Z3316 u124 124) u126 126),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1137 70),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1867,(zp true [19,22,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.2.1.1,(zp false [17,24] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3690,(zp false [20,27,53] [] 0 0 (by decide)),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z191,(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [33,51,53] [] 0 0 (by decide)),Z191⟩,⟨(R u26 Z1316 26),(zp true [11,14,22] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2086,(zp true [22,37,47] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2889,(zp false [3,20,57] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u94 Z1493 94),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk45.1.2.2.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3181 u30 30),(R (zp false [9,20,53] [] 0 0 (by decide)) u74 74),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z1009,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨Z1658,(zp true [14,28,37] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3498,(zp false [17,27,30] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1160,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨bk45.1.1.2.2.1,(zp true [19,47,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2784 u126 126),(zp false [20,27] [40] 1 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3758,(zp false [20,57,63] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(m.conC 10 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1175,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1175,Z1175⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2795,(zp false [20,54] [40] 1 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72) u126 126),(zp false [39,57,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u26 Z1327 26),(zp true [11,14,37] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2099 u72 72),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(zp true [31,37] [32] 0 1 (by decide)),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u94 Z1501 94),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3232,(R (zp false [9,23,30] [] 0 0 (by decide)) u74 74),Z3232,Z3232⟩⟩,⟨⟨Z1021,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1021,Z1021⟩,⟨Z1669,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1669,Z1669⟩,⟨bk113.1.2.2.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3531,(zp false [17,27,54] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 59 3 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1196,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z1196,Z1196⟩,⟨(R u70 Z1982 70),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2830,(zp false [24,63] [40] 1 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z340,(zp true [14,47] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1392,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨(R (R Z2204 u74 74) u110 110),(zp true [26,28,31] [] 0 0 (by decide)),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [6,9,23] [] 0 0 (by decide)) u74 74),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1580,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [31,35,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3266,(R (zp false [9,27,57] [] 0 0 (by decide)) u74 74),Z3266,Z3266⟩⟩,⟨⟨Z1039,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z1039,Z1039⟩,⟨Z1774,(zp true [14,35,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2633,(zp true [47,55,62] [] 0 0 (by decide)),Z2633,Z2633⟩,⟨Z3595,(zp false [17,57,63] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 3 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1231,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z1231,Z1231⟩,⟨Z2034,(zp true [22,26,37] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2853,(zp false [57,63] [46] 0 1 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z479 26),(zp true [21,37] [32] 0 1 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1419,(zp true [11,26,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z979,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z979,Z979⟩,⟨Z1603,(zp true [14,21,38] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.2.1,(zp true [31,47,55] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3282,(zp false [17,18,24] [] 0 0 (by decide)),Z3282,Z3282⟩⟩,⟨⟨Z1108,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z1108,Z1108⟩,⟨Z1841,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨(R Z2676 u124 124),(R (zp false [9,27] [46] 0 1 (by decide)) u74 74),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3656,(zp false [20,23,27] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z165,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [27,53,57] [] 0 0 (by decide)),Z165⟩,⟨(R u26 Z1261 26),(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2060,(zp true [22,31,35] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2875,(zp false [3,17,51] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u16 Z577 16),(zp true [26,55] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [9,17,57] [] 0 0 (by decide)) u74 74),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z998,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z998,Z998⟩,⟨Z1620,(zp true [14,26,35] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨Z2522,(zp true [35,41,62] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3357,(zp false [17,23,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z1149,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1149,Z1149⟩,⟨Z1876,(zp true [19,31,37] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2731,(zp false [17,53] [46] 0 1 (by decide)),Z2731,Z2731⟩,⟨Z3713,(zp false [20,30,63] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1179,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1179,Z1179⟩,⟨Z1943,(zp true [21,26,38] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2805,(zp false [23,24] [40] 1 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1360,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z783 16),(zp true [31,55] [16] 1 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 (R u78 Z1548 78) 94),(zp true [11,38,55] [] 0 0 (by decide)),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨bk109.1.2.1.2.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3239,(R (zp false [9,23,57] [] 0 0 (by decide)) u74 74),Z3239,Z3239⟩⟩,⟨⟨Z1026,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1026,Z1026⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.2.2.2,(zp true [41,47,55] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3564,(zp false [17,30,57] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 1 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1201,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z1201,Z1201⟩,⟨Z1996,(zp true [21,37,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2835,(zp false [27,57] [40] 1 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z344,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z344,Z344⟩,⟨Z1399,(zp true [11,22,31] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk43.1.2.2.2.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [6,17,51] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(zp true [37,47] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1584,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [31,37,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3270,(R (zp false [9,30,63] [] 0 0 (by decide)) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z1044,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),Z1044,Z1044⟩,⟨Z1780,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨Z2648,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2648,Z2648⟩,⟨Z3615,(zp false [18,23,24] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,30,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1240,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1240,Z1240⟩,⟨Z2043,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z2043,Z2043⟩,⟨Z2861,(zp false [3,6,30] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,28] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1424 26),(zp true [11,26,62] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.1.2.1.2.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3063,(zp false [6,53,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z985,(zp true [47,55] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1607,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1607,Z1607⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3299,(zp false [17,18,57] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨Z1128,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z1128,Z1128⟩,⟨Z1853,(zp true [14,55,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.1.1,(R (zp false [9,57] [46] 0 1 (by decide)) u74 74),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3672,(zp false [20,24,27] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z177,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [30,51,54] [] 0 0 (by decide)),Z177⟩,⟨(R Z1304 u90 90),(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2075 u8 8),(zp true [22,35,37] [] 0 0 (by decide)),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2880,(zp false [3,18,27] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z599,(zp true [28,31] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1466,(zp true [11,31,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.1.1,(zp true [28,31,41] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [9,18,63] [] 0 0 (by decide)) u74 74),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1002,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨Z1625,(zp true [14,26,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.1.2.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3436,(zp false [17,23,63] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z1153,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1153,Z1153⟩,⟨Z1884,(zp true [19,37,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2749,(zp false [17,63] [46] 0 1 (by decide)),Z2749,Z2749⟩,⟨Z3722,(zp false [20,39,57] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 55 2 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1183,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),Z1183,Z1183⟩,⟨Z1964,(zp true [21,28,37] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2818,(zp false [23,57] [40] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [11,47] [32] 0 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1382,(zp true [11,19,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2155,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z2155,Z2155⟩,⟨(R u26 Z2953 26),(zp false [3,30,57] [] 0 0 (by decide)),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1572,(zp true [11,41,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,47,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3252,(R (zp false [9,24,39] [] 0 0 (by decide)) u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1030,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1030,Z1030⟩,⟨Z1742,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3572,(zp false [17,33,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 2 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1206,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1206,Z1206⟩,⟨Z2020,(zp true [21,41,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2839,(zp false [30,57] [40] 1 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z348 u72 72),(zp true [19,35] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1410,(zp true [11,22,47] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u43 Z2225 43),(zp true [26,31,55] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.2,(zp false [6,20,24] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1588,(zp true [14,19,35] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨Z2456,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2456,Z2456⟩,⟨Z3274,(R (zp false [9,51,54] [] 0 0 (by decide)) u74 74),Z3274,Z3274⟩⟩,⟨⟨Z1090,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z1090,Z1090⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,38,55] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2653,(zp false [3,20] [40] 1 0 (by decide)),Z2653,Z2653⟩,⟨Z3619,(zp false [18,24,30] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R Z1250 u72 72),(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2048,(zp true [22,28,37] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2867,(R (zp false [3,9,27] [] 0 0 (by decide)) u74 74),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [22,55] [32] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1428 26),(zp true [11,28,38] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2242,(zp true [26,41,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3075,(R (zp false [9,17,23] [] 0 0 (by decide)) u74 74),Z3075,Z3075⟩⟩,⟨⟨Z990,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z990,Z990⟩,⟨Z1612,(zp true [14,22,31] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.1.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R (R Z3312 u124 124) u126 126),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u94 Z1132 94),(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1862,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3682,(zp false [20,24,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [30,53,63] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨(R u26 Z1310 26),(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2080,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2886,(zp false [3,20,30] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(zp true [28,47] [16] 1 0 (by decide)),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R Z1488 u30 30),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R Z2294 u124 124),(zp true [28,31,62] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3169,(R (zp false [9,20,30] [] 0 0 (by decide)) u74 74),Z3169,Z3169⟩⟩,⟨⟨Z1006,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨(R u94 Z1652 94),(zp true [14,26,62] [] 0 0 (by decide)),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨bk113.1.2.2.1.1,(zp true [37,47,55] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3465,(zp false [17,24,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1157,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1157,Z1157⟩,⟨Z1888,(zp true [19,47,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2772,(zp false [18,51] [46] 0 1 (by decide)),Z2772,Z2772⟩,⟨Z3737,(zp false [20,53,57] [] 0 0 (by decide)),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 59 0 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1189,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1189,Z1189⟩,⟨(R u70 Z1973 70),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2822,(zp false [23,63] [40] 1 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z300,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),Z300,Z300⟩,⟨Z1388,(zp true [11,21,35] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2178,(zp true [22,55,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2963,(zp false [3,53,57] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1576,(zp true [11,47,55] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3262,(R (zp false [9,27,30] [] 0 0 (by decide)) u74 74),Z3262,Z3262⟩⟩,⟨⟨Z1034,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z1034,Z1034⟩,⟨Z1755,(zp true [14,35,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3579,(zp false [17,51,57] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,(zb 62 0 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),Z88⟩,⟨Z1216,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1216,Z1216⟩,⟨Z2026,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z2026,Z2026⟩,⟨Z2847,(zp false [53,57] [46] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1414 26),(zp true [11,22,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.2.1.1.1.1,(zp true [26,35,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z959,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z959,Z959⟩,⟨Z1592,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨(R (R Z2485 u80 80) u110 110),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3278,(R (zp false [9,53,63] [] 0 0 (by decide)) u74 74),Z3278,Z3278⟩⟩,⟨⟨Z1095,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1095,Z1095⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2667,(R (zp false [9,20] [40] 1 0 (by decide)) u74 74),Z2667,Z2667⟩,⟨Z3641,(zp false [18,30,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [27,51,54] [] 0 0 (by decide)),Z156⟩,⟨Z1254,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1254,Z1254⟩,⟨Z2052,(zp true [22,28,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2871,(zp false [3,17,18] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,37] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1444,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨bk43.2.1.2.1.1,(zp true [26,47,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3105,(R (zp false [9,17,33] [] 0 0 (by decide)) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z994,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z994,Z994⟩,⟨Z1616,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1616,Z1616⟩,⟨bk113.1.2.1.1.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3325,(zp false [17,20,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z1869,(zp true [19,26,28] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3707,(zp false [20,27,57] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R (zp true [7,59] [16] 0 0 (by decide)) u8 8) u72 72) u124 124),(zp false [33,51,57] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨(R u26 Z1317 26),(zp true [11,14,26] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2089,(zp true [22,37,55] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2890,(zp false [3,20,63] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u94 Z1494 94),(zp true [11,35,62] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk45.2.1.1.1.1,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3182 u30 30),(R (zp false [9,20,57] [] 0 0 (by decide)) u74 74),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z1016,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨Z1660,(zp true [14,28,41] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3500,(zp false [17,27,33] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1161,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2785 u126 126),(zp false [20,33] [40] 1 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3759,(zp false [23,24,27] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1176,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z1176,Z1176⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2796,(zp false [20,57] [40] 1 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72) u126 126),(zp false [51,53,57] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R (R u26 Z1329 26) u30 30),(zp true [11,14,41] [] 0 0 (by decide)),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R Z2100 u72 72),(zp true [22,41,47] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,23,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(zp true [31,41] [16] 1 0 (by decide)),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1503,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(zp true [28,41,55] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3234,(R (zp false [9,23,51] [] 0 0 (by decide)) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1022,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z1022,Z1022⟩,⟨(R Z1676 u80 80),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk113.1.2.1.2.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3547,(zp false [17,27,57] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 4 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1197,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),Z1197,Z1197⟩,⟨(R u70 Z1985 70),(zp true [21,37,47] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2831,(zp false [24,63] [46] 0 1 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z341,(zp true [14,55] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1395,(zp true [11,21,62] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R (R Z2206 u74 74) u110 110),(zp true [26,28,41] [] 0 0 (by decide)),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [6,17,18] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z900 26),(zp true [35,62] [32] 0 1 (by decide)),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1581,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3267,(R (zp false [9,27,63] [] 0 0 (by decide)) u74 74),Z3267,Z3267⟩⟩,⟨⟨Z1040,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),Z1040,Z1040⟩,⟨Z1775,(zp true [14,37,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2645,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2645,Z2645⟩,⟨Z3596,(zp false [18,20,24] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1232,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1232,Z1232⟩,⟨Z2035,(zp true [22,26,38] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2856,(zp false [3,6,17] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z512,(zp true [21,55] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1420,(zp true [11,26,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,27,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z982,(zp true [41,62] [16] 1 0 (by decide)),Z982,Z982⟩,⟨Z1604,(zp true [14,21,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3283,(zp false [17,18,27] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨Z1847,(zp true [14,47,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R (zp false [9,53] [40] 1 0 (by decide)) u74 74),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3658,(zp false [20,23,30] [] 0 0 (by decide)),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,53,63] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1293,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1293,Z1293⟩,⟨Z2061,(zp true [22,31,47] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2876,(zp false [3,17,57] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z579,(zp true [26,55] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [11,31,47] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk43.2.2.1.1.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u74 74),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z999,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z999,Z999⟩,⟨Z1621,(zp true [14,26,37] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3359,(zp false [17,23,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z1150,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z1150,Z1150⟩,⟨Z1879,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨Z2734,(zp false [17,57] [40] 1 0 (by decide)),Z2734,Z2734⟩,⟨Z3715,(zp false [20,33,51] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 2 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1180,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Z1180,Z1180⟩,⟨Z1944,(zp true [21,26,47] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2807,(zp false [23,27] [46] 0 1 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,28] [32] 0 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1362,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [22,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2942,(zp false [3,27,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z784 16),(zp true [31,55] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨bk109.1.2.2.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3241,(R (zp false [9,23,63] [] 0 0 (by decide)) u74 74),Z3241,Z3241⟩⟩,⟨⟨Z1027,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1027,Z1027⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.1.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3566,(zp false [17,30,63] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 61 0 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1202,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1202,Z1202⟩,⟨Z2006,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z2006,Z2006⟩,⟨Z2836,(zp false [27,57] [46] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z345,(zp true [19,22] [16] 1 0 (by decide)),Z345,Z345⟩,⟨Z1407,(zp true [11,22,37] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.1.2.2.1.2.2,(zp true [26,31,37] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2999,(zp false [6,17,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z931 u90 90),(zp true [37,55] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1585,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [31,37,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3271,(R (zp false [9,39,57] [] 0 0 (by decide)) u74 74),Z3271,Z3271⟩⟩,⟨⟨Z1064,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z1064,Z1064⟩,⟨Z1781,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨Z2650,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z2650,Z2650⟩,⟨Z3616,(zp false [18,23,27] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [27,33,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1242,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1242,Z1242⟩,⟨Z2044,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨Z2864,(R (zp false [3,9,17] [] 0 0 (by decide)) u74 74),Z2864,Z2864⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [22,31] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1425 26),(zp true [11,28,31] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3067,(zp false [6,57,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z986,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z986,Z986⟩,⟨Z1608,(zp true [14,21,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3300,(zp false [17,18,63] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z1856,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1856,Z1856⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,63] [40] 1 0 (by decide)) u74 74),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3675,(zp false [20,24,30] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z181,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),(zp false [30,51,57] [] 0 0 (by decide)),Z181⟩,⟨(R Z1305 u90 90),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2076,(zp true [22,35,47] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2882,(zp false [3,18,51] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z611,(zp true [28,35] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1477,(zp true [11,35,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.2.1,(zp true [28,31,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u74 74),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1003,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨(R u16 Z1633 16),(zp true [14,26,55] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3439,(zp false [17,24,27] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1154,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1154,Z1154⟩,⟨Z1885,(zp true [19,37,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2750,(zp false [18,20] [40] 1 0 (by decide)),Z2750,Z2750⟩,⟨Z3724,(zp false [20,39,63] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 3 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1184,(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1184,Z1184⟩,⟨(R Z1965 u6 6),(zp true [21,28,38] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2819,(zp false [23,57] [40] 1 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [11,55] [32] 0 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1383,(zp true [11,19,55] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2175,(zp true [22,47,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2958,(zp false [3,33,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1573,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨bk45.2.2.1.1.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3258,(R (zp false [9,24,53] [] 0 0 (by decide)) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1031,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨Z1745,(zp true [14,31,62] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.2.1.2.1.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3574,(zp false [17,39,57] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 61 3 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1210,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),Z1210,Z1210⟩,⟨Z2021,(zp true [21,47,55] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2840,(zp false [51,57] [40] 1 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u72 72),(zp true [19,47] [16] 1 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1411,(zp true [11,22,55] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,20,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z936,(zp true [37,62] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1589,(zp true [14,19,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2482 u110 110),(zp true [31,37,62] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3275,(R (zp false [9,51,57] [] 0 0 (by decide)) u74 74),Z3275,Z3275⟩⟩,⟨⟨Z1091,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z1091,Z1091⟩,⟨bk107.1.1.2.1.2.2,(zp true [14,38,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2654,(zp false [6,23] [40] 1 0 (by decide)),Z2654,Z2654⟩,⟨Z3620,(zp false [18,24,57] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,39,57] [] 0 0 (by decide)),Z139⟩,⟨(R Z1251 u72 72),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,(zp true [22,28,38] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2868,(R (zp false [3,9,53] [] 0 0 (by decide)) u74 74),Z2868,Z2868⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,28] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1429 26),(zp true [11,28,41] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk43.2.1.2.1.2.2,(zp true [26,47,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3076,(R (zp false [9,17,24] [] 0 0 (by decide)) u74 74),Z3076,Z3076⟩⟩,⟨⟨Z991,(zp true [47,62] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1613,(zp true [14,22,35] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.2.1.1.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1863,(zp true [19,22,26] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3683,(zp false [20,24,63] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (zp true [7,55] [16] 0 0 (by decide)) u8 8) u72 72),(zp false [30,54,57] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨(R u26 Z1311 26),(zp true [11,14,19] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,(zp true [22,35,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2887,(zp false [3,20,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R Z615 u74 74),(zp true [28,47] [32] 0 1 (by decide)),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R Z1489 u30 30),(zp true [11,35,55] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.1.2.2.2.2.2,(zp true [28,35,38] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3179,(R (zp false [9,20,33] [] 0 0 (by decide)) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z1007,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨(R u94 Z1653 94),(zp true [14,28,31] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3488,(zp false [17,24,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1158,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1158,Z1158⟩,⟨Z1889,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨(R Z2781 u126 126),(zp false [20,23] [40] 1 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3739,(zp false [20,53,63] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 59 1 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1191,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z1191,Z1191⟩,⟨Z1975,(zp true [21,28,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2823,(zp false [24,27] [40] 1 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z315,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z315,Z315⟩,⟨Z1389,(zp true [11,21,37] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2179,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2179,Z2179⟩,⟨(R u26 Z2964 26),(zp false [3,57,63] [] 0 0 (by decide)),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1577,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3263,(R (zp false [9,27,33] [] 0 0 (by decide)) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z1035,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),Z1035,Z1035⟩,⟨Z1768,(zp true [14,35,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3589,(zp false [17,51,63] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 6 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1219,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1219,Z1219⟩,⟨Z2028,(zp true [21,55,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2849,(zp false [53,57] [46] 0 1 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u26 Z1415 26),(zp true [11,26,28] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.2.2.1.1,(zp true [26,35,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z960,(R (zp true [41,59] [32] 0 0 (by decide)) u124 124),Z960,Z960⟩,⟨Z1600,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1600,Z1600⟩,⟨(R Z2486 u80 80),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3279,(R (zp false [9,57,63] [] 0 0 (by decide)) u74 74),Z3279,Z3279⟩⟩,⟨⟨Z1096,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z1096,Z1096⟩,⟨Z1833,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1833,Z1833⟩,⟨Z2670,(R (zp false [9,23] [40] 1 0 (by decide)) u74 74),Z2670,Z2670⟩,⟨Z3652,(zp false [18,54,57] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [27,51,57] [] 0 0 (by decide)),Z161⟩,⟨(R u26 Z1255 26),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2054,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z2054,Z2054⟩,⟨Z2872,(zp false [3,17,23] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1445,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1445,Z1445⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u74 74),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z995,(zp true [55,62] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1617,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨bk113.1.2.1.1.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3328,(zp false [17,20,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u70 Z1140 70),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1870,(zp true [19,26,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3708,(zp false [20,27,63] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),(zp false [33,53,57] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨(R u26 Z1321 26),(zp true [11,14,28] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2092,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z2092,Z2092⟩,⟨Z2891,(zp false [3,23,27] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z724,(zp true [31,35] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R u94 Z1496 94),(zp true [11,37,38] [] 0 0 (by decide)),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨bk45.1.2.2.1.2.2,(zp true [28,35,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3183 u30 30),(R (zp false [9,20,63] [] 0 0 (by decide)) u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1017,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z1017,Z1017⟩,⟨(R u94 Z1662 94),(zp true [14,28,47] [] 0 0 (by decide)),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨bk113.1.2.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3506,(zp false [17,27,39] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1162,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1162,Z1162⟩,⟨bk45.1.2.1.1.1,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R Z2786 u126 126),(zp false [20,39] [40] 1 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3760,(zp false [23,24,30] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
