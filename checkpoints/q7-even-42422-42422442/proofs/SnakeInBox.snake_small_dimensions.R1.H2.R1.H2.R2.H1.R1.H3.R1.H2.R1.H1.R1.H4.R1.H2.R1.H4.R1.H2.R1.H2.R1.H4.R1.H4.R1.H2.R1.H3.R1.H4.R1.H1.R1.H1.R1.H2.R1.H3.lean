import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 8781695104366632828964) (lf 57349)) (node (lf 31338833174537) (lf 116561319755860) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862583865) (lf 900806794946347038) (lf 70922862583865) (lf 70922862583865)) (node (lf 1892581) (lf 918844283468480584) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3473761) (lf 8781695115361749106744) (lf 110511187370119)) (node (lf 34637770711055) (lf 102264245534736) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 95669054717996) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 7674584199774221926408) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957263) (lf 79172890550288) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957911) (lf 9371702677753190219800) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448525) (lf 139649654702126) (lf 14027448525) (lf 14027448525)) (node (lf 66528306159701) (lf 1071946878649925644) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 120958896783508) (lf 1144021519413788718) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723839311931) (lf 1008889887468552216) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973286937) (lf 123159127523406) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 8707691943194918322190) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335431) (lf 3178813) (lf 7231970444888118886438) (lf 1335431)) (node (lf 12416524425) (lf 7084234350616960499728) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 1008893186271871006) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3244397) (lf 8560226102284798001212) (lf 2885787659)) (node (lf 105015105904807) (lf 7379562399781945344016) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551661581) (lf 139649520484396) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 9445498652451324379144) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 7600842268271616311320) (lf 66524816023607) (lf 66524816023607)) (node (lf 14027399313) (lf 927837189072076846) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 855787287454646284) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362330137) (lf 15033720928) (lf 4362330137) (lf 4362330137)) (node (lf 69823350956091) (lf 94568603549726) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 8265006136212335362102) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 8707908115977032499214) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7674692304856976687146) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 711647914015047696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302198343) (lf 100066832859176) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 122608163454988) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3375481) (lf 9445831948510564352062) (lf 25840603766799)) (node (lf 11611218065) (lf 918813496874467344) (lf 11611218065) (lf 11611218065)) (node (lf 1695823) (lf 7527136367765052981292) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 8707709954294892953608) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 10268893331) (lf 10268893331)) (node (lf 864792845495894168) (lf 8264961083723387158552) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134705007206597) (lf 139650191573046) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 1062977062656868364) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 900827140340645946) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 8264925058224903012382) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 1008908579166224442) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9445480653445977653284) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3342673) (lf 7674674294856513683506) (lf 10134610055)) (node (lf 11611234469) (lf 6862963493724590800912) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 864783495485456424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 882780298318807048) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3408255) (lf 96217938911371) (lf 96217938911371)) (node (lf 133603213631667) (lf 6862900447727854010392) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 9371900847131911159852) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958097) (lf 738668406630367244) (lf 1958097) (lf 1958097))) (node (node (lf 972878684850667668) (lf 107213927448620) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528627387) (lf 7822320290746845429784) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023635) (lf 12885917760) (lf 2023635) (lf 2023635)) (node (lf 114852675792889672658288700) (lf 8781388847497343172622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88859811084653856798556166) (lf 918844280247222307) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866543) (lf 7379535385880762466334) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826975) (lf 927847084408291392) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 7674692301558441803812) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 9003074047650059616292) (lf 90119)) (node (lf 57728185999397) (lf 123158389522528) (lf 57728185999397) (lf 57728185999397)) (node (lf 8657575993) (lf 918821193455861790) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 954873080487510088) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3162467) (lf 9445831945212029468728) (lf 110511187435657)) (node (lf 11142328850567594852366) (lf 113259361976336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 7600842279266732589100) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 9445471630853560107016) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957257) (lf 1144003925214478352) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 6862963498122637312024) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858284177) (lf 7600923345159537033262) (lf 114912858284177) (lf 114912858284177)) (node (lf 13724936103172250681444) (lf 936839987327189004) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1302559) (lf 13087752250) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767532) (lf 1143997876692516888) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564368537) (lf 123159530176596) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 8707709957593427836942) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3211583) (lf 8781496947082539794470) (lf 1597579)) (node (lf 32438747504683) (lf 7822104113566684741648) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 94569274638376) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1008919574550937678) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3211631) (lf 9445669817824467091516) (lf 13624270987)) (node (lf 131403384971407) (lf 864770301345923088) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 7600878308063751618604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 7010591485112017682440) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1243039678052057092) (lf 107212585271320) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953443865) (lf 102264782405656) (lf 35737953443865) (lf 35737953443865)) (node (lf 942163) (lf 9371954891426951331886) (lf 942163) (lf 942163)) (node (lf 17114783927) (lf 1062952873400696844) (lf 17114783927) (lf 17114783927))) (node (node (lf 6510092319) (lf 1335420) (lf 6510092319) (lf 6510092319)) (node (lf 35738356146207) (lf 7379472335485979164702) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 918834387595395126) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 9445831922122285285390) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 9445579735936314867754) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 92368640737296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512007) (lf 123156577386536) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 936849883133509688) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 3506553) (lf 9445795923012080205892) (lf 43432789794823)) (node (lf 1417361) (lf 927820696397660176) (lf 1417361) (lf 1417361)) (node (lf 100948774286038799349235726) (lf 9371846803936382615596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 7674701293364533772296) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546515) (lf 1144003926154002462) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 8264979098121896673304) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406036) (lf 113262180548666) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816755) (lf 1099008059235991564) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348923201055662114) (lf 107214866939962) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691405471) (lf 100066161770526) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 7822320312737077985344) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7674611236765148987428) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 8560136028093227171896) (lf 13356032135)) (node (lf 130304812884139) (lf 8264916043329066860560) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455598217) (lf 7600959370658021179432) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004648) (lf 6051171642093026263048) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (node (lf 1089973376620322978) (lf 7600770210677578252312) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523123217) (lf 94566322470956) (lf 44535523123217) (lf 44535523123217)) (node (lf 2105577) (lf 846754799297871884) (lf 2105577) (lf 2105577))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9371846792941266337816) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630359) (lf 116561655005256) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 8560036925811680657422) (lf 2089087) (lf 2089087))) (node (node (lf 100616656707719) (lf 1008916280780783688) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833759) (lf 837756400163045406) (lf 140200551833759) (lf 140200551833759)) (node (lf 9445746397716005191888) (lf 954868682172563520) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227941) (lf 9002857874867945439268) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 6936741474914936373286) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 139648916504696) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575609) (lf 927828392710619166) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 9371954905720602493000) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3342691) (lf 8781505966376422457404) (lf 7379382255801213173892)) (node (lf 11745452175) (lf 9664692240) (lf 11745452175) (lf 11745452175)) (node (lf 8634004080183119200394) (lf 102266124582956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 8707610875103090622472) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940559) (lf 878296495538143256) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418983) (lf 7822194189957278826520) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 864786794288775214) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 1044928579017981964) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 105014032031887) (lf 13423370312) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559227) (lf 7084306415907579953182) (lf 12953559227) (lf 12953559227)) (node (lf 761931) (lf 15033368672) (lf 761931) (lf 761931)) (node (lf 70927023808609) (lf 9445588727742406836238) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1089541) (lf 3408193) (lf 8560226090190170095654) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 9371630615761105649680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125907840344261) (lf 95668786282536) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1144030862041382996) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3482023) (lf 9445777904215524180028) (lf 42334217707533)) (node (lf 12953444525) (lf 7600959357463881646096) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 819749698503360556) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 8707691939896383438856) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268876933) (lf 878296495940796446) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 113259898847256) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728659) (lf 102266795671606) (lf 1728659) (lf 1728659)) (node (lf 70926621122665) (lf 1044942872669356044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6510092305) (lf 878304194132918326) (lf 6510092305) (lf 6510092305)) (node (lf 34638576148511) (lf 8264916051025648255006) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 7527136375461634375738) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 9445831925420820168724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 882795696851320965) (lf 3490125) (lf 9445615764733333897258) (lf 882795696851320965)) (node (lf 59926403964965) (lf 7822176171160722800656) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 8264961092519480180776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1153024867290570812) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723245044590043142) (lf 3375485) (lf 9445795929609149972560) (lf 81605370723245044590043142)) (node (lf 864786797510852752) (lf 9371954874934276915216) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 131405666967695) (lf 918828890037256236) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372022478413690945710) (lf 8560226073697495678984) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282159239) (lf 864783491928686632) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 7527136356769936703512) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 12483264570) (lf 974919) (lf 974919)) (node (lf 16846250171) (lf 6125057700878335901710) (lf 16846250171) (lf 16846250171))) (node (node (lf 774711505958748292) (lf 918841539252813888) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200686117047) (lf 112160789856286) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810637) (lf 9371846814931498893376) (lf 1810637) (lf 1810637)) (node (lf 3178773) (lf 9445498667844487168036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 9445579743632896262200) (lf 22541666230281)) (node (lf 1062952877763674276) (lf 95667175669776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 918826691014000680) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757233557544) (lf 7010402333927667777544) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7600842271574581174410) (lf 10939924496) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 711652312329994264) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 102266258800686) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1071934784021839884) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 954870335063883822) (lf 1269907) (lf 1269907)) (node (lf 138001260109995) (lf 7822347312344609701912) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 139651399532616) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711704186097745982) (lf 7674611224670521081870) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8486322024707362447522) (lf 927853686511222860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9371810785588751483038) (lf 7527136360068471586846) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1153045214564909264) (lf 1008911877969543232) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 9445588739837034741796) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8560118003799113007142) (lf 1335429)) (node (lf 12416524453) (lf 6346364587667236257808) (lf 12416524453) (lf 12416524453)) (node (lf 17248559293) (lf 954849990474891294) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 927853681478058060) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399556) (lf 3260777) (lf 8707746011679214305340) (lf 7379454317793767399556)) (node (lf 16040452263) (lf 9371765723749927010320) (lf 16040452263) (lf 16040452263)) (node (lf 59928551710733) (lf 116559775957036) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429613) (lf 7231889363602151653384) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 9371720692151699734552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085556881) (lf 7600977388355065577518) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416615636) (lf 846777889042399244) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459918) (lf 13826023502) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 17046683768) (lf 1007691) (lf 1007691)) (node (lf 70926889590849) (lf 8707800029585975410702) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7010591503803715354666) (lf 1409392645)) (node (lf 129205167038635) (lf 7084261372214724771856) (lf 129205167038635) (lf 129205167038635)) (node (lf 7822338331541218279556) (lf 7600842277067709333544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 139646433460344) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483274) (lf 3228021) (lf 9445804925813288452156) (lf 9887797121270329483274)) (node (lf 12953444497) (lf 900799098633388048) (lf 12953444497) (lf 12953444497)) (node (lf 1062963875027697860) (lf 7527109346167288709164) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503516619794991923246) (lf 7010609499510527197192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954846693886673028) (lf 878307491057238046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719529) (lf 10201563160) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762089264516544363790356) (lf 116560447045686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950943320) (lf 1044949469739221004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 95668115193886) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 9371810782835944980538) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 8781695107665167712298) (lf 2617368583)) (node (lf 33538124849165) (lf 9371702673355143708688) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 7527136365566029725736) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 747672307484426248) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3506557) (lf 9003074085033454960744) (lf 113809185431687)) (node (lf 11289920813158002606098) (lf 6198817661073102192664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125297806) (lf 927836089560449068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936169) (lf 9445669789237164769288) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715094446217) (lf 918828887084204067) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 864774699392434200) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 113262583201856) (lf 1777863) (lf 1777863)) (node (lf 70926889492541) (lf 7010501416418004992014) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1026915284114751620) (lf 107215269593152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105015911309487) (lf 10604183582) (lf 105015911309487) (lf 105015911309487)) (node (lf 778271) (lf 918839885421969472) (lf 778271) (lf 778271)) (node (lf 3293467) (lf 8707691955289546227748) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 9445615772429915291704) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 783705508053106704) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 1008898683561574440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 6936642379230459625480) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973581) (lf 878307490117713936) (lf 1140973581) (lf 1140973581)) (node (lf 34638307680295) (lf 7084306412609045069848) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396644407632502259728) (lf 116559910174766) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880243) (lf 846766893925957644) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 1008913530592428078) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 8265096191712208519192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288969) (lf 13691191372) (lf 6510288969) (lf 6510288969)) (node (lf 140204578889919) (lf 6936804512115580141582) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 112163273277516) (lf 1384489) (lf 1384489)) (node (lf 35738356260921) (lf 864777997927317534) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 1144019866925105216) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 8707800041680603316260) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 9003056033251550101540) (lf 90117)) (node (lf 57728185999399) (lf 116561319788628) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575929) (lf 900806795214782494) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 8265069196502723313736) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3490145) (lf 9445777902016500924472) (lf 84122371432581)) (node (lf 61027123585063) (lf 105562780467216) (lf 61027123585063) (lf 61027123585063)) (node (lf 7181295691) (lf 6862972516317008347180) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 8560027915313891016712) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957193) (lf 79172890812432) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 6420241640352802766872) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858316945) (lf 8264961095818015064110) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329415253) (lf 1153011673150554124) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14765490330) (lf 12215148598) (lf 14765490330) (lf 14765490330)) (node (lf 68723570860077) (lf 1008889887736987672) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120901657) (lf 13825409102) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099197104318) (lf 7231970431693979353102) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597575) (lf 3244349) (lf 7674692302657953431590) (lf 1597575)) (node (lf 15637881001) (lf 7379382255796850196496) (lf 15637881001) (lf 15637881001)) (node (lf 1630403) (lf 9371954882630858309662) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1144026463994871884) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3309933) (lf 8707800054874742849596) (lf 2885804043)) (node (lf 96218744414351) (lf 7527136352371890192400) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 6863008545114027376684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824868412175078228012) (lf 6936777487219280986120) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 8264925054926368129048) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101206673) (lf 8265096203806836424750) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 882808885621522444) (lf 8523800631) (lf 8523800631))) (node (node (lf 6509813785) (lf 15033983072) (lf 6509813785) (lf 6509813785)) (node (lf 35738356211759) (lf 6715389548831227346974) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 9371810780636921724982) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 8781695092272004923406) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 8560136020396645777450) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 711647914283483152) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6912860231) (lf 105564391079976) (lf 6912860231) (lf 6912860231)) (node (lf 15906676901) (lf 129757338238988) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3408249) (lf 8707800059272789360708) (lf 43432789811215)) (node (lf 1417385) (lf 918813497142902800) (lf 1417385) (lf 1417385)) (node (lf 61028331806735) (lf 7527172396562072010796) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943791) (lf 8781496930589865377800) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671562903) (lf 107212987891742) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897448) (lf 819738703118647320) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704470204565) (lf 105565599039546) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523849851) (lf 1071984262045827084) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 918841538850160698) (lf 1351717) (lf 1351717)) (node (lf 96111964126363120197550110) (lf 783713204634501150) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8389369941) (lf 9371954898024021098554) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 6789167521225479897124) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 8560136024794692288562) (lf 11208351879)) (node (lf 12684992683) (lf 7379472327789397770256) (lf 12684992683) (lf 12684992683)) (node (lf 128106595147973) (lf 864783495753891880) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 936823494652559368) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 7084261376612771282968) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 1008900882584829996) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941737) (lf 747675606019325964) (lf 1941737) (lf 1941737))) (node (node (lf 7969822186296669536392) (lf 11678277678) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399648939) (lf 8265042148516679974936) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 139650862661696) (lf 1728663) (lf 1728663)) (node (lf 114852675792889672121417788) (lf 9002749776382260445198) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 7527109338470707314718) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 927847084676726848) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 8560136017098110894116) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 9445795905419894161444) (lf 155655)) (node (lf 57727112224777) (lf 123158389555296) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705601592) (lf 918821193724297246) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 9371900862525073948744) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3195235) (lf 7231979464182001549372) (lf 110512261177481)) (node (lf 11142328850567594819598) (lf 116557896908816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772278987) (lf 8264925065921484406828) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 6936723444023752441864) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389073414974177288) (lf 1144021517400522768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642841255) (lf 7379472332187444281368) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101206735) (lf 7822284274044454305838) (lf 15101206735) (lf 15101206735)) (node (lf 13724918087124272316500) (lf 828755793682972684) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 4228112411) (lf 12886237248) (lf 4228112411) (lf 4228112411)) (node (lf 11658900736126696767532) (lf 1143997876692549656) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101272265) (lf 14228062292) (lf 15101272265) (lf 15101272265)) (node (lf 70927023841401) (lf 8781496933888400261134) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335443) (lf 3244351) (lf 9002857875967457067046) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8264825971336519286800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 6862963506918730334248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 113258020143182) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3244399) (lf 8707908141265799938108) (lf 11476885643)) (node (lf 131404458746023) (lf 864770301614358544) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 7822239236948668891180) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678253408260) (lf 1144003925751349272) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023593) (lf 105563317338136) (lf 66524816023593) (lf 66524816023593)) (node (lf 1745107) (lf 95665834098734) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 1071960072789655564) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362280977) (lf 1597564) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956079) (lf 7527046288075924013086) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 918834387863830582) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 6936723450620822208532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 7674701312056231444522) (lf 11074183301)) (node (lf 1417261) (lf 7084306408210998558736) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 11275272232) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1062972120223285308) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 3539321) (lf 9445831951809099235396) (lf 43433863667727)) (node (lf 1581225) (lf 954842294161932304) (lf 1581225) (lf 1581225)) (node (lf 100949364644900102929465358) (lf 7600977387255553949740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 9445588724443871952904) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 12282159251) (lf 12282159251)) (node (lf 105565532782744) (lf 837753101628162072) (lf 105565532782744) (lf 105565532782744)) (node (lf 9003002017000365523092) (lf 116560715481146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816747) (lf 1153051255569743884) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274378863047984037892) (lf 107214866972730) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117051) (lf 102265185058846) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843421) (lf 8265042170506912530496) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 8707628904894762926116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 8707709980683172020280) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 774698308798349328) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 7822320299542938452008) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 6272532570977943535624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 878285499884830736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1089971177395601554) (lf 7822131139562495524888) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412305) (lf 1144008871808794668) (lf 53331750412305) (lf 53331750412305)) (node (lf 1908945) (lf 936826793187459084) (lf 1908945) (lf 1908945))) (node (node (lf 3959676955) (lf 900827139535339566) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 8265060162915189489688) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 123158724870216) (lf 2023575) (lf 2023575)) (node (lf 70927023726655) (lf 6789167509130851991566) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 127005875314855) (lf 109964249989192) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 837756400431480862) (lf 140200551768223) (lf 140200551768223)) (node (lf 1013431976714764496) (lf 954868682440998976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260709) (lf 9445579732637779984420) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 7010528451209908797478) (lf 1106053)) (node (lf 12416524455) (lf 139651063988344) (lf 12416524455) (lf 12416524455)) (node (lf 17248559295) (lf 927828392979054622) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 109959485259848) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3178857) (lf 9445588753031174275132) (lf 7379454313395251101828)) (node (lf 16040452267) (lf 139647641436176) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 105564659515436) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8781397851398063046664) (lf 1941613) (lf 1941613))) (node (node (lf 14026940553) (lf 878297595049787416) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432137) (lf 9371810776238875213870) (lf 14027432137) (lf 14027432137)) (node (lf 16443654372) (lf 1062942977795899404) (lf 16443654372) (lf 16443654372))) (node (node (lf 105014031999119) (lf 13691543628) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 7379454321087469649950) (lf 12685107373) (lf 12685107373)) (node (lf 1007709) (lf 15033401440) (lf 1007709) (lf 1007709)) (node (lf 70927023808577) (lf 7674728318260832927758) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 872488965) (lf 3440961) (lf 9445669805729839185958) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 6198817656675055681552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111478853765) (lf 7084333443002902364200) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 123153624793184) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 8781713131959281877052) (lf 9887652990688889487364)) (node (lf 1433773) (lf 7822320286348798918672) (lf 1433773) (lf 1433773)) (node (lf 130306960629957) (lf 9371765739143089799212) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438094895) (lf 8781478916191355863048) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295441557) (lf 878297595452440606) (lf 14295441557) (lf 14295441557)) (node (lf 11511308769138242404392) (lf 116558433779736) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1744981) (lf 105565330604086) (lf 1744981) (lf 1744981)) (node (lf 70926621122617) (lf 1062957271447273484) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1297089471254298640) (lf 900827140072210486) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 69823216705591) (lf 774706005379743774) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 7822284280641524072506) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 6936723459416915230756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8560226092389193351210) (lf 1105927)) (node (lf 33538124898317) (lf 8264898028930557345808) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 819747499211669544) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1153044112770859068) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3391869) (lf 9445804936808404729936) (lf 87420906365067)) (node (lf 63225878437907) (lf 79173159682064) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405532717199) (lf 918828890305691692) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248936173) (lf 8707800026287440527368) (lf 17248936173) (lf 17248936173))) (node (node (lf 1253401) (lf 11544059948) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 7600923333064909127704) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038938879508502) (lf 139650460008506) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1144052310303654074) (lf 6272631653468280750094) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1026915284316102818) (lf 954870336271843392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691307167) (lf 113260301500446) (lf 106115691307167) (lf 106115691307167)) (node (lf 794719) (lf 7600977398250670227520) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 6936777502612443775012) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 9445588750832151019576) (lf 40133852274697)) (node (lf 1433647) (lf 7084333429808762830864) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 918826691282436136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 7674485120582419595272) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574581174406) (lf 13087408144) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638441930803) (lf 9371657641756916432920) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 105564793733166) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 747687700647411724) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 1008901980485435427) (lf 1269899) (lf 1269899)) (node (lf 7010609527555859234970) (lf 8265069170114444247064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 113263388508236) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711701987074490430) (lf 8560054940210190172174) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8486285992611741450374) (lf 954875284275494988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588483047582) (lf 7600923336363444011038) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843877) (lf 9371954901322555981888) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 8707691956389057855526) (lf 1597573)) (node (lf 11342749833) (lf 6420151563962208682000) (lf 11342749833) (lf 11342749833)) (node (lf 17248559289) (lf 954849990743326750) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 954875279242330188) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3309929) (lf 8781532987974186729532) (lf 1138699)) (node (lf 12819226767) (lf 8264979093723850162192) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162629) (lf 123156845821996) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 7674611221371986198536) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1812127763) (lf 878304192119652376) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 95667712540696) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 8265060175009817395246) (lf 14027432081) (lf 14027432081)) (node (lf 16443539668) (lf 1062950674377408524) (lf 16443539668) (lf 16443539668))) (node (node (lf 999903581552427150) (lf 14228414548) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356244535) (lf 756691607138664478) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 17046683772) (lf 614427) (lf 614427)) (node (lf 70926889394241) (lf 8781587005880947834894) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8707691958588081111082) (lf 2483134469)) (node (lf 102816082649227) (lf 7379409277394614468624) (lf 102816082649227) (lf 102816082649227)) (node (lf 8412634141899923931268) (lf 8264925063722461151272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 950373879711924232) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3277173) (lf 9445831947411052724284) (lf 9887797121270128132100)) (node (lf 1581231) (lf 9371846788543219826704) (lf 1581231) (lf 1581231)) (node (lf 1062970472298815690) (lf 7600896322462261133356) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584176538449985582) (lf 7231970428395444469768) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719513) (lf 139648178307096) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400632852) (lf 123157516910646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 1062963868517138444) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351843) (lf 107214598537270) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 7084333437505344225310) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 8265060181606887161914) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 8707610890496253411364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9445777894319919530026) (lf 9597689991)) (node (lf 59927477723173) (lf 6420241635954756255760) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 7600923341861002149928) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 801715503818178568) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 3539325) (lf 9445831973799331790956) (lf 96217938927759)) (node (lf 11289920815357025861650) (lf 6346391613663047041048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125265038) (lf 9371873825534146887724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958121) (lf 8781695088973470040072) (lf 1958121) (lf 1958121))) (node (node (lf 119309428007061) (lf 918828892922937388) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550600218) (lf 864774699660869656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 116561118134336) (lf 2023641) (lf 2023641)) (node (lf 68727329366077) (lf 7674584203072756809742) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 30239724216359) (lf 107215269625920) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309471) (lf 10604216350) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 9371864829330008408128) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 9002839860469435924516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 8560226100085774745656) (lf 79791760533807327459983364)) (node (lf 34637770743823) (lf 783705508321542160) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 1008898683830009896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 7674512142180183867400) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361898509) (lf 900827137522073616) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 7822176175558769311768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396644407632368042000) (lf 123156980039726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16846315699) (lf 936838887815544844) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660251) (lf 107214061633582) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 954846691940007960) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120967257) (lf 13691224140) (lf 8120967257) (lf 8120967257)) (node (lf 140204578824383) (lf 7231952417295469838350) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592317) (lf 864777998195752990) (lf 4362592317) (lf 4362592317)) (node (lf 942183) (lf 7600977402648716738632) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 8781587017975575740452) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 9445777891021384646692) (lf 155653)) (node (lf 57727112241161) (lf 1144030864524427348) (lf 57727112241161) (lf 57727112241161)) (node (lf 70922862567481) (lf 9371846796239801221150) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990885) (lf 9371873840927309676616) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3514795) (lf 9003074058645175894072) (lf 110511187370117)) (node (lf 61026049777679) (lf 109960827043856) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 7084333445201925619756) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 8707601867903835865096) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361882121) (lf 107212048367632) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 94568200896536) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 7084387489496965791790) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867093) (lf 828753594659684364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120958896783508) (lf 13087719478) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723839311917) (lf 9371954879332323426328) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272277) (lf 13825441870) (lf 15101272277) (lf 15101272277)) (node (lf 9445881518900173848766) (lf 7674692289463813898254) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1204363) (lf 3277117) (lf 8560136018197622521894) (lf 1204363)) (node (lf 15637749897) (lf 7526956208386795044880) (lf 15637749897) (lf 15637749897)) (node (lf 1663171) (lf 86869741076510) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9371900865823608832078) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3342701) (lf 8781587031169715273788) (lf 10403045515)) (node (lf 131403384971431) (lf 7600923328666862616592) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 7379517379178834346028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 7674647250169005228040) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243006692703223812) (lf 1008913529116033048) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 783709906099617816) (lf 66524279136297) (lf 66524279136297)) (node (lf 8265082710607389065360) (lf 1008901982096457774) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783987) (lf 936852081955274764) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330129) (lf 1335416) (lf 4362330129) (lf 4362330129)) (node (lf 35738356211743) (lf 6862963501421172195358) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 7600977392753112088630) (lf 1827019) (lf 1827019)) (node (lf 17248821441) (lf 9003056021156922195982) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 8707709972986590625834) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 9371657637358869921808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 113260972589096) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 1004406082002976804) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3424633) (lf 9002947964452679057476) (lf 43433863553039)) (node (lf 12953428113) (lf 8265069165716397735952) (lf 12953428113) (lf 12953428113)) (node (lf 61028197556295) (lf 900814491527741484) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718439) (lf 9002857859474782650376) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893319) (lf 89620801880094) (lf 10268893319) (lf 10268893319)) (node (lf 105565532897432) (lf 9371765728147973521432) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406084) (lf 109963645616186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615675) (lf 1153049056546455564) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528088969221) (lf 954870335869190202) (lf 55528088969221) (lf 55528088969221)) (node (lf 96114251527134608856891438) (lf 783713204902936606) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 8389369933) (lf 7527172407557188288576) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 6936741473815424745508) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 7231970454783723536440) (lf 13355835527)) (node (lf 15906218155) (lf 7527046280379342618640) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013061) (lf 9371810772940340330536) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 1062924286097981448) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 133603213598867) (lf 7379409281792660979736) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 1008900882853265452) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105581) (lf 765690004797243404) (lf 2105581) (lf 2105581))) (node (node (lf 972878684850667656) (lf 13087653934) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001394393259) (lf 900803496411463704) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 112163608428616) (lf 2023647) (lf 2023647)) (node (lf 114852565098911132447113276) (lf 6272640660667535507470) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 927851487487967304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015642808479) (lf 7822257243650597011486) (lf 105015642808479) (lf 105015642808479)) (node (lf 8657838161) (lf 9371873836529263165504) (lf 8657838161) (lf 8657838161)) (node (lf 3178789) (lf 8707709969688055742500) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 9445831934216913190948) (lf 155659)) (node (lf 57728185999369) (lf 1144037463741677664) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691421881) (lf 9371864810638310735902) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990887) (lf 1008916275747618888) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3228003) (lf 8560145037491505184828) (lf 110512261243017)) (node (lf 11745452199) (lf 123154966773776) (lf 11745452199) (lf 11745452199)) (node (lf 13893197963) (lf 9371729710346070769708) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7674593206973476683784) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 878288798956634136) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841239) (lf 7527046284777389129752) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573265) (lf 8265006131814288850990) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936101522781798484) (lf 846770192460890124) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 4228112399) (lf 13087801408) (lf 4228112399) (lf 4228112399)) (node (lf 1423205656064114732) (lf 6420223629252828135454) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101272217) (lf 14228095060) (lf 15101272217) (lf 15101272217)) (node (lf 70927023841377) (lf 9002857862773317533710) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597587) (lf 3350935) (lf 9445579733737291612198) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 684626316250775568) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 7084324435803647606824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1144027563506499662) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3285391) (lf 8781695117560772362300) (lf 13624500363)) (node (lf 131403384938639) (lf 9371810759746200797200) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 8264961094718503436332) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324303) (lf 7674674271766769500168) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876947) (lf 1144021517937393688) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 109961363914776) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728707) (lf 1144009971320422446) (lf 1728707) (lf 1728707)) (node (lf 1144050111280365750) (lf 1098981670956531724) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6509764625) (lf 17046986878) (lf 6509764625) (lf 6509764625)) (node (lf 69823350956063) (lf 7600833264370896437278) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 1008906380142968886) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8560136008302017871892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 9445588743135569625130) (lf 13221666949)) (node (lf 33538124898341) (lf 7379454313390888255504) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 139649252048936) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 1153024867290472508) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 8707908152260916215888) (lf 81604190059559036492267526)) (node (lf 1384593) (lf 1008885489422041104) (lf 1384593) (lf 1384593)) (node (lf 100949364644900102929432590) (lf 7822338316140471222316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718383) (lf 7674728314962298044424) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546503) (lf 11275624488) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 9371783742546483036184) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 123157785346106) (lf 729159) (lf 729159)) (node (lf 17114816699) (lf 1153055653616320524) (lf 17114816699) (lf 17114816699))) (node (node (lf 10773348921001831055364) (lf 1144021520219095098) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691372719) (lf 105563719991326) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 900825486644019264) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 8781415881189735350308) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3359063) (lf 8781496956978144444472) (lf 1122313)) (node (lf 15906218149) (lf 774698309066784784) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 8265042157312772997160) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 6789041405042750504968) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600770206283894702214) (lf 878288798419763216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 8264852997332330070040) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395977) (lf 1144008871808827436) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105553) (lf 1044913185854963724) (lf 2105553) (lf 2105553))) (node (node (lf 10404224882845061103626) (lf 918841538044854318) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 138001528610987) (lf 918817894920978456) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 13422755912) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711704186634747998) (lf 6936741461720796839950) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 127005875298439) (lf 109964250021960) (lf 127005875298439) (lf 127005875298439)) (node (lf 7084410014100092207262) (lf 9371783745845017919518) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214564942040) (lf 9371900858127027437632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 7674701308757696561188) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 6936777503711955402790) (lf 1138821)) (node (lf 11342766217) (lf 139651063988348) (lf 11342766217) (lf 11342766217)) (node (lf 12953559225) (lf 9371873817837565493278) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1144024264971616328) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 7674728343549600366652) (lf 7379454317793297612932)) (node (lf 12819226791) (lf 8264961079325340647440) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162635) (lf 109962706092076) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 6936741458422261956616) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114358941237384) (lf 10939990040) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653869361651925158) (lf 774702706844860440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912724066449) (lf 8265042160611307880494) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443654356) (lf 1071950177184858124) (lf 16443654356) (lf 16443654356))) (node (node (lf 999886538786652302) (lf 13691805772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 7600815249972386922526) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 139653010145376) (lf 761883) (lf 761883)) (node (lf 70927023611969) (lf 8560172033800502018062) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 8781695105466144456742) (lf 2483101701)) (node (lf 102816082665643) (lf 6346391609265000529936) (lf 102816082665643) (lf 102816082665643)) (node (lf 117111747289221) (lf 7379481348182792060968) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1144037459111116896) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3178869) (lf 9003074060844199149628) (lf 9887797105876965343236)) (node (lf 12953444521) (lf 8265042144118633463824) (lf 12953444521) (lf 12953444521)) (node (lf 8707854109071898132676) (lf 7084387488397454164012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182222) (lf 9002839845076273135624) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108257235077) (lf 10940039198) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308765289750265880) (lf 123155503644696) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 64327135043605) (lf 109963377180726) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1098986069003108364) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 918841538581725238) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 774706005648179230) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 8265006138411358617658) (lf 2056347) (lf 2056347)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 8781587021274110623786) (lf 1006706695)) (node (lf 59927477723179) (lf 756683910288834576) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 8264979106917989695528) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1153055653616320595) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431691) (lf 3416479) (lf 9445831958406169002064) (lf 113809185431691)) (node (lf 11289668611578869858322) (lf 1143993478646005776) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125297862) (lf 9371864818334892130348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960209) (lf 8781587002582412951560) (lf 16040960209) (lf 16040960209))) (node (node (lf 3825410069) (lf 13087637548) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487963) (lf 7822284261949826400280) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777875) (lf 109964048269376) (lf 1777875) (lf 1777875)) (node (lf 70926889558125) (lf 6789140487533087719438) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117039) (lf 116558836432926) (lf 140200686117039) (lf 140200686117039)) (node (lf 778319) (lf 8265060184905422045248) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 6936804524210208047140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3440987) (lf 8560172056890246201400) (lf 40134926016521)) (node (lf 34637770743847) (lf 7527055287578597376016) (lf 34637770743847) (lf 34637770743847)) (node (lf 7969930299079227113608) (lf 9371864816135868874792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 8559928836122088685576) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 878301992559493136) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 92369177608216) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396576851988690042896) (lf 109962840309806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111830139851395719213236274) (lf 765702099425329164) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1532059) (lf 1008901984982138926) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029098) (lf 927825094175735832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901717) (lf 116561923440716) (lf 8120901717) (lf 8120901717)) (node (lf 115457101795695841518534718) (lf 8707628892800135020558) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322021408760414342) (lf 1008918479804039244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371806279240076607646) (lf 7822284265248361283614) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 876645) (lf 105561438748736) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 9445615761434799013924) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 9445561719338782097446) (lf 1138823)) (node (lf 15637749925) (lf 83572547584016) (lf 15637749925) (lf 15637749925)) (node (lf 1153027620231151800) (lf 9371900839435329765406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1597603) (lf 1008918474770874444) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3342697) (lf 9002893916859104002108) (lf 1006739467)) (node (lf 16040583343) (lf 837748703581650960) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 11543707692) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 8560054936911655288840) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 7084333434206809341976) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101206729) (lf 918829989817319470) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 1098979471933243404) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244527) (lf 9371702681051725103134) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 8264979114614571089974) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926620958785) (lf 9002947934765865107470) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 9445561721537805353002) (lf 4630618117)) (node (lf 129205167055019) (lf 7526983229984559317008) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670170696942895236) (lf 783718702192640040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1004417075240370184) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270329483268) (lf 3309941) (lf 9002893917958615629886) (lf 9887797121270329483268)) (node (lf 1433745) (lf 7600977371862391160848) (lf 1433745) (lf 1433745)) (node (lf 1062970472097464516) (lf 837764096744439852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584176538181550126) (lf 7674692286165279014920) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3691192343) (lf 918841536971112478) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 7084369463003828371480) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704738771141) (lf 12214796342) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 1071971067906097164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1368227) (lf 1144021519950659638) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 7379481342685233922078) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 8265069188806141919290) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 8781397866791225835556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 8781713122063677227050) (lf 11208302727)) (node (lf 59926403915789) (lf 94567664025616) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 7822284270745919422504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 828737101985054728) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3359103) (lf 9445831974898843418734) (lf 113810124972175)) (node (lf 92487031319406406267060242) (lf 6420178589958019465240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092016033906830) (lf 954857687056285740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248936145) (lf 9445777875628221857800) (lf 17248936145) (lf 17248936145))) (node (node (lf 828746454143238280) (lf 954870334929666092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559987) (lf 9371810764144247308312) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777815) (lf 123158187999296) (lf 1777815) (lf 1777815)) (node (lf 114852675792889672658419804) (lf 8560027918612425900046) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88858040197222780681601030) (lf 1144019869408149568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866551) (lf 139648580960286) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 7822347334334842257472) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 9445561718239270469668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 9002947957855609290808) (lf 79791760605864921497911300)) (node (lf 61027123585067) (lf 9371729694952907980816) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443753096) (lf 9371954888128416448552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 6936714436824497684488) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973577) (lf 918841536031588368) (lf 1140973577) (lf 1140973577)) (node (lf 105015777091763) (lf 8264898033328603856920) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 11677925422) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 1044925280483049484) (lf 2007157) (lf 2007157))) (node (node (lf 12617728148) (lf 95668451377198) (lf 12617728148) (lf 12617728148)) (node (lf 1548349) (lf 954846692208443416) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 139651667968076) (lf 6510288921) (lf 6510288921)) (node (lf 140204310388927) (lf 7674674275065304383502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 22542605918217) (lf 1008919577168183374) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862583869) (lf 9371810767442782191646) (lf 70922862583869) (lf 70922862583869)) (node (lf 942187) (lf 8265060189303468556360) (lf 942187) (lf 942187)) (node (lf 3195179) (lf 9002947946860493013028) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 8781713118765142343716) (lf 548869)) (node (lf 31338833158153) (lf 1144030866671910996) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657575997) (lf 8265060166213724373022) (lf 8657575997) (lf 8657575997)) (node (lf 1876163) (lf 8265096218100487585864) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 3539297) (lf 9445804923614265196600) (lf 92919001391241)) (node (lf 61027123585039) (lf 112159850332176) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 7527055302971760164908) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8781388844198808289288) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 107212048400400) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 6715389545532692463640) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027448521) (lf 8264979110216524578862) (lf 14027448521) (lf 14027448521)) (node (lf 68727329300565) (lf 846767993437601804) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14765490324) (lf 12483584058) (lf 14765490324) (lf 14765490324)) (node (lf 1423172670715281452) (lf 83571206193176) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 139651802185806) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 8560136005003482988558) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3162431) (lf 8707709970787567370278) (lf 1335435)) (node (lf 8560118005452542083208) (lf 7600743184681767469072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 1144001175227400222) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1008919574282502222) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3162479) (lf 9002947960054632546364) (lf 11476787339)) (node (lf 105015105904783) (lf 8265006115321614434320) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 7527091331768779194412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 6936804508817045258248) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981044251920580612) (lf 107212585238552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 100065759117336) (lf 66524279136281) (lf 66524279136281)) (node (lf 696403) (lf 1008901982364893230) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 1044938474622779404) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509813777) (lf 1597560) (lf 6509813777) (lf 6509813777)) (node (lf 69823350956087) (lf 7084324430306089467934) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 8265060179407863906358) (lf 2056415) (lf 2056415)) (node (lf 141304291655872) (lf 9003074035555431710734) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 8781496949281563050026) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 6420223621556246741008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 116559507521576) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1062972118612672548) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3449251) (lf 9445669822222513602628) (lf 43432789794827)) (node (lf 1581229) (lf 927820696129224720) (lf 1581229) (lf 1581229)) (node (lf 100949364644900102929465414) (lf 900814491796176940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 9445579717244617195528) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 107212987924510) (lf 12282175639) (lf 12282175639)) (node (lf 101717040758936) (lf 7379535382582227583000) (lf 101717040758936) (lf 101717040758936)) (node (lf 8117540287063797563540) (lf 112162668904506) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833403) (lf 1071986461069115404) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773096719422698307588) (lf 1008913531397734458) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115691405495) (lf 9371729702649489375262) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 7600959383852160712768) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 7010528450110397169700) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 7674692312553558081592) (lf 11208417415)) (node (lf 130303739125925) (lf 7600833256674315042832) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 7527172394363048755240) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 1152996279987568648) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (node (lf 837769598262853778) (lf 7526983234382605828120) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412361) (lf 9371954890327439704108) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 828740400519954444) (lf 1941713) (lf 1941713))) (node (node (lf 972878684850651272) (lf 878304193596047406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015911276715) (lf 900803496679899160) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 113263120072776) (lf 2023623) (lf 2023623)) (node (lf 114852675792886373586534460) (lf 6936723447322287325198) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059377319) (lf 954873085252239432) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833775) (lf 8264979101420431556638) (lf 140200551833775) (lf 140200551833775)) (node (lf 106390194929471084095537232) (lf 8265096213702441074752) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195173) (lf 8781496945983028166692) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3227955) (lf 6789167522324991524902) (lf 548883)) (node (lf 11342766245) (lf 13087244408) (lf 11342766245) (lf 11342766245)) (node (lf 12953575613) (lf 8265069173412979130398) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 1008916276016054344) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3309923) (lf 8707718990081450033212) (lf 6198790635083801870468)) (node (lf 12819226795) (lf 9664659472) (lf 12819226795) (lf 12819226795)) (node (lf 15772246155) (lf 100067101294636) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 774708756306296856) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 7600833261072361553944) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027448465) (lf 864786794020339758) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250566740) (lf 936842186350477324) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86441664369572064459407374) (lf 13423108168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656265465900) (lf 92369580261406) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 14564270233) (lf 139652204838996) (lf 14564270233) (lf 14564270233)) (node (lf 70927023841345) (lf 9445579720543152078862) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8560145025396877279270) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 684626316519211024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 7527046293573482151976) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1008922872817385556) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820593553129611) (lf 3342703) (lf 9003056046445689634876) (lf 909820593553129611)) (node (lf 131404458745999) (lf 7527172381168909221904) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 819749698234925100) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324271) (lf 8560117987306438590472) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295408787) (lf 774708756708950046) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 112160387203096) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990867) (lf 1144009971320455214) (lf 1990867) (lf 1990867)) (node (lf 70926621139049) (lf 1153024867290284044) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 6510092313) (lf 17047249022) (lf 6510092313) (lf 6510092313)) (node (lf 34638576148527) (lf 7822194193255813709854) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 9371954895824997842998) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 9445579723841686962196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 8560172049193664806954) (lf 13221798021)) (node (lf 24741897609229) (lf 7600815242275805528080) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 7084369471799921393704) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1153037515701092412) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 8781695128555888640080) (lf 81605370723237347941498886)) (node (lf 1581201) (lf 1008885489690476560) (lf 1581201) (lf 1581201)) (node (lf 100949364644899552838074382) (lf 8265060173910305767468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 9002893888271801679880) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282224791) (lf 11274838056) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 7379562404179991855128) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 12483231802) (lf 974937) (lf 974937)) (node (lf 16846315707) (lf 7674512145478718750734) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348923200854310916) (lf 900827140743299136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691372703) (lf 109961766567966) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 900825486912454720) (lf 1810645) (lf 1810645)) (node (lf 3375377) (lf 9002776810074652622884) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338247) (lf 3424599) (lf 9002857885863061717048) (lf 40133315338247)) (node (lf 15906349229) (lf 9371720687753653223440) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 8265060171711282511912) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757367775272) (lf 6936615357632695353352) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 711652312061558808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 100067235512366) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153052362330144976) (lf 1062927584632881164) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1302683) (lf 927848737299611694) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 918817895189413912) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 13422788680) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 7010528438015769264142) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6715398561535624495238) (lf 1144024269602144328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588751548590) (lf 7379562407478526738462) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1153045214564942032) (lf 1008911877701107776) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 8781505953182282924068) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 6936804525309719674918) (lf 1204357)) (node (lf 15637749927) (lf 5829855753602429288464) (lf 15637749927) (lf 15637749927)) (node (lf 141300197728441) (lf 8265096195010743402526) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 8265069198701746569292) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399558) (lf 3228009) (lf 8560172059089269456956) (lf 7379454317793767399558)) (node (lf 11745419407) (lf 819734305072136208) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 112161729380396) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 7010528434717234380808) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 774702707113295896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101206733) (lf 9371846805035894243374) (lf 15101206733) (lf 15101206733)) (node (lf 134706416615636) (lf 1153014971685486604) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459926) (lf 13825761358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565801365676) (lf 7822176178857304195102) (lf 105565801365676) (lf 105565801365676)) (node (lf 680011) (lf 1015928) (lf 680011) (lf 680011)) (node (lf 70926889590881) (lf 8560226076996030562318) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 6936804527508742930474) (lf 4630585349)) (node (lf 102815948431499) (lf 86871082516496) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670172896167502018) (lf 7527055300772736909352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1144037459111149664) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3195253) (lf 9445795918614033694780) (lf 81000834017446539126980612)) (node (lf 1433769) (lf 900799098364952592) (lf 1433769) (lf 1433769)) (node (lf 990906280989769924) (lf 7379535393577343860780) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584176538450182190) (lf 9445561702846107680776) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14295408773) (lf 13087522846) (lf 14295408773) (lf 14295408773)) (node (lf 11511308769138242289688) (lf 10201530392) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 102762974726248130400632900) (lf 113261912113206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621024313) (lf 1153029265336860684) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 319523) (lf 954870335600754742) (lf 319523) (lf 319523)) (node (lf 69823216705583) (lf 9371720695450234617886) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 864793391090106426) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 8707908131370195288106) (lf 2617319431)) (node (lf 59926403964941) (lf 756683910557270032) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 7379562412976084877352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 738665108095467528) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 3441021) (lf 8781713156148537688168) (lf 87420906365063)) (node (lf 11289920815357227327522) (lf 1143993478646038544) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8191291231262545068174) (lf 927836089292013612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958125) (lf 9002947931467330224136) (lf 1958125) (lf 1958125))) (node (node (lf 3825410057) (lf 878307491996762156) (lf 3825410057) (lf 3825410057)) (node (lf 67624059232307) (lf 8265006119719660945432) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827033) (lf 112163071557696) (lf 1827033) (lf 1827033)) (node (lf 70926889558077) (lf 6936714440123032567822) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200686117023) (lf 123155906297886) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 918839885153534016) (lf 1040479) (lf 1040479)) (node (lf 3293461) (lf 8560118002699601379364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 9002893914660080746552) (lf 40134926082057)) (node (lf 25841409253391) (lf 8264925050528321617936) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 8265069178910537269288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 8781289765007005958152) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 878304191582781456) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930791) (lf 6715371531134182948888) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396644407632502292496) (lf 112161863598126) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16443662515) (lf 828752495148040204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 1008901980485607470) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 9371873814539030609944) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385241) (lf 123158993305676) (lf 5973385241) (lf 5973385241)) (node (lf 141304358887615) (lf 8781415869095107444750) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486322024707295297670) (lf 112163273244748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1144019866925072448) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 8560226089090658467876) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 7010609516003201613862) (lf 1204359)) (node (lf 128104447385737) (lf 6862873421732043227152) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 1008893186003435550) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1008918475039309900) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812045835) (lf 3178861) (lf 9445615774628938547260) (lf 1812045835)) (node (lf 16040452239) (lf 9371783738148436525072) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162573) (lf 11543740460) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590572) (lf 8781415865796572561416) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013756563) (lf 900827138058944536) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 7527055291976643887128) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085524113) (lf 8265069182209072152622) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 1153022668266995724) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080579601) (lf 15033172003) (lf 2080579601) (lf 2080579601)) (node (lf 35738356244511) (lf 6420241643651337650206) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 7600923349557583544374) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 9445669792535699652622) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 7010609518202224869418) (lf 2483200005)) (node (lf 129205167022219) (lf 8264852992934283558928) (lf 129205167022219) (lf 129205167022219)) (node (lf 8412670172895966150788) (lf 783718702461075496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 122606552645644) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3252619) (lf 9445777905315035807806) (lf 1171471)) (node (lf 12953428137) (lf 8265060158517142978576) (lf 12953428137) (lf 12953428137)) (node (lf 1062970472298815684) (lf 9371783753541599313964) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114718443) (lf 8560136001704948105224) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 954870333990141982) (lf 3691241495) (lf 3691241495)) (node (lf 106115288604825) (lf 7379517368183718068248) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311307415701) (lf 12214829110) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955257345633878072) (lf 1153035862406725644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1400995) (lf 878307492936286266) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 7822203200455068467230) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 9371900854828492554298) (lf 8389402717) (lf 8389402717)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 9445795908718429044778) (lf 13355786375)) (node (lf 59927477723149) (lf 6715389541134645952528) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877768) (lf 8265006128515753967656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 846751500762972168) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198713999) (lf 3383707) (lf 113811198713999) (lf 113811198713999)) (node (lf 102816619585683) (lf 86871619387416) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 954857687324721196) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 9445831918823750402056) (lf 2105583) (lf 2105583))) (node (node (lf 972861642219094152) (lf 107213927415852) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559979) (lf 7600959361861928157208) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728711) (lf 12885884992) (lf 1728711) (lf 1728711)) (node (lf 114852675792889672658419772) (lf 8707601871202370748430) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88859811120685952419553314) (lf 1144021520621748288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911243935) (lf 8264961087021922041886) (lf 105015911243935) (lf 105015911243935)) (node (lf 2089183) (lf 8265069192104676802624) (lf 2089183) (lf 2089183)) (node (lf 3473695) (lf 7010609514903689986084) (lf 3473695) (lf 3473695)))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 8707908139066776682552) (lf 84122371432583)) (node (lf 61026049810447) (lf 100065222246416) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 92367299215400) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7231862342004387381256) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 1008913528579162128) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 756688308335345688) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 11677958190) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727597867123) (lf 1062939679260966924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14765211796) (lf 107214061666350) (lf 14765211796) (lf 14765211796)) (node (lf 35738222026797) (lf 9371900836136794882072) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 116562057658446) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 8560117990604973473806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592313) (lf 7822320294045380313118) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 918844283200045128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 8707908128071660404772) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p31553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c324843a825715044ad88b91cf6398c01c90e50255226629985351d9a1f4e210804f0c9210f23d8c54112b63ab439a8625117239ec0dd88950f5a22dc38785352215049e74688b91cf615044ad8ead024e07e410e8ed10c4a1cd432787d30a6614d47668421009e192421e844f0cda22643d8881922811f4e746854103761f4c885cecd009e442a3e9c127043a3b44327854112b63ab439a862503f206dc45c8e7b008219a444988950f561eb43f887d308fa002c0945141a2823ab2093c8b91cf615044ad8ead047e3b3431880410a6a452c76887350c9e080c09391578fe21eac4498668824f3ab4101864f036e39ec23e800b0cd222543d687d321ca049a8aac7b30fad452e2a08ccd837618f40e9454b9cc63b3471d8ed30972128412f8ccd0b9e152a45ac8cd0ff51c2e0db88b91cf615044ad8ead02321bcc17a82d910161eac45a914b047e3b3431885350e161cd43998ed10dd23b628a5c54112b63ab417a81b70de622e473d811905b2202c3d5881503f2087476887352283439419a48b98a8206ec02588b91da6190c0ec51358fe6233c40648b99cc61a4c025854112b606ec0ec863d0c92191c76684b909423b5c7568ed10e6a35e2351c1f3097f007412244b9897e167c25c45418376092c136826b04c23b4c75e8e631d361a0c0509141226a3b34210864903ae07e41078219043a0afc7468ead1da2193c2a08e7b22961a8c21e87c5228d1a8e31184210a66150c76b875b0e6a1c3c45b88b90f5a1ebc44a88a10cda1a8c22784930875451e2109147087d452e0dc8117023a3a941a982f504621ffc45f880f05a9451e01785d1091212ea3e2c01f089204e42c7847a8a833b4431184210d06398c75e824b024600e48a3914b1d4a1f14249843b087e161c2a0847b0892454e88481848f8b1bdc0508683037202ec3df87c50f561ecc3fd88a304621a8c1a6838105da1c646ab811f0b9a06128a5ced70eb639ec01c80a10d06092c71d914b0d46454605d914f9146453643c87c4a2971084249843b087e161c8a4c5cf0a91451e01c8421014206e41a9811904621fec3d587bf0fa202ec09484930a6610fa897d12f0ff545163e1883d917e20f289ace63007a09b476984a10c5a107c1358ebd04c23a6c8a080a10d0606e412581bb228a075c30286471dae1d6c351889f11421eac3d787fb107a08c4216834d06a614d475291351cf54516731803d04da3b4c250826b04c23a6c050824b0376083c10e8e8d1da2193c8a2912f8f5644ba8a2ced31cc618b420f80a10d0606e475e87fb111208c42ff834d06a61bc475282ed2287047408f817ca283028434181b9049606ec00b8031009e012c7668e7b083e18b425080bb0f7e1f0c3d587af0ff620f4118842d069a0d4c29a8ea51dae330637b82ec92b708640dd823f1d9a256c0e98c2f809639ec7318031002e005420f81bb0c061814310863d0c86191c7688ed31dae128429a842d107220f43d587af0fe222243e18c2f1d36321e0508257017530be122827305260a441468ed51ce63a34340864d00b206dc2ff81e50de60bc41758ea492b708644acc1bb03a108fe0dd804f0c92075211ecc8712b609e41428e9b1ce608f40538240847b1a3476a86871da61a44347867f1c7638f411e8c87047e3a341418ec906ce0dac75285b712b23304653495992b20bd40ed8ead185e0864740862f0d420724667c8a1199722fc3f44cc1878e0f6c6608bab0352172c667423f8d1a1a4411e8c87199608fc76a86871da619fc305895b00c607dc0f991411d92083c10b8e811da218bc32686a1113e0b3416587ab01de330445384c107561ad28a0c35f060a0f1c75e8ead08063302665ced51c7a39cc26c828719963b2435980cb19aa0f8c5d5513f8c5e00fc0e7513d8d2202b4123513b8dee0d8c176513986c63af289bc6f705da005c0ec5135823a0bb2899c415072d44c634386a8a25f1efc05d512d8f5e22342ff512b9ce63b54053868d048944a61ae82e705d2005c30281d8a24f171c2c285ea81e706e402c827703c103c6078801d01e52bde1958321065a2bda59ec325065e2cf2892cebd1db21014756512380ae193c0f051218212288c55081a11475155e2ab8555014a02a42db511f918a231c41948499162212288ec5db0b16147c2f5511b81ae43f288cc01f0026445e09c817ea22b176c27f848509ad43f60b7819488d7177487e446388d6118c2b6511386ce0bbc30982488ea31a3c122474f8ea21d3c30f50f3a1e60674888c179005d11f632781e288ef11f42ac8476a21f10842a18645087d44360dd910b8c920762345c2730182442a344c68b0d1216da885cadd018a2ba2884c17102e600ba883c58f02c9441643e867191aa2192337c6710be619ba881c179015d129624084a4a203177c2b687790b6d43fe2ee8445090a13f426b50fd888a136a87dc74d0f0543e624284b4a1ef1d3437d82ec90bb1a341244167848209140ba868f0d2216da0aec1670aba05721bac455085613ec41d88cf10b90dce1ba85b506e543d6341869ea1e705240bb819ca1e305ec0cb50ef934e269430f50ed8b060c9c39d50eba1d643b460f81a5159943b60d481b1148143ae5fc8def034e2aa2874c16f032d439e59b8d5f063e34f2872ce7b02aa3ab2871c1b904fa0d4411650e1823a0baa86fc1b50395) (ReplayFast.packedGroup 6 0x3b448a182ff1d1a049c76b8757071e22e441051438382450c173470f8252106c76c84151d7a44cc0e0919305d20b9c37b811d1dae39ec398870ea32700c474086290252105475e84111d9244cc0e081b505e20bfc746864f03fe464c3f288cd0fe21fec8d481e32342016474d80a71ce546a60188e81036a1fc43fd81df234209cc1418e9b10ba3b5232cc7170696173c2c486590a8d04a68d482ff1d1a0bf476482f1226607040188e81036a04a41768cc11dae18cc8d69189a312073a8d6c61300623a040da87e5119a1fc48d68ed10c9e07fc23e81df00b209cc13a8e731d36029c12451ad8fca22e646688a70c431b6c37186e91daa3b4c76c86530d020a0c171c76b0d6d04a68d482ff1d1a0bf4764830306020bc489980311d0206d400b802d022e04741718e7b007e46b476b86210e3214cc09487d5115a1fac11e81ce8c4300c474081b50c06188431c81cf1da21f9432781ff119a1fc445c51ad80623a0401f81b50c66073c3f287e90fd6233445f88ad0fe21f0c3ea81290a6614d476691ab0c0618ec768864f03fe22e645c81df04ea3a6a8d5c0311d0206d471d8e3d087e10f424984631da207fc23e80090176398a8d4d133038200c474081b505d20b9c37b8117023a3b5c73d8633007e073c3f588ad0faa04940a98344a267092c8d391331d79469e0188e8104b2398a8d2c2911daa39cc32991a380b207928d0c27506a208b411585f90012079245cc1c100623a040da88b90492009405382ef1ce60bc402c81e2917300c474081b504e60a4445c47778eee3b528c2c0311d0218cc36f86e523091126224802e8e1f1bc40188e81036a18cc01f81cf0fd622b445d870f0e11467e05080baa30b3b54769875b230946763ff919b917e1fa40e7519380623a040da9192a3330704305861303ee007c17751979daa3b24871c68521c5465600e802503ee18341775193a312072a8c8c6450a861c5a8c7c0311d0206d48c6c1c7231700c474091898076398a8c3c1b50c6607228c2c6810d3d460e3f488bf2303208c1c3517f8fca00c4740803b036a073c8bec62f0c5245ee76991798dc63b420adc63b06860d2c180830302b61966231856d0cb219f2093c639024d08f60188e810c4218cc11e5177807645d60da8629039d45ce03481f4a2e31bdc8704897917e225a8b7c1b90fe21fec0f08009045d1eb63f987ad0ffa45b23e0c8cf0f8145b68b4822ea2d71d6c67f51698142398a079c7ff0f5e03ca8b3c6851da91ea6872833080231ea400851659cc63b4c2108ecd097212844ca5163824a0e1c0a983f706894586769875b0719457e13981b705ee077c0ee865300b23b541548e728967107c3188535085912b625984ad0b6d45561a88386917b1c3409491551179456e249915a83af06ec31e81d6a2bb06ec0eb515b8a6614d421f8ecca2b301942b6514b884210fa8a0cecd0972128467b513b80c607ca89cc1ef03e200743058248a26f196c768512f8c8e074e0dd81d2a25744bc11751299dae229608e8cc08f6b1ed4452510b919a1fc2617c8b50461256e0dd804f0c92075a45cc1e100b239ca44cc49301751ebe3d787f4905744e474d46a38d0608b20f6c61f005e07b4351480b9cc63b4c2108ecd097212844b646a38c3e00bc395815106311506012823705d908f676b81278dee1c4a018c031041e049a0ecc20f03760a340e881d50c02180c35141d1802600540f9860b048904ae1468242824f150411f8ecd0376074c61781d0806322e473d854112b63ab40dd8e8d036e049c76b864700623b2417b812b1d7a074c0ec81f9043a005400b8ed11cc6193c11e862503be1fcc3d687fd101a1f5c74d880b22763a92405c11905a91f5e05082330f571a143418ed50cdb1b5c769462584ea189474d423d869a330475283591d360adc120412b80623b240938ed70c8e15040dd812b069a0d3c89b8ea4825706ec2a08e8d00623b240958e9b0c4a256c75683f905ee049c76b81b71cc61f5c11e829305223b54739865300b207943f887f50f561ebc410882b070e0f1412f876b0cd91f5e2a081271dae191c3d9c1bb002a076211ec1bb0c8e0914343823c8c4b09cc1418281225504ae2a0895b1d5a00c476483f91d1a06dc13a83511cc602841298387045622d44104031824e3b5c2a080311da604ac75e86251d3609543d9804f1cc61f4676684b90942325a3d9c1271dae191c2a0870b83760762312c1271dae00c40958ebd0c8e3a342a081bb051e08f60ec8ed30376005402782451cc63b3425c868d0942097c11e8ed482573b4c32385410376076400a804f1cc63b3425c84a1192e095c74d828f06be0902018c1271dae191c74681b7117239ec2a0895b1d5a06ec0958ebd081e07641cb8031069a0d74752811905ea0b5440587ab0fa2152e8728124825704ac0938ed70c8e15040dd8e3b1c7a152c74d8687051e090c122836b06da02b42db85d10d51152e1298e62825722e42a0895b21ca057458241279d1a22e473d854112b63ab437e870b1d4a049c17882f71d92189475e812b1da2087411f8ecd0a6a1b8c2a547b1916a1efa095c5410e163a94178895b1d5a0bdc76486251d7a04ac387c75b0eae19b676986e51db118960dd9128825715044ad8ead0e6a189445c8e7b0406193c3d8866d089e226438788bd0f661f5c09548b78842)) (q (ReplayFast.packedGroup 6 0x3b62093c0311d0206d4317803b00a23ab40e787e9117e208c1a683671d920fe41c340519c7a049c172830105fa0bfc16f8ec91d1a08f4028833b21e204a411d82b1058a0c0c13a82811d3639cc1b7823701d6004c1fe430380a208ec16282b1025220ac71e82e505fa049c18090f108363b6419d83f7047a3af417f8e8d1d920b7c178834d06063a6c1b78265046e3b4c3ac838b10420ff44668013104e03ac1e1818d1ce50ff609c83c58b9e060a181cec900623a040da83fc85c323348bf8e62847720ac71e82e505fa049c180805121e2106c76c833b07ee08f475e82ff1d1a3b24178834d0382189411d8e9b05c210b43fe88cf10520f0c1e2818d0ed639cc14f8ed485c32c0c5cf81a31916172c2f7423b83820b9417f8e8d05fa3b24312882b1c7a049c180805121e2106c76c830306e21e04170818d1ce60a440ad8c8d0d1a08ea170cb9f176e0a4c11dc76b1da9056e05391ac825320ac02883f7047a3af4093834d00623a040da8e7b007e0e1c41188bf0fd244fc0e7870f1da5014611e82e505fe3a3417e8ec9024e0b7c170830306020bc40e0815b071a10fc74d80311d7a0d3474081b504761f943f488cd117e1fc441180511dae04a43128c8105264692094c26522c101460188e81036a38ec71e81291da207fc32781df03c618940298265046e459401780510c8a1c4a11dc0311d0239ec01f81b51c7638f411d443f80623a0473d803f1d7a06d471d8e3d049a14fc46687e50477073c8d886331da204a476b415b847a3af417282ff1d1a0bf476482f100623a040da823b02b6092c1328e9b07fb398c29f88cd22fd056e11d823d1d7a049c0188e811c7638f41fe8ecd087e3a6c1268e3d1c76049c11e823b07fa3b3421f8e9b05ca0bfc74682fd1d923af417880311d0206d429f88cd0fca462c8d88ed10446056a21fc64106de0dc434384ad0d510ff611e8ebd05ca0bfc74682fd1d920bc40188e81036a18d402183fd1d36093421f87e5119a14fe3f887fb234110fe01891af1d0110b60188e81049a06d4871822b1daa028c14f8e7287fb070417282ff1d1a0bf411d823d024e0e34764862519023af414983fc847708f475e82e505fe3a3417e8ec9024e0b7c181830105e207040188e81036a3b4c12d91a90fca1fa446688bf0fe21fec3e191a11cc63a6c21687d10c4a00c47408e6300763af4769825b05e21084026843f235604e411d80a7067a0454168443f9d7a00c47408ed304b6150c8de8ed6885b00c474081c1024e0b9418082fd05be0bfc746823d1da646a43f288cd0fe2398c01d81b505e23af412d87fb1d92468474d87ed10f220fc31783031c7638f411b880b050239cc21f8533085a3b34210804d0a7e4564017443f80623a040da82e505e208f475e825b23521f9446687fb05fe3a3417e8ec90fe2468474d8127046e070416f8e630fd222fc3e188a1114e188424984a11d9a1084026843f087200bc31d87c48c4300c4740803b036a02ec004914103c607fc3108ed0a28300c4740862f0bf21a82405c0311d0206d417282f1047a3af4769825b23521f9446687fb05fe3a3417e8ec90fe2468474d8127046a08dc0e0830105be398c01d87ed10f220fc3f488bf0f860c0c405916b235645028ddc5f903c946ae0188e81036a013401780532356079431d864f1da145ae0188e8100763b4c3178ebd0a6610b4766854322d63b5a8d4c23d1d7a00c4740825b0c5e30be0da9188885b107c250842c9173449c38a4363831a0f0a11ec2e505fe0bf4093834d047a0d8c74d882b1172398a094c639025122e60188e811d923a3413a803b117120ae093838da36e398a172c12700623a046178ed305ca096c128882a85cb30bc76980311d020b948dd8ed70c66049c1a681b51cc600ec1c68ebd06c6105474d8683014246a4118438d80623a04731803b185e3b4c17291bb1dae18cc093834d036a1d6c1c651bd8eb6327a8dac8b50fc930be09391b502ea30ba8ddc1c10dee0baa8dac2e52337070437d82ea985f049c0e080311d0238ec71e8c2f092612b47668e630c6a010c8da91b7233546e643c883ea36f00c4740824f04b220aa8cdc0311d0206d405d919b0f8546d604d80a1013a3a6c73982650d0e46b61488244985f049c1a691ad04ca3a6c73180a100623a0401d824b036a1b8c36b8ed11daa46c43428c2f0fc946ce88587e487fb3b5476480311d0238f437186e505760adc7688ed921f607fc1fe876b18c946c601891751d0146be0da81ce871b073c3f488bf10460e328d6c2e503820bac30286130d510b9609380311d020b948d38ebd06c6458e74d9143849e398a387c0311d0218a48bc42e5823a39ec09382e5022e0d343878ebd235a3b4c8b191431dad458e0188e81007e06d431981cf0fd21fac45f88ad10461f548b151ad823a39ec08b81c1235a054c1a283470822084c15a82bf1d923a343128c80a35b00c474081b5227e1fac45687d5007e0492387c0311d02047473d803f024e007c1a681c1047a0d8c1ae8e9b1d921c3c45c51a98ffe22fc3f481cb03f20d0a8c9c1ff1d19450e31f8712917300c474081b5039e1f9446687fb0d4608b41158ed30d0a028c1378ed51ce60a7c640470f84e609d4746821303dd196634180a122fe22d4117412984461962093d13302520fdc208841508363b2475e8ed90e1e) (ReplayFast.packedGroup 6 0x9bc76986830c5e047c12580511d5a06d471d8e3d057e0d7420782e11d1a07ec0e587e50fd2233445f87fb0f8608bc13982e9024a3b34186c4a10175049644c812485c30704185865b042e0a540f842bf8016098c74d80511d5a070476483c307123a3413d82e0824f002c1318e9b023e014475681c10ab615ac37c8163023a0bb4870835d06220f0c746400b849600c474081b51d7a049c74d82651da6398c317803b039e1fa445f88a1057e3b54340800b1dae1d6c34f42e982860c341f641258c761084231843708761624026816280171bdc0188e81036a092c0288ead1d7a049c74d82651da618bc731803b039e1fac45687d5023e054c0e0812505d20fe476483670015049637b80311d0206d412581271d360994769862f1cc600ec0e787eb115a1f5408f815303820d34005c3691cf6002c092811705dd0da60e088a485d3049c74d80311d0206d41258ebd04ca3b4c3178e630076460c0e742e1858239ca15fc1271d36092c75e82651da6398c17080311d0206d40288ead0c5e00ec0e787e9117e208c2028759071d0ac634282e4824f092c75e80511d5a00c474081271d1a07ec8c787e7119e205c08f8153056209e476a82bf05c31b7c76c42bf880a0cdc39b838a8563092c75680311d0207ec8c787e5119a1fec0da87ab22d9049e0288ead00623a0475e824b038206d4161812704123b4432d82c1056239cc76480a304f60b82093c11f02a6092c8c787e50fce233446787fb102e049c15f82950532465a15fc1c100623a040da854b03e2007c031860d0cba0bbc7398ed5069a028c342827f046508f6342827f03d7028c117412780a23ab4178830b06620fe4764411f849607040938e9b06d23a342a18063052e047c75e854b057e08f40f581f6823f047c0938e9b22d2150211ec11f06d23a342a18297024e3a6c0288ead06163b241c48ebd07f233ca08fc1c106d23a342a18063052e08f40938e9b04960144756811f1d7a463c3f488bf104607ac0fb830b1d920fe48aa41eb80c6152c11e8051231e1fac45687d50fca23343fd860d03d6197476a868505d207040188e81036a0bbc1a691690461152e11e918f0fca23343fd81c103e607bc32e830b232d0b0614b865b042e44ea11ec0511d5a07040188e8103f2082489b81f2823f049c74d8e63014200c4740803b04de3b4c341862f06d23a342a1829700c6092c0288ead038206d40e587e50fce233446787fb102e08c41a6854b1d920ebc13e839d1daa19740fb913b061e0b0410b8ed1023e330411e8ed6823f38f4012811f032e03aa2a5c1271d3609bc7698683049600c474081b51cc602843fd8231069a229c1b48e8d0a860a5c03181c10616103c0f781f707de0b04306864b0cba1da41778ed5004a1ad426080ee8a870da474681271d3639cc2a1827b04fe3b2476a865d05860ac22a1c1271d36028c12580311d0206d42a1918f0fca23343fd87ab045d150e0288ead00623a042a08ebd06d23a340938e9b049606d40fc82091da2196c1588ec905c30d4411582e10ff515060938e9b049600c474081b504de3b4c731862f0d0600ec8ce822e86d3049c74d824b00a23ab40188e8103f60f0c1b48e73087f016413b81b5087e07842f985f9039246d417f443f836a1fc43f988cd119e1f943fe81c90bea0bfa1e1c0311d0207ec12581b51d9209d417b83891d7a14fc46687e523190e2612580311d0206d41378ed30cb2398a1b4c0511d5a00c474081fb04960da40938e9b07123b5436f83c304de3b4c31781b51cc600ec0e587e7119e205c1ae8ed900a23ab40188e8103f6102418143c39db2092c0288ead00623a04892830107171b6c768438980a23ab40188e8103f6092c0da868504f2194c3d681de86d30a6c163836907121b7c76a438980a23ab40188e8103f6049c74d824b036a1a1413c82e5119a1f941c48b1d08063af40e4826f0c5e3b4a1c4c0511d5a0c7c67943699db20b1c17880511d5a00c474081fb04960704204836921ca0dbc1a6835d1d7a0e248b88ed68713461c3ab87eb071222b4412436f823a070417343699d5a10240188e8103f60b0c57c433386d206441f6430380a23ab40e0833306621ccc89490e4860306d4314873703920ccc3f388cf102d0bfe0518277045d0b9613c82e485d3045c08e82de85cb194c8b742df80623a0473d803f0a950ac60e08295061607c211ec735066504a62e38548824f092c0288ead038200c474081b504c6099475e8ed31cc618bc01d81cf0fca23343f88127046e04a473d823d00160ba211ec0311d0206d4317803b039e1fac45688bb0fd222fc3e181c10c0a184c30c86f10dee092476b801501361d6c386915b0175002e0e0854105e2398c1318ebd00a23ab40188e81036a092c1328ed30c5e00ec0e787e5119a1fc411b87eb115a1f543f388cf102e0704124885d0cfe3b5411e87591db2002c76483f905620824162c6e91da10ac602887a91d59002e1788e7b00623a0401d80511d5a06d41858e8d03f6194c0f1800b0a9508f60188e81036a18bc01d81cf0fd222fc450869e8477070418582ef2226183400e81f6846f00c4740828d051e3a3476481fb22bd04a608e824b04c63af41328ed31cc6049c0188e81036a18bc01d80511d5a073c3f588ad11761fa445f88a103820bb466086f11dae1d6c3848733230a))) (q (q (ReplayFast.packedGroup 6 0x203c0008ea500623a040da85f70c5e3b4c0e28e7b02320b6c1a68353022e3af20e2c0311d0218cc76b86351d9a049c0e285f504e606d4026910f0926398c050912a824f049c14a8e8c824f00c4740828f1d36071c7698251024d071e0e38ebd051e3a6c13980311d0206d408b834d05360a747398ed501461a1432980f30465071e1478e9b00623a041268127851e3a6c0188e81231e10fc3f28e73119a0abc1588ed4822f09bc113405184d20e5a005c63f0d5100060188e811cc600ec0938001036a002c1a68367236e3a6c0e380a10fca23343fd87ab0461002e0938051057e3af48d3918f0fca1f9c46688cf0fe2205c0058e9b05c23b64892811705e20c0a08bc12703820afc75e91a7231e1f9446687f100163a6c1708ed90fd622b43ea80511d5a07743998ed70dee0da4177811705bd077615f8ebd234e049c8c787e5119a1f9c46787f100163a6c1708ed9102e01441b7822a8017049c000800b038200c474081b5051e09041218025014e184c34682ef047639cc76a82f11d1a0a1402c81dc85c300042098127057e3af48d3918f0fd222fc45087e5119a1fec0188e81036a07ac8c286df1dae3b541b4868505ca08f47468e7306160ccc0be42bf8002103c1864237851e1a1c121422b9d5a43942048336844f103c1cb41eb853a459c0f54217838246520f5c0311d0206d4139829b045e028c73941278002014475680311d0207ec1048e8d05c23b42000c001071a049a095c273051a10b474d4127800204ac09383f7069a3b2400580511d5a07040188e811c7a0e440ba8ebd070e208c45f87e9231e07ec1048e8d1da20c3c1608e73033a06345d0412b824e000409581f907ee0d348c787e9072222fc8c08ebc8257049c0058c2900a23ab40e080311d0207ec1048e8d1da2196c15d81f0824f3b2400580511d5a0ffc649411f8cba1a3425f81f680033b2400580511d5a07040188e3d023e07e40008227024e3af41fc91a7231e1f9446687f1059632d44ab83511d3608dc0958241190a466400e8015014e0ed418790f3174d049e0f5811f1d920004768805100163ab40fc80311d02049c6488ed908020c0464983af056a32020f5c0311d020704005811f00a23b240008227057e3b4c8b18687025500060fc800b00a23ab40e080311d02085c74682f70c4a00040f58ebd04563b6420083028457002c09341eb8382002c31280511d5a0bdc0188e81036a469c8c787e5119a1fc429f81df1d36194c8af8ed50d1a090a08fcec9023e014475680311d02082476882e90dc63b4a08fc0311d02047c74d914303d5047e00580511d5a07040188e8103d6047c11b82430d0e398c12e8ed2823f0704005913d023e01440188e810fe6233c4458af521ca04741b482ed1dae184c37886fb0df218cc121894f00623a040da8e3d051a0a441498e8d1daa13643298c450f0e17fc3568c4c83d7002c614411f9d92047c75e91a705ce08ac74d83350016014475681c100623a040fd82091d1a3b4432d81ea845707048d380511d5a0fe400580311d0206d41a88c2b03f608247468ed1058239cc13d80a304561ff4467882906220bc41b143119856328c1928cbc85cf0c440e0811f1d7a469c0288ead1d920fe40a9800b03f20ad48c787e50fce233446787f10ff6205c19882e705e20bdc74d8e8d06a2438c6418ed504f61974739806303ed0c4608f8ebd234e01447568ec907f2002c65a83511d360c440fc8335a31e1f943f388cd119e1fc440b82e68623014475683f9001607048d38cb506a23a6c0188e81185a0c440fd82431d1a182c0f5431187f200c47408c2d196a07ec1a88e8d051a3a6a08fc0511d5a00c4740811f1da60c44104917886230144756800b024e3b64186815d06d23b5c39982cb18950c360058396824f10641cb4001836a205440c88cd115a1fc43f581df03ba17cc00081cc823f3b240188e81036a18bc08f8ed105d2049c40c88ad0fd60afc0e442e980623a04317800b00a23ab40e081b503f207ec746865b058239cc15f81eb1d361a0c051827b045e1ffc45f87e9231107ae1468241003a07ca093c11f1da20afc0188e810c5e054c76480511d5a07040da81c90fca23343f887fb05ce3a6c341812705e20bdc746865b042e0b040f88e7304e607aa173c1531d92002c0288ead038238f411b82410486007400a80250052029c309868d05de39cc76a82f1028e0a1c19890f319060e7c5cf42bf80620494740412787fe0cc208fc0311d02047c092c25d1cc5047e0288ead00623a04104862f02a606d40e487e7119e205c0ae80511d5a00c47408209038204741b482e71dae0bc439a83348017014475680311d0206d4125811f02a6002c131826f1d363b4c731862f0d0600ec05081251da208240e587e50fce233446787fb102e08bc11881271d920ebc1ce8330824f002c1318e9b1cc6028412580311d0206d41378ed30d0600ec31780511d5a0494768820903961f9446687fb04620d3411782730fd222fc450811f081e049c76690f505d200c4740803b0c5e06d40288ead0412072c3f388cf112a205c0a982bf1dae1bdc32283690e3214f40b142bf80623a04104862f0e6a1d5419a86691db20bc4326877707dd049e0188e81007618bc0da80511d5a08240e587e9117e1f0c1864125824e002c1318e9b1cc602840188e810076) (ReplayFast.packedGroup 6 0x1dba3a5c7470bae0ecc391876e845b08b440e44058bb6101239ac3250e421cf2004c5e107d2002238cc6ad108514e629385388bdb176c2f6400d8bbe0032387c20d1d111c360ae870982be051c1a14353888a0d4a37cc88510d51bde2ed858d0bd91bc676d8e8703fe3a4a356c8df10a51a8e0388075161519fe531807714310b960df82e485f70ef417d466d87c6177c0e546598bc2072a32ac5e121e10bee0ed82fa88d7141c235464b91ca18ce45888088c4b1cec18ac31511a518862f9873a862b23544614313862615ac18a460d8f4210722fec133028e16240b045fb8a4e1c1429d42698bc209a2006c3dd001917de04491068beb176c3d284048be719c446145e9a21205fa2b2c08300fe00ba2a5c71f039d152646a881c8a8b149c21485368a871d0c16d42dd8b9e0b722a0c2e1118114fe46f886d0aa514f639287270c3d14be2ef834f07ae15ac3c044bf8a56452223ec5db0a3a162c2f44463906e20d221fc8e5085b22c442c44058a4617ba200c5e107c643c21e1c16f06050e7e29785b6871f44240c1438d81c200ba1c5c50f09b50e262e485170bd10d8e2f0836286df016c04943698aca15ac1b1c3c921e104a6295812886bb172428c85ea86b3237446f882f08150d4e36584d486a3177c1eb87810b6a065a1a7c5df07ae43a219bc74b0e92187a19ac5df0e9a0f8c3c343338a561522198c5d10a06121425b43118a561512187c885110502662ef83eb0d9a1e1204bc09700260262186c74507021d82181c5e1079e053c0cb430182de060a17bc14d22350bce0bc80d303290ba641b881285cf08b443242e58d0e0912171c87b05c3237c46e42df8bae1c8c1d3876e85bb04cc0c042db8bae1c8c1df876e85b31c8c1d381ce85af04c4096802e85ab111423d42c591aa234a15fc8670ec2231c46b42b190ca0abe46a8844853f231c433426987b6053c87841cf8bae1d0c3c781cf0ede08ee469822d91aa2382115c14302c1089e32a877e83d722143f041df9106221446441dd828e1ca418b41cf8f1e07363a187608397050c87841c78bb6449a095c179032d049602181ca822f161c2e7854680a301f43f888cd0f6d003e330865f0ad900363a680098e521e02003c1bd0cc245ca002c6170c1601740f94001822e3b2413980011d4a00c474081b5000e3b5c31986f300120d341ac8e9b05220a341498e731d1a3b5402c82f90ca607943f887f3119a233c3f2880d05b200140e781cd03f644cc756400980023a940038ed70de600c4740863304e606d40068e9b00123a3414c829702563b5473980a304661ffc45f87e9101e223416d8005001e073c2ff82510c9a45ea004c00d1d36000475280071dae1bcc0188e81022e3b2413981b505f20b5c40888ad0fee20040288e73053e3b543428653001101460518059237608ca006c0011d4a001c76b86f300623a0408b8ec904e606d4148828d052639cc7468ed505f2016432982d7226a0792003c0311d0200348be8006801b17e40068ed5024a19b2006c0011d4a045c76486850d023a6c769800d069a0d3c75e82bb00a1003613980311d0206d40958e8d0bf2000475281171d920be43428e9b052239cc02c81e50fe6233c40687f1119a1efc3408ed30c7e462c13285fd0cfe0b7400686a91cc6124c0e2c0f9016904ae146829922ce3a6a003c1171d920004752800702560bc417c82f31d1a3ab410982bb068504ae0958ed505323a34327838a825717ec08b8ec904e6000475280311d0206d43298e8d051a0a5c74d8e7306b2028c11987ff117e203c16b4007822e3b2413980011d4a00c474081b5038a3b4c0928ed5000e224441687f9100a04ac74d8291051a39cc746805905f20792092c1171d9209cc0008ea500623a040da829305320a7c74d8e8d1ce604ac17c80590ffe1ebc0f24007838a3b4c08b8ec904e6000475280311d0206d400388cf0fce1ff4406812b1d360a441468e731d1a016417c81e50fea22fc45582e31db204941a6834f1d7a10641318396824b00c4740812500023a9408b8ec9051a3a3417c80311d0206d416a8005039d04ae0da835904a21a8a003c1171d9209cc45481dd000e0b1201fc60d0e25001e454827300623a040da8e3d0d6e1da40e38ebd0256001c021803f0bfe3b3473d86f12321071e20c87a7038e181445c41c7a24e1c6a0e2c1171d9209cc0008ea500623a040da86e31da2071474d8359038e3a3414c82971daa39cc05182330ffa233c45481171d9209cc37281dd8d6e1dac76c41c7822e3b240008ea50dc63b440e28e9b06b209cc0188e81036a0be40ff81df0fe6233c3fe87d71cc5071608b8ec904e6000475280311d0206d4148828d052639cc7468ed500b20be40ff86e508fa3b643fa876b117e22ac35b412b822e3b240008ea500623a040da812b049a3a6c148828d1ce63a3402c82f903fe11f48d981cc8257000475280311d02045c764834f04e606d40e787e5119a1fc43fd822d02563a6c746829105f2468c73941278c261c4a004c1e5001208ca08bc27300623a040da812703f20a3c74d81c5049a3af414a829b053a103c7468e731daa07ec02c80a30d0a194c756811704661ffc45f87f5038e079208bc0311d020a3c74d81c504a23b4c1268ebd069a045a0e2c1c5117e1ffc0f541c785e20d0a0e2c1c50fd200c46178e80838b)) (q (ReplayFast.packedGroup 6 0x60a11ac23506f145ee2e8818285d30ba447451798aea45ce38285c31d2545c63908d40a2df145c2f7516d833e2f6240bc5b5102d45ae43285410e9545a646182c50ec20df40c04433888a141c23d4117886604dc08b5149a29211ca8b3c6cd0f09459636687828eaf1d5c43d5163864e2e8a8b0c7050e75457e00a8090a2b703a426e51598e8e0edc2eb51558d9e454e28084d8a29301248a55147884a16da8a1c78d19d545061e5913f8d9a214a89ec537084e12da89dc6cb09a944e62ac84d4a26f1b2c3c2513586fa1d82899c429212944ae19b877ea2531c7c39d487390e646e421550e3802a438a893c74d06ed44962e885b6a24721043f7511f8f12443a88ec58d221d446e320843aa22705e40718194a21f172c2f648cd818621c2254c537119a12a2252c5c1094a233429b45f38be61ce2886c74510d9236e391855311c5207e40f88daa20b1d343c350fd888a135287dc14502bd43e62cc84a6a1ef02240ae50f38a3612ea878c5b3097543b6220888a918f16ec2b884ed0852231a874c43d0c8212ea872c0e101ca00ba39ac6650e6923162e888c4a1c717448a950e18a0243e2043c08702b93b5e0a182f305ee0b5a76ac72311713b4e324914a9d9b050c42c41658ad60592440c42d11013b260a181649d5b159c26e4ea587d2065a74dc42d11ca1dca749c6210a753a360aa873a9d0f1fc43ae4c2b98562392740c4c7087e1db273dc0e710b1398e2e581829c7b15ac0cb4e3b829e2162660c04d02fd32d60248090991b016c0484c8b87c632163a68780988b012425c4c2f8b321db2616c48b0d821352615c42d09952e9e3a1871f0ed90b6e16d854110c92cf6022809088c31184158c2b10a6d1a263a3871f0f22175a269c68909a612424abc489096d21c622084c88d5f1abc33488711129253e024843891bf172c88e48dd8e861d7246ad1050a6d234e21f84c6919f128c466c84f10d12326266843f0ee1231e29c867110fa174a462c16f02fd22fe0a4802e91771c7c45cc7430bad22ce2ae88589163191421d471b8be614da38ac48509a9181638d86050e2922be2e585ea915b16ec3cb87050ba6441429d48a982de229e2e7817e914b14fc431435786ae21b244ec7470bad2266394878091231e5c447c70510c92236027910c9117120426348898d2612ea442c0450092151a441c04d228d0dd620f83748f8b16fc3e24167837e059a3f0c58f0fc10bee39182fa86a7141c1a9438b8bba0e2a092c635024920de0df9138846f06fc11b42ff836e0bfa08fc1bf023d1dbe1958b3c8bcf081489141d1837e07420f0c1b703c107960db81e4845f06e41174231837208c2119c1b9046510ae20f842a839306d40e444c98baa132229dc5270a7514de29385368ba7174c2f345d78bae1dba0c7c5d9031d1dc62eb87708edb175c3b647758bae1dd2267c5d5099d13362ea84cc898f175426344cb8baa132a40fc837103d21be442886e8f7722fc3dd4871919e21c241dc8cf10751f9e46787e6909f22c44274553918e154a43cc8c711891bd646a86f48fb323543ec484d91aa2132436c8df10d9206e46f881a900f237c403482d905a22ba43bc82d113921864168860908320b4420416d90f205b23e5c8790f951ef643c87bc8bff23342ff4011919a004243ac8cd114d1f2646687c88deb22cc37a45ff911217fa439c88f0bfd21c644585fe8b3b21d42ce486f90ee1672436c8710b391f66439859c8aa721bc2a9416d8fb205b20f1c64f036e078a435c3670486184c120802505d9219e0b78143032d1dce2eb877290cb1c8487642278bbe089a1aec5db06b91dde2c787768257178409541178a56045a259c041096508f60dc823c82b706fc0ad485d837a44ea17bc5e105ed21662f090fc8ea306fc3a848538bbe43ea428c1c121ed211e0df885c886f108421b443d884210f2090c531024107560dd81d483eb06f40fa41f7837a07da120c1bf048117be2ed85ee8bd7176c2f541f3837a07ca0f8c1bd03e107be0de81ee8a8f14ac2a34491884a124221cc421087110ee210843a89af177426b45f18bb617c2124c1bf0491090e0df8242848f06fc1234245837e091226cc5dd09b113562ee84d489b7177426d44dd8bba13723c3c5df0f0d1dfe2ef877e8f07177c3c1484580623a02176c1c105d90bbe0e082ee85d707041754843838243820cdc5e1033506562f08194832f17840cb47818bbe1e023c2c5df0f0914462c58510858306f4160483f837e44f20ecc26103b120d62e584049057172c23e48298b96176c2c5851d0bd5209e02484b6904b048c0bf419d8bc2067240ec3991033178487448178b420602223c4470ad920562e8817e9027007c09c48118e321172407c4850975203606d817b07be06662f081989017150439d48018bbe2002404c5bf0e861c7c3e24801829e0fa487442278e4e089a3fec5cf026e05fa3fdc5490fb50bce2f082f28a23176c28847f791b21fd644288508fe31be446c43898bb60e22157c441094a1174157884c8fd7076c81647e981a6035c01745118b9214442f547e18a4202240af856908f51f162bd87970f891f5e19287210e751f5618a87608fa3172427f84b48397176c0e547c58c4a1d823dbc8c30e711eb688f840a8f57118c20547a9918e211a3bbc1430112057a3adc73d11821d5e46f85d711ba) (q (ReplayFast.packedGroup 6 0x1c4c18852b38ea616da958c5730afe28021ecc70507b14abe210842509794ab638f9202a557086c0ea5035a06a23fc0cf8924a06b068c0d388ea9db73b6c81a81fd20014aa62dd8756a54f148495152458842108c2c78478a08b491482252a583863f2c12d8efe93e30dac2db49e593e2138c27689e493e327c427389e29d1f162474752a38842108c044858f08e94a86287929ea26744cc3ce8795142544ce4ec879113bd3cd627091329e633cd43988f30a53f1094211913aa53b068c4934e87834e23e2246c9fb13de10a450340d581aa123426b47678ae2174a1ecc5c31d0e14ea0f3c1e707b20c6216fc78f05bd1d7e3af85930ecd4a5e5498d63034a2f72644c0c51469296e52d8c890182299a52dc0cb0186296a456c57b11594966053868d24b1392e0d38a189c8b06b451a4e43877e0ee465146c9834e2882361c6c90d86187a720cc6118ba1c14631497d92fa25fc30f4e3f99ae1acc67545e79bee1acc6f045a98482090c00a92968b4f39147208e3f04b6390a0dbc1b70bcd0dee305824486ef16a42d385df0bc20ddc1bd83051c954a6e9048668a53306fc1238615005d4a5e30181d4a52b0c141f952938cb607c2723c63d1c8d392e15083f29c8f087c02381d49c8b391412e82591c951ef603e87bd0fd93916722825f1c8d46be93c91aea5232fd42148beea51f1a0c117528d8cba07c2945c06303dd342668480c314e54a2634086a0a50f1e6c3c78d28a50b1e2c69252839a1a1e346895281808a024a93fc05d03e549f602e81eea4f7196c0f94b958f1631e21abc0c501822e521aac35506ad49e68e680b2a4db015c93652778cba07ca93ac27b014608ba71bc79d0f3238da939c4590cd5380e27884e509de380a938c64d0cd549be02c828524db194c0f04c6998da31a42718c66908f029c423526b83c219ac43b87f8a4d3197442e5267814e0a8c1225265807a10ac8a280b4a4c700d486f52618d0e09940ad525f8c5e496c66786a0a4bb1934314920b24b700ec86f52598552091292bc3d323d549562c6835ca4a71acc3b846c78882139c264444b8d8e112c26a48bb8f1622ea254c573095149462bc84e70ba5493e2bc90198b7e174a7ebc8e511ce10b418784c70a9a174a09ac589010604d40af446f8266229a21dc0490c7611bc21d4fb984ce48da747c1330a8d3a0e7478fd71f7208047414e8fa03207ec1038e8ea0333abc0fe9018a48b49147f0824f1e494916129824d1df541168208f0f04b23f227e5cfcb208a3c341288ef8a08b095c9224fcb9e523f9412790449dff3bfc12982591f953bfe789824d1dfd07260ff81c8a49b416c1269004a497076c61452498042008c29e52479e5e093c824524584ba3f12921c2cb068d49061d883af177148fe149923aa47b33ec1148d4ca4771a3412152398436256291bc64303a548d62e385850bd9195e32b872ca4672f643cb8bdaa463365c3c68d98a45f3cb43988f26a45b1e0c3c28727066d10ce33d8432a4574744538489d8e3e2272914c5bd0ba5489e5ec872117914896025804f0a8d488e2e78310a443068c59b521f8b9e475a3efc1c1037e0dcc4c347dd8fbe10b43ee85d9018611042a98597099148760ba8182871b066c2d9856909b905de0bb88a9103205bc0cc8137029a0e3290dc5a10b460de290cc5210cf611ea2a0c78b0e861cec2a0876ca42f15a40a684d7091a00ba469c3bd11a5061e2e78137030d234e35984410902234c3ba47e982ee1fa21e2d10907891fa63f4911182ee066c0cc814d2221485629e878482fb05f42d18186a4271d143b052118d36326a87cc75d016243e2907c1ad14fd48363a683cb0f421e02905c66b241321dc3f7520782de48162e88180a4071d1c3ab5201833e2a328ffc17b033147f62ae856908f1036622680d909ad47ee5e884e317a51c5e3098716a393022c8e4417782ee05240cb5123a24610aa8fcc14906c547de39d83150ecd47d60b78180a3e719ac03e91f18f7a226a1b4c74d06d21e028f7c481099547b62d88782917f053445f51eb81b606628efc5c923bd47a62ba857f16c147963d191e4a3cf0f4c06d819aa3cb478c2f683518ab615741a851e38b4616841eb8e3d23c30f5c3c0516f8b9245ba28fc58b0a3e17c28efc5190bdd47760748198a3b7172c2fa51d98b9605fa8ebc17507220602254c5c1085212a28eacb33033e2a2a8e9c72122f147461d78229209914be29785a10601473e0d68a90a39b332c3e151cb8d361d8a8e4c67b0a4211da8e3c7051b11204e0098812a38b191c38551c3970a308c0cf8ad0a3830054012813896f315ec5bc51bf809a452a8dec7730a821cf28ddc77305c70b8c2e94b798aea160c5bc51b78b7614ea8d9ca8717a246c60cf8b2ea35b191c38b51ab9766068c58a51a9834e068c50e51a7952606b459d51a5951e06b459b51a38e461d5e3ab85d2a3432a345eb819f1669462e38f872115312e065c0918aa30b2cdc8c28bd8a33b2ce48c38bdaa32f10a429c51818fe20732565cacb23022df270dc5c30b8a386a8cac7431016175a8c8c1a317b5463e18785d283bf1cec0ef85d2a31b1c7c3908dae9703463457781a7170146360d6819f183d462e5168a4103462b323a8c3770ea20dca8c4c0150489461e0cf8a90a30b067c54751838a1617ba8c0c19f183545fe0ba917d8722) (ReplayFast.packedGroup 6 0x17a2998c60f0c321cb487b52b38c32185421292b2a65b1e9488e52118e0a363a860c6651ad518361928d3a8bd3364c86085e90c0a4ce499686950b8a471c9a481230c1a0c6c19d8d3b1b121c84749c5751d2518368e390890c1a0b2c69d8325189143066c985e90c0a4ce49968695238e4d240919211067643041cc9330a423171420e8399058e36549088a1ea183430415d933ca6734ce46c9534b81623d2299ed33d1b5e0eec69444978bb205ac3a28496a67317a49969338a6934cb40be534380b603aa99cc7a1058e05f40918d951b12326c3a19338a66317146ca8d89117615d4998532d883217a43028d93238e0e4420790c105764cb22f4c69526121a5420a8e8f0b1212fc32285cf256e04cc0ae8161009205142f44713822e4b7c2f4c5cf0e26186c2f4533b95f601d451446958d2a4d0c99d4ed3809e3b4a9a3c439009a05f29a1d1db268534fe1938d3ea68b012c8ae482180962082033c1ef03e2019c0075343831246729a0c19f14d94cfe0568248a67b0f041df8d02a6771a546c953378b6a060a8bfc5cb22fd1fd62ba85fa8d2b1a540c486510b961e9499b933d0bea460c99d87f50312470440980ed1f52063420890c0a67b4cdc99d81890ca2172c3d288290bea460c8e088130fea3d3459e80ed21123ea476f80f902ae287299dd3370c094ce634d83d8824f180c09353378312194499ac7a524694ae602d808e943f1d0c50f51d596fe10a45b44fb18f460f4444c414b86260c640a582ec9cab486c8eb4b718e521e1250fd2b911751a560be81890ca21e9491a88290b9617d48c191d70bde137c3fa8395082a1a523fac70523a91a563028ea50b8a39547d8908902aa1a5446888d90fea1be45b88481221a2c242538a1ea21b17648864b7196e215145af4e078aea15fc7035319828e34ea328c65126322f5a992c48109c61acc97ccfd70ee548061678a36a2831a1c121482389c648a2410c6430e151a5e3d09140892b15ec2de84948ca34c94328459da5f21cea24ac527115a17ec1ec8495053e167234acb2926222c12328d20116690e1e3a1871f0b8a04ec2c185d90a4e1c142fd917907b2218c338829f065e1a5c34d869505c214fc46188d711761db43288739039a0f041c388231042225c43a866b08821ae2999c64722b94cc617385faa4030b3c900532fa65e0ee41e08d06a65f370c1da8d28a65b35341da8cfaa657173c2db53298e0a12a2993c229206d4c6698c8adea64b0b3c8d4532389da13c451153218796214a98fc4ed09e22a1298ec22920914c661679318a637055415f5319835a28da98bcb2916662cec0b587450772125c47088ba903f4c441c18229103d4c561db8756a6231d14988481f903e0d6a746c7051d1a17ea989c3b9113918361e8860ca6230e0c8e548dd8e0a1a6c46e44a78d3602c425352e38a0e4b8a987ced70eed4c3606e8858a6171d0c3ab52e580ba024a24bc2c50ce217142ba87050a6e125c97248d589da10a446a85d2a1f31a6c3af4497892e1d72426c2c5109a171434d90f8a61304cc0be5307824605f2982c8630e3e0b848ac53038b1212fa980c22906b5079e2ad855d03cd4bfe0998ff1110a057a97ec1750726060a16ac013002a03aa09bc58b0a0a0b52097c12f026e00ba97dc38106fe327a97cc3150eb94bde28586cf0bd6156426d52f5833e2fba979cd610e0a356a11ac175072608d2978c173030543de211852d0ad91c6e2ba871aa17f24d40d489a09fe33a3c2c488b1097d0506301860b0cf904860a081208e13163c044870921ed3b2e76590bf04163fc2977c47b08ea18ec8a552ed9b124bae0d88a8aa5d3163c0af8161011a0d0a973d2e7034a06c45eb52e7951a06a451b52e58a4e17043ec445b8afe1714214870505630ac422d52e38d9e43f2970c2e124711cfe3b9843f23dd1c6e38d873ea21b05ac88641359d1e12fc09a88b087b315d41ec4945928a251c01752df828a02040af44bf826612fa96cc3a107024b6296ec3df0ca91c5e301871690171c142ba871f075a4b6445d840310154b6e394872505d54b6638f85c10e0a073a96bc5c50852188296acaf1034a28ba969c19b033215742d185eaa5a317143828429061a4b3e3f88536a59b15642f552cb829e0f9440c52c99432069456d52c78a1a17ac2ac855d09ae4b0e2d98194a32f17048cb525fa4be06940d48a2aa4bf2bb40d88a16a1e7097492f45418e3e1502269c59f09a5072631481c886d30f8c1b446f58ba243ca294c5290de948e63c992c28ecf16ec3b342df8e860b7a8f4c04724713a962c191e892af17444ab4353829e3a920dac5df06a504960da8124846f099411b411f854a047a962c14306c54b0e3a383a125831c7c2eb46218e0a188429b44c789ce110426344d38152134a95fc71f0c4a073295ec4210c32181c2e792b4a0d712043635065a0ca1e6c3cb89d8a0cb276c3ce8a0e9e3341ac78c84a120c947ae0b791eaa4af05bc92b50ef933a1c144d550b58c0e186430a860f21dd427621084250ba2146c25b42bf8ae2170c3828797057e14ea796d09d216a128479652bb86fa05f2893c39102ea0f2c89352b991c20b143ae4e8f8b9e3a3a7dec8e1058a07323e8c421084a1f42799c4210c32181c2c285c725693b6e214869b1e651bc676d86f1040a082c7de52b7884218643038589256b))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2bd936d019204d43dc8d5725e6356c46a8d550b1e02243848123026222b428484e31ab104d62df857b26da03242ec81351aae350c9798d5b11aa05ac3a28d55092a048c38441358b7e4c0c2c486fd1aae191409a8d5505b2051c276831b1a664de639081dea6ef0e448bd42e791760b9c3fa537581922caa413c5d10b66209c88453738b661bd29b8c5b303054db6167936ca6df11fc37a536d81922cac06481a31ab9222645683d909be22229b4c71f0e864da29b5c7050b7e15ec15f876102462364967830f09be493a9b4c62103be126c2ce50f1a1e245ea967c5d102fa20541be85b3096e1d8421392cea2c315d48b05367a3be20542d986e50de94b5e2bf92d68e6b15fc39a52978b1a4ce2874d0e9096d481628c81c69a4334840618a7aa397170c186c705061943ee8a786a08a07121428184baa1db048c8bc471380c603aa201c4290e26100a85fd35b0d9610d6285859f0b4213542b3877e8807138487640c9a39606940d481a121f606241fb91cb086a06a40d09297075a1c7c06488e310f2481497390bf134635dc59a8171238e36242ba85c30e76100c0e7520583120fdc8e584350352068494b81a5240a163499c8a87227b172c89e52979afa4a5c6ca925516754ce62e49338a6cb048c3fac5c30fe9481606488e1058a19c41d6871f23964d9498c93670b861c143fa81cf061a0684091837d165205d4902536783422cca9b2c1a1165d4d8e2178e8e9587069456153398a2e17aa98cc517038d44f629185ea886b472c0d281a9034210d487dcd7b1522364c92a8b38886b06840d491cb031243ec97390bf134635dc59a81710fc236242ba85c3086a34ec3908321269e45e44618123058a205418681751a9910d60d490fb03124b9c85f89a3239635dc0d08b3502e236242ba87e10ba2146c21a86251a9943ee0d081a523964d445438a1d0b921e7c37b44358b86149c18688d111b2443437c847f227905c6237858902663a3c0b98171086a00bc2b290faa62f11fc88652fda23a0d12312c7290c494bbe2e1830ca59b172427f92cd0e294b7e0ba917aa5a30e5c95bc6a7097547de2df81df8af6077a8eac79f22dd472e0d48078a20b148c3cf85f0a17b0c841968b269c0f069447842d99d1e3fc4099804902b901e603c82d9223a213e2c685cb0dda17aa389d33d0e25202e21487128e570694548471d8f3e447216cc2d9034a202a389c5750b8214da2f4c33d189112fe36586cd1a3d10ce0468432888f1cac22343dd8e520f7488244378c8210da16cc2d91519045e2c78133022e4b7c747842123950b6603c82d9101612fc2f4831b06424c642fb45e980f202242c784930c8a17a409181311b26362428485c50fea45e42938d8110c61c7439084811a7644346a68625801a0f7436f91048bd301e42f48708897f0b644058079092612fc703871306360c841958c49010e04c46c98d6b0c0a36243128d3b0872471c21483dd07fe42f2389cd931b12471c16687128fc336243828d928e371c848fb47138b8235ac62484290e3518966c98d6b25a2353225fc4930b1212fc38986fd1b2635ac69d884f0afe1c84190862514511426222850925dd1c26384867b0fc1472e884846e901717a46ae42d985b217a44058d5c85b317a403c8d5d0c8a0b62590c5c5070a472a514c5c50619202e6c98d891016365216cc2d9109f1ee46a642d989261c4c2c484bf0dfa364c6ca8d3b0b8a0e0416c47138b12173c0a392fe8c8b3a3c2e78589026612fc95b86450e251ee60ba846e8e37199438d44a581821292325c64b051112960618b2080f317a403c933889231ebc3e1407980f20e1c59c4079a5fa069403c445b8d22124203cc079070e237c50e4079a5fa069403c40c9875a22ea063d09509423c9203cc5c525fa0e1c9b293631d4a47545148a23144e10a4382848108821384252853708b6218c43486650d5a212442784c908ba128c06380c900661a6c05987b900f147569a89317227e475434d8b1110162c629b2c5c525fa0e1c2e5935b26c63a949b28a291462288c2148705075a4d9a9b2cea50b964d6c2e2838725ee4d9489f91d50d362c2c5818b1116320ea4214870526cf22ec1738536a3ab17148ea83ad0e8622ec50f88e10e0a0b1458883850ec5475675285c5163247545bf83850e0a4b3c3af53658b964d6c1c393178bb24c5a9b1c38726aa28729b0c4e509912336277848111994bf61c38b2aa27f172c97e43e187c244fa094c58502514d662a8888a8893108c224438783420e1a87cc38521f1125e1938d32870f125c1c3914982ea398a1c3c829070e4d449af4387892e0d341be935f26aa45246b08d5b1ac605541c35149a5e6160c6b1871f0e76230c33893591ac1141628284450b16452409b46378c8218dc239535f833e2a0a3dcc7c10f71125e0d08496a2cf1ca41f39166a5ef037c97b535d8f3e459a9adc79f23051f6e394877e8fb31f643ed53598b8a4afc6f685451ba1125e6b0819f15064d440cf8a8326a64d546ad8d431ac6125c1dc88e125814d5e09183d8a6ab148c0e353538e861d146dc53518f3e20d29a7c72106421cea988c5c5262101460db805700a14d363828760a6930eb41d48d28903f1d142e2881e874b0ea41d28d02a67b10b443453398bd24ce201fc601007d4ce66ae869583422cd22f4c695265a) (ReplayFast.packedGroup 6 0x17ba768c4ff1da101a603481f2a7b7163445753d9899621ea9ebc14f103102060a28081220d4f5685b8feb04a2412299dd1c1102603ba199c885066521ce0a78196883f107c4394ab38e9a0e5a079c0f305fd294699d8a5100ee01c4559533ba6762d8293ac68324e94f4e24d845508554f462c685f089eb130c27a42318d0608c271bcd991c6e358a9e7d065279b275c505879914114f2e9e593cd1a4a1e6468653cd8f361e5c68753cb9a56349c3ce8d1081931e6406453c9803a005404953c782b205f29e2d3c50f221e5c56b53c595a21e2c5674fcb803a00540474eff9f963bfc12f82551de94f0e051823d019e1f2c40153c18b6a0672895c6cb0a7a44aa9dfc58f089200bc0408474a77b0e5418053bb8f4a460a8eec3d323b94ee6185933d099117ee28c85fb22f605f42d9804d096d17ee90285faa76f163c2e882d72715168e3d285f08a1b14342d148a9826622a290fc133243d4b2696481ab034228d29dad2e7179a2a0c0d38d5ca7672cd450e81b11655497e64981ab035e29a2364d25f15c61b245ab53b19d8e115c84f53af891613729d6c4a121e51f660b58745031e12043ec4249814e0922642c3e302f63214429856b24b206729d5c029004e00741e253a98aea15ec6c451718e3e45c28f3c143069d035e8f380d712ca258c01753a7930a260c8728cee83af011c0eb53a3a746219a807c1db18913c1680b900f04a63c129d2c0a704814e8e1eb93a107ae4e1c6ca53a18f221e5c6cd52a999f233c43a392a8a73f2094185539d9b2e1e6c91883d71abd063e0b5813f0762063a9cdc5d1090a140495b439f8ba20e7a881c4950b9e14ac2f0816f05ee0c0492b8815025e0e54069848922064df42db539989e213cc6b2539780aa00cc07b807ca4e7188c32792729077189c0db842b10761fca9cac68f048d4e4e2f0816f226d4e46098817c89971ab417084caa71f1e8c91a45fd867617f29c6c5cb22f94e2e43391f5081a08aa9c4c1db051547f617086ad0d6647f43b653878f221e2c6c9538589aa136422680eaa70705bc0cc5381882e0d2a9bfc3f7217a439a9bec68f04854dee39187950ead4dde1fb8793026945f60b7917c899713342658551185d4b1e006872904921a3c3bf45a381ba4b1c2cf85a309ae4dd62b48194a6df0cec2fb536d8ee610fc26746398e9a1dfa01fc639007e19f21fec17507f94dae019862309424d6622b842aa67f48d43d281ab19254c5e35584028d231a4412251b7a6b21e343cd8dd0a33300741244c6ba62e1e6c6355197a4860d12269c5b309a545961ea9164985b15c48db43678ae230b2185c573232d0a86348933e842f0c2c1508367042e466412447dd89d21f72469c72311a50f160c383c4a42f052490b44618ae61182157c4e1055d0dd601b83749d5b3ab43c253678d4e12f29accdcf0f2a3852635cdf50f2a38e2528ca5100e631aa999c7430ec54c966c180cb19f94c5e6fb878d1be90bee19182faa2cb1e848b252e38d561112967c3c124a547f6271935882c702340b14497892e2caa8aac32d165d41e683c8457210544f633b913c82c7163c8fe8162a2a70f0445d5147846a324a89ec6730c3d44ee28d92d0a26f14b48a351159fa2402c12b8f02a1c316fc0e64ed1890a1362616c5bb0a6d2b2624285010975225633d84728e9f12148a946a5890a4b8a2eec48522a913f60658ac8889720ec44a4445890a13f487e439f8a02121422585dd088a30b41cf86a5086243821cfc61f0e9e0e7a746c72907a21e126eec72907a244da6dcc2290511367e242850122753416287913a918f3b447fb81fd20610d6e1ad88e08be717cc29d48898b7a4c923fcc8810ba505962ad81648f730f04686435b8a920d6a3afc64122951d6e595832f188517ee46f85fa8e13442c0f0464586420cb45a045fb8a3245ec2d990e88baf35f44638d8e8a8f20b43fc43338a8e22c4199459d80f231ba2b2c71f0eb514560258958898b0cac1968af485b70c8469a418b80964cca06fc0df0d9e0e2a09ac0c91ac20b6c09a818b26e904d692a813487b3163489e435d8882138422e42db8192355c09a85e300f1079e320863f0621062e0c580c91ac1062e2c1813b0192176409a85230aca17241ae83d90a2a149c2e187050bae1d0c38f864511761db40c583c10d564b342ce831b065e05542fd886310da14fc0f382db098a367a0f3ccf303ce310a2cec7050b86149c310859d0e76109c34988c1096a11fc43645d7a3aa358a28ac1350a46071c0648d5a87b304d42b291d50b0604ec06493530e120f6438f86450bae0f041dc82bd1a090f662e1852723aa03249a98db926ce048c2fd851507b11c261ae855923aa148c0e38ded1b661c7c0b583b90bae239c0f5818f017e44546ee82bd0196342a2b2c0c903461592322c5c30b062384471867110f23a322b2c0791aad04d616781348a2b1a4c431936f221904d606481351ab912560ba9376826b0b3c9b680c9026a174424a81750f72262c4c6917b102a4bcc6ad837d024604b445687f5057e137c14f874311ae358c3af85df0d2612e425d85ab090e122424282d70aca35640a2811509ce01946aa858f086214f42b64495826a17442df936d0192262c4c68d4302e21d149798d5b0a4e125409187f511124c5c43144958b7e15ec0be92cf06fa14549b58d54826b)) (q (ReplayFast.packedGroup 6 0x36e44a941218b9e04cc2c4938a810b050c42c80dd01ca209404291ed13410216412873b01ca4c7c8ca82690e76050c42c80e3028a0394433839902de4e6c4d18d4d05ae1d1c115815f1b220c6c17e85e9115204849d4802f0aca0214860539ba32a2094433873b0286216406e80e3028a0e649cd822b063622a40d88a8b285b2a44547942b8af6352a9cdd39b05ad4656412873b0286216406e80e3028a039498f919505ae268c9cdc1b111e54c7e3ca87931b214656412814310b20374072919527ea364297fc1b11509465641282690e76050c42c80dd01ca46543a38a81036235328cac73b0b1e16242ac82690286216406e80e901ca02fc4338399258223944738633061e46545468a81151629c43b384df263e2a1c9cd8715188629728cac589104a09a443383cf0e7603940d88d8925fe46546bb52ff81ca09a46a692d91b2546569cd8397240d310e3558db8904b09a443383cf0e76050c42c80dd01ca0e646ae8a831a861d1c6af87912582239c18788250b12163c6ad8d5509e61d9a412c73b10ce0f3c0728d5d028621640718145131a262c16b8d5f0f2215ec1348d430e8e0e640b7822b02be0c6c19e82fd0aca310c0908665005e02146aa473ba5fe1cec6b1880123291cee39d858f0286216406e882501c60514433834f135a0b5ca14c4110455465697f873b0286216406e882501c605144c59194a5ff1cec0a1885901ba2094071814501ca0fdc97f89a11b2a0b5ca13c80125d14bfe1fb873b0b1e050c42c80dd104a038c0a2886702de4bfc16b822b02be0214017812105fa4ba29cfc1b115254bfe0a1885901ba47b60d888f08e77050c42c80dd104a0394433873b135a268447883d70362262a412c0e510ce26bc4d188f307ae06c44c6473b82862164071814505ae20948f688010cda219c1eb814310b2038c0a282d70e762004336886707ae050c42c80dd273e16fc97f8a831aaa34cc6af94050af213cc39091f7063608ac2ac85891ab6367c46a8d56a5ff050c42c80dd25fe4fd29cfc3d7273e35829fac1b1151d4e7e06e936183622a4299eca8f0362357a97fc14310b203740d88a8114fe0e043a2872106421f1437e930327e51cee0728867073235ac6ae8d4d1a7636446c9857f07021c84190840b106621e439d86fd2606471a8f6c86707ae03946178d911b261e646ae4c2fa73a1e5c6b0879d1b2d20960728d951ae2366c41287971b312096433814310b203946ca80dd1526366c2df81b11ac615e40b7840f05ba481c6c78d7d11aa48446cc40e58b1a4ce441480e5104a172c2c6814325fe3632072c829185d03860a1885925960384072919585ae4ba2740c8590bc2008c0149331259603ba617d3db0a1620949ed858d0286216405f8d6f1b0a4ce429184411af630bc5484d518e8e3542412d3db09be172c88e858d0286216405f886707324ce4285851d0f4a4bfc7409195104a0c6c115812305ce47b46bc5195a7b6137c2e5858d2672142c28e911d0f4a050c97f8e810a461c7442c80bf1b0e2a4c6be8d71088230be2408c2f267a4d82740cd5b1b16072c6ba4825a7b6147488e878910ce0e644128d6d0aea352a412c58d0286172c99c93db0a3a4bfc28584df223a1e2442c80bf10ce0e640b785731a9635e441291ec9a971c1438f9194985f172c0b7939e911714ec405873b024635ac18d858d0455072e9dc87990b8a35fc6b48441090215fc4458d8f0e861c7c74086b319f230bc0e78757070201e46c48d4b17aa0f7c0e54c2f87320eb44338bd491171e64249871d1b1248a443d887d10fe1ab41628879111630bc9a786ab1a960f7469c53b98b8a1c146bf8d69090211043cc80c927ea219c0a18859073202fc26486ad085a21ec47292511176471c38e9210a3db362c6c18d6d088212049dc4c2f94524bbc6ba44c7a4a21acc43d86ad05c230bc2634eada3da3ab2438c4e910e121be3a285270e0a21bc46c92eea84b10a41ae54238f2a0eac4445421a46a181484453df8b7a138c9ef541f882641229dec5d1277950763c4911ca83717440b78ed702fd50660b881171fe1505e1db86b30e8e1dd2189c5d126e212f20e0c1c1037a0c4a9acc62726b1455e0bd874d07c60de27dbc1030165070e0e18fb7040a231a0e1c1c30416231a819d15703c13e7e81982851f3d3fce10584571fe546f61d586b30f261c7c8de54158b9a10bc25a5413a172412413c902c8a97170c382854aa8231e848b3540f95aa1e345664e7b811a441a0a2c1451cf550361858ab6a817008401380eea1db1c8487654098ce21fd2a03cbcf08522f5295dc1232575501637e930325e54a0602e928092c304d45e6495f92be25840648930a8070fac4335401a7ea2f6a9ffd0ef134d4ff648293fb834a250a8a2d14501754fe622b9264a7ef06945ec51af84ba18bc8d752f3a5e6357a9fac70517a90fb60a3814307d94fce5458a8f0e0a2a429f8c00d26fa48ec3bf53efa0e23fac0fd902ca7db0874666485187a21ca40ee88510f01118621484608d831b0487e53eb82b20114110810d25714fa6317825d24b530ae35980c518561db29f3c6ad05c2222c2a8876ca7cb0f2420e53e38f4a20aa9f0c7a522dd08b61db9301045a4562980c74507064c02839c40f0832105483953df8d6612047eb9252801300242da8352899f154426753dd89be) (ReplayFast.packedGroup 6 0x1c8c69b81b1079e3562115c86704560b6c1eb8c2e8b371e343cd8d6285b7219c116d3a1273908ae070813302be048c0a18859017e219c1cc925110f6206c35682e10d8e166c2cc822b258a0d3c1e9822d1b36494c67f422d87861ddc2eb8d531a024ef49808ca0845708ac4d3857901c204cc0af92510286216405f887b0d5a41ac22084e7099a1b1c2cc847f045608b4096813110ce0e642b282da8eef3b549298cee8acb09cc96590e5274e26b49bd898a85b733f43598d98845b02140a1885902de19b4a01822d2816264c2e8913b22f508b64d380e11dae4cf2115c0e10266139c091814310b202fc43383990456072c1eb822d1ac226a44d58ed726c108b60708133024603944568d5b133a266c76b92ec8397363c4568d9a81c30214072814301c24b141a78121039608b46b88d951b0e36646a98d8f1b3615e40af84e7274648443a2876711aa21f46be82c5226a481a116c08501c2072c0a1886707a60d3c96283c301ca216405f83990eee36046c88cfb1ad6353444582db1b261594220918d0d664ef49b68c9b0b3608b23bbc14301c2048443383d3069e4b141e1808501ca216405f839902be1ddc2bc88251b0626644cb8d49274645c43a3875709e63544a0d8a88904b0e641158cfd273a34f439184c68eef0384090815f010a072c43383d3258a0f0c67a8d351a8a35bc6b687231ace1e3443383990d661ceca0b85911fad1cee4c8898f09c613ac6b2941b1509072e433858f2851057e2dd882481c30214072814310b202fc433839902de057c6ac8d5d1abe262c4c681cb0e3e1e441158d550eee03845418cf302fe13ac35985b90b224be2115c7910af6139c2c886c70d5a10b443d88e50ba6164c96041cb81ca057c6ae8867185e050c42c80bf02be02146ac80e51aba358c40092e91aaa072c356887b09ce493c6b041cba0d623146ab415f810a03940a18859017e219c1cc816f0396500c96583df01b64ba40af939f1b29057e98f822b27ea057c97f84e70b221b1c21688e5036248e454045918af61c7c2cc85910ead08ae6c88d6b1a761c7c39d41cb810a03940a18859017e219c1cc816f03964c7c1158815110236046c88cfb1ad635dc38f86b3088212049b6488190ce0e640728085263e05bc23788a70286216405f85711152360c6bc88811ad922a62dd857102de11bc042814310b202fc38f88a91ae6359c2768c42915322a467b8cf51103138c8358881245122a626394231ac9229e6ba8d8b1b1235fc67c871f1111222e07288a91b110b6e2998d811b2233ec6bb87e11ad61acc201422b81ca072c98f88670732163c3bb822b02fa0c6c454837d25da0b6c6c8854b1b250b6e0d8942c8397050c43381cb05b6222c97483e91152363a445c16f114e35a216dc88b039622e40b782db02fd22e60a18d99284e35b216dc867185e17442dd88b91af635c46b28d6f1002138c38282db26f234d26bdc1430eee4ba41f4939e917302140a18d87284e359a0e5c88b010a050c42c80bf10ce05bc227857902fe16e42e885cf0396354461785d310f621f435682c51af622e48358c42917335f433688b89af7360c8358d789aa3139c2768d72988723549dc8d849173351c8e58d7a8397173c2e8844f1b1635fc6ba8d8d09ce072a445c0e5028605bc6ca8d9110024ba469d8d6b0e421cee190817f0afe16e42e885cf1aee364c6c484290f3218822f4c1b11ab1057e0d88a88828b1e346b0408581ca219c1cc814310b205bc074814501c61cec3b4808502be268c4d08d3b05ae1c8c6c987430aca22e447088e3058a21e42f483ef1aba23146bb8b2119360e4c16e87d79b224ea48e3934e8bd3050c072873b02be216407181451346268416b8867010a15941cc8d3b0e46364c45c88e310f223841628671024236242e18d912752471c8b081cd0fae0c6c1be8c4902ba481c046888b1aed15969c38d9085fb26a44d582d682bf1cec0af8791273a219a0afc0850e76219c0a188591152057c06e80e507324fd417e8321036229fa17ed36128564bb20afc15f010a1cec0a1885901ba038c0a2886707320bf4699898d1506357c6ad872305ae15ec2dd92e91aaa3584279930a85fb057c042873b0286216406e80e3028a219c1cc85e905fa269c5478d3d1b160b5c39185710b761d5c27984f11ada15946bc42fd82be310c17e814310b2037407181451516267427984f105ae35a42b28d7498871cec43383990bd24b04473830f0af61d9c2e988258b7e36322f4d2c50e761d0c6a842fd8af61cec38f92c502be02140a1885901ba038c0a280e905fa2a044798a7f14e2456416b88e111c621e454893f322c21ce43eb831b149217a433883668bd3198c213845302c62a1217ec15f02862164071814501d213cc27882fd12ca33d49db8cf68acb163c2f442fd82be13cc27888250e761c7c04291590aca238c69a88790b1e0bf2412d2c50286216407181451a8a26249db8d468bd317449c5456589e213cc26f815f0e76050c42c80bf10ce0e643a588e311ca21e431982fd0ab2163c9cc93bd0e2a310c64a42fd8e761c7c04287690286216407181450bc24cc416b938b0456174418d91611af5057e042873b0286216406e80e9017e219c1cc88f112c6260c0d8898b258a261c3a588e511ce18cc187812113361d9c27984f1131e264c22293bd0d56))) (q (q (ReplayFast.packedGroup 6 0xce60c887890b26459c39483f70f02168420282d0832306442cc833919260cf49eb87128b271cec3c7879319d10cf62cc8339067a324c3b1859316291d8e3cc81a1162d16668cb941d0b311cee675879919d91c4e5d9879917691b1e97d8c908b2716643c488350b2516662cc8ce319ca1e6433e45998d8e166433e46f383462ed2363c79b0cfb0b2c64941918596064232bc6570cfa339c3c58ce48cfb1e5c3c88cec8caf338c8a18ce88bef06b453541918bee1e2497e8c93067a06443cc8793162e324c0d08ced07d22ed2308c5cb0bdd06466498b15032233ac3c78ce883230fa40c845f79926175e2cc879b0f32338a2cccce50f3a33a22c9c1ab14d516460d08b14832306845d940a5832202942b2d38501e11536597869b167114e614c9276890719343358893221609e40db40cf8906033a265c6530986033c35c8483905a1f32224cd5d0f1e3652221c1ff0c9e016493544318c9e40ca18cc04725550bf6024911a824f049c3544119889619ba020c5350082046437988bc85b705bc8ec422d9fe210e2115c2970e25089e59e817e825b06ac072c08516690386113867c811b0cec3948318810b219c0a18859073202fc072808501c204c409680d7134626846c090e519f602346ae83c3258a0d3c69d8d4d1b2a1c8c3a386b30eea23943199389059631220a2c44109d21332046c0d701ca0234085cd930f323642046c0d701ca03844d189a11dae2a340a18859025a04c48728cfb026636240428d8110ce0e640b781451ad6023426f84e51aee174416d843102163654359822b003a220c0c18d930d260df42e187430ec608ec3b8422b8b1e33ec6c089a101de112402d808108f60c6c3318d91275246f2085c0e101ca035c09981230459023606b80e51b26039404280d71b0208ac22185510a9a051407089a313423b5c546814310b204b409890e519f604cc6c4899f024602fc2e1808d1b2a1acc3a184cb18561f3c4318481090614e429d86310e06107c01e80370215023607280e10266035c6c48551028a35ac0a18123100234ec04691791b21023618d831d220e0234624422b81ae0394070814310b204cc6c480851b02048c05f82fd099a2154338822b1b250bf607280d7028621640428d811346038409681311342439467d813302461acc6ca822d900234ec1168d92828b035c07280e11346268476b8a8d02862164096813121ca33ec09980851b02048c05f88670732110427481451a9a364c3a281cb1b2a200469d822d845a230c3eb422d9b1219c4115c7f51b21072e35988c8828b19b41348d951a761acc3918e9b0999035e070822b0396051406b8d55131e3b5c97f40d7828a035c33681cb01c204cc091822d0042009c4c5899b05fa261c1c08745057e26920a2c0d71002072c0a280e10266048c0118029133a26344d3898505fa15c4390832122e508b60e580e10266039476b822d25da356a116c0e11dae175c09185710b7608b42b284df09c62a1c16d84270a7219c446180d71002038476b8a7f039616440a28133151e4fcc9a7456581c2048c0a2876710fa19c46168ed7045a04cc9f9422d839605142eb84eb0ece06c4070812310fa19c4a028c2c81af072c06b8d63036215920e5c0d70bae0384099812302860d3c2b284eb039636620a2c14310ce05141a7822c894f1204253459181c2262c4c68ed71505159607089af135a3b5c5494145985e219a06bc5d701c204cc0968131010a050c42c80bf10ce159406b80f509d616642c8898d1ab6439467986b3028a4f643b345918b221e343c88d968b23219c1e992c50786175c06b84eb01c204cc1cc85911b16353c69e85710b761d1c8d1459189d61da42bd91710b224aa427586b318561dcc2c98fd68b33262c1e9940a81af1594115814310ce035c478898b131e10442fb40d78456038406b89911dae2a1206bc5650ed2166406b85e98f1a2a422ccc58f01c2050c2f080891dae491430c898d21ee0f0c32b40d78aca035c2f485bb0ae2175c433839915060f0c9628a7f15021c8c3a388890eae137c2cc40d781c204b4098814310b2035c8728ed714e1035e014898d01ae23ca2b2c5d704561e542b284df09c613ac39d85e90ae216ec30885998b324a8c47946118ed202140a188590c2206f40dd861711e217dc06d8089059a0c6c4b186d1129a1acc3788663237a26922ccc5e901c204b409881230286216405f88670732439476b8a71150e1acc16d84270a72218c35682e10ee21dcc267c599099d15963ca85d70456038409681310286216405f8867036217a43b3887b09961acc2b28a7112c625949878cf48bd30384099899d13363b5c54545658f2a1d9c43d82e107ee0e6496583df274e15943a589888acb16ec2b887690aca43943a389868baf03840428999132e3b5c54485e90eee02142eb8d8701c204cc6bf85bb0ae2219c1cc83c3258a34dc6a487230e8e1b1c3ab4777810a175c6c380e11332265c76b8a89026635fc2dd85710456359c09184df09e235cc16d84270a72218c17081b11ab20f0c9628d371a921d2c363c78d1b09175e04280e11332265c76b8a890bae219a16dc12d0262255c9df422b81c20214433822b1332265c76b8a8905b6361c2ebc3d70bd10b6e042822b01c226644cb8ed7151213cc0998d7f0b7615e443383990ed2361416d87430eae) (ReplayFast.packedGroup 6 0x2252464c1ad123922f62b888d490c706b4494484ba54a3bfa39dc1430052008c39d44a38b8a149c2148573221a212c43184a30eaa14da452c7470e8a2852444c6150c321d4c2e5939290af1acc0628e769023053c014802325961f7607788588fb306ac47f47cd8342251a3d4c13d11b61d2a3bac0730da91d8e2ed85cb02ea44da3a8c5e102f644da10fc7050b7e1e5c2bd936883af087c0eb473b90ce21641e980ee8e67137c95189e48d3f1a04317869f199e498a35ecef71e16094478d46bb9a520e746e145f98d7617e435e472f84d644ba38dc29710b9132e34084ca8e33098418c46f78b964eea351c6a30f4a447435187a5246a0b3c1e9816f0b96443c9dd855d10b24cec0bf46f38f9a05fa36ac441085212041ae871909911a8e04283d30d462c6c16783d30cad1a8e1e98cfa8caf06b453846138c261e443cb8d2e8c2734b43c68d2a8bdb1e2c6a545d992d6139c4b745d782de45ea175c751048a184c17545a3817e21622ccc3bd1111164e06b8b048a830c7c1908b1488bf0cb464e445d8f3e42fa21ac07914d5100e0a192dc871315d4382871a832320a464a413f8a16168a09dc19102761d8c3c4813f1056332209fc13f03221d8c3c4878b1056331a0c8c1910ec61e242e5813f0276460c3ba4191827e04ec3b18789223a0e240c88b190f162c5a1c4c7630b961e249ee4191827e04ec0c8873b0d4506460cf8073088204fc2bf838910ae1ea422f845d0e6e1cc43b18789246a04fc2bf813b032210a4670878b19bd06463b1878922de04fc09d819119aa15046694389888204fc09d86f30f121d8c2e585ed0aba216405f84c9099a12040c8c13f02761d8c3c4916f19aa1e4c35985d6827f04ec2c987630f1220ac66285990ec61e2409f8c93057632049f08cd1027633ac27786570aba0d8c65e87470b960f0c8c18caf11a6335a09fc7630f122ecc09f923519b904fe39d8a6b034a1cec53587630f12324c88e85cb221e2c5441593bb0bde15bc9f08cc519ae137c668807308822334214881082771d8c3c4813b106a04fa09dc7630f1204ec649911d03210ac61f48b70832306ac09d8c93162a1e6458b413f8276324c535879914d904ee09f88c9027504fe09f87630f1220ac41a8a628277100c09f87d90ec647943c4813b176a28d48ef85f5220a48d45d585a10ab62ebc3bf8705262d04ee227813f086a1d8c8f281910f1204ec2c686f7246a44141c485a1151629943999165085203c452d8f7a8277100c2ec84410fb215fc09f87630f1248d49f0873b14da28645458a650276149c2e087050562202c39788a4880704fc3b18789106a299a09fc7d9086a1d8c8f280f5117a23244a7857f027e1b3464080f10fba255c07a88bd119204fc366876323ca10d43c4882b129e1f642bf8c8101e21f7452d86ab032213a47be819f0a2e1b5491a8b1108063e023eec6ab0ec606445d68adb088213a40628073099a3df442b85170daa1ea45d58f811dce12841ae413f917a23244a787d90ec647943c48e8d027e2ed45d68ba315b617542208721027a15fc3b18789246a4f845d78bab0a4e1c1429f8863101504fe3c48e8d26421f6445e88c9129e15fc3b191e512ae030c0cf8b07161204fc39087dd031d255e0cf8b0e929f1d8c8f28789117a20ac5d4819f1615232636589568e770cf43b147338f9a253c0ae4657a23e1d8a21ac7630f120b2c614923510564f843ec87370e660c9432b8e8d086a32c46558ca5194e23246544657859630a43ec83250ec647943c486e10d964f442f7873b0cad1f663b193e10f1220ac15d8c81059630a416791e5176629ac6628cd100ea030427787d90dc21b2c9e880f1012e39ca3ecc7630f1248d466e852723ca2ecc2ec8ce927c2386c66893211d1a10d465e8caf0fb2335a32bc7890ec620ac3998737160e3294654865723be17d491a8ca70b720ac465549578ec61e2421ac43526b523262e282b0917b50743b146578cae22f2201cb17162a2c2c5868b0f0eaa100a462d225238922f65d9916315b50ac62b9842909c2110415848b985224e9217dc13d05f522a62078ea6914f0ef41d98c82862f02747db42ed85da0c5a445c1a714b91d8e3b18c9e910700dc9ac4881818a2eb242ac429055d1f3e64d87cf16092096155928c8faf0c1494647cf83462e823e6c04d087105de1e981768eef0f5c8b280990b6a38f20c8cc9f03221d8e64e879719351c4e0cd81990ad616d48f043398a0e43f209fcb07027e2b6a0c8c7890672064488e83468caf067c52f4599906a29aa19cc3390b32175e64082bb1925166619c8c9306762c1419c8c930b32175c38985990672324c3c483c30ec6195c39483d10f0a1b2c0cf8a668eeb336c3c58cd88ec71e245da8bad0f1637745db47138e26166619e85988e7716847d847138b320ce464985d707861c4c0658c888e271304139833b03221e24078873b0e260f447d885a1174230a40cf8a6108fa0ed404b8a6300ee39c239dc789001a1c4e32b86f3976e1e2c5da46a394de1e2c53646578cae1e2c9a04657833e29ba2ebca6b033e0f0c5d945998672324c19d87890cae1ca41e887810b6a175c2cc467f8bee2c522ebcc9b0f121ca41e887810b6a0d4c19d8797235516666728b1706a61bca19cc5d70f12164c19c83e9067a447496444058d4619fa19ec7891069)) (q (ReplayFast.packedGroup 6 0x266430a860f04e61acc36890dc88e71acc1d58772843f0cd42e8821f046b277c4fd8369133242d42bd882310fe21e4408934f04d226f210fc5d10b72168419a8369216a15ec4cc871f043e27444e989db09c6208c3a1887b10fa1d5c8fe82c5073225a446e9146843f42d438f85b90b420da42bd8999043e280c4f9874309c6208ca11875710fa25c41cc82c5046a2c844ae421fa16a09a42f09331028606bc494891912420c8410f44018fba279a19ac17b06d2108421183e30e9a1d442dc8401033215742b580bf19160cd435586dd0db211cc42890b50af613344f287f89217242c19a44cd933227948f784cd0882278a1b4d0b501221e243ce8369137e44cc48ecc8b121715ac2004369a16a1e5c04889cb216a1e443cb8a150f120da2452c8a5127123ce1d5854a91ab06bc48d48cd92264a9c4b548a5835e24322a7c5bd09023f5c9f3876d10f6153c2e9489592da10a44b5488f80e65092443c421084a14642e484b690a31d342ef84250a5a05d48924091812242d23e6c70513fd0d4621086190c0e1e848f1835125691cce38f857b0e8e1e4498a409181221ccc3e688510f4a20d448b819f11e521be1ea935c90a3268c3e687330346245a408ca070e0a28523eec70513d91f3604887cd059e23ca3e6c091265a1f344d147d9867621423e6c1a70e651eae0d689408e6724dc048834d133214b401480230bc205bc1e183550e660b3c15d80ef10b24e0c2ae86a307ae4af495985d1114a1f343ec8a0d0f2e1eaa3ecc71f0f16505c1db88e311ce21e418787d913724f7c4da47d996f226544118925111e27fa3e6c8a51376282c4fc8a1507661e449ef47ab937a283449689fb140e1c8419384e30e0a47da3d4ca0b13f24f7c50a4733812205bc2f0834d0a5a172c2d1d1e525650fb60d787a886ab021449b409187da02444c6899906aa168c399881112ad1ea60d888ea8e674a9c2bd879d035e06a44a7890d1046200443d92e11259168e1aa83ed012226342d1851d124a1ea484e89f5034225042f0816f10021ccc50647a9931a168c048851d0c8b1f6449245a386aa02444c68829254e23fc0d2881112810d561f68091131a0d54322858f10524a9c47f891d0052008c2f0814310ce21642d193308c8b14744dc89250c8a1c840d588ff213a27d49e68a0b0b8a132446989fe89931324186473394160d34296876925b24acc2e789fe8a3b237c28e435587da02444c689990e660d540d789188eeb161c911435587360c842bd879d069a00b430c82ef0baa10840d781b111d64724290894f069212042de84e310464184724887b110e0d543d547338122263401480230b1e4a9c4ab816f0286219c0ca8e810b470fac07745978e0a1eda28ec4210036108c011858b112a147446a44c9862a45821f6c98d07da2824048898514124a9c216c1b112090fb64c68091085a249c46f871d120a0fb49fd442d931a024446f84c887db16343994169a0163d2c127905e812326344cc802900460fb448f898f02d2165c076871d0f3e18643038f330e2202444758929124e248c48687990e0a030c7d440918c32181c79987110eea006c011871d01221e7c2168799034223b449f80730e0a3b7a2cbc79f0052008c887855b0aba02643ee442d8356241a0b4c5cb069a185430c81690f123ccc3a99393085a4ff42e58619069a18543a993930bc6006c01680290046165c4fc80791289165e2e58619069a18543a99393019224f44a592d9127d10b62e58619069a18543a993931e66145c46693db12be10b4494892701922432216c37f085a13260d58904885b06844a3894b127624fa0b4d16f0b96176c1a689990baa14b421685970f521dd43cc8f332566068449f8169127a1704240886e885b447422085e311d62484493892d09d212043c9923900f22394486842d221e13242ae85a28f53165c3e64775920a067c4a145978b02172c4cc8811221e17bc91a855d09be216405f859713ee24143ba8a008b2f160422085d5121613242cb848113f626d43c987a8921710b447292390356242a4c7d3510a46176c1a6852d131e172c41a93db25661e240e3816f1322249c0d08942932304d449f894725b2252a4c7c34d0bb614b42e58835213a4acc3c489f7026a05bc49e494fa13a248249dc3a10a95247e4f583ed131a247c47d852326a242740e389ef13c627b496c89e6923f0fb44c680f5034a06ac49d891f0b1a1c74399c1431d010fb64c68999279e0fb44f589e90af6253c49d873313de48e4473830f1046278c84e81b111f51cce4f5842113da16fc0d781b11002247c47d89b31d1e4274390832113ce1ccc38281de929f069c09a88fa87db268c1f68999279e15e4411887b0d5a41ac05f898d129e236c7668985835e249a4a7c579104621ec356906b017e21f416285bd129e2164766855d257a25bc3a283810ec21c140d7892292df06bc4944965835e24b24a7c1a9126d0fb64d1898d129e0fb40d888fc87db268c4a789650052008c077898d069a06bc0d88957270623ac0b783ed032925964c689a3129e25940d781b112ae500c4754965869a18542e886190ea64e4c4abc1a9036223b24a7d09d132924760d2894091b706a44a148d5811e11d2464c8c911f10cf619e813491a7161c95e47b78ec20b143db48cd8ba210842129366912b1084211858b0a3a) (q (ReplayFast.packedGroup 6 0x3832348c5d121d119662b3877d09a918863108f37218e127c8644631a63e38da310c62121a212747a546218936128479f45f395a61e3c56a45d99c3e1e646ea45638fc2364227ec36d13e101f6019810500f9132e02c84ca87fb08541fe44f58ac6115441e885f09e9132e142809d099513b67958fe704ba42ca198cd21018213f2151c09105460cc44bc850f11de17cc2ec4331854625e431084ed12d20cc40d888ee8c43185430c860f0c0e25f42968981054625e427689690f2a0244211842509aa1aac4bd82e38b7e0b8a276c52d13020244211842509aa1aac151897909da25fc2df878d12f60b8e2bd82e309a513b63108331854625e404884250846135c06e89330842068c466833109da25b2310c2a30c411416382880a8547024421184250a161354355845d1302181c0e3897b12fe25c438f878b0e86134c2ba87050b8623844718671058a21e429b875d0e721a4c33182a30a0a2252310c97911de17ce0d681a7122624cc2f8c6a310cd17660d889688bab09fc9e145b9807646ba273c037107513363c584e6824b170c2664043808604921a8c5c506a1010631880408b6f1e843bb45ab87ae1c4a046c1470119168e39493f08b0f0e449f245638c5a4f4a29fc5bd1179131601484c485570aac3eb448b89161b02269c78b174d116e2d584d2815b02b422d4539815a1a42296d29f0121149e950809085471f4404841ed854621743059266838307040f6451d8aea17ca273c5c511b913362ba8620898f1e2c50f44c5804e438a253c78d21c1022e0459218887f13143ad41458eda10fc0a2444180f22f72201c5d10b9e452a092c635224604921fec05d0a710ab61569268816f02dc8e693e8816f00ec24f80fb016d0f7e06d93a486d317842db8563032d091e0df80150052029c888419983a625643018015048d05e69d2824102f206621aad323145613bc5b143538c5e498a183c39511720c1a1a8c4e5094d0c1e2079382843f2964529878d14ad05ee1548846827b305c6108705183d03b607687970f222852076ca0b0f16283206bc7cd1415024609e80d701220e4400d802d07fa05f206bc2cf043e024490f817b0722035c0c490b5133200a401180ed060e241c47f8a8b06aa100a183c6190c0e487c38890ef060d0cd603c89f4860f030c1c88f8d034e282c4fa807909ca1d647ce86e71f4d087e24a809082f745fc048413d8122035c0c490b5133218640148607004604f40bd89db13ae1d8c799874d0e22274c4ef87050f160cf403c80ed11f22744061851727b63e7428e84e9139d05ee09e80d7216a05ec0648a0a82f7024406b90b50ec61d3410f8135034a0324483413da16a419406b813503523a1a048c0911311035e85a813d012205ec48d858301ae271c49b816f0b964e4c3a08307137e0cb419a835313963ccc4d88799138a1c848b985c30e0a45840919168866b02440bd893701ae22244e34307926e024406b817b138e172c0b785e10a5a168a0bdc17b01ae268a0bdc13d126e3ccc0bd801b005a172c88b42358dca1b9c2f8421f8f321e4c50a413d926e17840a1813d043e0c1c2c68234860f087c49b813d258a050c06b85e1216a275c506879304d219644dc933107320c842b7858913fe352c505421f926e19b409ec93701ae02444e3871d0b96183c0a185e10b1a43dc30c872d0bd605bc0a185e10b1a43dc0148023032e06541f2830701de043c76440d7926e035c167873b06d242d40488999043e0f7c48d89c1027a0f0c4d88721035a23dc19a925712cd0cd64e585bf098e0d444e6413d9332087c04883df1382139c220891b06d242d42bd85d5138a149c3b3887b066a1c8409e853e87bf0f248ff82cf0052008c15d80ee843f42d410f88d321dd0d5627584e311f9087e469821f216a26641c883551252248c1ef892109c6100e98388ac87bf24a484e920711d6048c27588ac86ab0f0c1b490b513320d544db8a030e420c9c2df81df09d6138c545909d13e50d5610f90b507220f0c1b489990b7615ec0d693070a7619c4461887d10ca208c47a909d1369087e1b490b50122266448d821f139616fc46989c502de0f0c4d88721064e077c74984e3024620544e14335878626c210fc091216a087c4e287051395087e37e84210ee9035e49b809101ae26fc1aa88d481af0da485a8999066a035c10f89df0e3e276c2df92bd0aba161c4e784c725ba25a211ac2692661087e06b84211d1e087c1ef91eb07d9087e0d880d7257a161c2ae83350b9e1084747896527261d041b490b50af6266438f896f0b7e087c2ec881d0ead087e263942311f642744f140d7866a0da485a857b0bc6266430a86190c1e181c10f87510f4e1d0411a871f0db2035c50185bb0b7225f41d587570f5213ac84e890681af42d438f87510e821864303871106d215ec4cc85bf01ae100c2dc897088070eaca11875713e613ac84e8a8a81af0da485a8705099a06c40d7840301ae244a201c3df23d6100c47546d9a16a08d430c86070e22178c19a87a706d2274c4ed8705099a25a41ef91eb10ce232211ac335135d087e19a85d1046a42d44cc871f0db2087c4ed94230b7225fa10fc369133242d42bd86d9104621ec170821f0aba207445d46d98c3242d430387110bc60cd43d385d106d227e44e889f30e0a13344b685b987be47ac43383ec899b) (ReplayFast.packedGroup 6 0x2ada4e1cb1f00f22c924dfc24f1e5d26f66068c1d085230124ddc3fd205926d603c8135136926e64da807921d526d655f81a51ba926c64d88079170126c655f819f16d526be5738aeb08522b924d6cdd500f237ba4d3ca3d03562b9a4d1c97b1459147e28f9235268e427c5b28b6d08522dea4cfd0b7086e427a4cec51f246a4d1c84f8dcd1bae10a46f445978e3e1d0c2cb499b9bea04d45fd4999a5222fc24cbcb550e0a2d62364c7431b661b246db49958d6635620aec85d12b2012c0ae41279e3a049c78d4993877a3b524c8c7f10a09263e7f38f2b049e411a3aec69b095109be2e4826f0eb926364c68a4b00ee2a824c6c07300e2315a39fc3b7077a36721e9c6b309ca031439f438d8e0a19943db40e987a64774074838c83af075c76349898c0a42ea4c0c981073a36724a7d349129e308a4c2c0910a8f037444c41e183c2151c35b498187360e8c68345b5845236740ed8c54832b4a340f8928b0e4e06542da877e86eb126c1ba47d7802a1f5a438c5750e0a14ea264c72109911eb619087ad269d1f5e24490e888ff11fc43847a98e420c84264454f89c6153a264c5c309911d66a008bd88d8b0fdc36e46c38c464a222a0c2510eb113d61fb8540806f00dc27a40b7813a02da171c79705c50c362e1830c8bdb15d42f646bb840a49ca31fc4230d85169601a87a887cb12843eb419d87ca0672262c01d0989122e283848a88b7169422d461f8d8a1afc36580910c3d13263cc84c88713170c1c44483840a120a267c4cf0d750c363cc830c888718a422141278c7e049a052c5b30149070e03681c292ff11647f9497d87ee04d24bdca2f12f3032450b4971865a2b7a396c4c3050a1cb24b7c32117911b0e30386190d8523de211842511ed259e836903704fe3de2490c0910a1e22f2368c96712410a9615286d081b31b8485440d581aa03624b6cd1d1b56076c639496b909604ea4b4cd1b1b4e076c6374967863e0ca462846d58ae6138436a49198b9224624b2c429213d257e1d583ad178525761d083ad17d110ce2c78432929f0eac1d68bc0874f0eac1d38d0292970e9c1d08d9c8d871b0c212915b01211f268508fe103fe408a267c3ab0742341a239c3ab0d6611cc267925281a31f24068494797c210a45f1456da80e2f4227fc4ff0e2901a62b6800f00d121ce1f288728a77460429d493b8d9611aa49cca7914821e7c22e80f1158e032c7c7493388523002496c91d0dbe242a494c05b0fa1249e1f18852924b1e143c1856b2781248e614813b09ad24865a0831d15f9247e8078d3a9237116446249198a2e4ada284c58f011214222ccc7230b31244e2788a8a805f281c502802e91f31d1c3a28e3091ef137404848f5990a455a477c1ab151523ae359814491bb171c2fa48d591aa23747f1825f1df9237612d825d1e4d23567a08fff04b242aa469c31d164d1f760ff901689af3b1c7f5820b2161036606e850f11321f7406c88590ad2135c2d9859f02fe011408a48cd98962334469438b8d960e2a3eec38b037e06ec16780dd0a1a0b2416686d710b2053c0a183411342235435e8c93035e243a35ec7dd20761af41278fd88717037428784d9071616cc9ba40d981ba00bc90b92c301b1235621f90e68dbb10fc59b86dd1abd234e6308c5f0f223192466c79d0f2631f219fcc4918961e446264087867e021a462c0570c9e47ca44cc425113122f6211842509aa02422a2c5c10a89226621184d701211b0e36780910d85225644a932f17820edc61144d78a1e135a44ad32f17cd22263a38229076e0d6c8ac485f8486090430187b286232314188475981421d649f4485d808e2562428c0731725211e7cf90d2907729245c7819f034e2bd488e8c48903b0dcc8cd8378803f007c44c480b8b424cda3fec6010c1648523bdc5b10ef613723fcc7e902de1ff23ecc7050a7d1f561d3937a8f0f170c3a1878f065a1b2638f87050faa4582268c6c909a21e1c0d6819f17ed1e1e36481ab09a102de12e80b68a831e1c57b87d885570aac2a08cae8fbb1af412b825d1f851f66194831d1685134636484d1035e068451f44d1954e068c51c42a98552016c268810f0fa11f5e316803d08551f4605380ee8f0f1e1c57c8af715fd1e1e3c38c4f064e31823c3c31f15ee314a23dc6db0dc211ea1d4c3a907560eb45de43a99a2e0ea460247818f0e1b7c3c047cd957638140618c048f5318a410590de8efb1a1413c822e80a3081413c80508eef38843c78e1e80a300cc028476d85ae05f23afc2d702b91d260c5817c8e53067c58d43239e7e040c76c42ed8b62168489c85ea83bb49040ee8bc882972c6c618832319dd007e3a4874d0e52052c746865d03e6007c0a882ec83bb0ec41da8cee823b1d7c745408d87a23a3419d808d0fb2077408e83fd02b91d8e0a3936e8ebf1d7c812427784ee09fc814475f84163eca0cec14f01b606723aec4ff101d0a9e15393a48eb743ec05e42ab865a1504583421184220aaa3acd1b5251d1d5e024875e8ea318a40ff87418c9e19aa36cc159012d18c636c863118d637ba273c45709cd1cee64e87051931164e0d781a90b262e8239cc44f0cd513d607f84f4899703ec26544f5893613d2396c65324de151c35c4713a4c6116490546dd8652312a295c52b26551b6671b86310f221e2c6f845458ae61512360ce130f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c06c800d129e1ee46f940d9874a26b2045cbc117ee253c1d1800d17bd02061f586cd124901ee28f816f1cc6020415e851f010201ec045814f10b2206416482cd021a0f7c7638f2f02fa412406c907102ae2c8c4cc8b4881b30c1428a902d1fd6093c0fe8c28811726140be89a11dad01ee28f8081011601ec1fb82cd134d01ee28f808101160fdc1f780d901ea06240a981b30fc61eec0a181530716149c07a82cd022204340ca8f2f02fa42a4763902d00663b5c02b896900f613844fe40d99d9a0b341fb814c8117022c0a783c300124c3442c8d0d1be636d46ef86b3217205ec82482c910b9022e04582cf07dd022e04582cf059a287a045c2f710b216ac2ae85691a1a16746d0808b144a317a040c51f01b24b2c06c80810a3e0aec15981cb0536424c1cd80e683970acc15b82bb1d9a039c0a6c6d11339039e6ea8aa7192602c479740d98a3e020406c83c302de394c67d80e7029a133c84981cb157e2a6c56880851456084c82482a1046e092439f8f2f02fa42dc301852b094246fc84f42138e8e424c114925f0586294c194907108160c14417902d05c209e43b841cb829a133c67d81ab010a2dac5a48b850e8e072c109875f058622e430741cb817e277c0e58b72829b33ec06c83c31be637546da8aa7076e1d1c0a68b570516088c6e589b100e613bc1618ec72152324c45c821b0dce212a145c0bf1bbe277c0e5c3d30aa2072a111caa70427141c1aa414d876e1d1c1e1816f05ba379c6f785c1113a2384162934d1be1039e28f80811c7603661f782c7059603649d2928b209240b467d85b5249632b206ccf8f10b24e0c0a686a313aa28e2040c51f01020f0c8b383e90562424c3658a0501ce0364109839d1b7613946de42139a36139425f40e79baa377c27280d88103147c0408099280615ac1a78d5d056e269a040c51f01ce020429290a913be24ea040c52f131211ec05f844f010227c44c082d703562a6c54a831f20e2102c417880704461aac14582c304250a2e54a928b0fd6294a111c289051608a40ed822314a50b5e5a482d705864e94307d31d16250b5e5a0928b0fd62bf2040c44f01ce14bc4c4847b0ed205bc433814305ba0e6416b80810dc21b5c30790a9216e2afc24f8f2e810302041618e7b04274e94109941281034a2ca0987d106860202307c6e106ab277c85442d79a3625dc4b98a771a06348c68f84e521521b8437386eb217242dc85886230d02193435b88ab112e44b433387010aea1eb2073c52f131211ec36580e301ce0b5c30789f106aa06ac54d8a390586497c9d2931c86ab2dac1aa90a90dce2e0c85b869b16260b0c3afc09715fa24e4763460f82de050c16e9347213e25943b69413037a06540fb82150426183c3af476d837e092430a876c92cb346c68a84291a450b5e50d8975054627c40a182d688f714bc7c78ecd10b24e0c4f8855d0ad215ac0a6847b0ef6149450690a912772afc56284e115691dee365877b0efd11ee7c7893b141a2a54515831f20e228e41098221205a11ec4b24a39952a294c512c1ef0fd528360d580c516e526265538db5141a287c16193a51311287e6d08d0d25161fac62f4a1b8d96039c0da85b105421dfca09872703ed0b5e88980e7036a0b5c2cf91f4941b3e3c4eac0f91e5d259614290b892974ec4858473f8d1e09222cecdd513aa275c6e583c5268e25921cdc94b1b860e6c6d743ef87de424c267859d0e7e3432111c1f90446088410c821321623b1c7f5902d0c52498c9048750940b2a9c54d839d14ed27c66868a7703562c8a4efc1071e5d16766e18daf075e34a228fc59d0a3d272e5108b4f00ea2be2428c85115ca01d456c49c395ce13bc57240cb9436032c513485180e221424dec9bd1a1203040658aa4937b28e45f980c5177526c604b898d1d8d269e27a899d869241c24ccc2291625262642e9048912b388403c8e34903f369c03c8dac8a3f207c88e8835105248d49a3909f0a3e26744cc451fa46a4d1c84f911d0a3e269c0d589ae90bb34341148c92903f2f5c4da8d908b3b207c2ce85cb223a20ac41a910f230616149a3909f10ba0aec0788f8f1386067c54589f10852272a42ec82b221e16149a3909f0b9617bc41a911d137a251c15d909f135e0b2c4c486eb012e424c85893b1076e2ef22cec81f05762f5c44a909307ea0b3c223c9b1067617f416382cb088e16746254447888e4d1c84f8a071409111e0a38e4f1ca6163c0408447220e07cc42e93ee927328ac03a8b62903f207c4ef845d223a20d4887855b10de03c47c789c3033e27c403c893893e329d40658abc9387279434589c293bf172c88e882b106a443c9c793470ab617bc84f89af0dc21e144c4c2cb0822025c83881571d8d207e40f8989059e26c24c4c81f15da307c4c48bdf064e490c83849899d1a504436582cf1782303c07889f1147d207e046898913be05ac5068e1d1c6636b41d8909307aa349440f82c719c528364c48a0780f235da502ce1d1c5e10a470649f393e62b3403c8abe93e7030467d4989a61204f609e898893e303147c7451f8342147a4cec9e7033e27c44ce8aa893e301e409a8aa2926730244998c18928f251c5f249a7934e2a2c2148a3a93cf2d4403c8b588a3f06944f281350a3d27965168079144925964b28de693bf36ec03c8dc0939b0d1483849cb80f2) (ReplayFast.packedGroup 6 0x1f0c66590df03fe40b40de805d071d05b605984f101750446021909f022201f4136888c822301f400a8f2f1d8e113c0bd816d020a04420bdcfeb1d8e093c36b9049217249843718f8f2162135c314864d272e47c4335416d9e5e039c7f5803301661f0c66585a50dc642c203ec043213e00542278f2f216e01f42368469009210ec0bd816d0436256a01cc0a10d063ebc350803922a105b685890b721523cbc7f581cb205a393c729816d1f1e043410a82970e364a2c95c8147001d072e0ff875124124fa20b6c25d0076188c07d80b7013e07fc4dd90b880fb42dc00a8043213e3cbc0b6807d0496223203ec043213e3cbc00a816d0c92013c2018ec7089e393c729807d2152119c858862303963e3c37090b9045a4124241902d041e256a116c2610522029c0b341cb8086427c324804f1e5e00cc00a844f062e1f0c3dd939703f2457203ec043213e3cbc00a816d0c92013c7638033089e041424f80bd0f861eec8ae81f9041e01f402b902c82db3fac12e844f02da42a423390b109ae1b8492e90b882db3fac12e862f1d8e00cc082849f013e02f485c87c31996437c36d84d68087072c021816d216e088e32181e984da0c620b6c1cb008600542278f2f02f605b48548471216207a4109c24b23d107a61f291b911461b0c37090b882db07a412582570632391c82486032162056c7c7809d02d907a61f291b9114618b401e92890142027485c90491f1e078e130925883973cbc00a8043039642dc7f580e703c6093c82492610dc63e3c858811102db03ec0b641e39e5e005402181cb216e039c7f58635089e00f424e8110807b00f48a2842a83973fac01e844f02f60f9412e91b91082228c3e380bd0176028404e90491f1e072c0efc1072151072e23882a921621b0c85c4043802a010c0e586e704da109c9f684768397010c7638f2f007a005422790b70c5a12841f291b91082226c3e381950496095c82481d9205a072c85882050e81072e31e821d03670754025817c832b040c05e40439d8e3cbc00a844f1fd618d402190b701ce017e02f81118dce42a202fc105093a4992021cfeb1d8e00f425083e504ba010c42084d703fa1f1c816831705823e3a029c10f01250056797801500a61b8c37380e7216242a417e909f02da03d400a8f2f00a61b9c85481b30dc642c407386d700f600f40b684530c4e03ec275842b1f1e37ec420926100be1f1c8248feb049e02ea029c0151e5e01ec2f190b7022242a408986eb0dc2149485890b90d02017c7f5825d032a427c024822d012e323465a82c3059608840298c93055641c202fc21b008e024c02f805b09ba07262cf9370832b3cbc9d6820903f241c40a1d3c7012d044685b84df0366044407a82c9021a3e3c04e814321621bbc1fe902d02da427c45b8feb03fe02da0b6c45302d9050e36d843b1c8e42e484f8feb007a18b412e809e822306cc85b81112162041c5578453213e22dc024822d1fd6025c12e82c314c904460d986db087642e484f803d0c5a041c04f824b04ba391c7f5409f817a453c94440159e5e393c7298ec7013e42dc37186e701ce42c48548459020a050c16482cd057a05b484f88b7086e446c7f589230b9e0054127811082db1274313926482873b1c37390a9020a1b8c85884590dae42e47278e53155e12740a1909f0b9e22dc88d8feb09ae005492e8a4d0496093c15b811182ce412204fcec700f6178c0e490a90dd61b8485890b9013e130429280f505920b340888f8f013a046c84f88b70329046e31184a127f1027e34090b10c9a188c763807b1c9a39440e5909f116e3fac26b825d06a643cc34f925d0fca1fb43f785bd0932493c2bc845110ea21dc43d887f0d6a1ae433482e10e3e1d0c39991530aa621b408d809f02d9072e340864d0c4600cc250845726d6278441c91b9083e21d4451889b0d6a1a7433586670e3e16fc10686ff03bd0726082849f03922abc16482cd1986319c12e82571fd641240ec902d040a4fb485841c9893e0414019845908aa42c484f86db116e42e47f5868104ba18bc3ad40e78142027407390488367127c24e90b705fa427a0cacfeb04ba248a0bdc49f094242a4234909e82a31b9c30840d98a2a0612045d04904ae3cba03dc07b2292022a029c2f103f2014c0a881e9089a40b40358225043642c47f581e30fe61f9c0e4408b811601ec134808b00f605ec2c382cb01b105ee045807b02f637540ba8def032a219c16e866d0732379c6f985c11be21d0c45d823b269906566f78da116ae0c9c4e6417b811602140a689cc81b34b141a3408b80f60364045414d966a0c7c69d4143893e12744cf408b97ae022c4d6897d1b2104f628a817c81cf49847c740d980f60b3c045c08b07c20aec06c80e7212626b41d6889481cf0acc139834d05360a7414782951f1e42e4824902d01461a143298233100a20b435c80c309862afc53490a90dce42dc34d8ace81b3022c15d84d102ea0b7409e408b81ce022c1cc84d102ea0b7406c862521d626d45fb8c23182e152c61040d981ce13440ba82dd01b20b0c87589b5180e2ec45fb8bdf182e3084190869b07110366073808b13720362073c2cb17ae111c0738bd713e63e3c945902d12d201e462581db103d039e5e08d1b00f2349206ccb991782393c72983f317be076c816882500ce156c31c408ba126)) (q (ReplayFast.packedGroup 6 0x22f40df8141027614e416886790cf619d43188093245a0cdc3bf865906e20ca685182fd9fc2097479241418586050479486eb214609260838092828306fc37588bd076e0ca417e82490026016c0328631028219dc339922d066e02943bf81830ab6100c23a41418dd6024c053814106e207249c242fd917a0e940db809301764f2c1e981db07be13ac27982fd0cee19cc23583370fb636921efc5d91c390f4e78380fb1ecd0e96063849f08763cac77c8e5f1dd23c1c34083a486531bac1db8fe120464f2c1aa824900b60ca475e4249837e22f43e880a701d6050433b8673091644ac31841418c62249c0a08248876f4a4c93d801d258e18c2063c0c7093e126c79143a583fa1cb21cec7d101d613542b4836284ef09dc814901104fe3d9a1cdd0a5208209fc13c8f850582408a13bc39b04ee09e47c5439ba08e0a147b6438f9a3229d42758d1a871741041288fe086e3380c17e84f309d2385a1aad0a5050a3e12117c22f0be61e643c98ad68237027407b811a869b46dc707432983fa02ea190ce2b1bc21e6c71342fd9bfa37fc3cb8e0085bb128478342d78a5610f2155c5a125e10aa61258242854b2234189429d94fa29ec3c68a7685172d445b5879b16dd08ce45f8858816b00741224093816a024a08fc5a3023d08be5568aab0f162aa2116c3710df60bba0e2c68d0cba0a920dbc1c5036d02ee05d8c5f0176318c3cb8c6083c3194c0f042258bae03c2108c5610b5a1dfa0f4c95b06250386070863083bf0f9c5b841d7a36e372a0e2c7770f361e5471141b79bb2376c3c68dd482f7293c5138077156103ce72f8ec109423aea03ed3c5281e2b4a020c07d1d8a39e40208ea281cf184c69492851a4d02f6392877e817700ec63c879b18fd02e64c68af8816b02d4569879d159d02d63cc879b1599024e5558aa90f2e2a9a045c755008101f676087551d89017e9418d1080771e643ce8c7a80731a6c56b40158ba2059a007c00f0dae005424990b700be42c43118f2f007601f40fc80931d8e022c25c8649047e1c649a2824b00724122049c07d03f200ec00a800f216e017c8588f2f092600cc102820d205a41c415681d904223e3c824909304ae321c3d8927480fb00ec00a800f216e017c8588623092601f476383fd0436011c816864f0dc212e4324823f0e32092c824868301e61a847c788a1021a016c44b8739012501f685b805f21623cbc311803300fa40b404590a9013f041448d408b8dc2003a03ec00f216e017c8588f2f0076083c15681d91f1e412405180f7023605ea01dc05f2162003c7f5803b09ae07fc4dd403b802a003c85b8f2f0076097424993e90fda453405e86e103bd017e36d800f802a124c85c800f00fa088c76380b92162017c81682051e5e039c019808b1f1e4984a0984e724da427c3f984b10f8242a408280b4811700cc07b809e80bf02e4858800f00fa088c763826d041e08fc797909f2762039c313805e80fb003c7f5807d01163e3c930924681173fac05c90b1011640b40ff800f21720054249926f0fe61f0479780e700760712045cfeb00fa491c045800f002a0a3404dc2e5015645ea03ecfeb002a124c05c90b10c52026c824807d205a07fc79781e9239a496a03ec00f01763b1c85c8685011600542498215185208248388f2f01ce07a43df88b5047a08bc7c7827304fa01f494540bb802a124c2d281b70fd9026e7f580b9216218a4045800f217249847c7809b205a07fc93787f30fce496c797409b9fd642c400a8493051a0b94797809b007602ec3e18ccb22e906de8a6822481731b8c007408b801e1a9c00a400f801e022c12591e9036d022e007824b217242dc0eb808b1d8e42dc00a849303b240b49f690b10c46081405c8f2f006608cc1168f8f01ee027404f4233806608142e684af0fa642a42278105118908b67278e530459075e00781b7a16e3fac0b6c25d1e5d02e6763816d213d003e85c90b7002a124c05c90b10d86227c45088b5107a075c0db8ec7001e40b411990490efa0284797423384361c6413086470c9242ec84f84b30a2a3eba007c0470436393c72981d900ba412411e8f8f021a1c6c14b92b9012649f40a3858f001d06de0eb90b9002a124c36188a3229a228441e8897113e442c7278e531106427c119902d040a1aec0db926f215209cca0982831f1e12ac2578261212613f49d24233802a124c0ec90491e5e028401980ba83af075c85c42259e5e07a601d919e83af005424986c31142332c7f591771e5d02e685b80b903ae3cbc85c8015092600cc0f4821d04c2333205cd0b7217200542498feb1e5e00ec05c81e9a092028405d87bf116a08f49478f8f0582504a05cc015217242dc05c8ec71e5e065481681e91f1e132c37590a883d30894086805b05221f4422280930dd631120cac2250cb60a3493f40b99fd618bc7978195017240b20cac035002a124c0fe92630fda45340ca40b99fd60b047c7809d01ee16e204fd26f092202d2001c6230d86027c4518003229a02e20bdc95b213d014e02d805282db4ec4441844b24e1044601a92790b4901f6182909280f71fbc43b92708087223423b40158086427c03e8641022207a4021909f00fa19047978feb002a092c127913120910056021909f022210ec858801508d242a403e87570b9e0124210807b0c523cbc01d80e702da) (ReplayFast.packedGroup 6 0x91491f86db11aa0b3c165836303be01941e5808b050208b2032c2c702760b3c16586e1043e01940ac80b11e49077e08e80a5278e3f2a0acc06509e231ec5ca8c7c823f003c003833705261a340ac865d0c62047c161928d03e600348cc4159800e003c19b829304f6003c00380bb03be1b8436d87c9066e0a4c31886cb05560b2409d85a302fa2354052815906910aae049892905230f4c14180fb05173e1c0ff8f5685073be40ff8f2683bf0cdc14981df04f70b0c166813b247e496414793cb043b18c404986cb11ea031406089bd07d20c820efc6db023a02ea052c0a5071d062e1c590a282cb0a1c13d90468227044c7f18e7d041a3f52089c113040e082475f4113a0d2082c75340f3a15a410c13f8f86819f03f40808000814b080c0ff8fd480d703e40818e6e80cb31d4639878b18e100e60328f06800f00e4003806785960b1c09e40539e563c3413f8ee8802f07c40f7860100260752003c039001e005c003820f05860b340298631058614e410e86ef059a083c10d81bb0bbe056c0f293cf0ab615ac2b3877900ce1374035852508f2013c76991090a55019e0f28219043622e4493816509a1014e09d93cb0126044c058804b9e563c1c13c8f0c800f005c01c800f019e001c318404184ea010416e9026800f0b2413081bb000e1bac31e88bd245a4f2c1cd804b03be4a4a025c093279609dc052817d0306012c08381130806031c79440078dde08442ef82c904c202ec9e5809300a60e9407981df24fa019c00383e50a4a01c42c7828b08ca062a0efc80b0fb5062e2ef8067000e14942c783491e321dbc27a8b5881e70bf4141928a80a7024c05d827702fa012c0c5811312b63cb4079805327d61dd478c840925e5044e1ef81b11bae1e5c6ec40f3808203cc0818f06819f04f401c4081893a3ca200bc039001e005c318404184ea03cc10290ab09423c9a00bc2b3056e005c14a80ce802f0f840ef82b3056e003c15e80bb0226020426893ed23d208fc4ac8e8f001e005c02588170efe1c9417791ad0081044e14d80cf8f06145440b408b987a30ec3cb8c3e808309d402080cf040a42ac8578fad0116418a067d02720563eac04590148073003c06783370072044c16381cb0c6108e611c820b1d8639bc1438eb884733f9c7ab82871fbd072e16182c70592072c11c92c705070aac3ed4239906e07bc0f882390c72180492441cb83960a0a08ec3b702390a0e05d93cb01260a0c7b380f91e0d0a0e1ce81ff215a0a147c341cb8176024c0be81cb076e3c1c0818e8a8397029c9a1805b008a4ae4493876c8227033c01c8337027613b408982cb059e072c14181ed03ee0a3c073807d050e08b41e3824301f203f40028e5e850704ec2768363050605040734283866e029c45c813b06c6039c141822d08220f249a183ef067d072e08982cf0596033c09d88d5066e00e429c86ef0b464c840ad81e503ee22e412183d70ace0d8c14793af039633ec1988797264a2ee2089c1130c610a3e7c48ee904ba3d5a116cfdf211e097479041f783de07c400e837a828301941ce825d0459044e09d85a7019e235419b80390a721bbc10885a32796044c16681e50ab6159c393814109ba072c2928363042a07dc23c8013003a09140b386030805050619b815b0a720a9c0538141124e4d0a0e5c06509ba1494227839d039608b685982851f1107963bf863926f9056e429937d0f050506049813b0b4e235419b815b11721a3c0ba89270a561c5c875922f0e62040c7624113866e168c09d82d1022602ec1f98363106e07c432f863880730cdc1398291051e0a3415982b705760af409d88d506c6193c05d81ff1fca3f9c7ab8ef91fbe1a0402c876b0d6e22ac3d781e505e20be47e98141036e02c401c414182821e0c012822c86c70d8c81341f583be0a543fe81f4876f0edc1f9c1ff040a39f2198c33117890fbe1c783b704060814454434da36e0d343c78e1087d31e7460743e78c52082c94d85a487cb3a54761827f1cdd017e02f92871a4e1e5469743b79fc63afc0fe902484eb425c75d8205204106561db8195205209d482343b7a07e424413c901e800f001c0f887270ef50e9610885df16e21e142ad8066871f40947d98209202d0bf694582b104550656141827d202105061f093950f05033e37580cf05920b3416782bd066e14e40a090b3214606547c486312796168c1429293204d06567f28f290276169c19b82c1021a056c45c90271d82180c347817502fa07f429585e5237e31bc24e909882830cdc06782c902760af416782cd0dd60edc17e836302820e940db85a301764f2c1ef896d03b61e5c6d441418dd60b2409d82fd057a0cdc29c85a7059e056c45c86030d1e05d40be852b0bca46fc06383de819f1bac19b81bf028209cc148828f051a0acc15d813b032a42cc8518f291f12423c81380fb013a130c02c876b019e17e20cac8bd05fa0e940db8ead245a024c33b837082830cdc3758141058e14e403084d9032a3e2485990a31e5203ec2618a88832b0b1c29c86eb00c2136409d82cb05fa0e3c9498e8d03290e3e17e83a5071e0d8c032825d073b3f9c1428f5686c73c1c12e8fb2832b01f407383631dd2019407f8f07032a397a1b1c25d01f63d5a032cf2b050a3ba2030c5391172029c1ce806100ca13541b180f0866f09c44b541418dd6))) (q (q (ReplayFast.packedGroup 6 0xe601c8107014900e679281031d79005600386d70072001c01d868704ca0104321801526420aec1214041a4c223dc34381bf0a7a48b431c8236802b0104003803b0072099437182bd059a168c00a80ba8083016401d800724c223dc13280390d0e06fc37382b70a724f2c0f284d90082156c2b3853d0c6e019202cc0070076099416886e300b202ea025c5d123ad00e6003803b0072099c321804b056e1ecc172404b800e00ec7dc8038808f00748af4039800e00e4353803b008e0af404d4047800e00ec01c86a7008e0adc04d40478076001c93086e70096038419f4039800e00ec34386e704ca49843548641023e0b2c15b81b700be00e40238040823f001c01d92610dce012c08f4047893a011a08fc631067e0b3c070c7c9052201f202cc03b000e4984070805880cf0f1c1e6824280971b8c0034049a46e001a01dc049000e00ec13682cd246d012600386e700ce0b2c15b93cb00960122033c007007609b432181b2807700ec1668066817b040405e40678076001c16582c3056e1b9c09d904500974f2c124804a807700ec1678066823b3f8c793824f2085046e7ef903f049e3c82033c0670076001c37382bb058e04ec822811d1876046c523411d809617940838a52823713c427984eb186e30d42228c38817b041c7744067800e00ec37186e705760b3c03387c9082206542f28a77020e02f201dc03b0176001c371811d00ce4fac0be403b84ee00ec9e5405985163d9a01dc277000e1b8c37382bd00b23d9c7b68f8b1eae3e147c386530d0a18a40ff811b00761da4466403b8d6e22ac01d88970cd1046e62f811b1495016615e80070dce1b8c13b80e1023e05040a19029215a3f9c02c8629007610c20a1c2770286408c7f0904121420164342862908621e4c0f041438986050c63b85dd08d631bc2778c6c8287130c3ca879d09e617e445588970f5e19bc93790248283294c3cd8a56823f09dc62f8a4b0236408c7f090412142016431484310f22429434281e0823713c42758c590e9e316a070c2bd000e1b9c37187c901c2130c1488067023a1794562817d08d61b62070d029215a07fc7f3404381c2010a05ac6010c0602d40f94119841e0c64300927e81f736441938b3481cf115c08c888281c3038479280f71f09038608280ff1dd103665298a550f2e295a063caab00ea373a035c06b1dd203f472f40bd85063c1a055c1d312b2180c8c440a58212397a04fc5d10a05007e1e8801e81170ff4746927c8093408c8208279214900561a18066800f022c003820f01b1001e04580070ba22b240078337051a005416782cb058e0c040fb813b0a72168c2d384bb00921bac2899281066e071427680a5051e039c03e828706ae08b401ec30502250056045800f066e0a3400385d1017a027c370803d058604ec29c85a70c6208440f2815b002a156c2b5856701564402024c5d1030a13142d78166807b001c2e88ac90116003c19b828d017a027c28d80a50a261b8416881cb119a017c18984ab007a0124972403d822600f41828217252a20dc0f781f106ee05bc1b680130c020b5a052c0630fa1027e1468ac909761bbc29c82a10cba0714161800d03e1022e04580a504c2001c2e8809f0a72013c25e40a58116001c05282cb058e08fc18940a58116001c2e88ac9001e027c05286e10a36031c9e540d983d2001a063c22504ed029625c804f8c92013c8ae82c30e15027e00385d105660adc11f84bd0b660362045c0070ba2003c19b809f059e0b2c15d82c7027614e41b184bb0dc21bac07088d501ce022c99081df0481027e00385d1013e144c878409f801e001c19b809f017a174406386e10a360294161813b06c64f2c070c141243a22e2052c00f05a2072c05288cc818f174487840bd837e174495786eb0db612ec25c85b1090e14e416180c7227a02f431840c78c76038204fc00f066e001c15b82bd0526027c37785130176029608e814300cd027e2e886eb21e10196049806509e613a41908e290f32377a032c0651b8e13ac6e54081869a075a033c38f014a41a40fd8fe280cb1b043ce87991c1d011e84d9021050a3e0a021cebd1cbe03ec737404186aa408a01ec239215a3e1c143908c800f01940338065001e001c36d86e1007a0ff410782ad12b60104850803121463c947c2811b2129010623b8081008209ec84b84591d75010623b8042807b019400780070db61b8401e81f90436086416182cd056e04ec02090a10062428c8118f2520ce015c31182570e6e10c482081e3247e08747c24041859a0b0c10d86db0dc20102021c08102b209ea020c043008100f6032800f000e1b6c370828104960984164803d008e027c85090a32082408c0638749214d031e32786830c461cc43aa90f5113e228445a889705fe199c7c2844f06dd027e04f895b0101027e0db86cb013e024a040c0c70102426204fc3df09d6374c3ce8e188103031c04040418c62024c3658370807b256c23b8041119a1b2c04f90a10062428c8208f25212a189c22b80c7014200f204fc11f212e426479190211d76188c019809e8083010413a4281827a019208fc15918d1010623b8041023e09ee6e28dfd0f36380208fc159023e42820acc45308aa3afa08fc031040a408a032c00f000e047c16582c705760cdc3468245003a49dc163813b066e4964147868d0576) (ReplayFast.packedGroup 6 0x82c01c82d100aa116401986f11ec20a5407f882915722adc06492d3147501563d2800300720b4437686e903860a54414820b1fda3d6c96980fd031a29043328a3a80671e94001803905a209cc1058205002a1bb42f18459105200cc7a8829525a64f6c890403380aa03fc2618ab9156e13e406480d110b5005600186ed0dd21b943cf87a50f120df401980150e5e145411f812908ee017401d806500b2318c6308c6518ba315c2bf80678b86165a02cc0c700ea37246e880591b9901960328e4118ae116422b90c480cb01d4106806280bb08fc23b85150e5e04a42f1837d01ea0af4029806500ba019c7cb827f050a414c0ec903080cf08fc39780671f423e947ca862b06e9019e11f827f050a0a1c03381d90b520d7c8174067a0ae00dc8274065841a018c332807716b2163438640639b9237446e68dcf00bf170c3828575257d01766878d131a22342c02cc5c300af15d42cb405398c230cc63281350d662e442868c5a802b00e43d286df0dca1ba437680030066324c00a82d0809343347fb81c304a20a3482940419eba3e840fe82511ed20a347b94015802a010402980491dda09747d04053a19a097479c404981fe2a0a020cf5d1fee3bf47ff84c301fe127c5528ed115450056139864d00a6292c0248015051a0164314804100ae3e6412e8eea80af1164082866b1dc6224c02b87088083292c631804101ee3cec784869b0886316422792970171016602c8f5b020a3b8202cc04101ee3bea024c049049e094477780411e75014e10582050092014c0208f53051a3d42029cfc9051a070a024c04900823b8412b8f5e80933bec12b8ff8808303fc2618459154a04dc550403d98c631846328c5d1c82134c2e18fbc806700cc01cc6ed0229003e0078251049e3d1a019c0030dda1ba436f879f0f4a1e241be80330e5e145411f812908ee00ec01c803c8077292c5548aab155a2a2c550871f0e8615cc2e1838c80671e9400182d119261bb437486e50dbe1e7c3c48033007600f60848f9a80771e243d2879f0dbe1b9437486ed19260b44067803394962aa45558aad0de2134c38f828d11c621e401990d7200200d6128905880670834105866522c2401c5508a8b0d3611dc2178aa28023417478a825d1f99003e80382571e01000e37686e90dca1b7c3cf87a50bc6092c15982c904c609ac0078003002200e4525803520b2082c7e64017838e2a2a008cfa31f363bc47b081050416292a001c24b0bc6000c008827f186629cc07f80f71df6082c79c4011802229cc13c8016802300447cb81051dd9004634281b90c9a00ec7cc8eeb1eb6188c01980a1041615042d283e712a2318c632925d04fa1f9438f8743117601bc45a80110bfe238411882d30dfe14a201dc459020a3b84105862900f6169200bc5db14962aa45398aad0d662a9409b84db154215642b485670abe19940348f68801f09ac13182c90566092c37686e90dca1b7c2f1800f006a41647e6820b002d00d601d80a3007200d47fd90cf02223cf201ac055007a3c047a18035041611643de85a4807b028c01983170f8e1ed4430803d21ae4004317849f0d061a8201ec459022213ec24f900680773e8c7cd8ef11ec202840828110801f1bb437486e50dbe178c001800f00aa08f43ff8ccb007603fc07b8f3b1df63ce41058352807708f440187cb014609fc2ea80cd09824f6c0d080ca801f1bb437486e50dbe1e7c2f1803b007a01047708eed041611645238a590d66003a020c033014202cc3e187c719961ed443080411f423d74317849f251101062d284591ebe127c27d403d9dd63d6c7cb80a1022100ee37486e5007604147708eed1dde082c311864d0e2500ee37681031dd5000e00a80030076130c01e8ef51e22082c22c800e807b00cc18b87c710c213e427b8459093e415a01dcfc920a600ec78740039eea3dcc7b88ee5093e000a01cc0ff01ee3cf200bd05d1eee3c5482a80b71f99005600a8f0f01fe3b9200ac0f7020a3dc2007ca4d08d6293a003c00f000b001c00a8005052e005c086821507fa49fc93e866100821b9c01c82b10c6100e614b80f1045602a426a4017802a001414b82c1000e005c02086d700724a2c05d803d0c6100e600386e700820b3401c8092807b00f41d24041800a001c00a829700c60b3c36b86e705960b1c38d928b0c02182c33086a90e2a03c4077814f079e04aa00bc015000e09b41079236800b005400380410136005c02e821507fa088c93e927b000a0b4413280bb279618c402f80f3074a08241828966800b005c00a809b042a49f4002800704460174020808b0dce0b1c029806703a20124047405380ba085493d927d07fa0b4409d898f208a014c208833b0612046c0cd876b0bca470a029c0bd0276087c032829c80870cec0474017800e1b9c02180070082026c02980150dc6016403e83a501b2024c1638e8d0822005c089407d80fa1b9c02140538082001c37382cb00a5026e00a81bd053223dc15d809b00ba08540fa863081370aec02080070dce014e021809280930cec20e4041859a00540038059059e0b2437182bd0276012404d93cb0176014c05a804080a70474029805f00ca093c1058f6d07ca059493e83050235026e167863080bf017c7f3406581e6259c106820907ca04644c7805f9eae09fc7e240598dae001a01dc09d0221)) (q (ReplayFast.packedGroup 6 0xf201cc37d27b6071c02a839900a620a401c82c31ac60df41cc805300920df41cb92f30c0a09a41a280631a7e373c0398eb480c722ec3a188e1058a01946ad404995560124545405396ba2d6c5aa80498e8622ec11d806480031bb49ed80350f3e1e943c4837d00020b3446f88af1336071c09a856f17222ff45fa804900cd00062e586ed27b6000c36f800101e2071c2f582ed0ab2155c26a80eb0b66446201dcbfd00f2376a01cc98d007100de4f38ae280031bb401a86df0f3e1e943c4837d056e00dc0e38829131a00ec000819f17de13a42778bf1259a2fca01cc34b087e4bcc3028eb4806f0adc37693db006a1e7c3d2878906fa2d745ad8af90e3e1d0c0e3882900922d544cb8ea50b861eda01ac0030dbe1bb437486e50f3e1e943c485db27b6172c01a8037105205bc02a85eb0536155401c82cd05921434069817f02ce14541a580530d8a1af46148c81198a38fc03b8eb280a72c5436286bc80734f6c01c8ad503562e2201cc03700aa0a6c1cc81c702de20a42e593db06fa00e402982c302fe1b148e088130246102c0778831259a06ac3388ac1281a2a2a029c37d00aa0a6c01c80530b9617ac2b781c705a207e403181ab063e0a6c53c8903120229ac5458a970b860f6c54e88b902aa055c114853b1d3e3a7438187070d621aba031c29b06fa02fc0298399081606ac41882c5105e0b84356874314f229ac2398b21158e4b34560405383562b4a01cd3db166d00de9ed803700ba0b341648039171206846134039807206845ec403992be0df45928b8715de2c5401c86c5081500e63a1882f10620b8416292cf16422dd404f8b6c806f0af402e40358b961bb49ed80030dca1b7c3cf87a50f12176c1be806f006a05bc02a81c70bd60e642aa8037059a0b24069817f02ce048c28a834b00a600e4031832d08161af4418940919c1018e5808b1906561af201ccc9f00722e2a029c37d00a6152c45d88e908c6102c195832d15f5014e64f8b3900730cb435e40378b9617ac2ac93db1052071c7528055017e0df401b803900a606ac5b48b7f00c61c142e188d111b21ab437c85050a6e35f421384ff096a11fc5bb406387322dfc382830d0f5a2d341ed8b4480a70e645188a8b065a1c1420587ad10622a6416283db061a2a7a01ccad703562e2a01bd3db1052071c752805507320df401b80390a9606ac5994039a7b6071c02a839910523a9401b81ab167100de1be8a8b0a9628bc196840b106621e49f99128806b01bc37693db00061ba437286df0f3e00dc16682c301e20b5409b8035259206940d58069038e4b344e18ae7135e10e434d90c2806f01bc37693db00061ba43cf87a50f120df4031805311be071c09a803915e63014195803700ee4e0475740538bc603c4168813704de35f403c8b9d00a62912031d3db06fa1c7c03188df115e4ddc0e3856f00720cac01b873d1196118c20583ab15ba2f143c38bbe80c74f6c0788137006a018c0d2805390a2014a037c6ed27b6000c3cf878905360adc15e8055006a01a403781a503562bca037d3db06fa018c0d281ab038e20a47528aeb15ca170c332859680d306ac96a40558b9620642ae85ea806b4f6c1be81c700a900ce52181a1145d000e37686df0f3e1e943c48003059a0adc019803480cb170c9a64035a7b6016401a8aa917f2067c5ac403580b24f6c541803516ba067c5fe4035a7b60164541871f105200d44de8065033e2fec5f7801517e61d0c0a2406596b62c745a78b530e8623aa02cc5cb116617aa019c003056e0b3437686df0f3e0df49ed85cb0066071c01a85eb0aba216402e8055021203f40d581a51f362ba456e86b315e500ce2e586ed27b6000c15b82cd0dbe1e7c1be81c7006a17ac2ae885900ba01540d581a515d22b7442b8af280071bb4374879f0f4a000c01985cb27b604541be81c7105217ac2ae885900ba015402c80638356069456c405d80ba06ac0d28aee80bb28b40d08a4080b30df4029800100aa04040d581a51cea1994572405592f62a2c0d08a450f0e290a029c32b05a20e4c1a583f11d5e3aa433283a8806b00d426d40338f4a1bb408a803314964f6c57c85cb0bd6157442c819f172100ce37687890f4a1e7c36f86e9000604541be88290b964f6c0e385eb007615642ae84db10b200cc00080590092014c02a405980b239d2019c9bd1cee39d4024803280b3071c080803a80ab2aa46e684ef1bad014e3a793390b1a01246e684e91bc101263328063065e2d3a01ec053007900e609a8b8d17362e744798b96806f04d43328ae5180a300c3c38bfe806b13642ac859f0bd500ce2f38d0e802b2fcc5fe86b31775000e37686e90dca1b7c3cf87a500060054019872f022a015411f84770a2a4f6c024803706560d2c01a403786fa4f6c024812914a2172c2f585590aba136c42c803700723e747a785351f250126024807100ea2d92024cab700ee28b201cc6650f9a00e4038885101862d7a01cc97b0f0e2ae201bc459224100d683d90811efe41fc01b90748067005400186ed0dd21b9436f87a5006600e402a803505a101064f28a16806b172c9ed88290bd6156426d84050092010407f817b09861bc486b9001051a00d2019c0150dda00cc08a80559052172c9ed85eb0aba216402a81a510a1015652b8a55019228ca019c01500061bb437486df0f4a) (q (ReplayFast.packedGroup 6 0xe441ca85c5242236fc67088f90d36460c3b2809d1c49002e005806700a600ec00080470e0a172c41583950bde04ec26f80b10d3612a46b8404780ce366a005c06700a603d400085e300162dfc71885cb105601e49088e0b0c0a307403980471dbd002e03380530076366c382839500163282033c03b01ea00dc00080670f16022c5be85cb1056443c1ca93bb1c12157409d807301b2067c08a408b80ce1e2c045819f1671022e01d878b01160414578408b80a600ec1ca813b01620004887855d1056172c2ba80d918064eec039809b1825019e029803b0002178c1be808b221e0e5403c855d00ce024c46882e111760e6440c8bd4812717143a193330ec21a6c39d40678002443c2ae80f500ce2b2a045c0530bc601e402985c1007600041be808b0e86017c38280130ec2234446c82e10df222ec28283991056443c2ae815510322b92045c001221e15745ed806787862064088810e801700dc00080b10015018e285861080a700dc01d80f5020a46ca005c69b1e9a3d2c38b800a8077000488e8001246a019c01b803b1bd200044158dcd16b215dc03985cb0146460c6f0403b80ce2cac01d8067000248d401b80630002172c23e858300a61e2c6f68dd10a0a01cc214886910920d748c18de480a700dc03180010b9611f42c1805300e6022c07c91830125022e6f580010b96026c8c18de280c735f43c58dd88077000491a8067011600dc00085e306fa20ac031803b1bf202846f6406380c6019c0458387006e0df46b0809f1799022e01b8d5680cf019c03ec1ab166d019e03181ab1676000491a803700fa2ce2031c0370002018c91a808b1bae0e4c308882b1bea324c26f8dcd0d3602c4033408b800248d40318037072618444158c9325e6137c0458b5116b62d545a7811981621d72045c0010b96018c91a92f30c0a0e4c6498175006e20ac379819f0116355c058869b179a09a424b8345024d022e07a8dd91bd6373c5fd80730852011c7674067a5e612a46f4406381ea06ac59b806316722cec0009235006e20ac38f806704d22cbc9bf808a821f0e6483941058002443c2ae80d982de103c0cb407b96ce2d9459f8b470f522d82031c06317121e645c540638f261e3c5c340558e0a170c8b083152425014e6e78e150f26384a01bc00122dd00ce000923480271e2c438400180f6018c1be8001083200cc00983d90f12178c01b8b5900aa0e643cf878926aa014a049cdeb1b9e378c36a8dd880f7213c03180130066106400087890bc601dc01b4063802600cc20c806324aa2caa031c01300661064000878906fa1e7c28b93db16b22d6c5ae80632632024c08c8b5480c7043c57140138f3e004c08288df006610643c485e306fa148c0e3806301b201ec079c0791abd018e0828523038e03cc019841900021e241be80550732358c0318d5e80f700ec03d8bf8812b04d46af4013820a146446f92050002221c009804502a6204c1668094820b00040a9807700661064082411986fa017c15b843e821f172c288804681e710640198d608027205408f85b300261a42036c0f3170d016e38e8048806700cc3cf805b0b1a20a408c93391afa01b46cd8d8f1b3203240428bed180a2644186406d80661e7c6cc800100da00cc3cf805b105204649ed85230a16163499c8d7d0726043c0648bdd010a016a087ce391c2a38c456b8e2d021e327a03bc5cb0235016e3cf803308321e2402d807717ba04d40d08b8880ef016c08e879f006601dc064805c823b00cc3cf8d9a80b34bdc1f84033823a00cc02c852327b62f640d08b36816702cc5b6411f902a16cc41380190d21016608e80590001047608e8033011d0476042811d0066017208ec5cb0002046e414804682334f6c2c685cb00024c0c747888508d2145c4584033909e00ca08aca431836300c6058c13021f15d4058809a80671e2420c8033026a043c1be89710a4622bc0e3856f0eb244a446082e117b6017c45d83ab057a2efa019c10f00ce00ca089c2c9072d043e042805b9052172c000804700b3148c0868058808f05bc0238023044d011e0b78227008e004c010805b046501569c1810f00a9044669f8b388207040c5ad4109965604169af8bcc8207067c5fd40f795be01e459740f395e201e45b740ef892e439a070d2f30c0a3ad40818f1c80232cac0cf8bcc801f003c008403b807637da06ccdd7026a2fc2068c74706b5033e8b68b36819b49648ff40cb83422f42063cadf01922cda05dc1ab167502e65328435146901c60d08070816f06ac58d40b5965e06ac5434049809206840d28a1c8167068460440a982de1d341f1890b06d2116c9c140a181423742052c6f90a09028e6eb8dcd1bd2026c07c86d481431c142828671053e230c46b886500ca368c134935280f704d44cd8bef17ea2fc43a1807a813f018c979839927ae34cc193916b0d9236c42e08db2813b1fdc1a8409b8b822152049cb1d0782014a047d3f7151d022e59992d7165901f65978b3325b22ca203dc99100c901de579807183562912037c4411af9019e0648049946e00f60d58ade807306ac574403380d200ca01ac1a11485000e2ba87050b8614ea000c7a5006a357c01a80030dda1b943cf87a50f12176c1be93db0b9600040b78055038e17ac1cc829b0aaa014c01c82cd0592034c0bf8c9302ce0d2c28a86bd065e) (ReplayFast.packedGroup 6 0x3660ba8bad125e2ea4498839f175502e616780a1001a04ec647872303ae32dc53081a7174a042465d809d114e07942788cb901b243fc35580bf0ee6239431980b903c5079600685710276079464f41098e4600342b885bb027613ac0f983bd021107ce00681a7174a17c40f1c1ad1611075e00685bb0ae2323c391813b0766480c0eb84eb14b9075e52e800d034e06b40eb8bad010a2c3a0ebc00d0b7615c4391813b0766480c27881ad034e02840f181d71929078e5d580851619075e00685bb0ae21c8c09d83b3240604040d681a70e9623943198b05088a1aac3528433017230a49c48b9e817317c421981e281430b3c00680a103e6028405c81f5001902860eb80b907ee00342b885bb027605bc18181ff14322c1c27985d310fe21e439a80a083ff00340fcc1ad14b907d67258ada83e7068c72241d7859e02e433f800c81730b3c05c81d19116003205cc0b9010a06461678a3481732e8400685bb027615c427985d310f60b840b78303258a17c405c8ca30e6632ba05cc13b1326327a006c13b1936327c0eb8191193a074438285c303ea048c006871f0a3a1994050400d993632740e88c9f03ea048c3fa8869109207cc05c81d71926064400685cb265a4f849dd8b1919aa223c66d41f5814a326a0f9cc9b032215cc2bf85811932076458a40b99936075c64985cb0bea07cc64d85cb000204ec18080b883e7326c0eb93e11925075e64d81d703e607d4535852327b616420fac1a503e7075c5d981d31935075e00681d7065a07cc0fa8cbf034205d464d81d1001a172c64f800102762edc134818121da32ca0fac1f303ae326c0e8800d0b96327c00081a1061a2edc46c816f0df24d940c041f383ae0cb464d8c9f03a21e1c1fd85ec83af075c64d81f18b96000490e41d79936327c0e88705001a04ec0c881f10b1a4ce40eb8d7d197e14143f88a2883af32440eb8c9e83e3003464d8c9f16322c240ebc3a10702075a006cc9b0f3e00320f4c0011cc5003664d871d160a07a464d8c930e3a327c000813b246a117c39d8605284242ec1a2800d0d8d07a664d871d027647943d18c9d17422c1403c8c97033e477c52e40d18772034444e41e58b7e4c2a0f1d3891851078636587a683af327c2a581d1993207440eb41df85ee0f120ebcc9903ae071c0ef851914b9077e0eb85e3027602e446e81351741075e000930903ae4cfc56d81d18b8e07420ebc1d7266a324a0ecc0012611075e0648c9e83a7172c0e8c001060101ee2e580010bf501de03b807a83974f540e5900b04aa3f420e5c24d04b6417a0e1c1c3118e464c42241c59cce3c0c1058f44837306dc770825f1ebd06de12d82591ddd06ce44683108337403486d825d1e99027e04f917a832f0b9c547419582ea0de208fc11f1b2506361978325164d04ae095875882f7069c5e44143828636420bcc1a717b5059e5e4832517b105963068d9082b71c142634159a00a420c1038edc82af16f42dd8d7482ab069c5474149834e364a0a1ca0717ad05060a081ad0282068c51b4141a3522b7a09bc1a7152104ae0d393f28253069c5e54127834e2e3a08fcd910f16365208ec71f0f1645e208dc2fb077a0ba476a41158b9e45f2088c79717b1043e192916082131acc8dd4105882641c207bc5e9152503be9d0923081ab143c986856902920352074c2eb103903361f180cc81c31acc2a740d9997632e42228cb6819b242c066915681971704230406981ea01a205ad0bd092d02a69bf80ee80bf1e2c02f40038f16000a052c00102f9028e30e863e814319f461440058f12001204fc6a726e5027636780e8813705e481c40999e2e09747e840938d66192c929408f8e861e3498d805e806705ac019408d864e0154545407d87d638f404c4067876205ac0608067260100ee46c84f3231d00de3d0808c80670ed4980400b8d363d22004c19f011d0006004800b271e1814000910f0ab647941ca80370bc64d4422e886f01e200cc64f813b19021cec05c8fa901822202019c0090002002c22e9351271e47941c8882b006e178c0198a8715222a2c51b8a8f150a2a0401d8a888067002c00480010c22137c9c7882b223a01f4058803316721a6c047cb37165a4ca4599403380fa002c22e800923ca00049c7882b006e067c058803280fb002c9a8800923ca000488e8037236501ee1a280ef0d7901de1a2937f0d7900ce5ec8bd517a62f3c2b685830b8201cc1574009800200cc41a800880bb447402e40098002002c88e80370bc600241a28077021246148d9919d26fe1e6430280790eb2422203bc001223a00dc00580090b9611f40b780a900ee1bcc047809b00f601f4547407b868a024c03d409b868a2a0c07780e0812742f40498b39164e2ca42648b328127024c21488ee81271814755907700e64fca03dca851aaa06ac03d408f816a355a004d11d0bc600240498109011e026c59c879901ed026e04d80790f32461a04dc0491799024e6ab808b81962cba033c7fb031d00ee01d807880a706ac5724047a476056a005c001106a002c547800b0002011c41a8a910f162a4a023c001246a20ac88e800b006e0df441a93f315162a4c54385c11522017c00181cd02aa23640528a228077120427084a28017000491a8001223a002c01d80f5020a4612005c001223a014c01d800106fa019c0058e310b96))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc0218e94813b20fc9be809d048103b61c1903681bb06bc56f40d7a49a42c2051c005212501be0378d988123002c00081e902fa04c48844063859e35840428bdb07b206a46c9402f87260032016c2b9152202145ed8001029100a63a39303058e00341c1878b1176238416280651a720c9415a8c4680470b1c0068fdd020a093481e401b86362e3c3318163179d002e00d8023001610847478f33005219144eb402980161084747801b07da002c2108e8f0036008c464401b8232008c00d800b0122108474792bd1e6615749868186804700a400d800b1e66008c08c81768053002c2108e8f122e008c00592bd0aba002c2108e8f0bc6068c0848091261a24da011c00b257a15742e786150c3204541a787532725006e00d8a0f0f1200bc00d800b01221084212842301da282c68289071d1e218a00dc7890122006c21286150c3200b430e84230052181c01180630f2e035c9e780ed058e00346828d9f0c3e23fc4fa86a9264202c434d89c72532028a06bcf330015018e03182c7001a1e24048801b084a185430c802d0c3a108c0148607004600bc504878d142634146cf861f120a27dc354932101621a6c94c89c901473c4c11482bb0545018e0058f33279d002e048800b0a16184400580910a161b7c45e402f80c60242005c091084a002c9e780d7023200bc4ed89d913a62744382853f139e06d419c87a70d560642017c02f0546035c048842301be028c4ab402f80164f3c06b802f024204ec06e8898805f048408c80d7012200bc064893d0362151c47e402f81ae04842bd811700164f3c0488425033622f4490833909be174c43d82e103a200bc0ea870525d5075600593cf01ae045c2bd88bd09be174c43f887910fa0b14514934f03aa14fc4e283dd136d07564e083dd136500be06b800b279e006c0168029004600bc408853f13dd07461d588ba8337048406b800b01221aac0f086cb019206443828811127e0b8c4c289128323046406b800b279e1864303871101221084865819121aa0b8c283848c8323108400593cf0c32181c38890cb093a3d3209dc1b1120d0376048801b005a00a401180dd026a2512090c0d7085a024444c80dd11b5045e2dd85bf1405035e08c800b279e27fc50480d70c32181c38889f5024204ec08b80910842432c24d842921aa141c4f4413b80164f3c30c86070e22436c08bc7a70dda14b2005c117001604ec84e898502ed04ee08c800b11fe04ec50480d7058e003430c86070e2218544fa86a9269504ee50582c7001a1a6c08c89f4801726ac08b82c7001a186430387110122006c30a8423059e002c6cf87a10d520b2c0ea93ff0335002e163800d0c32181c38880910036109430a800b0672141c08c86a9027627dc6ba86df05961c140ea819a8017046400582c7001a185430386a903a2108450089f7032224120e8c1d115161f6447e41d1a56216fc27985d310fa0b140e88d7513f61c1445692bb094d0746163800d27fe2132005c2c7001a186430387110c2a23ec4f5840102321aa44f180b1001504ee21088bd0dbe188208cc0910842109428085d1096d045e163800d0c32181c388809108421094211811903a2283c50180ed0f2204ec68281b513f2241c4f680b10852045c79841d1858e00340488421084a185421186070f2e1e345008a131a0a06d46cf890513d627dc354819181623b6a08cc091084a108c50489ff1416035c0768d05036a367c29688ff13d227d426f8118830f05dc0c381351149061e94e894282ef282419a8940827702442118d9f142904ce1e4921a82431b9c36b88bc822f1bac2964109a06a23b43d5890c81c7001479740a1880e001201fc271109600360068a5d01420b3c649400d8142324c01f8ca1001a069c0d68ba123ce2c1206cc1872831027629591c0810f05bc8ee809102ed00fe084803f001a0284649809d1932038c04381a3081e0362084c00d03f2021a071c09d19324eac2e7816f05ee06044c28953025d03665d0895512a61fe201fc00d0bc600fc3e740b98af64ab2043cb05007f0284649809d19320034090803f034e2e8201fc0a11926027464c921f0bfa02e47218a5d0142324c04e8c9902663a3c09d8087185208fc4a98133010e3a3c21093030b12173c0b8811728320b641998187082e103401f8eca8173027464c80a1192604845d040a18b26003204ec00d013a324c05081af160902860428ba1013a324c0d4800c813b028464a809d01b21d8c0e880b881b302e400681a3160902e604e83c317410276167809d10f60b84647813b01b202e404e887f10f221ec1708c8f0e4604ec64f8993173e0ad4614810f176502e664f80b9258a027443d82e1191e04ec4c980e305762c0a071cc8f013a21fc43c800d112217dc00640d98a86327a04ec0b9092a003409d80d9035a068c05c839102ea15c41678a3514ca47e41e493831046299c04e80e301d1036609d800d0ece02e405080d902124b140c880a1017204ec006876701b2075c1678a6283af323c1df80b9092a028405c813b001a1d9c06c81d7059e29920ebc109014202e409d800d0ece03642b8882303ae0b3c53341d7991e02e41c88533086630a40eb8a6b064a17b464f41d7a7221422084c0a1017204ec006876701b20b3c50c40d982ea00340d384f109d603649628911121e2c2c586839f161d) (ReplayFast.packedGroup 6 0x442097c0d30f3a0df459483a106b21a22069c79d07ee0cb4088816f010a02a40a781b1143a09a44008819261a06745948b3b0732034a088c1a9003504360d7810c821f0b843a391fd0e9633cc9658d32821b06b454141098ae215f459940d3810a1d1c0d78b1b16624f7c0078b2e815f0e446b08d33010a16ec1be80af15062034679899311c20b14999869b001e355a057c1ad165502b60d7808507ee00041be8b2705be4ecc47082c52666003c2a64051835e2ce2026c085035e2cea01dc1af1439006e00980af03d2006c0568bcd00022f5c5ed837d17b2031c01d862517b900ee2df871f039e0ffc404401380022f5c040804d17ba2f6c00d800117ae0e445e58745007616fc1be85fd0676051c1678bd5146e15c45ec806500262364091830f02c240642c784f3179d013600d8037009900ee5ed800102222f5a00dc00117ae006c56f803b035e2f3201dc04d003700045eb923300022f5c1be80d3059e2f6c51b85bf07222f2c028801b26064d8c37e8bcf242615e401d401b81a62f6c0008bd7059e28dc1c88bcb0e8a16fc5e4837d17aa15c45ec8759057e019409188d911ae0c3c37c88790ece0d9c91387c50f6e043c27984270035039e37e93030255034e0008019276a034c0b8805081a72f545e68bc901a605d45ed8051102a0b340918b8f063a474c5ec40d383d202be1198bcd000207d4973405180a202ba063c6fd26061d62057c1f5000208cc9da405180a20e44057405197a2077c5e68bc900022f5c1be8bd90f3a25bc5ed81e900a20e240ba846f17a902be5e5800117ae2f442de8bdb17b215ec3cb931111b20c3c2e984f1240102b6000808117ad0266193907280a3000404c8797028201444b040999ac22f6c3ce81350e550206026804500ef0424028c1af018d01360008650808b2cac0d18bcc8043006400585cf02de05fc0108193029e157417b812f08de003c06a85e103ea06cc15e82cf008a02b4247807703ce07ca022c52b015e0d8410e400f82de0bdc00c85e10a36174440a800f038204bc0698489015e14ac1b292d0804f00042248d92801f00640e5816f102a470428d849305ee000407a82bd059e07d41668225001e009c11886e30dae07a44938269068207bc0408045009a0142040c019039607a41348341124e05bc40a82252382124c00085e101ea06fc09c81d106c214c408684ad00a302040a48099087e421c78f901d207a3adc83c8050810311dc46680811d06070c4bf84531cc239fc1278e98813305240ac809901ce399c744824f1d4102668288f37049e3fd2013c00f02de20540fa82cd044a0b3c15e80190ba2146c00086f5004e08540df809903d20f8c318400f82de20540fa82cd044a0b3c15e80190ba2146c06a86e50dbe1bd40138215037e003c0f4816f102a089400c81cb07c609a41a086bd029605340de89951ac506f60d788d315e90536000814d1ab9033612580cc813b092c04e409f849606f2006c09f001906ce12581b282bb092c0ae4233858e003204dc24b013503a612580e8808f092c02340ab849602aa0fbc24b03ed04f6125813c80c3092c030423184960b92116c919001908ae125885e844f092c15341ed849607b20ccc24b0331089612585148447092c9f6421f84962aca10ec24b26f9085e12593a4842b092c29c4211a27e0032106c24b1041082e1259140840f092c91d420584964962100c24b246d07fe125886a83fb092c41f41fb84960b420fcc24b048107d6164800c83e7092c35441e984960e5a0f2c0052091078e1e5811e827704ec59441e182d603420efc69b17b5075e16393210d2e1afc12241c180320702005c00b0ff1036600580d883ab002c0ef41d1801608ca0e5c00b28350706005910282e3002c0b8412f801604ba0dfc00b0fd105a60059108813305a488a8251013106f60be8821054906ee240854508521a6c467415b8b86056a0cdc25f1fb23eec1008e848323096c0c88eb103f63a420c8c20703fa406a0c3c18704b639941038f1a830f395c77982011ded05de0bb82090fb905de7d982031fa90456194811504b6097c77d415982b205dc104820b1d6d05de3878fdc80870b1c021800c82db0e440008d4d1b2a0ee41d98bd7078634ea0b1c0010ac505267a29005049e416a08fc0ef023d05060a091a082770e0c59c41318826103c163800d000a04640908237283d0486090824d137d04867f582531e05046608b8feb1e06097c8054117822e05b485b411784b609647a541159ff2096479d4109a3222ce2082c391060d03ae0008a81165206b46a6402b875e34ea013ccc10971008600582f705e604ba00cc0191316008401381a91269009e0108085035e2452010c9a100421c7401389150342074c49a40278032262a010c0191316268401081d3003224d44d28793026a381a010c0191342074c4a489dd034224ac88e8789142204d40d289088033008420c8021000226844d480eb0016185c0158021082a006401386090c36103c0e08983058e00340df8391130e474415d896281d71e5c4d240438826072a010c9a9059e0b1c0068027004223c415d89630086261c3ef83c70792260c49a80eb018204140ed82cb129904160df81bb037a3d947b3824d1ea1010e163800d0576258c0df81bb003206f40108383045240447e282cb129a076c0fd81fd1306)) (q (ReplayFast.packedGroup 6 0x35d498380031af1006e0e9801317a2004c00a8d750f12178c1d680b322aa17b400bc1a100d9005600981d303b2022a001c2e700060fe408e4013a7c2004c00a807b1505004e03d8015151e004c00d80150042145c0e9802b0342290c3c3801680570e1401a4013a3aa0fdc00a822f0042006c28b8ad515ae0cb41c2802b05b6071c0918a8b0e0a1fd48bc829f2316235c134801280574754038801b805607d494b93e1003600545178a2d03a625e2015d29700f647549f0801b002a145c5188a2f145a0e144d182db038e048c0018a8a8037005494b807b144100560e9801522de145c2e4880f0da64b3200ac517002a4f6c15b801a802b00ac00a851727b64f84081402b8a2e00549ed8068802b0084032851727b6006c8b787a501ea03c48ea8001001e014c017801515e62ff460a8bc700e60cb4062802c802b1e2401780f501e21d0c38f8015070a00e42748f8500561b94039818b043600c200ac0f5137a00540a28bf2805f113c07a80c9137a00ba029c06500aa032402a851727b620a4029405580ce03d400780650a2e4f6c00d916f0f4a03c400089bd00fa2fbc33d805480fb145c9ed87a523aa20a4017c19f005d019e032851727b645bc3d280f523aa0e144de882925ea00ba032c51727b6033a02acf6d1f0e1b7c3728f8b1f121a641288f570436083c02a84831ecd015673782551cd500ee33d821b009e11da017cb5d163a2d4c5a7878b0e861c7c475402d805a00bc7b58e6d049a086c7aa402f84320884734824d1cd500b673782211ef100ae34584a515b9006e9f0834b27c2074c99c807b0b16161402486dd0c0a025c979801b1d69009e25d81fd1095008600081c90459006e4c689ca80272a2c00d92ef153d003e10a85c90a2e12ec11893390b1616143eb400b801600046c8800b0002003c5eb80131aba03246c9400f8002002c0098d5d010a2cd4007801f83562a3200dc5c30399003e0058013001e009c009800f0f122474089400f83ea003c42c9383002600040058d5d010a053c0a68d3b07320df4205882f05c207a4000800b002635741f18d9305be3652007c1f5001600040098d5d0042003c6bb808506fa036c67d801b1a7605341d1840b10620b146c9816321f1006e00580010026357406d8cfb017e03546c082691002353491e84cf1b2a1d1c04940138832000400d8013059e05041e191968027004c0058001072235340b6800b00020aec1658cfb003e00aa009c391081e006c00982330016000416782bb247a0504082904c80371064000800b003605b40428bd707220b3c5468013046600b415d8cfb247a030482682171f2100b6000800b003636540b6808517ae0e446a6816b059e2a34009823306fa36440a1889d01a2239c91e81eb079a34ec0c780bf018617746c0401b801600040428bd7072235341678a8d0466364c01b802c8027002c0008013003603940a9801300361e24119800b0002047c1eb839102de0f0c6a6807d1a76465c67d923d01f60ebc04d40138002002c1198d93023e0e446a682cf151a004c016cd3b00ce0aec67d40138312000401b81408017004c1c88013007600b400d80851656043400583e300aa0522005c013005a006c01d80851656043401780190caa002c2b58d5b00aa087c3c04055802600ec016801b005e35841348d630b3602ba016c013007600040c48391276a3584014cd5f0f2e04d2009c055002600b404282cf01d5004e0098029151e069c0d6801b010a2cda014c2cf00a9004e02a82cf0052006c0428013239e2ce2009c79700aa004c014801b07ae041404283c3046600640a3808100ca021c3d0922a81030f5c11981ad0b6e1e848e88b1a80cb1c841be808d143900a602a823306fa06248d481370b7e1e5c3a281a701ce1d84468881b00660aec538401380aa01940098029059e0262014c05500ca004c01481a7059e2a3a014c08f00520154032801301de0df4989808111c20b3c2fe82c5034e04ac2538a90811f0154032802d8222004a014c05500ca004c16780d300aa0b3c032801302aa015411980650026023c167809902d603bc1be9171111200a40168cfe8053015403280130466023c167809901de4c4c47082c502d60df48b888890e8e04e42df8761034e1bf4538802920e502660d38a92811f0204032c055059e02148d2808501d601541e19171010a08cc077801906fa469c03285950b7e057c444812e80cb015411983c3010a15ec0a380b5011e1d2c47082c507661d1c901806501322872032c4df06fa06b427584f316722cc45968065266612145998693282902d62de80b4828f483c59340b587661d2c90188e109e20b149888a90811f2a1c0d68b2e80ab00ec6a18147003600ec0428b2b1abe0df46b080551ac6023c6ad80210219015601d8d5f1ac21e5c0428b2b06fa04344008d33016a1c8402a81498042356a0a3c03b1abe051c3cb8d60828f00ec6af8189000204d49da413987620ee46a0412f810e33fa088c2cf01a7069c540403b80760442056c08500a100ee042803b035e2cda01dc1b1022204bc0568085007606bc59d80d300422cca069c08510022c9c3908b2901a61e741be8055167104be0568139003606bc042892d167502b63ce812f005e04e400d808504d201442df80ac8077021401d41398f3a0fdc0648135152104be0d7812f010a) (ReplayFast.packedGroup 6 0x28dc0e9801a803f02740be401b951a00045418003146e0aec007800b078629fc042801b1526287454880f702360b2c524401d878605bc119917d079204cc12380e8803705bc3d091e30305000e548800115060aec0008a830466000c54680130f4a2a1c2e2882b0dee2a1491a93f3151213840dd8a8a80070004541800b0bc6000c54987a1002a003c119800b15020e0c1da8229014607941158130802b1e840ba874d0796449c906837925b600940eb4003801e000454182330f1a0f040018a7f0346150c50e88e10a920b140198a81243e2a2c547823305ce1334091804b150d000e1e0878d00022a0c119800315020e0c11481e1151d000e2f1818900022a0c1198003150e1a6c0a08001150617f4545815b151d000e0008a8302ea178c0c4800b0ba2060409181410bfa065c545400187ee000c000800d8bc600d49da40018006000454683f7025a4ed2000c003001a004c00081d3152601bc3c4911d0175000e006801b1b3200545ec80011b22000c910401b8006006c00f801d0d29007e00a800d003d006e001801507ee1e7409a80dc8007006c0ba8015001a0fdc005801907b203648bd80270c6200e40a1813517aa2f440148bcf0112163c166870d0246000c5ed40298eb214fa013c00b003605d48bd83d9002a00341fb8631028606a45ec401b802a009c1ec801b00522f6200dc015001a009c00c800b07ee0f64318803901b2006c9bb923917aa2384162830d00c500e65ee897d1b31009e013800d167600540d08bdc804f00540008027002a01da014c1a91b21007e5ee800117ad006e00a800d1796354c00081a91a990056006800b003202140b781d50bae035400a801f0212055c026879500721d0c00d8d471a92138c2a787d50d6600a4698401b801a035400f804d00721d0c3ca800b003207542eb8157010a04240b783a1003606bc59884e327be1f54007819d164d006e042801a807302b400f402990e6003a00fc00d003e074c6ca401f802a002c2eb801903aa00046a68d891aee364c96c8d90802b00341fb81d30c620214134919707ee02a4005800d003e1e9c056801520e1007e042826907ee02a4406800b003207540068d951b2236241d385ed1b25003600f892d00720034020803a803f003401c8d91008200f459a832d001635346c980270702007c2e786050fc200a4837401f801a00e46c88041007a2cd41968d93004e002c00c801f100207548fa8d3b21da362200fc00d0072010401e801f166901060068039021500f601c800d010a00ee5eb8d9107ee25f49da4039a6a2074c02d4027966a06845eb400d87ee00340138035810a178c08693b2804f00342f192e6801b002c006808500a2009c06681f4804f06bc2f1800d010a002c00c81d5004e00d408480d516662ca4598882310fa0b141868b36805320048cb4027801a021400585d7003706bc597400d8bc6002c00c8029035206bc0508bd115be1744006809f0a362f6c90e801b059a009c1c28b8f0dc61b9426b40298bc6002c00c81a9035e2b7c06c802917a900d600580a0806300a4167802d005f35843cb8d5e805b0b3c2998d5f0c0a4bcc09a853f179a355440080d50a4202a48cb8d5909c641f2014c2cf005a35841678085005100b600581a9014202145ed85330926002c3ac86050a7e2f3c29081f5070a072485381b523f500a60148bcc801f003c538802d16360b3c6798085177200bc0d48cfa805f00b458d800f07b229c2016c03519f6003c538802d23b633ca016c03519f6074c0d08bb8803b0fdc19e400f801e08cc679803d001e08cc6798085016d003e0078cfb035a00c2007c1d31772178c0078cf719fa01e43c4911d0e51003e0078cf100722ee4016801c801f003c00ec01319f5003e0178cf306fe002c2f18005005e003c07a81fb003a1b9437381e521520484279803b19e90076005803f009e084c11184b90dda144c4a58cf4801f002c10a801d0ba2003c67d802f19e60104678820b04560dfc25d80050dda0462020c00f19f600e40168bb8801f003c00ec00b19ee007401c8175177200b47318cfa807b06945dc401d8162002c678820b0456007467d802f09e233cc08a837f0dda038a00ec1f902e60074115820b0b4e006404885cb013a061201cc085163600e467d938d035633ca01cc085163600d601781af19e500c60178b1b010a33cc0d48bb8805b00b4017c02f1772021458d82cf0cad00be0d382cf14e100b60d48cf280571e4405c40218f16015a00dc08300fe05a40c1401780c208ca00ac38503e900060008793002d0006000883503a6447400985e3002a01040d08a36802f000441a81d300b900560d28001223a074c01e400183e2074c42787890026006c29188df038e00041d683a112ba2b845f5894717ca1c7c19681248003006c00a8789000200842f18789002a01e429181c711be48e44708671002e300c60d830b0246029200bc5e30f12005403c8523038e4b645ea40018036148c45785590026071c00088df268e00543b483f7002e2fa46128c01183224cc1c0908b1e6a0fc406f8c10802f004c42787890bc6005c0008769002a213c00d852311be071c00993470056172c1fb838103422dec5b28f3508522dd402c908a805706845a540218bc601e45e5401b909e012200ac013002a006c1ec81d300422b0c60540218002))) (q (q (ReplayFast.packedGroup 5 0x1600d80010466000c0058119000a06e4060923317ad009e000841304660aec16580ab001608c4012c11f023100860db8ee08023006c008401f830e06440cd401b800208cc00585e1010a0aec0b7801b003e00041658009010a0d1c00580010576006c0078233000600840d68d3b247a353407d80ed1b2500860048347000208cc0058b3715ea2ca409d818d264d0076005923d1a9a364c1c181e480270594624400d841a05f2004c0010786000400e932d003a003400093e30026008499a80030f4a08cc07a8611233a137c34d80088027004c8d88002804300040098233000603d405891b2803b000c07a8141003a36446c9800d000208cc01b85fd023e36546c481430ba20aec0079153078223841738549024600cc8eb8d4c803b000c0d3800c8033069c0014011800603d40a0400d800200345eb93e3001a2f5c00087a5179e48d40088b8f000601d45ec8665001a2f5c0098bd109de2f543ac80ca801b0004006833b00410036010800104660aec007800d003a0f1c5e5822907a22f741cc80030bfa2f545ec85bb0d1200ac472810109e613c42758633179e2f445e992e30511003600082bb001e0044119800b003200341e383d108262b7c5e58bdd02ba2f641148791207a3f741058116803b0074010c00d15bd00760008011171e08cc001800b006e17f40ae841d17ba2f540af86e90dda1b945ed8bd9018e181400e90031ffa40247f48203020209547df8f6303da3f3a00ec2090042096c86c401980020044119800b001a2b7c01b85fd02ba10745ee8bd50dca2f6c5ec80c70c0a421402f825b1fb500461658000801b06b40014001800200346ab8013000200646ae400d8022007400180f50002074c0068d5c803b1e240018001179a069c07940118006000400c8d5d03a644740084019800603d40064003803200740008003005e3572001c0190f1220d40014019803a00046b08027003a000c000800b004a358c9a88d5d0032356c01892df1aad0066000801d000600946b193511aba002c00c81d500510096012800f003a000c0008743005a148c287851b1aba35640708d56805b00740008743006a35740168027004a003c00e80030002002c13480d50bae34cc6ac85991aad00d60138175003a000400580130422172c6ab869b038e06046af93571ab5009e012800f003a000c0008d43004e357429180131aae237c9a881c71ac235546b18d5f1ab64c142824027800200746a18027005b2f3404a8002805303640224027803a000c000800b003207542eb808501aa356c0848d571ab200b44118d63021e21ea012c2bd000500761678002803747e400e40038006) (ReplayFast.packedGroup 4 0x6c119800301ea002c011804310761b8c06b820904063f02003c00b001a00543728006801b0044000801b0012003415d83f480230004119800d07aa00143d0801d0006006c0088383025100460008233001a0f5400287a1003a000c00d8178801b005400082330016003400a800b0022005c37280a28023006c00480010576004200bc01500020b2c3728001057600540028009000208cc001800f0dce1b5c00b824d209a412c01090130bca247a010d27d25163a5c07f8f6e802f3f1c7f7827f04f23d649458fb4802b00140008233001600fc165813c8023003c0ee8bcb077634c2002c0010466002c00b82cb0022001400a81990576106c0238024802b0004119801705960aec055841b0022002c08c8015023d004600082cb0036000c00881271891004636b86e5000208cc343801105760aa2008c0012642000c0008233002e0b2c100801100161b9c371811f278e0c8c08381c4802f0014000823305760b2c055800301ea002c20e86e50dbe1bb408a80170202041c01080bc800b000411982bb059602ac007801b0012000c20980050552085c103820b043a0fd4098877f0372159c06080c5275e2f4a002c36b00020f2c209823305760b2c055800903ee0854007801b001645ec01380a7000a1b9c36b84d9023e050c00c91fb108d)) (q (ReplayFast.packedGroup 3 0x4415d8009059607dc0ff841100d606e400f80f901fa310472c8e5b05ea3972008c001000a1e940a8400d818203145e94007800a000400580090f4a0b2c88e8347083900160038005001600341b980110df60652008c00b000e001400683730012210c72a8000801b0004165801b0466000c07a8411001a05740a0400d8002104c208800707960b2c15d8009001a0044949811f0036000c07a815910750046002800b00021044119800301ea006c20982cb107600447828009002600640b3400d800e000415d8009059649f40f1800c8023000415d800f0596006c0048003123e076c0bd400d8002104c20882cb000a) (q (ReplayFast.packedGroup 2 0xe000800527c6001c3d280090466000c07a800b05760b2c208800f0022025c9e4927d0b1a4f4409f82350dd600fc46a81f9079220ec00680f1037205da008c001000a1e94005801102a200fa008c0010006001400382bb046603d410a8011040a029c11383c90aca142c0784011801600041198003000e) (ReplayFast.packedGroup 0 0x10466000c165800b0279)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31553 : (runProg 6 (evenMask 217) (s31553,get4 s31553 0) p31553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h88 h90 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,Z7480,(R u1 Z3 1)⟩,⟨Z997,(R Z4684 u124 124),Z997,Z997⟩,⟨Z1632,(R Z5282 u124 124),Z1632,Z1632⟩,⟨(R u113 Z2506 113),(R Z5794 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3761,Z7760,Z176⟩,⟨Z1165,(R (R Z4827 u26 26) u90 90),Z1165,Z1165⟩,⟨(R u45 Z1892 45),(R (R Z5418 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z6787,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4037 u124 124),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1389,Z4951,Z1389,Z1389⟩,⟨(R u120 Z2078 120),(R (R Z5520 u26 26) u90 90),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2949,(R Z6943 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4420,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1523,(R Z5048 u124 124),Z1523,Z1523⟩,⟨(R u43 Z2251 43),(R (R Z5633 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3260,Z7133,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3598,Z7532,(R u65 Z26 65)⟩,⟨(R u88 Z1032 88),Z4741,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5305 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z5831,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z7782,(R u1 Z200 1)⟩,⟨Z1185,Z4859,Z1185,Z1185⟩,⟨Z1962,(R (R Z5442 u26 26) u90 90),Z1962,Z1962⟩,⟨(R Z2757 u56 56),Z6817,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,⟨Z1420,Z4972,Z1420,Z1420⟩,⟨(R u120 Z2094 120),(R Z5570 u126 126),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u43 Z3009 43),(R Z7001 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4450 u26 26) u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1576,(R (R Z5209 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z5667,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3299 120),Z7163,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7599,(R u1 Z44 1)⟩,⟨Z1089,(R Z4781 u124 124),Z1089,Z1089⟩,⟨(R u43 Z1789 43),(R (R Z5340 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z6068 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3858,Z7817,Z308⟩,⟨(R u88 Z1239 88),(R Z4880 u124 124),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1996,Z5465,Z1996,Z1996⟩,⟨(R u120 Z2816 120),Z6852,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4236,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1460 u90 90),Z4997,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2198,(R (R Z5597 u26 26) u90 90),Z2198,Z2198⟩,⟨Z3105,(R Z7027 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,Z5230,Z1592,Z1592⟩,⟨(R u45 Z2334 45),(R Z5744 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7410,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3696,Z7691,(R u65 Z125 65)⟩,⟨(R u88 Z1122 88),Z4802,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1863,(R Z5379 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z6724 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3882,Z340,Z340⟩,⟨Z1293,Z4926,Z1293,Z1293⟩,⟨Z2050,Z5498,Z2050,Z2050⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6886 u70 70),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4364 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1496,Z5023,Z1496,Z1496⟩,⟨(R u107 Z2233 107),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3181,Z7079,Z3181,Z3181⟩⟩,⟨⟨Z959,Z4589,Z959,Z959⟩,⟨Z1613,Z5259,Z1613,Z1613⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,Z7455,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7484,(R u1 Z8 1)⟩,⟨Z1004,(R Z4700 u124 124),Z1004,Z1004⟩,⟨(R u16 Z1644 16),(R Z5289 u124 124),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2510 113),(R Z5805 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3765,Z7768,Z185⟩,⟨(R Z1172 u24 24),(R (R Z4831 u26 26) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1925 109),Z5424,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z6792,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4046,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1394,Z4955,Z1394,Z1394⟩,⟨Z2082,Z5544,Z2082,Z2082⟩,⟨(R Z2968 u26 26),(R Z6953 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z724,(R (R Z4428 u26 26) u90 90),Z724,Z724⟩,⟨(R Z1541 u26 26),(R Z5055 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2272 107),(R (R Z5638 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3264,Z7141,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,Z7536,(R u65 Z30 65)⟩,⟨Z1044,Z4745,Z1044,Z1044⟩,⟨Z1742,(R (R Z5314 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z5845 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,Z7786,(R u65 Z233 65)⟩,⟨Z1190,(R Z4865 u124 124),Z1190,Z1190⟩,⟨Z1969,Z5447,Z1969,Z1969⟩,⟨(R Z2785 u126 126),Z6840,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4116 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1430,(R (R Z4980 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5580,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3044 107),(R Z7005 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1580,Z5213,Z1580,Z1580⟩,⟨(R u109 Z2321 109),(R Z5684 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,Z7604,(R u65 Z65 65)⟩,⟨Z1094,(R (R Z4786 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u107 Z1819 107),(R (R Z5347 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6545,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,Z3863,Z7829,Z318⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z4887 u126 126),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2018,Z5480,Z2018,Z2018⟩,⟨(R u120 Z2820 120),Z6857,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4250,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1464 u124 124),Z5007,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2204,(R (R Z5601 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u109 Z3143 109),(R Z7032 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4544 u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1601,(R (R Z5235 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2357 109),Z5755,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,Z7417,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7736,(R u65 Z130 65)⟩,⟨Z1130,Z4808,Z1130,Z1130⟩,⟨Z1876,Z5383,Z1876,Z1876⟩,⟨(R Z2650 u56 56),Z6733,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,⟨(R Z1302 u90 90),Z4930,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2056,(R (R Z5506 u124 124) u126 126),Z2056,Z2056⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6892 u70 70),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z618,Z4384,Z618,Z618⟩,⟨Z1504,Z5028,Z1504,Z1504⟩,⟨(R u107 Z2239 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,Z7090,Z3211,Z3211⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨Z1617,(R Z5265 u124 124),Z1617,Z1617⟩,⟨Z2482,(R Z5776 u124 124),Z2482,Z2482⟩,⟨Z3491,Z7459,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,Z7492,(R u1 Z18 1)⟩,⟨Z1017,(R Z4726 u124 124),Z1017,Z1017⟩,⟨(R u88 Z1656 88),(R Z5295 u124 124),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2514 113),Z5810,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3774,Z7773,Z189⟩,⟨(R u88 Z1177 88),(R (R (R Z4836 u26 26) u90 90) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1939,(R (R Z5432 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z6802,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4064,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1401,Z4960,Z1401,Z1401⟩,⟨Z2086,(R Z5549 u126 126),Z2086,Z2086⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6966 u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z764,(R (R Z4436 u26 26) u90 90),Z764,Z764⟩,⟨(R u78 Z1548 78),Z5198,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2299 45),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3270,Z7151,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7552,Z35⟩,⟨Z1067,Z4750,Z1067,Z1067⟩,⟨Z1769,(R (R Z5327 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R Z5862 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3830,Z7790,Z263⟩,⟨(R u88 Z1229 88),Z4869,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1981,(R Z5452 u126 126),Z1981,Z1981⟩,⟨Z2805,Z6844,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z496 78),Z4196,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u26 26),(R (R Z4984 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5587 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3063,(R Z7017 u70 70),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z797 16),Z4472,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1584,Z5217,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z5709,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,Z7292,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3677,Z7617,(R Z87 u70 70)⟩,⟨Z1102,Z4793,Z1102,Z1102⟩,⟨Z1847,Z5358,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6599,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z325,Z3873,Z7839,Z325⟩,⟨(R u88 Z1248 88),Z4897,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2032,(R Z5485 u124 124),Z2032,Z2032⟩,⟨Z2839,Z6869,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z558 107),Z4275,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,Z5013,Z1468,Z1468⟩,⟨(R u43 Z2222 43),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3151 109),Z7068,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z930 u90 90),Z4560,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1605,(R (R Z5239 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5760,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3412,Z7422,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z7740,Z158⟩,⟨(R Z1146 u70 70),(R (R Z4813 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1882,(R Z5394 u124 124),Z1882,Z1882⟩,⟨(R Z2654 u56 56),Z6740,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z350,(R (R Z3998 u26 26) u90 90),Z350,Z350⟩,⟨Z1360,(R Z4935 u126 126),Z1360,Z1360⟩,⟨Z2064,(R (R Z5510 u26 26) u90 90),Z2064,Z2064⟩,⟨Z2893,(R Z6898 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4400,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,Z5036,Z1510,Z1510⟩,⟨(R u43 Z2243 43),(R (R Z5624 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3235,Z7101,Z3235,Z3235⟩⟩,⟨⟨Z984,Z4624,Z984,Z984⟩,⟨Z1622,Z5269,Z1622,Z1622⟩,⟨(R Z2486 u80 80),(R Z5781 u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,Z7467,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7526,(R u65 Z22 65)⟩,⟨(R u88 Z1026 88),Z4736,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1666 88),(R Z5300 u124 124),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2518 113),(R Z5820 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z193,Z3797,Z7778,Z193⟩,⟨(R u88 Z1181 88),Z4848,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1953,(R (R Z5437 u26 26) u90 90),Z1953,Z1953⟩,⟨Z2752,Z6811,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,Z4965,Z1411,Z1411⟩,⟨Z2090,Z5559,Z2090,Z2090⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6992 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4444 u26 26) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3277,Z7159,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7589,(R u1 Z40 1)⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨Z1779,Z5333,Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R (R Z5872 u124 124) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3845,Z7795,(R Z271 u14 14)⟩,⟨(R u88 Z1235 88),(R Z4874 u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z1992 u70 70),Z5456,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2810 u56 56),Z6848,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4216,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1444,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1444,Z1444⟩,⟨Z2177,(R (R Z5592 u26 26) u90 90),Z2177,Z2177⟩,⟨Z3073,(R Z7022 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,(R (R Z5222 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2329,Z5716,Z2329,Z2329⟩,⟨Z3352,Z7406,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7624,(R u1 Z100 1)⟩,⟨Z1112,Z4798,Z1112,Z1112⟩,⟨Z1856,Z5374,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6717 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3878,Z7844,Z333⟩,⟨(R Z1278 u26 26),Z4921,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2046,(R Z5492 u126 126),Z2046,Z2046⟩,⟨(R u120 Z2871 120),Z6873,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z605,Z4337,Z605,Z605⟩,⟨Z1477,(R Z5018 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R (R Z5610 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3173,Z7074,Z3173,Z3173⟩⟩,⟨⟨(R Z934 u90 90),(R Z4580 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1609,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5766 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3447,Z7449,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z162,Z3756,Z7753,Z162⟩,⟨Z1161,(R Z4823 u124 124),Z1161,Z1161⟩,⟨Z1887,(R Z5409 u124 124),Z1887,Z1887⟩,⟨(R u120 Z2667 120),Z6755,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4012,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1371,Z4942,Z1371,Z1371⟩,⟨(R Z2074 u56 56),(R (R Z5515 u26 26) u90 90),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u113 Z2934 113),(R Z6937 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4404,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1516,Z5042,Z1516,Z1516⟩,⟨(R u43 Z2247 43),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3250,Z7128,Z3250,Z3250⟩⟩,⟨⟨Z989,(R Z4644 u126 126),Z989,Z989⟩,⟨Z1626,(R Z5274 u124 124),Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R Z5788 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,Z7475,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7481,(R u1 Z4 1)⟩,⟨Z998,(R Z4688 u126 126),Z998,Z998⟩,⟨(R u16 Z1637 16),(R Z5283 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2507 113),Z5797,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3762,Z7762,Z178⟩,⟨Z1166,(R (R Z4828 u26 26) u90 90),Z1166,Z1166⟩,⟨(R u45 Z1904 45),Z5420,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2688 49),Z6788,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4039 u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1390,Z4952,Z1390,Z1390⟩,⟨Z2079,Z5527,Z2079,Z2079⟩,⟨Z2952,(R Z6945 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4422 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1528,(R Z5049 u126 126),Z1528,Z1528⟩,⟨(R u43 Z2252 43),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3261,Z7138,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3601,Z7533,(R u65 Z27 65)⟩,⟨(R u88 Z1033 88),Z4742,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5306,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5837 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,Z7783,(R u1 Z206 1)⟩,⟨Z1186,Z4860,Z1186,Z1186⟩,⟨Z1964,Z5443,Z1964,Z1964⟩,⟨Z2759,Z6830,Z2759,Z2759⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨Z1421,Z4974,Z1421,Z1421⟩,⟨(R u120 Z2095 120),Z5572,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u43 Z3018 43),(R Z7002 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4452 u26 26) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1577,Z5210,Z1577,Z1577⟩,⟨(R u109 Z2317 109),Z5671,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,Z7164,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7600,(R u1 Z45 1)⟩,⟨Z1090,(R Z4782 u126 126),Z1090,Z1090⟩,⟨(R u43 Z1801 43),(R (R Z5342 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2555 113),(R Z6088 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3859,Z7819,Z309⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4881 u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2006,Z5473,Z2006,Z2006⟩,⟨(R u120 Z2817 120),Z6853,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4244 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z4999 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2201,(R (R Z5598 u26 26) u90 90),Z2201,Z2201⟩,⟨(R u45 Z3108 45),(R Z7028 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z883,Z4524,Z883,Z883⟩,⟨Z1593,(R Z5232 u124 124),Z1593,Z1593⟩,⟨(R u45 Z2335 45),Z5746,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z7413,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,Z7700,(R u65 Z126 65)⟩,⟨(R u88 Z1123 88),Z4804,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1866,(R Z5380 u126 126),Z1866,Z1866⟩,⟨Z2628,(R Z6725 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨Z1296,Z4927,Z1296,Z1296⟩,⟨Z2051,(R Z5500 u124 124),Z2051,Z2051⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6887 u70 70),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z615,(R (R Z4370 u26 26) u90 90),Z615,Z615⟩,⟨Z1497,Z5024,Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R (R Z5616 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3182,Z7080,Z3182,Z3182⟩⟩,⟨⟨Z960,Z4592,Z960,Z960⟩,⟨Z1614,Z5260,Z1614,Z1614⟩,⟨Z2435,(R Z5772 u126 126),Z2435,Z2435⟩,⟨Z3471,Z7456,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7485,(R u1 Z9 1)⟩,⟨Z1005,(R Z4704 u126 126),Z1005,Z1005⟩,⟨(R Z1647 u24 24),(R Z5290 u126 126),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2511 113),Z5806,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3767,Z7769,Z186⟩,⟨(R Z1173 u24 24),(R (R Z4832 u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1930 109),Z5426,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6797,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4048,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1397,Z4957,Z1397,Z1397⟩,⟨(R u120 Z2083 120),Z5545,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2970 u26 26),(R Z6961 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u16 Z727 16),(R (R Z4430 u26 26) u90 90),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1543 u14 14),(R Z5056 u126 126),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u107 Z2273 107),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3265,Z7142,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,Z7537,(R u65 Z31 65)⟩,⟨Z1063,Z4746,Z1063,Z1063⟩,⟨Z1754,Z5316,Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z5850 u124 124) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3821,Z7787,(R u65 Z237 65)⟩,⟨Z1192,(R Z4866 u126 126),Z1192,Z1192⟩,⟨Z1970,Z5448,Z1970,Z1970⟩,⟨Z2787,Z6841,Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4118,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1431,(R (R Z4981 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5584 u124 124) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7006 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z794 16),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,Z5214,Z1581,Z1581⟩,⟨(R u109 Z2322 109),(R Z5685 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7206,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z7606,(R u65 Z69 65)⟩,⟨Z1095,Z4789,Z1095,Z1095⟩,⟨(R u107 Z1827 107),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨Z320,Z3864,Z7832,Z320⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4892 u126 126),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2020,Z5481,Z2020,Z2020⟩,⟨(R u120 Z2821 120),Z6862,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5009 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2206,(R (R Z5602 u26 26) u90 90),Z2206,Z2206⟩,⟨(R u109 Z3145 109),(R Z7033 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z906,(R Z4548 u126 126),Z906,Z906⟩,⟨Z1602,(R (R Z5236 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5756,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3388,Z7419,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,Z3713,Z7737,Z139⟩,⟨(R u88 Z1132 88),(R Z4810 u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1877,Z5384,Z1877,Z1877⟩,⟨(R Z2651 u56 56),Z6735,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z347,Z3976,Z347,Z347⟩,⟨(R Z1304 u90 90),Z4931,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2058,(R Z5507 u124 124),Z2058,Z2058⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6895 u70 70),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4388,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,Z5031,Z1506,Z1506⟩,⟨(R u107 Z2240 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3220,Z7097,Z3220,Z3220⟩⟩,⟨⟨Z971,(R Z4612 u124 124),Z971,Z971⟩,⟨Z1618,(R Z5266 u126 126),Z1618,Z1618⟩,⟨(R Z2483 u80 80),(R Z5777 u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3493,Z7460,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7493,(R u65 Z19 65)⟩,⟨(R u88 Z1020 88),(R Z4728 u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1660 88),(R Z5296 u126 126),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2515 113),(R (R Z5814 u124 124) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3793,Z7775,Z190⟩,⟨(R u88 Z1178 88),(R (R Z4837 u26 26) u90 90),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,(R (R Z5433 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2734,Z6803,Z2734,Z2734⟩⟩,⟨⟨(R u88 Z398 88),Z4068,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨(R u120 Z2087 120),Z5550,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6967 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z767,(R (R Z4438 u26 26) u90 90),Z767,Z767⟩,⟨(R u78 Z1553 78),Z5199,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2300 45),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3271,Z7152,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7556,(R u1 Z36 1)⟩,⟨Z1068,Z4768,Z1068,Z1068⟩,⟨Z1772,Z5330,Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R (R Z5866 u124 124) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3835,Z7791,(R Z268 u14 14)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4870,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1986,Z5453,Z1986,Z1986⟩,⟨Z2807,Z6845,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z498 78),Z4200,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1435 u26 26),(R (R Z4985 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2155,(R (R Z5588 u26 26) u90 90),Z2155,Z2155⟩,⟨Z3065,(R Z7018 u70 70),Z3065,Z3065⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4480,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1585,(R Z5219 u124 124),Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z5711,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,Z7402,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7618,Z88⟩,⟨Z1103,Z4794,Z1103,Z1103⟩,⟨Z1849,(R Z5360 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6600,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3874,Z7841,Z328⟩,⟨Z1273,(R (R Z4901 u124 124) u126 126),Z1273,Z1273⟩,⟨Z2038,(R Z5486 u126 126),Z2038,Z2038⟩,⟨(R u120 Z2868 120),Z6870,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z565,(R (R Z4318 u26 26) u90 90),Z565,Z565⟩,⟨Z1471,Z5014,Z1471,Z1471⟩,⟨(R u43 Z2225 43),(R (R Z5607 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3153 u126 126),Z7069,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4568,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1606,(R (R Z5240 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5761,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7747,Z159⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨Z1884,(R Z5395 u126 126),Z1884,Z1884⟩,⟨(R u120 Z2660 120),Z6742,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z351,(R (R Z4000 u26 26) u90 90),Z351,Z351⟩,⟨Z1361,Z4936,Z1361,Z1361⟩,⟨Z2067,(R (R Z5511 u26 26) u90 90),Z2067,Z2067⟩,⟨(R u49 Z2902 49),(R Z6932 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4401,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1513,Z5037,Z1513,Z1513⟩,⟨(R u43 Z2244 43),(R (R Z5625 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3236,Z7102,Z3236,Z3236⟩⟩,⟨⟨Z985,Z4628,Z985,Z985⟩,⟨Z1623,Z5270,Z1623,Z1623⟩,⟨(R u49 Z2490 49),Z5782,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z7468,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7527,(R u65 Z23 65)⟩,⟨(R u88 Z1027 88),Z4737,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1669 88),(R Z5301 u126 126),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2519 113),(R Z5825 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3799,Z7779,Z194⟩,⟨(R u88 Z1182 88),Z4854,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1955,(R (R Z5438 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2754,Z6812,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1413,(R (R Z4966 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u120 Z2091 120),Z5561,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6997 u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4446 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1573,(R Z5206 u126 126),Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3280,Z7160,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7593,(R u1 Z41 1)⟩,⟨Z1082,Z4775,Z1082,Z1082⟩,⟨Z1780,Z5335,Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6006,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3847,Z7796,(R Z272 u14 14)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4875,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z1993 u70 70),Z5457,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2811 u56 56),Z6849,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4220,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1445,(R (R Z4990 u26 26) u90 90),Z1445,Z1445⟩,⟨Z2178,(R (R Z5593 u26 26) u90 90),Z2178,Z2178⟩,⟨Z3075,(R Z7023 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,Z5225,Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z5727,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,Z7407,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7626,(R u65 Z115 65)⟩,⟨Z1113,Z4799,Z1113,Z1113⟩,⟨Z1858,Z5375,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z6720 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z3879,Z7851,Z334⟩,⟨(R Z1279 u26 26),Z4922,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2047,Z5493,Z2047,Z2047⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6875,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z607,Z4338,Z607,Z607⟩,⟨Z1490,(R Z5019 u126 126),Z1490,Z1490⟩,⟨(R u107 Z2229 107),(R (R Z5611 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3176,Z7076,Z3176,Z3176⟩⟩,⟨⟨Z941,(R Z4584 u126 126),Z941,Z941⟩,⟨Z1610,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5767,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,Z7451,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3758,Z7754,Z163⟩,⟨Z1162,(R Z4824 u126 126),Z1162,Z1162⟩,⟨Z1888,(R Z5410 u126 126),Z1888,Z1888⟩,⟨(R u120 Z2673 120),Z6758,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z357,Z4016,Z357,Z357⟩,⟨Z1385,Z4946,Z1385,Z1385⟩,⟨(R Z2075 u56 56),(R (R Z5516 u26 26) u90 90),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2937 113),(R Z6940 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4412 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1517,(R Z5044 u124 124),Z1517,Z1517⟩,⟨(R u43 Z2248 43),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3252,Z7130,Z3252,Z3252⟩⟩,⟨⟨Z991,Z4648,Z991,Z991⟩,⟨(R u16 Z1628 16),(R Z5275 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2496 49),Z5789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3517,Z7476,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z7482,(R u1 Z5 1)⟩,⟨Z999,Z4690,Z999,Z999⟩,⟨Z1638,Z5284,Z1638,Z1638⟩,⟨(R u113 Z2508 113),Z5801,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3763,Z7764,Z182⟩,⟨Z1167,(R (R Z4829 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z5421,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z6789,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z366,(R Z4040 u124 124),Z366,Z366⟩,⟨Z1391,(R (R Z4953 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2080,Z5532,Z2080,Z2080⟩,⟨Z2958,(R Z6949 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4424 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1534,Z5050,Z1534,Z1534⟩,⟨(R u107 Z2269 107),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3262,Z7139,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,Z7534,(R u65 Z28 65)⟩,⟨(R u88 Z1034 88),Z4743,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5310 u124 124) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z5842,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3817,Z7784,(R u65 Z231 65)⟩,⟨Z1187,Z4861,Z1187,Z1187⟩,⟨Z1965,Z5445,Z1965,Z1965⟩,⟨(R u120 Z2772 120),Z6833,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4104,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1422,(R Z4976 u124 124),Z1422,Z1422⟩,⟨Z2097,(R Z5578 u124 124),Z2097,Z2097⟩,⟨(R u107 Z3037 107),(R Z7003 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1578,Z5211,Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z5680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3310 120),Z7165,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,Z7601,(R u65 Z63 65)⟩,⟨Z1091,Z4783,Z1091,Z1091⟩,⟨(R u107 Z1815 107),(R (R Z5345 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6316,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3860,Z7821,Z310⟩,⟨(R u88 Z1241 88),Z4884,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2008,(R Z5478 u124 124),Z2008,Z2008⟩,⟨(R u120 Z2818 120),Z6854,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4246 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5001,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2202,(R (R Z5599 u26 26) u90 90),Z2202,Z2202⟩,⟨(R u45 Z3115 45),(R Z7030 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z899,Z4532,Z899,Z899⟩,⟨Z1594,(R Z5233 u126 126),Z1594,Z1594⟩,⟨(R u45 Z2337 45),Z5753,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3378,Z7414,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,Z7734,(R u65 Z127 65)⟩,⟨(R u88 Z1125 88),Z4805,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1874,Z5381,Z1874,Z1874⟩,⟨Z2648,(R Z6727 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨Z1299,Z4928,Z1299,Z1299⟩,⟨Z2053,(R Z5501 u126 126),Z2053,Z2053⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6888 u70 70),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4372 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1501,(R Z5026 u124 124),Z1501,Z1501⟩,⟨(R u107 Z2236 107),(R (R Z5617 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3183,Z7082,Z3183,Z3183⟩⟩,⟨⟨Z962,Z4596,Z962,Z962⟩,⟨Z1615,Z5262,Z1615,Z1615⟩,⟨(R u16 Z2455 16),Z5773,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3488,Z7457,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,Z7488,(R u1 Z12 1)⟩,⟨Z1009,Z4708,Z1009,Z1009⟩,⟨Z1652,Z5291,Z1652,Z1652⟩,⟨(R u113 Z2512 113),(R Z5808 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3769,Z7771,Z187⟩,⟨(R u88 Z1175 88),(R (R Z4833 u26 26) u90 90),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1931 109),Z5430,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4056,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,Z4958,Z1398,Z1398⟩,⟨Z2084,Z5546,Z2084,Z2084⟩,⟨(R Z2971 u26 26),(R Z6962 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4432 u26 26) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5194,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3267,Z7143,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7538,(R u65 Z32 65)⟩,⟨Z1064,(R Z4748 u124 124),Z1064,Z1064⟩,⟨Z1756,Z5317,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z5852 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7788,(R u65 Z239 65)⟩,⟨Z1193,Z4867,Z1193,Z1193⟩,⟨Z1975,Z5449,Z1975,Z1975⟩,⟨Z2801,Z6842,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z486 78),Z4120,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1432,(R (R Z4982 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5585 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3047 u124 124),(R Z7007 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4466 u26 26) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1582,Z5215,Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z5699 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7260,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7611,(R u65 Z70 65)⟩,⟨Z1100,Z4790,Z1100,Z1100⟩,⟨(R u107 Z1828 107),(R (R Z5351 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z6597,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z3866,Z7833,Z321⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z4895 u124 124),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2021,Z5482,Z2021,Z2021⟩,⟨(R u120 Z2822 120),Z6863,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4262 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z5011,Z1466,Z1466⟩,⟨(R u43 Z2212 43),(R (R Z5603 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3147 109),(R Z7036 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z907 u26 26),Z4552,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1603,(R (R Z5237 u26 26) u90 90),Z1603,Z1603⟩,⟨(R u109 Z2360 109),(R Z5758 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3390,Z7420,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7738,Z141⟩,⟨(R u88 Z1134 88),(R Z4811 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1878,Z5385,Z1878,Z1878⟩,⟨Z2652,Z6738,Z2652,Z2652⟩⟩,⟨⟨Z348,Z3984,Z348,Z348⟩,⟨(R Z1305 u90 90),Z4932,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2060,(R Z5508 u126 126),Z2060,Z2060⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6896 u70 70),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z639 u14 14),Z4392,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1507,(R Z5033 u124 124),Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3232,Z7098,Z3232,Z3232⟩⟩,⟨⟨Z982,(R Z4616 u126 126),Z982,Z982⟩,⟨Z1619,Z5267,Z1619,Z1619⟩,⟨(R Z2484 u80 80),Z5778,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,Z7462,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7513,(R u65 Z20 65)⟩,⟨(R u88 Z1021 88),(R Z4732 u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1662 88),Z5297,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2516 113),(R Z5816 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z3794,Z7776,Z191⟩,⟨(R u88 Z1179 88),Z4844,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,(R (R Z5434 u26 26) u90 90),Z1946,Z1946⟩,⟨Z2742,Z6809,Z2742,Z2742⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4070 u26 26) u90 90),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1408,(R Z4963 u124 124),Z1408,Z1408⟩,⟨Z2088,Z5554,Z2088,Z2088⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6968 u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4440 u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u78 Z1559 78),Z5201,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2301 45),(R (R Z5646 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3274,Z7153,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7558,(R u1 Z38 1)⟩,⟨Z1070,Z4769,Z1070,Z1070⟩,⟨Z1775,Z5331,Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R Z5867 u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3842,Z7792,(R Z269 u14 14)⟩,⟨(R u88 Z1232 88),Z4871,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1990,Z5454,Z1990,Z1990⟩,⟨(R Z2808 u56 56),Z6846,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z500,(R (R Z4202 u26 26) u90 90),Z500,Z500⟩,⟨(R Z1437 u26 26),(R (R Z4986 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2175,(R (R Z5589 u26 26) u90 90),Z2175,Z2175⟩,⟨Z3067,(R Z7020 u70 70),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4484,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R Z5220 u126 126),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z5712,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3328,Z7403,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7620,(R u1 Z89 1)⟩,⟨Z1104,(R Z4796 u124 124),Z1104,Z1104⟩,⟨Z1850,Z5368,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6709,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z330,Z3875,Z7842,Z330⟩,⟨(R Z1275 u26 26),(R Z4902 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2043,Z5487,Z2043,Z2043⟩,⟨(R u120 Z2869 120),Z6871,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4320 u26 26) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1472,Z5015,Z1472,Z1472⟩,⟨(R u107 Z2226 107),(R (R Z5608 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3169,Z7072,Z3169,Z3169⟩⟩,⟨⟨Z932,Z4570,Z932,Z932⟩,⟨Z1607,(R (R Z5241 u26 26) u90 90),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5763,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3417,Z7444,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3737,Z7749,Z160⟩,⟨Z1159,Z4818,Z1159,Z1159⟩,⟨Z1885,Z5396,Z1885,Z1885⟩,⟨(R u120 Z2661 120),Z6743,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,⟨Z1362,(R (R Z4939 u26 26) u90 90),Z1362,Z1362⟩,⟨(R Z2072 u56 56),(R (R Z5512 u26 26) u90 90),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2916,(R Z6933 u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4402,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1514,(R Z5039 u124 124),Z1514,Z1514⟩,⟨(R u43 Z2245 43),(R (R Z5626 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3237,Z7103,Z3237,Z3237⟩⟩,⟨⟨Z986,Z4632,Z986,Z986⟩,⟨Z1624,Z5271,Z1624,Z1624⟩,⟨(R u49 Z2491 49),(R (R Z5786 u124 124) u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,Z7473,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7530,(R u65 Z24 65)⟩,⟨(R u88 Z1028 88),(R (R Z4738 u26 26) u90 90),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1674 u80 80),Z5302,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2520 113),(R Z5829 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,Z7780,(R u1 Z195 1)⟩,⟨(R u88 Z1183 88),(R Z4856 u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1956,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1956,Z1956⟩,⟨(R Z2755 u56 56),Z6813,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,Z4969,Z1418,Z1418⟩,⟨(R u120 Z2092 120),(R Z5564 u126 126),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2999,(R Z6999 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z776,(R (R Z4448 u26 26) u90 90),Z776,Z776⟩,⟨Z1574,Z5207,Z1574,Z1574⟩,⟨(R u45 Z2312 45),Z5658,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3283,Z7161,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7596,(R u1 Z42 1)⟩,⟨Z1083,Z4776,Z1083,Z1083⟩,⟨Z1781,(R Z5337 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6008,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3848,Z7801,(R Z273 u14 14)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4876,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R Z1994 u70 70),(R Z5461 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2812 u56 56),Z6850,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4224,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1447,Z4992,Z1447,Z1447⟩,⟨Z2195,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2195,Z2195⟩,⟨Z3077,(R Z7024 u70 70),Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4512,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,Z5226,Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z5733,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,Z7408,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,Z7627,(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4800 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1859,Z5376,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z6721 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3880,Z7852,Z335⟩,⟨Z1280,Z4923,Z1280,Z1280⟩,⟨Z2048,(R Z5496 u124 124),Z2048,Z2048⟩,⟨(R u120 Z2874 120),Z6877,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4348,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1493,Z5020,Z1493,Z1493⟩,⟨(R u107 Z2230 107),(R (R Z5612 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3179,Z7077,Z3179,Z3179⟩⟩,⟨⟨Z957,Z4586,Z957,Z957⟩,⟨Z1611,(R (R Z5246 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5768,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,Z7452,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3759,Z7757,Z164⟩,⟨Z1163,Z4825,Z1163,Z1163⟩,⟨Z1889,Z5411,Z1889,Z1889⟩,⟨(R Z2678 u124 124),Z6784,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z4020,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1387,Z4947,Z1387,Z1387⟩,⟨Z2076,(R (R (R Z5518 u26 26) u90 90) u124 124),Z2076,Z2076⟩,⟨Z2946,(R Z6941 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4414 u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1519,(R Z5045 u126 126),Z1519,Z1519⟩,⟨(R u43 Z2249 43),(R (R Z5631 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3255,Z7131,Z3255,Z3255⟩⟩,⟨⟨Z992,Z4654,Z992,Z992⟩,⟨Z1629,Z5276,Z1629,Z1629⟩,⟨(R u49 Z2499 49),Z5791,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3519,Z7477,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z7483,(R u1 Z7 1)⟩,⟨Z1003,Z4692,Z1003,Z1003⟩,⟨(R u16 Z1641 16),Z5287,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2509 113),Z5802,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z3764,Z7767,Z184⟩,⟨Z1168,(R (R Z4830 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u109 Z1924 109),Z5423,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z6790,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4044 u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1393,Z4954,Z1393,Z1393⟩,⟨(R u120 Z2081 120),Z5537,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2963,(R Z6950 u70 70),Z2963,Z2963⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4426 u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5054 u124 124) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2270 107),(R (R Z5637 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3263,Z7140,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,Z7535,(R u65 Z29 65)⟩,⟨Z1039,Z4744,Z1039,Z1039⟩,⟨Z1731,(R Z5311 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z5844 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,Z7785,(R u65 Z232 65)⟩,⟨Z1188,Z4863,Z1188,Z1188⟩,⟨Z1967,Z5446,Z1967,Z1967⟩,⟨(R u120 Z2776 120),Z6839,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4112 u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1423,(R (R Z4979 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5579 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),(R Z7004 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1579,Z5212,Z1579,Z1579⟩,⟨(R u109 Z2320 109),Z5682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7168,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,Z7602,(R u65 Z64 65)⟩,⟨Z1093,Z4785,Z1093,Z1093⟩,⟨(R u107 Z1818 107),(R (R Z5346 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6336,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3861,Z7822,Z315⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4886 u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2017,(R Z5479 u126 126),Z2017,Z2017⟩,⟨(R u120 Z2819 120),Z6855,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4248 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5003,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2203,(R (R Z5600 u26 26) u90 90),Z2203,Z2203⟩,⟨(R u45 Z3121 45),(R Z7031 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z904 u26 26),Z4536,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1599,Z5234,Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z5754,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3380,Z7415,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,Z7735,(R u65 Z128 65)⟩,⟨Z1128,Z4806,Z1128,Z1128⟩,⟨Z1875,Z5382,Z1875,Z1875⟩,⟨(R Z2649 u56 56),(R Z6730 u70 70),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,⟨(R Z1301 u90 90),Z4929,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2054,Z5502,Z2054,Z2054⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6891 u70 70),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4380,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1503,(R Z5027 u126 126),Z1503,Z1503⟩,⟨(R u107 Z2238 107),(R (R Z5618 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3184,Z7086,Z3184,Z3184⟩⟩,⟨⟨Z967,Z4600,Z967,Z967⟩,⟨Z1616,Z5263,Z1616,Z1616⟩,⟨Z2456,Z5774,Z2456,Z2456⟩,⟨Z3489,Z7458,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3557,Z7491,(R u1 Z16 1)⟩,⟨(R u88 Z1016 88),(R (R Z4724 u124 124) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1653 88),Z5293,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2513 113),(R Z5809 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3773,Z7772,Z188⟩,⟨(R u88 Z1176 88),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨(R u109 Z1936 109),(R (R Z5431 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),Z6801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨Z1400,Z4959,Z1400,Z1400⟩,⟨(R u120 Z2085 120),(R Z5548 u124 124),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2972 u26 26),(R Z6965 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z750,(R (R Z4434 u26 26) u90 90),Z750,Z750⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5195 u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2277 107),(R (R Z5642 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3268,Z7144,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7541,(R u65 Z34 65)⟩,⟨Z1065,(R Z4749 u126 126),Z1065,Z1065⟩,⟨Z1768,Z5319,Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z5854 u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3825,Z7789,(R Z244 u70 70)⟩,⟨Z1194,Z4868,Z1194,Z1194⟩,⟨Z1980,(R Z5451 u124 124),Z1980,Z1980⟩,⟨Z2802,Z6843,Z2802,Z2802⟩⟩,⟨⟨(R u78 Z492 78),Z4194,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1433,(R (R Z4983 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5586 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3057,(R Z7008 u70 70),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4468 u26 26) u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1583,Z5216,Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z5701,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,Z7264,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7613,(R u65 Z71 65)⟩,⟨Z1101,Z4792,Z1101,Z1101⟩,⟨Z1837,Z5353,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6598,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z323,Z3868,Z7834,Z323⟩,⟨(R u120 (R u88 Z1247 88) 120),(R Z4896 u126 126),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2022,Z5483,Z2022,Z2022⟩,⟨(R u120 Z2823 120),Z6867,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4263 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,Z5012,Z1467,Z1467⟩,⟨(R u43 Z2213 43),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3150 109),Z7047,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z908 u26 26),Z4556,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1604,(R (R Z5238 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5759 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3392,Z7421,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z148,Z3719,Z7739,Z148⟩,⟨(R u88 Z1136 88),Z4812,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1879,Z5392,Z1879,Z1879⟩,⟨(R Z2653 u56 56),Z6739,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z349,Z3996,Z349,Z349⟩,⟨Z1306,(R Z4934 u124 124),Z1306,Z1306⟩,⟨Z2062,(R (R Z5509 u26 26) u90 90),Z2062,Z2062⟩,⟨(R u120 Z2887 120),(R Z6897 u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4396,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,(R Z5034 u126 126),Z1509,Z1509⟩,⟨Z2242,(R (R (R Z5623 u26 26) u90 90) u126 126),Z2242,Z2242⟩,⟨Z3234,Z7099,Z3234,Z3234⟩⟩,⟨⟨Z983,Z4620,Z983,Z983⟩,⟨Z1620,Z5268,Z1620,Z1620⟩,⟨(R Z2485 u80 80),(R Z5780 u124 124),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,Z7465,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7522,(R u65 Z21 65)⟩,⟨(R u88 Z1022 88),Z4734,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1664,Z5298,Z1664,Z1664⟩,⟨(R u113 Z2517 113),Z5818,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z192,Z3795,Z7777,Z192⟩,⟨(R u88 Z1180 88),(R Z4846 u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1949,(R (R Z5435 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2751,Z6810,Z2751,Z2751⟩⟩,⟨⟨Z406,(R (R Z4072 u26 26) u90 90),Z406,Z406⟩,⟨Z1409,(R Z4964 u126 126),Z1409,Z1409⟩,⟨(R u120 Z2089 120),Z5558,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6970 u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4442 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5202,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3276,Z7158,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7588,(R u1 Z39 1)⟩,⟨Z1076,(R (R Z4771 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1778,Z5332,Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z5868 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z3843,Z7793,Z270⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4873 u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z1991 u70 70),Z5455,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2809 u56 56),Z6847,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4204 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1439 u26 26),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2176,(R (R Z5591 u26 26) u90 90),Z2176,Z2176⟩,⟨Z3070,(R Z7021 u70 70),Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4492,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,Z5221,Z1587,Z1587⟩,⟨(R u109 Z2328 109),(R Z5714 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,Z7405,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z7623,(R u1 Z91 1)⟩,⟨Z1105,(R Z4797 u126 126),Z1105,Z1105⟩,⟨Z1853,Z5373,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6716 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3876,Z7843,Z331⟩,⟨(R Z1276 u26 26),(R Z4903 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2044,(R Z5491 u124 124),Z2044,Z2044⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6872,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4332,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1473,Z5016,Z1473,Z1473⟩,⟨(R u107 Z2227 107),(R (R Z5609 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3171,Z7073,Z3171,Z3171⟩⟩,⟨⟨(R Z933 u90 90),Z4572,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1608,(R (R Z5242 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5765 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3418,Z7448,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3739,Z7752,Z161⟩,⟨Z1160,Z4821,Z1160,Z1160⟩,⟨Z1886,Z5398,Z1886,Z1886⟩,⟨(R u120 Z2666 120),Z6745,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z354,Z4008,Z354,Z354⟩,⟨Z1365,Z4940,Z1365,Z1365⟩,⟨(R Z2073 u56 56),(R (R Z5513 u26 26) u90 90),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u113 Z2928 113),(R Z6936 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4403,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1515,Z5041,Z1515,Z1515⟩,⟨(R u43 Z2246 43),(R (R Z5627 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3246,Z7104,Z3246,Z3246⟩⟩,⟨⟨Z988,(R Z4640 u124 124),Z988,Z988⟩,⟨Z1625,Z5272,Z1625,Z1625⟩,⟨(R u49 Z2492 49),(R Z5787 u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,Z7474,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7531,(R u65 Z25 65)⟩,⟨Z1031,Z4740,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5304 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5830 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,Z7781,(R u1 Z199 1)⟩,⟨(R u88 Z1184 88),Z4858,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1959,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1959,Z1959⟩,⟨(R Z2756 u56 56),Z6815,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1419,Z4971,Z1419,Z1419⟩,⟨Z2093,Z5567,Z2093,Z2093⟩,⟨(R u43 Z3005 43),(R Z7000 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4449 u26 26) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1575,Z5208,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z5665,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3298 120),Z7162,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7597,(R u1 Z43 1)⟩,⟨Z1088,Z4779,Z1088,Z1088⟩,⟨Z1782,(R Z5338 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6044 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3854,Z7811,Z300⟩,⟨(R u88 Z1238 88),Z4878,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1995 u70 70),Z5463,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2815 120),Z6851,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4232,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1456,Z4993,Z1456,Z1456⟩,⟨Z2196,(R (R (R Z5596 u26 26) u90 90) u126 126),Z2196,Z2196⟩,⟨Z3078,(R Z7026 u70 70),Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z5229,Z1591,Z1591⟩,⟨(R u45 Z2332 45),Z5742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3372,Z7409,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7629,(R u65 Z118 65)⟩,⟨Z1115,Z4801,Z1115,Z1115⟩,⟨Z1862,Z5377,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6722 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z336,Z3881,Z336,Z336⟩,⟨Z1292,(R (R Z4924 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2049,(R Z5497 u126 126),Z2049,Z2049⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6883,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4360 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,Z5022,Z1494,Z1494⟩,⟨(R u107 Z2232 107),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3180,Z7078,Z3180,Z3180⟩⟩,⟨⟨Z958,Z4588,Z958,Z958⟩,⟨Z1612,Z5253,Z1612,Z1612⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5769,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3464,Z7453,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z172,Z3760,Z7759,Z172⟩,⟨Z1164,(R (R Z4826 u26 26) u90 90),Z1164,Z1164⟩,⟨Z1890,(R (R Z5415 u124 124) u126 126),Z1890,Z1890⟩,⟨Z2681,Z6786,Z2681,Z2681⟩⟩,⟨⟨Z360,Z4032,Z360,Z360⟩,⟨Z1388,(R Z4949 u124 124),Z1388,Z1388⟩,⟨Z2077,(R (R (R Z5519 u26 26) u90 90) u126 126),Z2077,Z2077⟩,⟨Z2947,(R Z6942 u70 70),Z2947,Z2947⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4416 u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1521,Z5046,Z1521,Z1521⟩,⟨(R u43 Z2250 43),(R (R Z5632 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3258,Z7132,Z3258,Z3258⟩⟩,⟨⟨Z993,Z4676,Z993,Z993⟩,⟨(R u16 Z1631 16),Z5279,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(R Z5793 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,Z7479,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31553 ok31553)
