import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29585 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 61027123601455) (lf 6862900447727854010392) (lf 61027123601455) (lf 61027123601455)) (node (lf 61028331806735) (lf 139651802185806) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 17181229094) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898505) (lf 107212987924510) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 8855364980474223640600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 1144027563506499662) (lf 1777875) (lf 1777875)) (node (lf 1144050111280365750) (lf 130857453863016) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3959676955) (lf 17047249022) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 11274649640) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668568) (lf 78074452492296) (lf 140752589668568) (lf 140752589668568)) (node (lf 3350935) (lf 8560118005998136262698) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 86869740339216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 900822184887795758) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 17181032462) (lf 66528037642281) (lf 66528037642281)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688749) (lf 1080947480969183256) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523123217) (lf 7379535399074901999670) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419347177) (lf 104465416306736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 13087211564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1080950779504066590) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 14966636582) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 6789167521225479897124) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777367054) (lf 1080971125838446656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638307647519) (lf 7822320299542938452008) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 104462731952136) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1153051258388316202) (lf 3293461) (lf 3293461))) (node (node (lf 128104984289447) (lf 376848) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 116556286296110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 6567833601843698991118) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 107214866432016) (lf 22541666230281) (lf 22541666230281)) (node (lf 132504104607913) (lf 105563317338136) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101206729) (lf 927843785873408058) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 103366441533496) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563219) (lf 10939760686) (lf 2080563219) (lf 2080563219)) (node (lf 33539064487963) (lf 113260301500446) (lf 33539064487963) (lf 33539064487963)) (node (lf 761883) (lf 15839518828) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 6936804524210208047140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348923201055662114) (lf 116561319788628) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1144019321196298398) (lf 837769590141796396) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564517) (lf 6494019600652427411464) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 1153025970023153712) (lf 3260709) (lf 3260709))) (node (node (lf 8560081976655523119240) (lf 16107044880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 12214796342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 93468420816916) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 109962438312073) (lf 1080971123154092056) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 9371900858127027437632) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443654372) (lf 127556100358206) (lf 16443654372) (lf 16443654372))) (node (node (lf 10330573011789929414664) (lf 14227767363) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029098) (lf 9371810767442782191646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 950362887279837232) (lf 778319) (lf 778319)) (node (lf 141304358904001) (lf 6789194543922755797030) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127005875298439) (lf 864774695634010128) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744825) (lf 12214255662) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 8781505937789120135176) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 1153051259596275772) (lf 3277107) (lf 3277107))) (node (node (lf 26941055131685) (lf 105561169854480) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 131954281152576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192090831) (lf 107763145932836) (lf 132507192090831) (lf 132507192090831)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 7822131139562495524888) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 14228095060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 103365502009386) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605750792) (lf 1008913530189774888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653869361651826838) (lf 8265096191712208519192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 1144046255204139120) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 134156257230956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579283) (lf 1008913531129298998) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211759) (lf 100066832859176) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 6789041405042750504968) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 7674692304856976687146) (lf 3178761) (lf 3178761))) (node (node (lf 31338833158153) (lf 954855485616750608) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 105561169854510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820840) (lf 6936714440123032567822) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622097) (lf 819738698689396760) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192777) (lf 9371954895824997842998) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 129754184122416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243006692703223812) (lf 1597486) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115288719513) (lf 819741997224280094) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901705) (lf 14161412144) (lf 8120901705) (lf 8120901705)) (node (lf 1144052310303654074) (lf 8560054952304818077732) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 999903581552459918) (lf 954873085252239432) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405495) (lf 100059182383148) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8560118009296671146032) (lf 3424537) (lf 3424537))) (node (node (lf 101716705222821) (lf 113254932529168) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 131949717749806) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 7010609502809062080526) (lf 7315742795) (lf 7315742795)) (lf 3457359))) (node (node (node (lf 79790579942186610048679940) (lf 131954482479120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16107700401) (lf 123155503644696) (lf 16107700401) (lf 16107700401)) (node (lf 1080987069898670280) (lf 9371900854828492554298) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 12215148598) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 10604183582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 2097375) (lf 1007691) (lf 1007691)) (node (lf 141304358985967) (lf 7674692301558441803812) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11275640994) (lf 123158389555296) (lf 11275640994) (lf 11275640994)) (node (lf 35738356228145) (lf 1144014369366392876) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 8781415865796572561416) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 8781496956978144444472) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 837769590141796368) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 109963645616186) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429613) (lf 114359142055956) (lf 68726792429613) (lf 68726792429613)) (lf 3375457))) (node (node (node (lf 25840603766799) (lf 107212987269150) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 7379562404179991855128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109332) (lf 8265096218100487585864) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443539668) (lf 17181425726) (lf 16443539668) (lf 16443539668))) (node (node (lf 10330573028832560971784) (lf 15033172035) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227823600260169882) (lf 900806795214782494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1062972119417978928) (lf 1827023) (lf 1827023)) (node (lf 141304291786944) (lf 7010609516003201613862) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 8486322021408760414342) (lf 83570936971280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728433) (lf 13825065006) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 9003074085033454960744) (lf 3424567) (lf 3424567))) (node (node (lf 59926403964965) (lf 109959484866576) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695947) (lf 113263120072776) (lf 1695947) (lf 1695947)) (node (lf 9372026984762366017742) (lf 130852890460196) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359083)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 9371657641756916432920) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 15033401440) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312604388730732592) (lf 127554758180906) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 360483) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1080947481775046680) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 950349690858405902) (lf 2023623) (lf 2023623)) (node (lf 13872496542763149099064) (lf 17181868148) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684845205) (lf 954870335869190202) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956079) (lf 123156577386536) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581)) (node (lf 3326223) (lf 9002857878166480322602) (lf 3326223) (lf 3326223))) (node (node (lf 57728186064937) (lf 3087368208) (lf 57728186064937) (lf 57728186064937)) (node (lf 15369576645) (lf 109959216431150) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205353373736) (lf 6272640660667535507470) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 107212987154448) (lf 10134610055) (lf 10134610055)) (node (lf 26941055115281) (lf 927825091356901400) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396716473473078771784) (lf 7379562422871689527354) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 141303419117745) (lf 101167015591986) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876947) (lf 109964249595950) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 927828389891784734) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368585) (lf 14161510460) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347548) (lf 6789194542823244169252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 109959484866595) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 12885426220) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 7010609521500759752752) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160357) (lf 139646432821264) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 139646433460270) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 8707709957593427836942) (lf 16040960235) (lf 16040960235)) (lf 3375445))) (node (node (node (lf 92919001325703) (lf 878288798956634136) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289668611578869858322) (lf 139648178307096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728707) (lf 1144016568390221882) (lf 1728707) (lf 1728707)) (node (lf 68727597867109) (lf 107764756545596) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546503) (lf 12886237248) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559963) (lf 819742001653530654) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728667) (lf 950362886474530852) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 1153024869706203172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 109959216431148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 7674638242969750470664) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 9003074058645175894072) (lf 3162411) (lf 3162411))) (node (node (lf 90068884532267570048622626) (lf 927843783054671888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668971721) (lf 131953878499386) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 8560054943508725055508) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 81605370723237347941498886) (lf 819744752982736926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 864774699660869656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 109959485259848) (lf 974937) (lf 974937)) (node (lf 8121147495) (lf 134153572876356) (lf 8121147495) (lf 8121147495))) (node (node (lf 972861642219094152) (lf 1335416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860077) (lf 9371873817837565493278) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517712) (lf 1071972722139840568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 7010555475006696325162) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 86864505847824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 983086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 96766553096206) (lf 16040911015) (lf 16040911015)) (lf 3277113)) (node (node (lf 59927477755949) (lf 131949449314320) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712331) (lf 13422755912) (lf 1712331) (lf 1712331)) (node (lf 1144046262788341966) (lf 96768163708966) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3441009)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 10200907800) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 139654083887216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363561) (lf 17181261866) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403094675) (lf 107214597963820) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1143997876692549656) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 14966489108) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 6936723459416915230756) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 139649252048936) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 96766150443016) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 7674728333653995716650) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335525) (lf 113254932512784) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 113257751363630) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 6936741461720796839950) (lf 132506789388457) (lf 132506789388457)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 1335312) (lf 13356032135) (lf 13356032135)) (node (lf 35737416572945) (lf 83571205586968) (lf 35737416572945) (lf 35737416572945)) (node (lf 16174948559) (lf 7600959380553625829434) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 114361155321906) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 116558434312338) (lf 123158389325870) (lf 116558434312338) (lf 116558434312338)) (node (lf 1531963) (lf 100066161770526) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 12751462462) (lf 14564270233) (lf 14564270233)) (node (lf 14020088509751603462204) (lf 8560081973902582349860) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 16107044908) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 7231862342004387381256) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 8781496952580097933360) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289417) (lf 13422362640) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 113261912113206) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 9003056021156922195982) (lf 16846282987) (lf 16846282987)) (lf 3490133))) (node (node (node (lf 92369178402950) (lf 878304192119652376) (lf 92369178402950) (lf 92369178402950)) (node (lf 837769598262853778) (lf 9371765728147973521432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 9371846814931498893376) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 134153036005436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 31337759301653) (lf 13825761358) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610995) (lf 7379562407478526738462) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321749) (lf 1062965521542905892) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 8781695104366632828964) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811084653856798556166) (lf 711652306021711888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691421881) (lf 1144030862041055276) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074085041038983332) (lf 9002839845076273135624) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 8560172059089269456956) (lf 3178801) (lf 3178801))) (node (node (lf 128655344099490) (lf 102262903357456) (lf 128655344099490) (lf 128655344099490)) (node (lf 7969930299079227113608) (lf 109964048269376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856700463) (lf 97867541135396) (lf 62129856700463) (lf 62129856700463)) (lf 3195235))) (node (node (node (lf 13825597574) (lf 1008913529518686238) (lf 13825597574) (lf 13825597574)) (node (lf 105015777091751) (lf 900803496411463704) (lf 105015777091751) (lf 105015777091751)) (node (lf 974919) (lf 954876378753957966) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 130855843250256) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850651272) (lf 1015875) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1423205656064114732) (lf 1080950780041494558) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1585320401457315920) (lf 1062977069569114216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 1153018273038991402) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663433) (lf 864777994168942608) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 954863182198259758) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841)) (lf 3244349)) (node (node (lf 26941189349391) (lf 139646433427472) (lf 26941189349391) (lf 26941189349391)) (node (lf 1941713) (lf 123159127523406) (lf 1941713) (lf 1941713)) (node (lf 62129856946257) (lf 104464745218086) (lf 62129856946257) (lf 62129856946257)) (lf 3195253))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 7084261376612771282968) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 123159530176596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 96768432144426) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398543) (lf 1144021518340046878) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925158) (lf 927825094175735832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 9372026969911710318676) (lf 1827033) (lf 1827033)) (node (lf 66528440295481) (lf 134155988795496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302683) (lf 878304194132918326) (lf 1302683) (lf 1302683)) (node (lf 35738356244527) (lf 92367030157352) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668560) (lf 6051171642093026263048) (lf 140752589668560) (lf 140752589668560)) (node (lf 3482023) (lf 8707691958588081111082) (lf 3482023) (lf 3482023))) (node (node (lf 31339370061861) (lf 1144001175226662928) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 102262903357486) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 6125057700878335901710) (lf 62129453998121) (lf 62129453998121)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622121) (lf 83570937135128) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 9371810780636921724982) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 107763951239216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 139648916504620) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617518104) (lf 86869472018462) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288969) (lf 14161362986) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 6936741473815424745508) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572064459407374) (lf 107215269625920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 900812292772921384) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 8707664940288851722288) (lf 3326229) (lf 3326229))) (node (node (lf 101716168335497) (lf 100059182383120) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 1144030862041055278) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110232232) (lf 6789194530728616263694) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 107215269134352) (lf 40133852274697) (lf 40133852274697)) (node (lf 12886352040) (lf 109961363914776) (lf 12886352040) (lf 12886352040)) (node (lf 16174948553) (lf 927843786141843514) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 104465953177656) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 13087244334) (lf 3691241495) (lf 3691241495)) (node (lf 67624059232307) (lf 116558836432926) (lf 67624059232307) (lf 67624059232307)) (node (lf 680011) (lf 16376291444) (lf 680011) (lf 680011)) (node (lf 14093884494345342271550) (lf 8560118002699601379364) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274378863047984037892) (lf 1144030866671910996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 900819985864507436) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 6936741458422261956616) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 9002947953457562779696) (lf 3309861) (lf 3309861))) (node (node (lf 8560118005452542083208) (lf 983056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 12214829110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 96766955749396) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 2885804043) (lf 107212585238552) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930803) (lf 837753101628162072) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311307415701) (lf 105561438748736) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443654356) (lf 129755123646526) (lf 16443654356) (lf 16443654356))) (node (node (lf 10330573028832560988180) (lf 14228676692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150620029082) (lf 7600959365160463040542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1040479) (lf 1004406082808283184) (lf 1040479) (lf 1040479)) (node (lf 141304358772929) (lf 6936768496512700645414) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 819747502366670982) (lf 900803493189845008) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197744817) (lf 12482723886) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719)) (node (lf 3309875) (lf 9003083068043453907004) (lf 3309875) (lf 3309875))) (node (node (lf 33538393350187) (lf 105561438289936) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 12885884992) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 114360215797796) (lf 140203907735783) (lf 140203907735783)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 8855148807692109463576) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 139652204838996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 104465013653546) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023082331250702) (lf 107213659013160) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076653868811560468630) (lf 8855392002071987912728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 139646433460344) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164280) (lf 17181802604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550660251) (lf 107214598537270) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 102265856147496) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 6936615357632695353352) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 8560136020396645777450) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999397) (lf 92367030124560) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 105561438289966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 7674584203072756809742) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 837753097467314200) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 9372026953419035902006) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314385) (lf 130853695766576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981044251920580612) (lf 107214597963822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107875993) (lf 837756396002197534) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973286937) (lf 14966718512) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084845) (lf 8707628904894762926116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 999903581552427150) (lf 1008916280780783688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405471) (lf 113254932529196) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990819) (lf 130851011411976) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 8707691961886615994416) (lf 3473689) (lf 3473689))) (node (node (lf 97318121808009) (lf 131948911902736) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 1144046255204073518) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 7231970431693979353102) (lf 7315742763) (lf 7315742763)) (lf 3490127))) (node (node (node (lf 79791760533807327459983364) (lf 13087211536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131954281685160) (lf 131951596797976) (lf 131954281685160) (lf 131954281685160)) (node (lf 696403) (lf 1080966173204283450) (lf 696403) (lf 696403)) (node (lf 68727597867123) (lf 134152767569976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 13087719478) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 10604216350) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 614427) (lf 950352990869733412) (lf 614427) (lf 614427)) (node (lf 141304358985919) (lf 8560136017098110894116) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125355601207458) (lf 1144037463741677664) (lf 125355601207458) (lf 125355601207458)) (node (lf 35738222010417) (lf 102262634922028) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241445) (lf 6789194527430081380360) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 8781505964177399201848) (lf 3227943) (lf 3227943))) (node (node (lf 32438747504683) (lf 927841584031383568) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 113262180548666) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177963) (lf 127553281785876) (lf 16175177963) (lf 16175177963)) (lf 3408225))) (node (node (node (lf 43432789811215) (lf 107212987285534) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855654) (lf 7600923333064909127704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 954873080487510088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 9371846796239801221150) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 1071972721602969648) (lf 2089183) (lf 2089183)) (node (lf 141304291655872) (lf 6567833617236861780010) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1035927981061849222) (lf 83571205406736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 14227767342) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257863) (lf 90169483231246) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 1153055660595642472) (lf 3506487) (lf 3506487))) (node (node (lf 59927477723179) (lf 113257751363600) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925323) (lf 116561655005256) (lf 1925323) (lf 1925323)) (node (lf 1144046262788374758) (lf 134151425392676) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 92369177608216) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 139653010145376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 129753781469226) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 1335340) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 9372026936926361485336) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 950362884998135822) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 6272640672762163413028) (lf 2056315) (lf 2056315))) (node (node (lf 1548443) (lf 1080971125435793466) (lf 1548443) (lf 1548443)) (node (lf 69823350956063) (lf 131952670539816) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 1153024870108856362) (lf 3375377) (lf 3375377))) (node (node (lf 57727649128457) (lf 360464) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 109959484866606) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 6936723447322287325198) (lf 132506789404873) (lf 132506789404873)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 13086588944) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605713) (lf 954846689523777560) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716465226540187664) (lf 7600923351756606799930) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107210014896) (lf 103366038880306) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108257235091) (lf 113262784528430) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717040758936) (lf 86869472034846) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368537) (lf 14966816828) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347516) (lf 6936768495413189017636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 352291) (lf 109959484866627) (lf 352291) (lf 352291)) (node (lf 140200686117023) (lf 13422362668) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852597349) (lf 6493992579054663139336) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 7674692308155511570480) (lf 3408159) (lf 3408159))) (node (node (lf 128104447385737) (lf 12214255632) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 102266795671606) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 8781496933888400261134) (lf 16846266603) (lf 16846266603)) (lf 3391829))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158002606098) (lf 7379517368183718068248) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 7822320312737077985344) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 114361826410556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224791) (lf 13087801408) (lf 12282224791) (lf 12282224791)) (node (lf 138001528627387) (lf 7084387480700872769566) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056395) (lf 1004406082002976804) (lf 2056395) (lf 2056395)) (node (lf 140204578824383) (lf 8707718976887310499876) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 30239724216359) (lf 13087244408) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 1144024264971190316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 1153055657374416952) (lf 3244331) (lf 3244331))) (node (node (lf 90068884478223274941366282) (lf 1008908577555300368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 12483231802) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856929839) (lf 91270471270436) (lf 62129856929839) (lf 62129856929839)) (lf 3514795))) (node (node (node (lf 113810124955783) (lf 878301993499017246) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091763) (lf 9371810764144247308312) (lf 105015777091763) (lf 105015777091763)) (node (lf 729111) (lf 1144024264971583560) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 17181474884) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667668) (lf 1597560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723839311917) (lf 8855392005370522796062) (lf 68723839311917) (lf 68723839311917)) (node (lf 12986944728738600517712) (lf 1062965523153518652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 7674638261661448142890) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 10603446288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151792) (lf 1015854) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 97866064740366) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 59927477723173) (lf 131949717749776) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663173) (lf 13422788680) (lf 1663173) (lf 1663173)) (node (lf 1144045712696983758) (lf 97867675353126) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3457393)))) (node (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 26941189365801) (lf 819738698689380376) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 1015928) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 97868346441776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 113262784528428) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 14161313828) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 8560036937906308562980) (lf 8523833451) (lf 8523833451))) (node (node (lf 10551960965571011592206) (lf 900827140743299136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576082975) (lf 8264961092519480180776) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 8560172049193664806954) (lf 3522833) (lf 3522833))) (node (node (lf 92919941079177) (lf 131948911886352) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 113258019799086) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 7674611224670521081870) (lf 132506789159081) (lf 132506789159081)) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 548880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 1143997876691910680) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 7822320309438543102010) (lf 123709085573321) (lf 123709085573321)) (node (lf 1990771) (lf 129754318340146) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 131952334995502) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 102265185058846) (lf 34638710399027) (lf 34638710399027)) (node (lf 761939) (lf 13154017348) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 8707655926492527198244) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 983084) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 9002857881465015205936) (lf 3522847) (lf 3522847))) (node (node (lf 128105521160329) (lf 13825064976) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 116560447045686) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1153055654555844622) (lf 16040943819) (lf 16040943819)) (lf 3539285))) (node (node (node (lf 109961364447366) (lf 900827138058944536) (lf 109961364447366) (lf 109961364447366)) (node (lf 1089971177395601554) (lf 7084387477402337886232) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 927847084408291392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 17181409340) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759301641) (lf 13826023502) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911211163) (lf 7600923336363444011038) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402717) (lf 1062972118612672548) (lf 8389402717) (lf 8389402717)) (node (lf 9445881518900173848766) (lf 1153051257985663012) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88859811120682653817520134) (lf 756688302966505488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691421873) (lf 131949449314348) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 7010609499510527197192) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 8707800054874742849596) (lf 3162419) (lf 3162419))) (node (node (lf 15704875170) (lf 1144016568389681168) (lf 15704875170) (lf 15704875170)) (node (lf 8560226109437932765320) (lf 113262583201856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438094895) (lf 101166076067876) (lf 69826438094895) (lf 69826438094895)) (lf 3260771))) (node (node (node (lf 13825720463) (lf 1080971123556745246) (lf 13825720463) (lf 13825720463)) (node (lf 135802505339063) (lf 900803496679899160) (lf 135802505339063) (lf 135802505339063)) (node (lf 581655) (lf 9371900865823608832078) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 134154378182736) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1597564) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 86869741076510) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441489) (lf 1071984268823871592) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293443) (lf 6936777505910978658346) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128487) (lf 900806791724777488) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 100063611633710) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 129751902421006) (lf 66528037642343) (lf 66528037642343)) (lf 3326269)) (node (node (lf 61026184060971) (lf 139646433460240) (lf 61026184060971) (lf 61026184060971)) (node (lf 1941701) (lf 131955220676686) (lf 1941701) (lf 1941701)) (node (lf 62129856946225) (lf 107763280150566) (lf 62129856946225) (lf 62129856946225)) (lf 3277173))))) (node (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 7379409281792660979736) (lf 34637770743847) (lf 34637770743847)) (node (lf 100948774286038799349235726) (lf 131955623329876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 97867943788586) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398537) (lf 11275624488) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 927825094444171288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 1144030862041350228) (lf 1777863) (lf 1777863)) (node (lf 66528306077785) (lf 17181769832) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269907) (lf 900819991971561526) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 11274666024) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564909264) (lf 6272532570977943535624) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3514795) (lf 1153022671085568042) (lf 3514795) (lf 3514795))) (node (node (lf 26940786647049) (lf 11274616848) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 900825483422728238) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 6493992582353198022670) (lf 66527500509225) (lf 66527500509225)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 26941189333009) (lf 1143997876691894296) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412305) (lf 7822320307239519846454) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347153) (lf 114361021104176) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 139651063988268) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242404392) (lf 1144001175226777630) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967257) (lf 14966669354) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 7010528450110397169700) (lf 16846315707) (lf 16846315707))) (node (node (lf 999886538786652302) (lf 1144021520621748288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 1144006672785571880) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 114358336749576) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 6936804530807277813808) (lf 3375385) (lf 3375385))) (node (node (lf 128105521160359) (lf 105557411610640) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 123153624596526) (lf 15503794375) (lf 15503794375)) (node (lf 1080992018976014504) (lf 6936768483318561112078) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408207))) (node (node (node (lf 40134926016521) (lf 109964249595920) (lf 40134926016521) (lf 40134926016521)) (node (lf 131954281685160) (lf 113259898847256) (lf 131954281685160) (lf 131954281685160)) (node (lf 16175079633) (lf 8855392020763685584954) (lf 16175079633) (lf 16175079633)) (node (lf 16846315699) (lf 107764488110136) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 139648916504622) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 123155906297886) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 16376389748) (lf 1007699) (lf 1007699)) (node (lf 115457101795695841518534718) (lf 8707691955289546227748) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348921001831055364) (lf 1080987068958376032) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260921) (lf 927841584031383596) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906709733) (lf 7010528434717234380808) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 1153051258790969392) (lf 3326245) (lf 3326245))) (node (node (lf 8560118009301034123400) (lf 1015824) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 139650191573046) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 97866467393556) (lf 68727060930667) (lf 68727060930667)) (lf 3391835))) (node (node (node (lf 1171471) (lf 107212585271320) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 837753101896597528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 1144019866925072448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 134706416615636) (lf 130854635290686) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84628054252196339615170568) (lf 15033172003) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150619963546) (lf 7822320294045380313118) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778271) (lf 1044951123838697520) (lf 778271) (lf 778271)) (node (lf 141303419248833) (lf 8560081975002093977638) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1035927981128999074) (lf 954846689523597328) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115557171377) (lf 12885426222) (lf 106115557171377) (lf 106115557171377)) (node (lf 6912794663) (lf 9003056017858387312648) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 1153055657777070142) (lf 3326259) (lf 3326259))) (node (node (lf 59926672416811) (lf 954873077803057168) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181295691) (lf 12885917760) (lf 7181295691) (lf 7181295691)) (node (lf 132507192058063) (lf 127554355527716) (lf 132507192058063) (lf 132507192058063)) (lf 3309929)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 61027123585067) (lf 711652312061558808) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 131956428636256) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 107763548586026) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389090457605750792) (lf 1144021519011135528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 14161084424) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466033208) (lf 134156391448686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627475) (lf 1144021519950659638) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 105564391079976) (lf 69823350956087) (lf 69823350956087)) (node (lf 942147) (lf 7010402333927667777544) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 8707709972986590625834) (lf 3293449) (lf 3293449))) (node (node (lf 57727112224777) (lf 92367298560016) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910645915652) (lf 1144019866924613678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751456828358694338600) (lf 8560027918612425900046) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 864774695634190360) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843385361) (lf 100063880609846) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314353) (lf 134152230699056) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243039678052057092) (lf 107214866432046) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288604825) (lf 864777994169073694) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901657) (lf 14161428530) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 1153014974101405732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140077751713934) (lf 1080973874818842696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 12214255660) (lf 140200686117051) (lf 140200686117051)) (node (lf 8929278100447367282850) (lf 134149546344456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 9002839867066505691184) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 8053440528) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 8322482222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 7674692289463813898254) (lf 7449960491) (lf 7449960491)) (lf 3539279))) (node (node (node (lf 79791760605864921497911300) (lf 13087244304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 10201530392) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 9372026955618059157562) (lf 679955) (lf 679955)) (node (lf 66528306159701) (lf 17181376568) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546515) (lf 12483584058) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 139648580960286) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007643) (lf 950356289404665892) (lf 1007643) (lf 1007643)) (node (lf 141304358953199) (lf 8707709969688055742500) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125355601207458) (lf 131954482544752) (lf 125355601207458) (lf 125355601207458)) (node (lf 11806208975238779568176) (lf 1144016568389681196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 6936768480020026228744) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 9002866893062316474424) (lf 3260711) (lf 3260711))) (node (node (lf 25841543503883) (lf 1144014369366392848) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107668906181) (lf 116560715481146) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177957) (lf 129752305074196) (lf 16175177957) (lf 16175177957)) (lf 3440993))) (node (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 7822284261949826400280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 9371900862525073948744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 127556503011396) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094446217) (lf 16107462768) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 927828392710619166) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 1044951124375568440) (lf 1826975) (lf 1826975)) (node (lf 1157564758318907584) (lf 6789194546121779052586) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1384489) (lf 1143997876691730448) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 15033172014) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 91268994875406) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 1153055660864077932) (lf 3522871) (lf 3522871))) (node (node (lf 33538393350181) (lf 113258019799056) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 123158724870216) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 17181212708) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585039) (lf 7084306412609045069848) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 16107110512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363565) (lf 130853293113386) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422724115) (lf 548908) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 83571206193176) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 1062965520066510862) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 6494001601647080685604) (lf 8523849851) (lf 8523849851))) (node (node (lf 1548437) (lf 107214866939962) (lf 1548437) (lf 1548437)) (node (lf 34638576148527) (lf 11275272232) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 8707718980185845383210) (lf 3440913) (lf 3440913))) (node (node (lf 57728185999369) (lf 100059182366736) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369674949) (lf 1144024264971190318) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 6494019603950962294798) (lf 132506789404841) (lf 132506789404841)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 13086605328) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446957) (lf 1080947480969199640) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 864793391090106426) (lf 14027448521) (lf 14027448521)) (node (lf 8892402629997261095088) (lf 104465550524466) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 116559171977262) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495894168) (lf 86869740470302) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 12751364158) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675216444) (lf 7010555471708161441828) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 417827) (lf 109964250021960) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 14227767340) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258181) (lf 6789140484234552836104) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 8560136023695180660784) (lf 3440927) (lf 3440927))) (node (node (lf 101716705222793) (lf 12482723856) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 105565330604086) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 9002947934765865107470) (lf 15906726091) (lf 15906726091)) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289920815357025861650) (lf 7600878297068635340824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 900825486644019264) (lf 1728659) (lf 1728659)) (node (lf 66528306045013) (lf 127555966140476) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 13423108168) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 837756400163045406) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 950373881590972452) (lf 2056347) (lf 2056347)) (node (lf 9445881521099734106334) (lf 7674728330355460833316) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 56628540203047) (lf 139651063988344) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047669808) (lf 1144027563506122796) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 8707655911099364409352) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 8707718990081450033212) (lf 3391789) (lf 3391789))) (node (node (lf 90068884532267569981440010) (lf 1080966172666970128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906121) (lf 12483264570) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574799) (lf 93469494558756) (lf 69826572574799) (lf 69826572574799)) (lf 3539297))) (node (node (node (lf 10604372102) (lf 900827138461597726) (lf 10604372102) (lf 10604372102)) (node (lf 101717107957927) (lf 7822320290746845429784) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 1144024264971616328) (lf 679959) (lf 679959)) (node (lf 8523800631) (lf 127557308317776) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822186296669536392) (lf 1015843) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1423172670715281452) (lf 954849990474891294) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1585320401457348696) (lf 1062972120223285308) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 8560081977201117233194) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 819741997224149008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 17046683694) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 104463134605326) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 11068532865974057410602) (lf 1144046255204073488) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1941707) (lf 139651399532616) (lf 1941707) (lf 1941707)) (node (lf 1974385) (lf 101166210285606) (lf 1974385) (lf 1974385)) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 837753097467297816) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 17046683768) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 101166881374256) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013723795) (lf 123158389325868) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 10603560990) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 14966620196) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 6494019616045590200356) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705583) (lf 7379535391378320605224) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 101164197019656) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 8781695107665167712298) (lf 3178773) (lf 3178773))) (node (node (lf 101716705222823) (lf 8053424144) (lf 101716705222823) (lf 101716705222823)) (node (lf 6912860231) (lf 1144027563506122798) (lf 6912860231) (lf 6912860231)) (node (lf 1080992019110461640) (lf 8560054940210190172174) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424585))) (node (node (node (lf 1122313) (lf 1597456) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 100065759117336) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595529) (lf 900822188109135930) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 130853829984306) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 131954482479150) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399019) (lf 105563719991326) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 13959323728) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 1153018272636338212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 1144019871287689398) (lf 1015852) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7315693605) (lf 6494001586253917896712) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 1153024870511509552) (lf 3178789) (lf 3178789))) (node (node (lf 6789194545579406164104) (lf 14227767312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877828) (lf 123157516910646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 90169885884436) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 109962438189190) (lf 954870333587488792) (lf 109962438189190) (lf 109962438189190)) (node (lf 1089973376418857106) (lf 7379535382582227583000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 927847084676726848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250566740) (lf 107764890763326) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759285257) (lf 14227767331) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610987) (lf 864777997927317534) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369941) (lf 1071972720797663268) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 6494019617145101828134) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120685952352403462) (lf 83565836697616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744829) (lf 1144046255204073516) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449944167) (lf 7231970428395444469768) (lf 7449944167) (lf 7449944167)) (node (lf 3195187) (lf 9002947960054632546364) (lf 3195187) (lf 3195187))) (node (node (lf 128655344099490) (lf 900825483422728208) (lf 128655344099490) (lf 128655344099490)) (node (lf 8560262138234951729288) (lf 116561118134336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110620845065368920025317422) (lf 103365099356196) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309923))) (node (node (node (lf 113260302033030) (lf 107212987891742) (lf 113260302033030) (lf 113260302033030)) (node (lf 101717107859607) (lf 9371846792941266337816) (lf 101717107859607) (lf 101717107859607)) (node (lf 974871) (lf 113258020143182) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 17181573200) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595987) (lf 17046683683) (lf 2080595987) (lf 2080595987)) (node (lf 12886450362) (lf 1144001175227400222) (lf 12886450362) (lf 12886450362)) (node (lf 1153045214564909264) (lf 1099008065611399276) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3318163) (lf 8707664936990316838954) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 1008893184392282128) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 100063880069166) (lf 581699) (lf 581699)) (node (lf 66527500738633) (lf 130851414065166) (lf 66527500738633) (lf 66527500738633)) (lf 3350935)) (node (node (lf 26941189316623) (lf 711652307095502872) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756332376260) (lf 13825409102) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856913489) (lf 129753513033766) (lf 62129856913489) (lf 62129856913489)) (lf 3309941))))) (node (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 7600770210677578252312) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 14228062292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 101166478721066) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225005488064806920) (lf 878301994170105896) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 9076626847213796245654) (lf 9371873814539030609944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 131949717815408) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 130857722298476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1532059) (lf 954870335600754742) (lf 1532059) (lf 1532059)) (node (lf 69823350956091) (lf 900812289283047464) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 6493893499862860808200) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 7010609518202224869418) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 864783491727163408) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953868501719538221060) (lf 927847081589604398) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807751488355205487820872) (lf 6789140487533087719438) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688745) (lf 10200924184) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 900819989085880374) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347121) (lf 127555160834096) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46730922074117) (lf 1335342) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115288719529) (lf 10603577374) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 11811840048) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 7674611236765148987428) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581552459926) (lf 954873083104755784) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 376876) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 7010591507102250238000) (lf 3408153) (lf 3408153))) (node (node (lf 128104447402121) (lf 109955994992656) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 131949449314350) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 6936804512115580141582) (lf 7449976939) (lf 7449976939)) (lf 3440975))) (node (node (node (lf 40134926082057) (lf 123158389325840) (lf 40134926082057) (lf 40134926082057)) (node (lf 16107577512) (lf 116558433779736) (lf 16107577512) (lf 16107577512)) (node (lf 132506252353737) (lf 954865383637680186) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056519836713138) (lf 127555697705016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 139651063988270) (lf 10671562903) (lf 10671562903)) (node (lf 32439015923739) (lf 131951999451166) (lf 32439015923739) (lf 32439015923739)) (node (lf 679963) (lf 2097363) (lf 679963) (lf 679963)) (node (lf 141304358985975) (lf 9002839860469435924516) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10773348923200854310916) (lf 123158389522528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260913) (lf 100063611633708) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 7231889363602151653384) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 1153055656837546032) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034107016) (lf 17046683664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 110514274869385) (lf 105565599039546) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 107762072190996) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 43431850270731) (lf 1144021517937393688) (lf 43431850270731) (lf 43431850270731)) (node (lf 34638441930791) (lf 9371783742546483036184) (lf 34638441930791) (lf 34638441930791)) (node (lf 972894631594852500) (lf 1144019866925105216) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 134706416615636) (lf 134153170223166) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988168) (lf 15033720928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224218816401005428890) (lf 900806794946347038) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843423) (lf 1062965522348212272) (lf 1843423) (lf 1843423)) (node (lf 141304291786976) (lf 8560118003799113007142) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1035920284480454790) (lf 1080947480969019408) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197728441) (lf 13422362670) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040927463) (lf 1153055654153191432) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1153055658985029712) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898341) (lf 109959216431120) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214667) (lf 139650862661696) (lf 5302214667) (lf 5302214667)) (node (lf 140203907735759) (lf 129753378816036) (lf 140203907735759) (lf 140203907735759)) (lf 3342697)))) (node (node (node (node (lf 106663500726406) (lf 3187075) (lf 106663500726406) (lf 106663500726406)) (node (lf 61026049810447) (lf 711652312329994264) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 15033368672) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488242360368) (lf 114360618450986) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1225023082331250696) (lf 13086605356) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 35737953558569) (lf 1080947481506611224) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 14966439950) (lf 1728663) (lf 1728663)) (node (lf 13872496543862660726840) (lf 17181818990) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269909) (lf 900827140340645946) (lf 1269909) (lf 1269909)) (node (lf 35738356146207) (lf 109962437656616) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 8781289765007005958152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 8781496949281563050026) (lf 3326217) (lf 3326217))) (node (node (lf 31339370061833) (lf 1144006672784883728) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295834821) (lf 954873077803057198) (lf 14295834821) (lf 14295834821)) (node (lf 108807751488355205487591464) (lf 8781388847497343172622) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 107212584452112) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605737) (lf 900803493190025240) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192721) (lf 1144014369366966326) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 17181311024) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243039678253408260) (lf 107215269134382) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105565532897448) (lf 900806791724908574) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272277) (lf 14966734898) (lf 15101272277) (lf 15101272277)) (node (lf 68727329366077) (lf 6567833613938326896676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 109964249989192) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 12482723884) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 17180983304) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 1153022671488221232) (lf 3522841) (lf 3522841))) (node (node (lf 101716168319113) (lf 8321875984) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 139646433427502) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 8560136005003482988558) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3244369))) (node (node (node (lf 79791760605869319544422404) (lf 139651063988240) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 63225610002451) (lf 10201563160) (lf 63225610002451) (lf 63225610002451)) (node (lf 1745107) (lf 102262903865402) (lf 1745107) (lf 1745107)) (node (lf 68727329415253) (lf 104466221613116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 6863008537417445982238) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608356753915930) (lf 1004399484933111844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953151) (lf 9002857874867945439268) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15302172834) (lf 131954482577520) (lf 15302172834) (lf 15302172834)) (node (lf 11806208975238779568176) (lf 1080973869248479276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 7010555456314998652936) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 1153025970560024632) (lf 3326247) (lf 3326247))) (node (node (lf 32438747488267) (lf 864793387331960848) (lf 32438747488267) (lf 32438747488267)) (node (lf 128106595131529) (lf 123157785346106) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957302051044) (lf 130851816718356) (lf 131957302051044) (lf 131957302051044)) (lf 3473761))) (node (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 864774699392434200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729159) (lf 1080973869785677896) (lf 729159) (lf 729159)) (node (lf 8523817079) (lf 129755526299716) (lf 8523817079) (lf 8523817079))) (node (node (lf 828746454143238280) (lf 16107724912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311931) (lf 927828392979054622) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1062965522885083192) (lf 1843297) (lf 1843297)) (node (lf 141303352131776) (lf 6936768498711723900970) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 26940786663461) (lf 756691601501437968) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933595545776) (lf 16107044910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911047) (lf 93468018163726) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 1153055660998295662) (lf 3178809) (lf 3178809))) (node (node (lf 59926672416805) (lf 123153624596496) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027415749) (lf 131954818023496) (lf 14027415749) (lf 14027415749)) (node (lf 1144046262788374734) (lf 93469628776486) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3375473)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 7822176175558769311768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 16107143280) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 134151828045866) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 1597484) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 1143997876692516888) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 14161182740) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615723) (lf 6789149506826970382372) (lf 8389615723) (lf 8389615723))) (node (node (lf 12617728148) (lf 107214866972730) (lf 12617728148) (lf 12617728148)) (node (lf 34638576148511) (lf 11275305000) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 93467615510536) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1153025969620500522) (lf 3457297) (lf 3457297))) (node (node (lf 97318121824421) (lf 102258474057744) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404162) (lf 954876376337989678) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388489) (lf 6789167509130851991566) (lf 132506789388489) (lf 132506789388489)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 286736) (lf 11208417415) (lf 11208417415)) (node (lf 62125695672337) (lf 83570937151512) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206735) (lf 9371810782835944980538) (lf 15101206735) (lf 15101206735)) (node (lf 9445818464106941382832) (lf 107764085456946) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295441557) (lf 116561319460910) (lf 14295441557) (lf 14295441557)) (node (lf 105565532782744) (lf 1144001175226794014) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272217) (lf 14161526846) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050138345532) (lf 7674638258362913259556) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351843) (lf 1144024264971190307) (lf 1351843) (lf 1351843)) (node (lf 140200551866551) (lf 15033172012) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258149) (lf 6936714436824497684488) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 8707709976285125509168) (lf 3473695) (lf 3473695))) (node (node (lf 128105521225897) (lf 12885426192) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 109963377180726) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1153035863346249742) (lf 15906726059) (lf 15906726059)) (lf 3473749))) (node (node (node (lf 110512261243017) (lf 878301993096364056) (lf 110512261243017) (lf 110512261243017)) (node (lf 133603213631667) (lf 819738703118647320) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 900825486912454720) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 129754989428796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 837756400431480862) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021966727823514) (lf 1004417077119418404) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445881521099733975230) (lf 8560172045895129923620) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120685952419553314) (lf 139651063988348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187618913452080) (lf 116556286296108) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 8560117987306438590472) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 9002866895261339729980) (lf 3457327) (lf 3457327))) (node (node (lf 12483649698) (lf 102262634922000) (lf 12483649698) (lf 12483649698)) (node (lf 8560262142083443769540) (lf 139650460008506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574767) (lf 96768029491236) (lf 69826572574767) (lf 69826572574767)) (lf 3162467))) (node (node (node (lf 113260302033030) (lf 954870333990141982) (lf 113260302033030) (lf 113260302033030)) (node (lf 101717107957911) (lf 8855337958876459368472) (lf 101717107957911) (lf 101717107957911)) (node (lf 778263) (lf 8855392031758801862734) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 129756331606096) (lf 17114783987) (lf 17114783987))) (node (node (lf 972878684850667656) (lf 1335420) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1423205656265465914) (lf 9371900839435329765406) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1585320401457348688) (lf 140750642372676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3252619) (lf 8707655929791062081578) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061863) (lf 837756396002066448) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620096901296) (lf 900819985864507438) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266164902) (lf 114358739402766) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195197)) (node (node (lf 26941189349415) (lf 8322482192) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712325) (lf 116562057658446) (lf 1712325) (lf 1712325)) (node (lf 62129856946281) (lf 103365233573926) (lf 62129856946281) (lf 62129856946281)) (lf 3506545)))) (node (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365777) (lf 927825091356885016) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434569) (lf 17046683772) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 103365904662576) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 131954482479148) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 900806791724892190) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 14161330214) (lf 8120901717) (lf 8120901717)) (node (lf 17114816755) (lf 6567806592340562624548) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777399822) (lf 1008913531800387648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705567) (lf 7379562412976084877352) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 103363220307976) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 9003056036550084984874) (lf 3277077) (lf 3277077))) (node (node (lf 97318121824393) (lf 139646432804880) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 1080980466318344238) (lf 5302181895) (lf 5302181895)) (node (lf 1080992019110461608) (lf 8781415869095107444750) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457353))) (node (node (node (lf 13745036271621) (lf 107214597963792) (lf 13745036271621) (lf 13745036271621)) (node (lf 91882494582086001678942224) (lf 102264782405656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353743) (lf 900822188377571386) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846332147) (lf 17181327410) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 13087211566) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 109961766567966) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 15839420524) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902398014) (lf 8707664933691781955620) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 116561319755860) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656606) (lf 17046683692) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 8707718983484380266544) (lf 3227941) (lf 3227941))) (node (node (lf 8560118009301034123428) (lf 15033171984) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 131953610063926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 91269397528596) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 900812294652502150) (lf 1008913529116033048) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8929061901273685835922) (lf 7600896311467144855576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 9371873836529263165504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615636) (lf 114361960628286) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010609527555859234970) (lf 864777998195752990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1062965521945559082) (lf 794719) (lf 794719)) (node (lf 141304358904033) (lf 6936741474914936373286) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 100616656707719) (lf 10200743952) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691389105) (lf 139646433427500) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274567) (lf 8560136001704948105224) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 8781695117560772362300) (lf 3227955) (lf 3227955))) (node (node (lf 128655344099490) (lf 927847081589604368) (lf 128655344099490) (lf 128655344099490)) (node (lf 8560262142083443769480) (lf 123158187999296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203907735787) (lf 104464611000356) (lf 140203907735787) (lf 140203907735787)) (lf 3342691))) (node (node (node (lf 26939175854089) (lf 89620801880094) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 7822347312344609701912) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038938879508502) (lf 1144027563506466894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 129757942218856) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595979) (lf 17046986878) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 1144001175227432990) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 1099009165123027054) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326211) (lf 6936804527508742930474) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999399) (lf 86869471903760) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 1144014369366392878) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 134149948997646) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 61026184060967) (lf 86871619387416) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 13825441870) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 134151559610406) (lf 62129856913457) (lf 62129856913457)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p29585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14041ae8361209e045a854d03f10011ef641187bd08fd429e33b867b0a5941b627590750666125436b502d861640b483650a5a08e0d52822c4cd206d13f62738447096a13f2816c73105de40b23c4c78b0f1140ee3bf872506a2038c175903a8fa31f441779044a14720a43d4c7f50f51428602180e6a0ff1394192907ea13f137c339869d0632427635f904109e9426e7de82e4a13313b419c8f88a12f12a484ac57f0d1d424e19482fb06d9412e081904a89e3128c21484f0a123114c26b508f80863462846c4790781422e34a9036a113111427e508780860382842c4ed210941fe34a907f1ef142161958f88a0af1dfc3c388230fa61cc43e89057023940ce81980bd0faa047439dc78b0e751da64038768a1071f34840c8070e5141fe1709036a017402c08e5045a08a0d4283ec817102a1ada83dc77f0f0e208c3e987310fa2047426084f4a05f0c34817903ca00f401c41050798bce104283bc4eb0666049c26a86d6a0e702fc18b9072a0eb13ac1998f7ca09b41343985073894e137c080905f023941c6350869f0a591ce639c904506a53ce61078f38a0df13ac35183390db911a6227846888cb0e3c232506d81864082835c787201e047a834c5450b9d0d2e721834b1c41419e0698f7ca0cb028c0715063889e1192830c7d30fa1417e7c780e2a0bb02f4810505b8d460bf282cc29106a9415e23984f4a0ab08ac1aa50538d320bbc35a50518bbe178c296504f81ee00a4815501989c64062826c8230f91412e276832f01a6049a80cc4f50f92208c398882120311c9e250844b0e4d1db63c5876ca0933dfc1a890478fa241163e98786a087406c3d950418f9240fe4118820a07b138c33a830d0d7d40ee0518116a07302dc08b503789c619d419286bea06b0cd40698f88a067129c27a50318d7e40be410902d90461dfc1a8502b8162003a814c4e70a01409e1d183dea04b3e8435a5023902e2052810c4e5060a040408e501f8f721f4c40e86b48f6b201c3da501d89c61a5480186bf102a406e40b88248e4f117c07187b3102e1c9a80cc11d08fa1afa80bc0c701e540562b386d4a0271ad427a8fa19f422052808c06b0119403e3e98738a01b1f443e9880aa0170d44804c731200f208c3bf5005819619f414250038d2a1ad27ddc4e71f75050e00d8142a0030e3c2334575853e12b407345738aea15cc24b45bd8b7a17aa7ffc6a31ffb19f436b4fdd827215d47ee409f8a46149c04f825c9ff7202c396c7d30e593fe62a2859e9fef15241e285a083a304bc16281e903a13fd62b885ea9fe718b412241d98b6e07627f8c6230a8a15b40d0859e9fdf15b40d0874a9fdb018c10381d29fd704f4320825a9fd304f4322825a8f2b1f1c3ca4fe787ea135a7f2c3f309ad3f8e1d3800e9fc30dec22c838a8e7f04f4002825a85eb1cfc3ff877905e93f7e25884969fbb00e40b4410d821a003a7edc54b029d1bc637880028deb1bd40014fd98aa2173a3fcc7f910221f8a3adc37b0a7e11641c6472f901e1d6a383c0e70e0e1cba7ebc65b015a1ff637e87fc8ea71d7c3ff87529fab15440a547fb8072125a3efc7930df31fac3fd46f3812a18f409a878d0f261bcc37c875b0e3e1fec1298659053202aa3a5c03302cd1d1e2aa814b826e052a380c80f0e8d1bde37b874a8adf143c38087de881f0e0401a840f0ade0eb20e8c5ab03a116d62d985b509ad3f4e2d885ea8eb31d1c407875882c314b400781610a5a003c33f8fd181aa0a227e7c6410cc13f3638e80ac9f9716dc0ed4fc9812a09423b0c6f90ec1053e09b814e8e430dfc2ab83968dfb1bf43904fc7826e152c0a54751901e1d423aec74910221d727e2c4b108d11e463ff87909f87190412e4fc18352052609b8148829b04dc2ab814c828f14f400b81469f7f17040ee4fbd8b7a076a7ddc4af09fd3ee60998025040e05627dbc8230e6135862b3859c9a9315242ce4d4588fe1cd440387be9a1f04f4082810704b934364e18a4d00862fc25a8c0210ac20562581cb030b062d42106cd0d041a343c1058d48841b08541068d049a1b3514686820f1ac13ed6337868f1f670d54382c805100e1e0a381c80910161c0c382879f0e5a0f0423d80e49f631fd43cf4faf957e2b242bf8ac68b4b18ac2d1c5a50a22168a7d6c4e7089e12bc24b4d3b82f605bc69d4fab89ce10dc1f48412879b040c09243c5879a0f1424b46a58b7e076a163c2c705823bfa1f0c6a70d4a14b21edc3e1090a0f6a7d4c1370aae053a2ddc0691f4d16e62dd85b909ad03d625c80f49f4f27f40368a069f4b04140074fa3897203da2c8c7cb0b1f205c3d945078b22141c2c74fa1902e1f2a7cfcde10352388a7cec4eb092e1b1c26b47ab8e0a1eaa23bc47d08ee1afa7cdc4e907460fa421a84129f331a8c36c4f9789ce110427e4f9587d20ff27c9c6a30c8a09720efc5bd03bd17c628e85230c8a17b436e45ef8be2146c2f74f9181ce3e3e39888230e493e3635f82e18e721f4c41540f983ae076c08385bf0b82135a077c0f9091203ba16fc2e109aa0b7a2d6c55d0b5a17727c5c5470b393e2608581269f0f015c1ee4f8591e623c42964f83895a0a643464f8186163de27bfc4df0936136427a4f7d8206049a7bdca4d17c60a445e04f79818604727bbc4df085e129c27c4f75894e13c27b9c5270a26053a7b8c09b04b5) (ReplayFast.packedGroup 6 0x33400751338cde44c634a86bea09f12241e6466987d21042331c6690a2a198a393c4a10ca6137422f87270b1e11f4827512f8d3a0c5c7c6512d8996101288fc4d90ca6441e279859108bd43d606680a0a1bb16e42f650db8586133a84fc67d0dad3f460af8fd09a7734ec344507b8c9211b282bc6f10e393fb63298f829f93403427c4d3b88f20ef25a8c57f0d21208e3e684f8902f3edc385c7c909f11bd63ce87c70afe0ef423c868e814b0044052804d0dea1c2a408c3a307ad203e06a802f092d11ae32480a308d5201e067800e900b138488f47f589b6441a3f6c4df20f51c0e26f90568c8712ac38145f18c8617c207cc13b01f11fae08090da8fd3040487a47e78cea43723eec4a5213d1ee621e87b88287150c0a147db82623fb23ecc1791a751f5e09a8fc88fa706045a84147825e051a08fc4e5023d13e626f84f884a704d41294255826a0952128c13504a10566098815882bb04c40ae41578262055a0e9c13303a5075609981d487130dec1c4438b86f60e2a1c3c37b070d0e361bd838c828304bc0a0440589c2101222fc44b08bd116e225845a89ef137c27b46bf89c61afa091c4e50245046e272811a8243139409046c189c61b0235ec4e30d791b1627186c488171384205440989c21022201c4e10805101e2708406828b04bc0a247998fa61e6238cc7d30e311e863e987a08f7f20443df46f590221bd23c7c8110f1d1dde40887768e2f1fd438b447f900e11fa3e3c80710091e6e40b879a8eab205c3aa45af904616ba267c823099d1dce41187728efb1df43f647c58efa1f9a3cbc77d0f2d1c363e3870c8ee31fac3b8471f8fd61c7a3e1c80f0f850e8640783a08de3203c37845af8fd216ba287c7db0a1d1f0e3eb850e8f831f7428747bf8fb2143a267c7c3099d1e6e3e284ce88ff1efc23f47998f8211fa1d0c79907411bfe3cd83a080071bfc001512b8cde435634e810121a944a62b0815b8262056a278c4df09e1449e061811d89ca0472279c4df09e54496320809d04ee096a232c4b108c9448e08180c7024d1b0e27186c29f0719cc7c14f8189ca3e0280ac4eb20291d6e00c875a8e9704e43a543cd89da0f327e1c13d1f851a9609d86a49f3313ac7cc4f93827a3e4a0efc13b03bd0e5e1bf83968c8f114c32340a188aa02820b4c13902d105ae09c816a83af04ec0eb450389ce140a27fc4e709fd059e09c816682cb04e40b241638272058a236c44f08d9119e227846688d7113c235441389d2104a282c4e70a090eb61c083ac83bb04ec0ee41db8276076a20ac4e9082910462748410882f13a420b441989d2106236ec4eb0db91b5627586d48db313ac36c425d827a097212fc13d04bd096e09e825a84b304f412c4f71827a3dc2095c4ed0255049627681249f1313b47c4412789da049a094c4ed02511b5e27586d68db713ac36d5115896a4452868c33521a1076609d81d89fdf04e47f74fbf82763efa7cbc4b51f2d04b6276812ca2430bfc7bec4ed1ef90e961d28496a23f046c26584049eeb129c26f80e721063dd288ec4a71efe1c1e38387d4a23742a4346506789d60cec8335119817e09c280ac67b2029445e8558732a22b139c22084fea2271e2c40e508989ce42223cfc7f508f21e7c1e05111818e426227ac4df09e9441e2529106a21f1a64809510d85061ad286dc0bd21b5442e0738ffb0d1d442621b83fca20f205435a510590061a22881c4e5017a0472880c705069d43fe8038354a1fb028c234473188e61cc287dc77f06a51e76403879ca1f3420c06f50f7a1c6039a394c729100e1e0c1a850bb89c61a7485d48218d1e20043ffc82309c6208435f475f8ffe1d7a80dc69d09c60c6433a86be8eeb406c3ba5019a03211cc2388f8ca1eb129434e831f203143ce339868e9ffb13b419d8ffc88bb112c22e50b989ca42e2398c4e506aa1dfc3c18823100e1cc4402811d08fa1a3a5a7c5810b0a2d3a878c39b078143be3d18712a1db1cc441188010d1d1bee00187c70df540ce27290329f7b04ec7de50eb817a038a83cc04101cd3de627283251ef13ffe2758ffe9f9703bc07880cb055d1ee61d190788f171f4c3dc471b8f161c6a3d1c8230f4503a609d8fca81bf03a423980dea1bb0c8c86e50e9a07e1fba873c311164d43963b3877ea1c742043c14465889e1192800c44f200143863ea90df8f120d5a3f9c7f50fe5426e33e909b20dd43760a982708eaf1fd43ab50db8d3219bc86a500b89ca402a40ac68d05070a0c40a50d9860a02f41a89009204141ae272822900d241ac1a950d7a0461e0284dc6a3066e042c84d50d5863e3e362718f8ca19712b486550d3a15e1a32818c4e32061434627680d3021604b2867c57f078143361f484d6a13b137c26d869521391ece26e87b2a197038c864cffb0d190a0e40b880285030a0424a82828f671a54337844b093e194c3d950c7817a1c9a862c6e106e1423684686889f1b3e3408e50c3816e430606584b301e542fe225865308bd40d62769034a17b0bbc1a84fff866e3ffa85dc66f060e40c285cc11d216f40241aa50b5881a01ea859d00706a51ece22f87b30f72205c3e98803104a207434486bd216317dc35850af8b1e200a856c66f2039404e26f84a509b6404a7e2c44f1f8942ae40b87748ecf208c3b3504f90061a32280c10309da031c25b8f7d079a)) (q (ReplayFast.packedGroup 6 0x2eec9288a46a4d70a34051866f24aa49aa933c2a70ef60ab4051828d07a2499c5d9867317aa494c935c77b1799499e15382ad01460a341e892671812304422584df09b22f0c339926b017e307c34e8319203640dc41288270836163c3e3908108fe117434780e507660e142bc803d07b62fca933c2a7055a028c1e8828d249619bc94784db24ce2eec14680a3054e0ab41e8924b251e136c3ee528f8cde2ef480d88270f8e1a34946c65318054a2e18c832515753c360f081ef03da3c3279bc1e703d23cda944c555029d4a1e061912ea50b2dbc5e881cb1671495e0819256a50713648635281948e2eec561907317990f4625283d0a4ff02f482f9102a4fb1b0c854868ea4f71a3c2bf8bb6a333010c8cc5279897e13d293bd04109e52a2606180bf14190f4624f84ad15110f261e883c9092d15ae2b58569092d49a626c845ea4cb079c0f68ef8a4bb08b4306523389b210bc81b51698cea40de91984f291f319bc33989cc83ef07641af836105fe49d470c8e2f1c7e380415f81f716c51dee8b49265055a0bec15c80a3054e0a341a18663206e0bfc195836124ea3a4493480a3149e23e45e18c1f11ea30245658b7305ee12b405f86730c9a19548f8925d0ef609c434d81550add493e05f80e2a06f45a493282ad05f6041c05180b9012e026c84282e30d260ab4153828d24d2293c5e18c1f159612b405f924f206d49a69348ac31816291c5dd908b095a02fc9275269893e1c9c26e926924d545a614682a7055a028c9329169055a041c1959256a4eb393c1b08e5aa2d329345e08c1d180e2b2406184a122d2038a939c66f24a9444e8899002a2371a5488d86bea4e34184279526f8d1a49b680684f2a4d7499c52752698cde19cc52c4c298cde19cc61452678ca6434a932c2ad05f60cb491a9263813602e2930c4ad0f8e4204347847d01c5497e17186a505bd2b4605e8ad0887f10fc281525d8cea02fc07187251f6e1d9c81f812104e2084c362525b898212fc7c65259949a2f4c5e08c1d180e02fc80d84a1249d495e09380cd01711db63b6882ca4ab127c929c65309ba434a928c0bf2036493e413908101c5493605f90caa497302c24f865309ba434c924c6731789491e2228502a48b40a41ac8489024d490e7c190a9203549065e08653178548fe1d1843d07bd48f621784f6a4770c2c06187ed06a148e602b82ab246f032c7d15235820e478a8f3d1e709e948ce3ff87c8a4630a8402080dea45f194c346522da29a3e3c8d94fd9845a175c30745b78b6e3f62915c327164d48a68bf8408a44f1a54337915ca44b1a7418e86bea0f30a8483c5045a08a1f22911c439082948860168058a43f0e0c26b521d8d2a194c8ad521b87d21ee27f6cfed243340347bf5217873601ac2045215864e47ea909c325213948461cd806d0811483e26c84f2a41b179c208520b8bce1b6a904d04d1efd481e17086c2a40b01a4046520385d61ad2900c0430afe45628ffc31d22f947f619091fb80d204828fcd0710da947de18b810123eb1f247db91268b8317040ed51f38636047a8f8c76b0ed2403c8f7c8271ef147b6080831f0d3a40628f5c551029d47a6337868ca3cf40347c151e58f821e541c451e38d460b8a8f0c72d01cd477e34a866f0d621a242fb86bca3bb3dfc3e687c70d1a11f488e51af80d646bc20351db80d6046a8d0c101234147663cb8744a3af0eb424b518b8186462a857d0af0d11471e3e3879d08fe1a3c1e080bb051a471a8eac799101546d68da811a9f17151c7c591d38a3a19828e8c73b1019473e83084f4a39b18fc33051cb819201728e4c6a30db9471e01e80f6a38b032c07b51c3874610428e0c051019203c28dfc06b023d44e689c845ea37b1a1c72451bb9f4a045a402c39b10093e5621c8f948c8f102403f860e84af095c32351b98cea44c28a2c79d0f8e451289dc385227546de06380f6a36b11ec20251b3862e040489351b18baa1024203847b235f132c08d51ad805a06fa8d5c3850c92418a8d4c33b024d469e1c78810a34b113c26b83f308cd468e3d488290d85434e869845ea3430c7c881519f8c8a3dc28cec4e3017e19d43cc882b0d79458e8b18828a337100c85186bca33302f403580e1232f42048ab519580e60f328c9c447096a13fa8c8c39b00d645548ab518f80ca034c1e651558f3a0f021dfc4ab0c9211b41c283c322aa0efa8c6c67d06761b728c5c101225d4626014805aa30f1a548bbc66f22ed461605e880580d620128c1c33923031a8c36b517f8f521cda8bec5d70d8145ee34a86bca2f311f434651778baa1af28bac39707f945ce1f5852ca2e31e8c81f916f880645b626486bca2d7133435f51698e4a41167db903f1ef341147bc4505895e14128b3c52d22cb0fb42f08410a2c71ea420351618d2a457e33786bca2bb01a4193812105c21afa8add03721523e0a8acd14d1ff643ca096c10b0259455e39a87a71009455623d868701cd454e34e91518cde1afa8a7c64921f943ce14c90f2a29b02fc14c80e6a29719bc84e51498f7e1f8a8a3c4c908094516329908d8afe42327b3c6530cc63d9a8a1c54d0b9d201e06a8806a283403c090459189b2194c7bf859108b544fe82084f4a27b3edc090513b88ba44e62c787cb09e944de20490a30d811fde22e858f0f9613ca3d5c7ab0fed433e1cd90cea26b) (ReplayFast.packedGroup 6 0x3a049d1fd16e1008e00180231385019e2f383e90c6e10442ca8599092247e2011c4eb0006008c217842b084a30545f8921b17f9008e1e88003180e0a9c5e080bf094e1dec90787c91f6e008c5b891fd00ce2b241b2924480cf08b4717402387a2000c60382a7178202fc14684a7241e0ab43e48fb709b23dd4686803d11e223cc60a82410b36008c2f18b7123fa2b2483a906d24120e448384023982a110c31b40038046271400180231efe31243e48fb70ef6019c565924506ce2cf411b83651c5d019e1e882a7178602fc8fe8b728047000c26c8c4907a2129c153828d0ca64a047bf859123ba1f243e587cd070a00f47db87a3207e408c3e38b510d1a477c3488bb708f22f142bc83db2412106c83a8ab91366461421a8bb880070f442538c0909b613d41e882a7177602fc3398c0911c2237462484a709be1dec146816d0f921f343e787670f8e42043f990951f0643cc5f5864b0ca215ec07380e30022019c1f184c30f7a0e64011800317ee0e8437f843508221c243df85d1009a17145b5842f24b9000e0118011017e238446e83e507ce1efc2b780030e920254136826f0fa60c548398bcc80cf0f442538c4911ba238460482a7177619cc05f87c90f960a343e687c7212a3e0c325865121e615ec840877b01ce038c008903f0f46136c2fa84df02da0e1c3e187c10f7e1c2438e844d0f7a008c37f804d07fe461c2118c0b09d6019c0498699179a0cb4056809105f648d42f8825a8127408c94a86b680cf1aac2fb879b080e024c03386fa889b004422680ac870f1dec604902309b6137c34b85c50d6e4a542268011015a1c8c3cb8387197610bc4de4cbb997a0fdc65d529585d61e6c88ec0fb022d31261e884a7054e44745dd92950f9a1f1c62490f2a52b302426d83d12523129c27a4c498af2447460282411812136c1e882a7177602fc33984a7051a4a445f5844309ea31243e68c0b21021b840738639007a0fec1ed4c4998924272949c2fb06e54a4688e8c0909b60f441538bbb017e129c14684f50f9a42040738043137944761e884a7051a05b426c8f7f0f961f342c787c7223a194c346845b08be1a4423e8671014e4a441da83b91ee94a4629a928f8b1648663f1878f071144767bf87cd0f8e1f2481f8fb708960f4425384df054e0a345e18c170ce602fc87987bd25224474243848924322b2c8d98f7917aa307c351832d0dc21b5a88ec3990af2136488e8bf307624a3a948cc1709b24a442218bf2a523106c947c3b31ee944761ef803d22394866842907517aa406c60f43d195120ab4153828d149a29245238a3d149e0f44339865324321a32943c69d206d4a0e0858128a413122424983dca24f48248934ea583de3a92940d2191f0549ee2918664a4d719d484e513989b244e2933d1d9071143d608490f4a4af0cac09440cd819a4212928c0cd1ef949160818116a1971924865522d817e02f455c4ad1817e2b4290ec32316e144d60689134a3ab127c2548a74a25f1b8c8974c7b98f617645d1512fa05241de243848920ed431e8ea868ea0ff0ccc36b4faf983215fc5fa4d45895a010c8a64c4986462daa544c2ad0ef6431c5448c4920fe127c3399245051a198c6a283670dc61b9408b80fb1f5e137432986990d1a2004401903f2046406c3588c190b8e2cfa7d7cacb250e307a6a2c49f089619cc922828d0a063e5c7d784e501863a443298bf3086e2ffc8d9839b1a893ebe7cb8503093e112c3398acb13fe2afc32980bf248e10dc7d78ac10d2213841cd91d4a0ff4914839866317aa194c83f86e31d2141fe55d8bd5147e48745eb4c498ef649145618a89218e1dec83982ad225e0d9c3718c09022e03ec6248a470fd6302a624d07f189144be7cb8beb2052126454490c70ef641cc15689bd179a291c021922c9513301c3bd9073055a431c5e992451592040454492510dc6307433a912ea4a30ab43bd90c7149a12848398bd3248a0a347cb8ac9149a2a246868f91236548a69148122a18f0a9c5e0877b248a0a9c8638bbaa48b040c08b83672489431e3bd82ad054e0a3455c8a3d20e62ecc8638f970dc62f143f58bc2a18f127c86386e30dca2f145e18bbf0d2a19bc18f86bf215249ea863d241249541ce08382fb022d1dee8639257054e1dec55c82a7055a1dec5dd80a3051a2ef451e924125051dee156925124ae0a9c3bd80a3051a499c8399281180541ce33982ad051a49546088bd520e6293a933cac324b22b2a925c6631d21431e92586e3055a40a424c92570ef6028c153828d218e2b2c5ea8bc3149e040418b905f8186417c89350c7a4961b8c156925724a2028c153828d205212647cb9247218d46661cd9198a18f499c26e865308be163c40186911f5e431c521857f1495499e5dd8a4717d6301490089bca03f1374329901f08bd495e15692572495496633992549e2f0c540e58f16a4a30a9c5e0877b17a6492c15680a3051a494492bc33324ad49465448a4d180e2b24080831720e6303c3718f9724a21cd408e5251949a12848408d0d01c9492e3bd80a3055a0a9c146925924ce0a9c3bd82ad01460a349258c0917aa494424f844b183e2f0c52784e3203602fc41387c7210211fc34780e5076644545f952518ce619bc617524b81460ab4153828d249619bc92a926b24a212b45235251851a028c925866f24aa))) (q (q (ReplayFast.packedGroup 6 0x137c04984a500aa19cc061828d11c2136c27a87cd2102039c3e48fb70ece09bc31b837d05fe23d48d98709090e12c436b86a317a22b445e448f58be2009c47084db0126015417b8003055a0a3412084a516a2019c47a84f480cf214c42a8067148a10944af4b51818619cc25284df09e61f243e687a30f8e1a34324846511ea214c42a8a4300ce29141cd847f09861014035895e91eb19cc06187c90ece09bc3e690811f6e129426f84570e1218dc07391b3090e0df417f83210dae1a8c5b140678872019a470c5f1004e024c02a82ad149e129426f8003051a2d445f988e109f210ac4e248e191ea030c33984570f921f347db90810c6e23840734b51851a000c0498055055a2a2452748e186fa0c845b9475f818619cc252832524b6165682284f487430c845ba437d8022440c09084c701fe03f400f847f015a0df482b4055812604642f8802700060ab4153828d147a48b41d08055176d0e862f88027055a0a9c51e8119245a024c25283a10f9a13d426d8bc287430ab41538a3d0be2009c252828d2102039c02189b285ef17c40138093094a000c15682a7051a0bdc1d08a3d0b2a2edc37ac4290afe13e43e687c70dea49845a88385014641ea2cac2a702320ab41d08a3d245a17c4013809300060a3402ac4b11192232c2529001014618dc84087cd00aa106c27c43a185ee0dac1b383610be2009c0498003051a23841d08a890ce61d7c8d98ad1018612945f98bc909b613d43e690810b2a18da1d0c5f51c420c5c1d086e68e131f1c8408708874319cc5688c4915122f2435183a0989319cc5688a8917e52b4625284291f924252544c4b108ca400432480a30dfd0e866558e1f089e23a41d08e2884df04c409a826e91d3129426d86af23cd238604982f706d60d9c1b085f1004e0ab414688e10642289a470c0c30ce61294710875f2366047451f80fb098213d43e48767207e09b47bc824d23c629423afc4a50e6a3edc3e387c90d1e182427c42f78be2009c04984a5055a0a9c17b8bbf0dc22f0c5e2866f213a0c9c5b042f7894a19cc17b8a4b0dc2293c9098a5085ef030c252828d05ee305c26d84f50f921f347db9081236618dc2ca8bd085ef030c3398367094a0a341a186e111c2307c19291f1231649d41368bd520e60bdc05187790dfe417c3af863d01fa0952470c0c3094a136c27a87c90f9a3edc81f90812366422c31b859517ad1efe26d84f2812717c401382ad149a0a9c08c8ad11782000c14689c30f7e024c25884a70e6a420407180a320011efe08c87be80ab12c41c79001016a003c02a83a707b11f0e20d842f0856109460a8bf117fa1f062cd84b1234d1efe4e18ac9149a2fc468684ab01ce1c947db80928e4704f409d82df1199190e39b87a90e6a1394035839b08fe130c2024637895a038a2f8c003095e0ab4153828d20521b8c37286430c6e292c60a8c17183223bc47680bf095a1a543df8ac7211617c48ad4637851a0a9c1568003095e40a437186e50c8618dc60e8a51138e12b4900911517e918de14682a7055a000c25790290dc61b94321836b06c219d439188f311e2306c4e187bf0c6e2dc23dfc4af20520d841e8472380063eec14682ad095e40a437186e5054e190c21b87228ef712b490047239f76106c3bd91150e451c2625687091f051dee33a909710021e8c81f877b17fe17541cd916e8f371324201477b8cea1a548c386bf06462da2391c675095e2fcc5218be9017e12b42ea9187034617c64138649210217c2321ca3d17822f0c5df8bc50cde190c3918bb88c8712b42578fbb083610ec4d98bb7008615fc84b86431012028c7d88467070a0f0a391c66f230e209c3e39115212e2eda384d14f01c51bfe339924c8c6f18dc1168e2106420c8c56646fb8a9a198231bca4b18322b1c05f869522b9009e0138b6c8be343f4071457b8cc2154c23343a1820e3f9a0d1c695007f1a3485486bc804f0ab452482a7177a02fc6078673095a000c14689bf004e00fc5f681a307421c9407180a30d550e8617f8fb70ece40fc8fe8271158a07fc199832b182617c436241a3804e0d7c2bd403f804e0d7c17f89bf055a29241538bbd017e303c33984ad051a010c8a687250e563edc3b3903f0e2e47f41388ac506660cac60985f109c61b140ff8213194e346404687bd03760ec47134027937e0ab452482a7177a02fc6078673095a18dc65a8cb9004e2fb4021914d1a421c940da81a303761ef47108df91cc20e6c0ff81fd07622fe47328d75081a397a013c637055a29241538bbd181e19cc25688eb11ce000c14683d1075e32e465a89bf017e23a422b8ac500d247f46ba873500f642043b4847f07fe038c073827104da009c04a803f02aa0e847e646ab8962400231bc2a7177a0c545e78321158a23ac4739251070e42122f8cbcf0d3230422cac0a320e515ee1b08e2e8adf146c2ce444d85ca467c16f43d1889a3df2001ca890006300c1538bbd181e304432983d1158a198c74883611cce0c845b643d19512000c3bd83d1181e300c1538bbd182213743298f831006408c922907305d62f3c011c6990d69000e1e882a7094e000c5e08c1b0046307433a909d054e48745e0402387a20a9c0018bc1180e008c1b086e1182a15bc21789c28adf02fc26c88f111e6129c27987c91f6e270c0498ac920ea1136928838781a2) (ReplayFast.packedGroup 6 0x231a65accb512891f6626c903686bf0d7c8ad87d91d36061469f51a7863e467e35f918b88fa047216dc2db09ad3c0e7958f0303de3bb2795c1e103d23caa7c3c4b906fe0e042cd8f86a30b13ac2288381223f19f488f5171863e46fa5adc4b316b545be1c183812419456e1af8d531d7205cc772514f835a3f1a88fc0cb092d401e069828899d30a7c31b4811887a204235cc23716551ace35984bf0d712cae2e3860c93232644595806913312646037899099b7129488f499180d62642669c4bf099a40ca667c325063e2d02461ccd3118607b40f98ce89187333c0f88cda91832304461852c998301b45774cb3996633040f98c9c85cf04f409d82e68fa704c43e94cf586aa401c3614ce38fda0d52669ccf519c607bc6695149993a32ac0f08ca4a21743847bf51078ada059287ec63d04a9436e2b6827902c9429e08091028367152c0d9814aa12b069c84a4c8f80d6323a84ac56d005a05a2845c0bd221541fe2ea8b9aa0f715c40b250718066058a836cb8700d62692832c02d0ada059a82fc6752315415e16090daa08b136c8f64fc980423f22800c19f005a15c40b34feb8042056a7e6c02504263f2237bc6f702b13f262b181589ef313dc27c84bd08de10127bac49b241d3c8e21284f89e1719d424d909c9dfb1f143a74ef5805201da3a5c5710e951d6625b902884d70c6c080881684d309ac23e8268847f00942b081fd047e1d640ac481780d6109440b811e9dd7176c3604ebf873610742024eaf896e03ca2f2c5e507521042754c3e9087217341ca83fc9d3f0f3c69ec549072d34ce251841d09e51efe25187be9a63128c27c4cf789460e6c20e85db09f245c43e44cbd8d3a47fa65dc033012532e6414882b0f524184201846f09e500fe337803e96b702dc2334b0f962615fc587435f86be061c0bd81931a610d7e1af818d02ea34f21afc35f1a652d3e5a78f0b1d96078479a4b4f969e078c0f68ea8969f3ae40f38ef496072c045a78b0316b532d64a3857f1255329e24d910698931c6c3ea4ad18b022efa47ac003056523a601382b290472f4c18b8ac88f87087c5b14315862e0c52171c1cb05c51f061628e188c73072c70c45f1a4da1a3a2cccb6d03962f3a028c051001d0e1e0f48dcc86bf060474a42e384363a720fbc1ab0291068e0d181f71e46078475f41f783ca07a475741a39dfa3bac0f78e9e80cf2d8414c8a2680ab12bc814402780060ab4153828d0be2009c02a81f7149a28f44ff84a50ce6019c1b0836706d649441af86e1149e294426d86950c72106c1c386491fd61a340d188011006174481f902320361ac451f85c302160b8c31a8599239918e60fb82ad00ce0d7c3708a51149e1a542f8802709b60a9c51e8a4d0ce612943e19036870f1194521842b12bd0d7e15681f714960ab40fb82a7147a293433985f1004e000c1468823149d019e02a82ad03ee27fc3e08a51066617c40138a4f09b629341538a3d0ce6129442a885300060a344118a4b04820e1c2cc806709e61f243e687a30f8e1a3432486390a9e0d7a31cc6330c7217442f38a45144e110c4af92111485208e26d84a515a11f0615681f7149a293c1538a3d0ce61a543e087c9207e1afc3e1c323144d1f060fb82ad149e17c401384db149a1bfe25284f48767101c25e84f2870f0e1c36c86db0cf641c21c3c5df0bc6429c838907e86bf41d4244906283ef17c401384a700aa000c153828d03ee0dfc1af8bc111922ae408189b30f8213e43e487cd207e420437f80bb07650d7e2f8802700aa000c153828d070e0d7c4b94315862a2a9a231c59b247d0e1e05f800303ee0dfc2f88027094e0a34081838711e2270c3e184f90f9a42041d9c0e30146045c1ac83d0870f000c0fb83b3017e17c401384a7051a1c243e684f5070e136c4e243b3820612242318f7d06b2045a1c3c5f1004e238425384f509b62fcc001828d151107de2f8802700aa000c153828d070e07dc1afcac911ea2ae20fbc0030be2009c1c382ad054e0a3441183b306be122425880051efa42141e682ff06b20d8412c8033005249d40fb8d2f1d16010c68688e917e5208e00185f1004e0e1c25382a7051a2f043e084f90f921f3481f90810dfe122405d906508cd1bfe7be9075210a0bfc5e2915317650d7e08180030be2009c1c384a7055a0a3405f83b3091212c47be835906c20d7c08b8e2f0146016c0718d2f2102021441143b3817e129c23390630146192407186ff21021f0c411438780aa000c15383b308ce418c05a86491366270c4b98839107a3e0c400903f070e41d484289c7203626d25a8c5190a56198226fc5170a5219821d9c9c3054e000c02a8489136612c42f88027094e137c146897313723df40819075210a0d641b08117138e26d4051901b104e19cc05f87c7210243cc07283b9076633dc23f47c1883610bc2158425177e2edc3e08bb891eb23845448abe91c3129c215804309f2420c8a643a1a292162a17bc139026e0702049c16b0cf615c436e40558be2009c26f800308ae0a3404984a500aa19cc06188e109b60bdc47a875f09ea23f43e487cd1f6e420431b80e707420df247ac2f70be2009c0498055055a1d7c52842f791ea0ab417b8a4b0be2009c47084db0126015433984a500060a34568c4f515a21f3452187c70d1a192423242f785ee000c22b85f1004e)) (q (ReplayFast.packedGroup 6 0x4e26050800ea70f08a45b653858472161495d43a58cfe0e9258dc29d05262c6a9c1c6eb0c3a4e0633e833723911ede25487b6a6ff300c3298c1081eb032c02b82ab01e9285e3318a16a6fb01a40358a309a770b848a847b788b61edc2c78fb1100634ea7d9cfb30d19474634691d102414dee11e8356a6f308a4045537787c2135a85bc2290526030c85b5375862644ca9b9c7c722f14af611492bca6e315fc73f536f90321f1c4098fb70d1211f4810536d845626829b5c2b11c994da64e2865313794d9e5b993658ca62daa234c4af08d14d8e96c8c169fc70e047f1536184660d5c1798c1ea6bf2624329898ca6b70a7c05e935aa6bb0c3c10e8354a6b74cd45ba535985e62cfa9abc233167d4d561878b74a6a70a645da53518e2602329a7c32716c94d3636f8ffea69719bc95c5349836e0ada8d5c7c70f3a1a448d583bca68f0a7c05e867306164cf49a1c78306a94c6e021806b0736465c2ba508b853e12b4337831326351e7e14f92bf13691cae845879f0e550e9e403867d074d429e8538bc69ff712b4021857f01ce3fec34550a7a686429a9a2c1e11da14d0e5e3831b16c94d0633982930d194cfe2a2859ca67b0a7c3e390810ed243cc7c18ce90aea09b4138863d012a09543ae87d2a677194c35a507d8f02133483e53398cf61b7299bc20325910df614f80bd095a139433783130d2a1afc958882710562004392900f0d1a15d4071865306f94cd611490b6a5633edc81f92b0a6671e8c20553318f2a0e2a8e9c51123a54cbe40383a6a65b0a7c95f46818a3e14a4340929ea3ff14a4292838323fd4cae28b851f0b394ca62b5859ca64f194c60551dd8a3e0e04292838323b94c9628c8521027204dc2ce81bea1a7127c8695323805201d250bd28d1d21259650b804512c94c762c0931ca643010c697531f85322f0a98ec66f0d3a0c7c410531b8d1a20047db903f22d6440a98cc04121150f4e1e985a2a62f144c28a86a8a193026c12e40e5895a43240725315817a4572072c4ad017a03921d3c3a71fbd4b7e371832d25be40a2989d25b10354c162fa9304a17f127c85f5311820e1a8c172530f94a20a645e2530d85422862979c48709120a1294dc489090e0a1c94d92f2a61718fc35453098a26148c330530780d61012982c581161d4c0e3718331213d30ae3398c2a819f0a0414480cf04b94c0605e91daa5ff1a6434a8c4c8907120c26b46a189d63efc26b86a103b94b6e32092daa5fb08845b64c69893e12a463445658a9a197a287c26d04e209542b2850ea3df1cd48f752fb9e263be40f68eaca5f319bc86a52f789d20e8c7ef457b8af611a297ac31b16d94bce0af800ea5e30cb47cc52ef83963be28d6d1ad038d4bb618d90a6a5d7194c5e652e98dc23ffa973c65317750dbe198836ea35b46b402d52e5863e454a862c331218946061969180985719bc61540d181a23df2971d04b177d4b8634a9036a5bf121c8c052dd8cc64b6474852db8aaa198296cc65318094b5e05e9078a5ab192494bc4b3252d071625680e70d1e00f42bc81c4a5a7072c16552d1864e2dba967ccd30d7d4b365258299177d4b2e8759083a1064a42964c4cd023d4b1e141868aa58b1fcc3c252c3853e290a86ac0bd21a94b0608082ef20d54afe17790d8a57b0c4487f9132a1af08ac33785d7062233d2813d0d706a510ee25a843b204d42de034830f216e048295dc3130ffe11cc7da473182020c1439892b6a1cb0d54872826ca5673edc81f92b2a5730c4c80584cd20614ade080830521714ad605a800e8fff19bc189835521721dfc26687fea5670c4c958d151099a440a957c30721fe4982956c2ef05da2cf27c7c305017a429c7c78574a5573edc81f811f099a4542954c4ad053e1a3a845c4ad21154a9e09d800ea54b02e408b4ef79d763cdc77b52a38ce619bc61152a197ca194c5ee529f8702114424b42f78a3214842ce82f6a53b144c28d85a08143031405043ad89a23e9424b852107594a6e09e8139050d21ce189830715751d8625c80f101e6015c15743c79fbe12e45ad80b7078e03c2287c7610a1d1a2e34584710d2121c64388873001d21fe43f8881001d4a66064805301e14a5e05b8468a4f7144c93d52958cfa19dc12d5281896a10ec27f5275891213fa938c48509fd03460688097001d08fe0bd823ea0f312b483c5159895a4562835c30f20d5329e26c8ca69e6f078479b51fd818647f22c8c49b0b2143ce25690f2a29b12b48a652218d2a40f28eac19f244146a625691d48f73034c8d4414389d61ee2097c12f02851ece27187b28fef126c26c87f6a4db031c8424467895e119a930c69d060e4542757c2a901963aba92ec5d50f361b0280cc69506264062278c739023d10a627884290f9e496e3f9861086df1b841b74fdf889e3f7a928c41d0736100a23acfb709ca1a64810810108ea133a40ac66f102a400a926c02f078e0eb291fc10b024948b61bf85290a2e4802455c303060222aa1a5c34b068a0d1c70e521d91c6194c47d521ba4e2207280fc49b203d484e2ce8cb51ed144261bf8383221148462579062a41f194c7b5489b913622942ea889ea4130dfc2948517096648063309062a3ff1aa426b51f1893a12a449f51e78a2e14a4292851f1f09477e3379286a3bb17ac20c51bf8356052a8adc8630afe216a69fc5d90baa) (ReplayFast.packedGroup 6 0x2cc0868bcf094a4f143ea87890d0a201c584822913692c260598b62900f4ecc1aa468581664ec22f1c2932059043605985e3021a194c9d18bcc821b02cc08685e30cc644547488e670dbe1b4474688070d0a08ac2ec880d17ee2f2c26e82ef0d32409c35a480d886e49c4334480796c62dbc5b38b6b05de1a64254857f09ba4dbc35a45e380aa1b7c7dd841b0166043488a84370bc60f8c342880702020bbc96093ad09e1201e5e489b5179615fc03485d907361eaa342cbd1258227022f1cb6316de26845b4810105de095e11e806b09e1043618293b0816713ac35180b3021a095c34285f50bc61924329880705260a7c9ce92971479201e2f186530c92201c973936501864cd44de48078572203440384a5278a1f243e687d51f6e1d9c3e3878906aa4d74114823f1365201e2278107252e135c1f48806901b2d845b6867301864a5c25293c5144e4cf43e645e38bc632dc3318cc3101a0a3414e8293053e4e745848bbd147a127c26e8f7f0f961f542c7871b08be028c077803d00ae26cc5db842b04524812406ccb7020e135c1f4880d177a2fe46018673018601bc24f91d0996f113c65b8293053e28f408386918d22135a65bc44f020e135c1f48691100e2036252937327960bcc5964807977a2fe452480c300de12b489e903a8d230fcc5ad468584ae043405983430dde1a1433192dd1d22194c973937f26ca4e7406184a50456338a342c343021a1bbc12b86a30d0a1924232869105260a7c3438a3d1d0a12cc80a9063072a1672348c343275e3932342c10d06861bbc66382570d4613ac74891d32612041c26b83e90bda1b5474786770cc20e542a3854d1d0a3a2c2fb938b068639345ad82b08bc72d845b684a52795095e08680b306860cdc33e8fff23921bbc30a86191cc6398412b86631cce1abc342868726fe0d441a3d0472789095e19b80b31ffe0d0c08686ef0cfa472430c8e610c2a398c30f8e210bc6179c9c18e5f0d4613ac12b8229043a0d1c35786850d0e0d443c39061278a2cda1a3ce611cbe399c26f8347020e26e4355932f022a0b9a1a3c4df196e0ed41dd8e5d1a4211842a9924d0cc2125c295880684af179c5b68b69084a2682086c0b30d4613ac0868257274e4454329834725b24d949738beb273a08ac33983550e0a425a1a3c649089e0d1a1f1c22b0452270212bd3a70166043412b86631d22399c3688e8d07c60a4c14f8b61177e28f42ec84b71772100e21b84fe87c744541a181191c960ac415784b709fe100c20d843707c601ec7418d7f036e06ec7168d2d040601fc4d042578166043488a86a309d6113c7dd84af086e1a447c5825720c51a4608c807b0d220a4c5b08bbf176e26cc2bf80691af11a467dd841b0686100c25483e30d224f3440682b10f120d441759051820e40e2201cb67176e4eec4dc43e38afe2efc5fd93bd1381043605986a309d60cdc33e934d239204343248653222a0f8c721829f0d0e39842b3859d0a264f3c2f68a47086e0fbe25b84fe87c7445432983e325b24d945f5822b0afe38849df8e6087c7192465b83479f76484412bc3ef020e135a086c3370cfa47249a680b31cce198c8e993091f7610dc2f640b386860bfc187830b021a02cc5b086490d4619f47ff93832392095c3778b6d114e22a49b285d10bce185482884a5278a11945b483950f922d9c1fe839b0f4610741f1840281670c2c1878b61021a0c3c17f83430cfa3ffc9c191c90dde2db42e885e70c3e12949e28b690f921f343d19081068e2d9c059829d053e2c1491c8a26868f10749288e2509920d1c80940b3894a3ffc17f867d2392186430a830f1152229c35180b30cc62dac72582570b2241441c2855907b606bc0a440b3914e12c41c786ab07ae028c8758fe30166289a086c30b061e2d849c78649061e0bfc35184eb0cfa485c146829d114e22a49b28b05089e3eec9088fd107de043426b521785fe19f48e485d1269a4e3c324830f16de4d947dd84af08ca106c21b8b67235626845b487a7242d4f3e1ca9210a71f0c2c187938f16c14f367258f8b1c8d4e3e9e6830f05fe19f49a693cf051a0a7414f8b6f160a289c2bf84b7019603dc4d08289033e069c9c753cf861e4f349a68b6f0afe1a2c4019023279e0bcc59353cf8d66171c59353cd861e4f2688a8b66a65f4cbc95a476b8ce6030c136876b20c2403c9e4537386a21e0c9b987eca7974d04400880b1f6e41849e4cf81278f130427a53c589b613d29e1c4db24df129493753839ffe4e0c37753c1847a0e6c03587ab8c1e1eac20453bf836e168a07dc0fb061e08ac85c53bd80d612a4339830b0186190c09053bb81864cd298dc0bd26354ee686f880ca74f1b7c923517988e645e2595c2351655402e9d3900aa76f2f3c5eb84a50cde0c4c84e53b58ea6074a9d9c28d053e430c51f53b1861e2d8a9d7d29705614eb603789ba847f19cc149830b018609c43478355047e04829d5c7f310354ea611e89a2a74f1e0c9b9c47326e54e965b98069138946ae2bf84a90f8e46ac23c9096a74726f49608b6aa72b0d0c7ff833727064e5472f53a18cde0c4c9cfc69520614d561899354a73b0a4c5dd539b85260a7c51e5399860a42f29cbc29d04720d529cac30f16e548ee252829324754e4e2f39380a7230c141858bb2a71f08f4713538d85de26d29c5c293177d)))) (q (q (q (ReplayFast.packedGroup 6 0xd54060867309ca08bc27a8f7f09f2130425d8f810e6a1f1c3b4847f0d1e09c41d885330abe05ec3fc422f85260c2c1aa867301861f243e68fb70ece1f1c8d98f81024208fc138868f01fa00940fe822f0ac2178a9efc0bd19d14f7634c84db278a4f6e7d086b6a5cf4b9c5e153d989b2116a9ebc2491e8d4b2e34c85c725954f562158fc8a04f0bb48134691889e1a429e9c23305e60d5a9e8c4390bca0e0433443d78b360f5a911d22d0962235a754c3e92445179622784e907d210e42f28ea8a19b13a486651b5884a01ac3d18fb7099a13248da43e189d20fa421c85e51f2a17342e583e0a79b0c6c18b8b60a36301ac8d850cb8d56119405190ca8deb129437a53bb87f20fd420851afa77646ba9e3c78f0fc546be21291ae8eef1ddc3a453c180d64ef29dfc1cb04423be2846c04321194ef68d793bb88f610229dbc5c7046e1842858d0b10d114ed63298688a3e704048f9537787d210d48e1516580860232848c4e90bca0f82754cea926ed0e4621c83e90bca13a41d1916507c217341c88f9487c314b41f09090a76719f419886daa76301ac8da520b8cfa0cc4905520d87d210e490651f380d247ca0a1c3e9028510a62bf8428a75b4eb441250afa15e117a9d7c0c9001d0ea61d48496a3df0a6438491eea75b42ac16542e7820e0b9a586ca4105422c329d2c1e91c114e8e6f6816f1c014e86009853d02894e668b88350a72b08d41a9538f8f0e4184698527f8e060d4a875c2b11c85420e93f90eb0982420a9c5c77d0e9d473e8e78786904319bc4105385853a0a7c5095171894a45c29c1c0c3061604828b8c77f0f0e40fc83091709f930a4c5db417982f23f221a4c3450692387a9b9c34b1c9d4dbe09e813b05bd4d8618790548a9b153c2a69062a6bb1bac72647ab8bb21eaa08dc7ad0e76046a96cc41f073601bc96c535ba67e151428d534d98b20c9c5c252cf8cde0c9c9675337862e40ca28dc51b0b9d4cbe41387c70d114c6e8999043a0862c22989c81d20c2405296ec5270b9d4b6618d85d924513e4605e8f9102354b2e17886b6a067136c81952b38dce0dc2955c4db259548be24f922ea49b4c4c3595217893e137432993410506414a902c5d1101947460098144a2e349e48a8513d843a08cc4d750b98616030c85c47f98cb61fe42c5510f89ba402e32990528ebb402c1a840c1818212949e287d50f121f343e387c90ece3edc33982930616030c3b593cb1f0209c434783550242192c07e80250ac205ec0fe85e384aa1d740ac40c18bc60302863c2290119023e215808ea17f194c72545a98ca6396223ac39508d9030625293c50faa1e243e590230f921dcc7db84db02020c1417780c085930bbc88740c18d32414c23a90210596047c1a982c90d6e192c2d480c100c607e412981e5276941ae3c48352a0a3111427f503b820245c2816c2f3204f08cc1a9501d80f6360246ed0e306ad13c611e806b060a13c21e3c0a324a90df60198074823b1ce408e40b381660df460f831311ba30441e38c091efe1f249d292aa878f0df40598c1f11ba30443af8bc319c6293c1e3828d21850f1e1be80b3183e2374608875f1786338c52780cb06260d0c3758e6919923934155827b162e0f1c4e2938517e5338e25283130cde02f49598cd3142f1f249e38f8c91bb0df4059834311ba32dc52748dd86fa44545f984a90166307c189829f017a4acc8958bd5020e40ea1bec0b30686338c9ba882b20c223743759015142e4dd44159061202a23941be8a49203a0a3414990c3177940769ba882b20c24054472837d149220b43c493a127320bac82893b6a02b12949e248dd99c602cc1a18cb711b93e2e0518b0989ba42fa46ec3130cde02cc1a18b0911ba1374329901d21160bcc50c48dd91ba0df45234ce381660d0c4e38f8b0dd6304c67184a5278a1f34840901514a2409c146829321862f12813c0b3138e3e2c60984a5278a1f543c49361167d405614f80bd0aea18dc02180a30d562fd27c5c0b3138e0d0c5848ce30dd2111427f84b726b62942671c663264e3a421c7c38f16b532de25b8759147b28f427f4b099f76015451ec4450dd1201e24584d68e6312a42bf839b0896431a07dc4dd20a502ce05980fb17860a4c061810d96e64cd44e240fb816603ec0868bd502021cc4956906b13891cc60598b728d0b0a7c86c410d982219f41a183371ffe472437785e7272a2ffc21289c481f702cc07d8bd516e604349d38c16821b44545f9857f04561cc414f8a4f096e13fc21b810d0bb22ffa07dc0b3222a2fcc33e84eb0d460cdc9a691c9182e17442bf810d09fe120425b8a4f053e02f43428bff07d2135c07d8b728d0b2fcc60b841f26362712086c41b086e27149e08bfe816702cc0868685100e28f417786990bc62ef49739012947b2f3c5e68bb3094a194c9e5480796120bbc34c932d0bc628f44038bbc96132f3c5d98f8b24751a1608686851612040418282ef0d3240549608cb719c64a3280ac69905de4d948098b6c96131a1433180b3021a2f3c5e686531d224ec473386d11d1a2d8c5848f8b85e62cba584c4a5278a1f543c487c91f6e404c99b83528d0b04343428101060a0bbc34c8b09258226fc671c4a509b64f1438187c906a63edc3b9811f03f20b2a65bd013137d2c26342932d0d320bbc0868b6d144e201e96a90128d0b) (ReplayFast.packedGroup 6 0x3f84162ccc9198e3fdc73942bb993a326c6898ff70022475c05641d58c7a025415d943f1ad6377c10581d48577375431d8e0906ca074e7f98e18806f122413e803683a350fc2d581e90e7a1d440e881d300c635d20eacd6b1bbe37542d581d4815702ac2b68ff10d5909561598e4f05760b1470440ab8ada14bc2a485470a8a39bc74480ab1bcd075603182c503aa1d4c12a40ab88b2006404a816502ce0984016943d1a521d8c39787950dfa1cf41c580ab008e50ea356c59f0c5a3a2a311cdfd0a8a188c28d8ff8857f06940b482bf1bee0d947f98e00857f3f1c6e98017288a168c1d782bf0a5e15242a385451bf637fc6fe84590c7647641c5463b83e6051a15fcc9f19420afc700836b0c5a0adc2d1859f019612e41d242bfa8820aba159c2bb057e382a12dc51d04b505a60d28fc7056500de7ee8169006e125a159cdc31bae005c6f8856d195632a42b481a50566098413e82751fee386c71180950a861ab471685470b420ebc1c4878d0e5e094c31d86608d5b0254a1e87630cb71e543ad42b39b86005c2b68cab19520a342bc8fdd212a05a41598d19000a00dc06b9299092e3fdc2d084b70966388c28a852f0a8e151412d8e2d1c52386c22c865b1806301c5dd8beb0d5a19cc1db85f08ad306942b4944304fe0592a24c3671c5d4cc63a184592661511e0f98df706ca092aa21c1a5288637c2a22c62d1c01510e121944186d638027fcc6231ff106960db81a51be150fe0f4814681570254055543d8c7a094aa1dc541002e051229bc537028950961329424a87305c40a254379cb639a41ad8e2ea86b0a4485e524f8522493a850c4ab214150ce25c8fe3001e014c1ec443f8dca10faa18c0f1005201e2a17c82d080d472e07991cb01dd203e275867d101d042606580b70966040c80b9123024a09cc0788029021150b605b90728f8339a43e08e3e8ffb0d64158465b812a116431e80ab0ffa196aa15c00500f150a62ea94148be312942f854279892022aa12c7010e5e3fac2858252a60b127c2528c02a49319bc9244e319c86381c1628e30961f4c14587858517dd1f665b58b630d3a1f62a11ce2b0da238baa10d0a30811048e08080c3062e048aa0fc5310ac20eec301858a8e9314d43e983890f1e1d22a0ec47308f60f0206dc4ab08f6036c1e0410980b2003c99181090141506e27681030ef15066a0b904124c1505e25284f8a82b1e8c81f8406a82712b414f868ca8231b8c02a50c38552430aa07d123248a0d6480b421782a6085a0fec411082a0eac03a4025804a07f40ac417b9d623b0c0bd8e968253040c09451d79bd636f422c8de08ae715cc8eb540d86864e6c7bd540b8cea09c22dfc5bf03b94ec63d18fb7276150267cd8065047a022a8b2c42b22c9501e184905491d323a4158540586560f4236ec67d0db9101e204840708f245b29f5c6c32146102a67ac5db062208a467a411b884a44b43e493eb0235500e090811f08f611f426584cd0816428c36254018d461b529ffc3b907114ff67268e1d06d239029fdc30d2166488285ec30121794fe611e90e124794fde8d9904d20294f06016819f02cd4ef63718370a4bf041c92f517f860a45fa896c7a31f6e4f0208dc4f709f212f408d46db80d63edc3d1912d05fe1b6c2e893bca7eb10948bfd12d0f9245fa9f9c00700e94fc626d92ca91eb23d41585269893649a29ecc49b27b131a62528c68a53312e494c51c78952471a384c2990e11191e2138646a28b12748a2501989b64062544c2991511190e2108642900b108440252c9864e4b229f7c4db17e54fb603d8db6a7cb01ac60051a7820240fc7db869d234d4f8e1468354a60f01ac0348b98a5933edc96493e2a2ff01ac21293e509f2130425e846f023e45fc983411b88e6046a964c06925914fae26084f6823701ac08d8406a35f01ac21293e509ee0bfc3e486dd1f6e1e8c2e891aea7d301bc4d6506ba0d61f529f3c425225934c62158d30a7cb109427b912d0f91462e7db903f0d821b0c266918a88ef0c4c3bf87870fda40fc830927908ed4f8e81f8fb7064e11dc90a53e18f9213da590d1fd209a13da4c4c98900862c8223ad28908ea053a9cac6950d6d114e22a845304b549761799394a2830a3c1aa4f8d8d8611e492e448d80de1232669d06127891f9e775882b00de4502392c72521023edc3e68cd2852b0a543f348078082201a669d2910982440a2cac4a7017a0c9433a859519a613047c653cb894e4aaa403c29501cd1a9e35385e1100d44b63d18fb700d6048408f847b22594de605e8120a6a7129c9e2480789d20fa421c88070cd1487e0518fc4a39b4d4c52050ed853e294250bccd3017a129433792b1142d165e03493788a5b165c296448d861e0482117c6a3020e13ac17280f91f7a12348e440c1818208ba7c0c3272265164e3249297254114b62c9852c8ff30a4c18583548def0bb437b477988a2487a3b5c0bd053e4ada37bc21d06a51a465ff806b00de26ba2f1c42f09f1157e9e28be4872b4a5c5ad8395239a1a4225dc5170a5219921d8c4db200508fe2f386ee84770fa420a40c185261294061830b0fda0d5491d80c10ce64d8411d8235047e13d427c84c10c1243b47c0423f8ce6030c3e487cd1f6e1d9c3e391b3024209c434782f9004a158437b8778845f12949e5829306161dac31e80c30fda)) (q (ReplayFast.packedGroup 6 0x2dd46e7821f167d373e89180c7079a01946b98c1316ea271c2158c1f09b633945f3926d248a2f5c5ba835d06b6075c9778b3e99cb08a46724d738c7612dc8288d729b9b0f3400480789b931a745ea4dc5a06a2f0231dc4b720a218ea6dfc49f0ca619bc88d4681820613b4228941b05a647fa31dc0c5096e448c17f80c709da32b4825940f0d02028c05b850111fe23c446f863b119135ce47b88fb0a0232b26b4cd330bb61f243d1903f22da4942674c65322710efe14f917919d1036e1df80a301be038434380da9a3701a4675c327023d3396a1384f6811f010c04747ff817a0a7c3ff4cd38f8e48ba662d081268532be02a86631ea532b63ac80c50dd111ce23993c49943445c2724c9f820240ca64cc31d0bb61a743624c97881a17ba140c13d02720a023edc53527fd1d4608586a306720b92284c7010ea23ee428487da961f19bc3614acf8622176c337927c9553059483d933893cb137432990ac88a71a5417990b322a10b66891903505b2114c26b498980ae3e8a10bc225042d032606491948def0c0c37b47dfa1f213d23d5c303164d1e6605184688eeb0bbc1798b4a8da3001c03c43c78ce60f1a1e9c29317850eb606192b685ef040c3dc8bbe8557192494b86fc818b1d6437183ef0cb203120ddc06d0f5503160dd80c50eb21b8c36f8be1136e08b45b241bb818a06ec11e936c837703143ac86df07c62dba0b4c233109103ae45080b310d103161f783f1018a043c27586d70fbe1d6437183d31312045437e86cb0d46448c0b482ab0f321bf2062c4b70dae1f7c40787590dc61bf436f866507a60fbc8e080c501e203cc02b81bb05560bdc21b83cd0dc60fc40758e21075a041c3ba43ad822e279417e905b08aa114c95382e881d713ac36886cf0d960eb426b848b01d50bde1f7843700f103ae7ce83f919ca33ac2fb8ce6818b0f4c36b87df101e1d6436f80c5222a4c9407582f693cb13ac1f8905b09ad262665484d692cb1ab4565480fa43a23ca3efc6631c591e667108775a7221dd4567830315511dd618083091555160e1f884d680971e5c387804a87a71d6436f91150b4612dc1e986e31f9602dc3318e2d0cca389c2d18b0f162a2fc42c18e2687a744541e9476389d6447a1e9c05d07a6028c25b91cb0eb21b8c1578ca9101d0f4e36b8dc30eb2198c71686df0cca44541f783d301da389c70e8687162a160c5f8451b8a22146a3a9d27b22851c0e9b489c28dfb4a845f146d787de0fdc5ad45418a824742356c653158519969b18c14818b03149d746598c6209222c0c58105424c62328d17106a5192e3258f0d1e6e3bba325ceb31d9a079475146418cde4cbc972463ba08646e2311c3310cfa40147c986d68bc317848e1461b8736108403592288717004429983b908b20e2c9e3858c8ba7176c03691630d7917162ea9421230d16be253909c8b430aa4849459f864e285a2b5ccd3103913f637284fc8ad30a6484b450f8dca491a286c31d09ca1dd491244e58d320bc4969435989ca14341ad83591e5d14362728f4f06ca3d02272c36706ba0da479344d38d2a45f223bc4a5229510ce8e783528817411ca0343c988f2102a1a5c2ef06060d421a4c0bd095a0a7c272830b0ce61fe485c8fb30efe1e0c3c384c70996133407e933d0ca2192c7db87670f32143c09082710ba6171410385ae858b10dc11d42bf89b6129c8e79434857708ac181835284f350543e44277894a44fc930425b8efe11dc381903f08e245aa129c0d31ef9014e06480531f45094605f829901c50856148902e841b19bc14f903083a33d8476881e91e25073e189918b21f506961bd91e482d34dcc1a583491c81051e29f820c815702ac4c4804700822792055c96514e900e61db8388806f06942b481691f8e00dc01c81d1028e15b40b280ab1fde15b413a827d195e37646b982bb1fee005c29e8e391c6e059c0168d1b076e02041c487950f221d0c3d7943f039e38147de8e3c828f074401c8df3288a3f1c6e98c9f1942168c1d782151bfe511c0a38dfb0a920f142cf8277013a096a10ac5a30a8e4494320859f0ad612c433241478a7a005c998814683a30744311420d88b23f843ef865c83ab11647f087df0cb102ae2b680ab195907462b68ff11c7602ae13a8164807337146df8275220d00de0d2856902d23f1c0558dbd1b7e00dc7f88dcc806f3fbc6b48c97193215b401b853d220e09e40b3802d0072344400982bb1fee37246e383b701020e243c887af039e373c30d859f0a2617ac2f6841309a61b5c1b58244839f17e421940ab834a15a40b48fc7057e15b405581d502ca15b42a3859f0c5a186c7f7826104f20b140b3801d005a083400881d10792073c6b78e0b042a38520e7c095026a50fc39e872f04a2094c0e7850d0de10f266b58ddf041637520e8ce1903a237b2106cd131a2e08340e842c58ada151c2cf862d02ce00b4697856d04fa09842a385a1075e0b14008853b07920e22219c40108650f263c6872f012a094415c81d683ab02ac7f7856d012a04d40ea8cc31bd635fc66280371fee005c29e8e7106f60aec73d90651a5a007c1db83890f1a1cbc37880631c2e075c0b282b904c21f5a15dc62f0792168a0eac0ab1fde15b404a853902ca059c86d826104fa00b4a1e87630e5e1e5437e873d03aa0aec00b81db0a264a742cf83af0c5a) (ReplayFast.packedGroup 6 0x2dc5fb84d90946019489182ff17fe1a5481b8675177233941978bda85b3412c9368bb917960b2633a928681eb032405b80f1018e0f34032912305fe34cc3e487730f4640fc75f84cb099203d493690750592307c7758b728593412c1ca8bd716ea139459f40f5819202dc0788d330faa1e2406383cd00ca1f243d1839b083a102407a82c905b10e568dc8eeb16c10b665b885db18390b2660d911122460bfc5b88be317a6270c17782af84520d4a07ac0c9016e03c469987d50f1210741d780a3018e0f34032912305fe03d408483332222419c15783d317c90abe06480b70146336c5ee8b6b273a0d2c5e641099816336c60f40c9814235cc06380c924da41d42318109055e2fd46098c01183a2f5c6058c1f01e2107499386991eea1f2c811920324890abe05080c90212031c891907524da412c6b983cd00ca0bfc1578bf9181e2db45f68bcf18220e6c61485db27d62cdc265850c855f031c0648463224641d4936904b01420f3403282ff01e20abc25182c917fa2f2c924869d206e10ac4dd42c985fe03d45b88bc10cea35a2157c0c908c603c4050810924da412c5b38bb717922fc433a8be922460bfc2ed8273193203b465c4273884a26e2084c0c7055e0f32078c4d90fe903260508d73018e0f34032912305fe03245ed8bdf17c603c407a82af17b103d6252841d01da3afc3d187a90f9220a427984bf22a103c6064840b11a903b6252866f099212f481b40c98192028406383cd01da01e401480ef01e20a342598c07137a2fdc5b5866f19e903b606480a11ae6448c17f80c7079a040c08b82eb00f200a407780ed051a0b6489140ed981e279460840c98142031c1e69123019203b413987610da20b2419d80f50212302a139c0a1018e0f345f584b3286103b607680c904e6028489182ff018e0f34081811705d60abc5fa90671f924122157d29900f109ce0638c1d055e2fc2064c0ed0142031c1e6912305fe040c08b82eb04e610ac03c802901de03c414684b30192419c1ca8c0716d638dc5dd439585d60b6617f904884e7448c139833b138d09ce07680a1018e0f344dd8079138626cc20e80290ce60a4c07884b3137a1364381926e81db35cc609911111a903268248c0a814335cc89180c901da1aec050827311d6239c815839505b20cf2290cc0f260a4a349a043959ae603b413980c911d6239c815912301420bfc5de8675182244c4412902308c6300c26e8c0f251a400c175924484f723dc47d902a84e7028407680c922460bfc13d83950ca21484815883d115223cc13988ca8a4302840769123018e0e54290865105fe1d843408bc1180e3c2c60d4681894a19bc84e83d387a6271216cc0c92246040c27683e9248a0b643409388872b040c27683948ca309ec05080ed018e032489182ff0a422ed446989b717c62f7433a902b094a13643b08bd917ca10ac970452184f6028407680c922460bfc3288dc911e6270c5e08c07205619d424d84d9206e10ac2908bf09b9309ec32880ed22460bfc8a8882b20c237247bf80c9137a238c215902b0a422faa6e4c0ed22460bfc3289151105641842528f7509e61fd626d8c088ca349b407686951b91148625c940e84f703b413d88f088c702dc259940e84f7448c17f847711ed09ce114829322e20d52050c0ed1ae6448c17f8103206a1fd405085190a42149c29588e71072229c4668f850452194413b82eb09b240e446f40a19b9e03246b9912302060284475902b08c502866e787f5206a448c07680c70192040c2768e39202e09cc13d80a1253e003a71cc0b72056233c4718df311e5373e3fa903501da03246b984b91b9e40ac475883d11ae233c479842b283137ce26c827699cb10ac6724dcfa06a448c19788d585fa49123fad03522460cbc0768d7305fe2f7c4db8bc70d3a2f8c8a8882b20c21fd425984b917ba2f642158f748feb448c19780c911a62344815810308c7405c139938881db03b43fa8be720ce118a3fac7f50972031c16480c920ea23fc815940e88c703b43fa80c705920324468902b0ec1102e0639111210a2f9a076c7f5018e0b240648d73068603b44738c1320560abe833876081db0d0c3fa84b9018e0b240649123020603b48159017001e0284139876081db0d0c3fa84b9018e23fc41c88a720ce232446a8dcf01da03c405b88df09b20abc23188ed081648f2076c0ed0ec1373e09c84b901ee37d402b81531109235625c828d051e03dc02b88848feb0b246b9912305fe1fd447f88e711aa20e4453833320ce10ac46888c90452386c47842c99ae6448c1bf890111d62d6c19988f3222223ec40788d30592233a3fac0c920561fd46e743d397e62dcc1e98d31045242923fad0672222448c19980c920560bfc6f987f517e62dcc5f28bc3183627142158e378452386e149938f06a91fd689183332222419c6f982ff0fea2dc44e18bf117c62f4c11484a3068f0bbc1a383528feb448c199911120ce37cc26d81030fea2f1c2c989b717b21a6421587bf0f96408c35a82eb022d1fd606383cd00ca448c17f8e1b136a26cc17786990ce60a4c3fa8649252e1c0a70dc4db202a1f543c48e1b045233949ea83549c372d8c5b08dfb852642f26f9cd7322460bfc5f68b6d137e2f7c5e78bbd181e3044254822905de19cc149834f0f061f1c3468649252e4a326e7cbf5138e))) (q (q (ReplayFast.packedGroup 6 0x18f409f80370eae0ee40c681ef03d2380c29f8365002614f41c487950fca162c2b08def033a090a01bc1e903de380c2e1853f006e0e5c06b8115070e03747038365269218f415882b704c206746f7802122521d3c3e2941f0f49193e16b8fe48967025487e4037822a00da1cbc1e90b8614fc29081e90a7a170c1cb446185ae0bf21cbc013072e051201bc18d031205cc70880371c0d0e5e3a087430e3e1c343b083af015e115c69e863d07ee12ca024c13f0e5606249d087430e1a1d0438f80a3007a03bc06e8017072e1d840f485c303de380c00b80dd03124e843a0871f0e861a04230864f14261c3405183af07ee383c1dd8e11034234f46f7846900422924215804888c3116405743978e5603740c480a3007a03bc50993a10e861c343ca87410e3e005c0f481ef1c0614f42e187b11c22151c0d08def0042013c02483970eae00e4707862f1496171c5274397875e0e5c1fb846109fe383c2158a488f63005c3b083b90776193c3d2c3f71c1d1d86027800101511d5e3278de08e57376c0f48e068e131e5c387804e8d8b37546f381eb1bb91a0670b81e91d11194665181e9197d193e73781e91c190e1e1c38dc08c7b38440f48e7e8a7f14fc0f993a48a7f384c0f38e568a4304546e044b38776383a237d2190b19117674491bd1cfd114e7488e850d0e3932205c0950c7a3f5a203c23922810f4e05e84ad053e15fc21680430e5642821cec67326790e6602190c685b3507485042c9893e194c85e870526810aae05f8708851f438c1a642798e7620b439b87a900d6175420342739c420da472742178f7213548c640f5a26a125a064c2a90cfa0a22058c31308a5028618991a705de43ea029d123018e0f3417f80651ae602840768bf916da26fc0298bdf209649b483a8bbd179e304c33a869d0bb61b1441487a90eae085c588802713122fb402bc39b08421022029c0ed1ae6032406383cd016202dc05080f517da015c20d8273182612e45b68bf911ce01e47f1802900a60f7c1468579181e4c145674273819235cc07680b7014609e202bc0ed1ae630446b980a101da2fe4139839d08f211bc07a80c9137e031c1e68b6d045202dc60188e50146019426e80571826176c34a94150ba61c4c3d883e508ba117c29f864f034a005404440579ae6032405b80ed180611e407a8bed018e028c8338bbd00ae49546074057851a0a3c7d18057162109ce0768d730192031c1e680b7180602845fc80a300ca0aac20487a50b1e09cc60842ab9ae603b40508bf901922db405b80a30bb6304c13cd067177a09e460840f581da35cc06489bf018e0f345b680b701422fe4051806522460bfc1cd842101ea2f3c60886990212304c8338bbd04f309e4401852084f3300c2c782739612303a084c5db226d03d6888903518262ef42ed867523461022076c0c9016e448c17f80f505b20424076911104f22f645b38beb04e62f247ba89b90faa08a43c4835305de2fca13cc2d9019202dc051827916d626842128ca704f74d9c5b84279855603b48888109019202dc0518279000e234446f827b119a0bbc34c901f11e10aae07690670212032405b80a30012238c46988f3119609ec24d86730526494a13cc10905b2032405b80c7079a019489182ff04f22f744de8229084a0e543d687d51ef109e606480a30936136413c82ab0836102c1c2845d0b1e200c0769067019226cc08489b7016e270c3819340855703240518f750f96163c9348279016e1c0a13cc109018e448c17f83cd00ca0b642128f750faa09e406480a30f96163c155926884f308a41ca40ed821203b416c80f5019202dc06383cd00ca448c17f8c0b17ea2f9c4e3849b09b210945ba84f304520e543ea410981da0b6406480b70146031c83a89c7084a042460e40ed85b2032405b80c7079a01941cc83d3084a03b45ee8b650bb609e47ba40eda24649b482582d907a6109406480b705fe03b46038bd31782126c26c82c881db109435d84a5249203b43ec84250bb6174c36184bf19710f4e41c80f513720e641e984d909360b6489182ff136e412c93689b3136a19d434e9037083612ca1ccc2d901ea0e6420d842504e60f4c24d84d9107212ce41e83d30192028c06383cd00ca448c17f89a10bb6102c1c2845d0f621e8c81f86c10d860f2626483c887330b6406383cd00ca0e641e98f750f9250542ed89a087a7032405b89bc87330b6407a80c9016e031c1e6806522460bfc1cc8beb16d6176c11483950f5a50ba1ccc2d901ea032405180c7079a019489182ff093613647ba87f70f921f541c287a3282a17542ed8b67073208e41ca439989722dbc58292390b36015c5b083dd22d20e648a343958e361e241aa83d301190b6607a80c9016e028406383cd00ca448c17f8be917ee2da44dd84b305b22f6c114839487a70a3401e8fa285b312cc05083d31802032405b8bf709b2126c89182ff05b112ce05080c911b6236405b8bf709b2126c07a8be9014612ca1e9c0a10192236c46c80b717ee136424d80f517d2028c1e984b3883644ec205c0b128650f4e05080c7079a03245b489bb22460ccc5ed8229016e2fdc07a8be900ca0bfc1cacf750faa1e2438d90c7007a4f8c7d140f58142448c17f80f516d226ec215839518020ccc8338bdb177208a470d8bfc872b028407a80c9137610ac06383cd16d2) (ReplayFast.packedGroup 6 0xdc6ec809523ae02a204ac5471f9d00de0be80dd012a04cc3b78036826704cc6b58fef1ba605f4a12413f822a0242099c13300c6007c37840f3809e00040488fdb022a4a247418e47007a0e146e580ef01ba1164054c46d148d013e000801703ca013c0548d19229e349a054c1b303ee389a027c0131a26004c0008de5002e02440f28dd70372013c02ec0250495013e00080131bca005c0f28dd7009b18b46f640018122005c0f2801300020ee408a804d009e05240d481af1a31013e6eb80498092344a026c0010772005c0f28013009a36f468881f71b8501360098017009a000404883b51bc607946eb80f31bd9013600083b90a760e1400b81e52512013422c804f1a3238740a4868702da066c6f885610eb61e4c3ca86f90fca19742e38588809f01340fb8d1d0d0e11b4603404d9c5a07dc6964001802e07940098001009a05246eb404d8002052400980910002090c012c3691bd900661be8243209641c2000c091002e004c00080150032051c01281e5035604fa012c1e500ba3462000c01703ca004c000850b0ac200946eb8df10332066c9448e1d01523462012c0010ac2142c009804d004a004c00b81e5012200040ab8561009a007c0b6853b1ba6067439583890f2e1c3c02780dd028d055e2ae85610a76055c02681591ad6374c6f4803300f20ffc2068de30c0600e43c887af086213bc6f683690c3e1bba0acc5610a1600960d481971bea4a240128dfe82af15842858dd700ba37c409f819925123874054c0251c5900060b68091002e079400980010152375c02e8df1027e06649448e1d1c5a1a1c1c581151b8502a6000816d0a76055c054846e82af004c0b680910a760e243ca87e50b1617d46f683690491051e08a8dbc81e70da432c40a98352065c6fa8687251237fa026c04d1a2a065c689404d833e06ac6e9400182da013407980910a76005c0f28013027e01740d581b50e560e2408a878d0f261e546de87010e3e1f940ac81570b1a000414c80a880bb375c0d792891c3a0454716805d1b8501360b680910a76005c2d581e50266004c0e6820704120814026813f251e17d430181470356377c6f18ded06b619620a3cd711c5638847129423192d04fe6898d190352347494481151a5a344402ec68700b9013602687e30f1e1f6a026c0210a760dec2c6941f0fb606943c687970cda1c04378870f1fd6013c02680bf049e0a64045826d0ed21c52048c53b002e07940f580130b861b1470f809102da06a40d581ad032e390468f8e551bee00541dc80210ac21f6c3c687950f2e1c043f2870f1fd6163414c804e81e70ee400a8748815f1f142c540918b86004c0a486c480bb006429d8091028e07543ca85c70a161f942c340258d0e14ec00a819507121e4c3ca86f90fca195c2e38506802f004c6ea80171c0e009470481f11f82380a012c0171c0e017470680131baa05240d781a91a2e00942904017802637540a480131baa4a240098dd5002e38240f88e03035a384470b86af0d0e306a00bc16d00ba38340098dd5002e4a248a781f7032e385c7088d171bde1a1c2b0838b0a41005e0098dd500ba383429d8017075e05b470192891c2e053c2a58e110c0a1a1c28387e30f1e1484048c0191fc101760098fa91ba9005e0098dd5002e3ea470640178026375400b805d015e06a40d68e110122382468b83b92512385c3578bf28123345c1dc8115012102be00981491ba902466e08d171c0e03bc06e8a4280bb004c6ea81491c0607c470481150026375400b8d171b82009470684750e410096008816d0026375470192891c2e14e402e87930f2a1e5c38f87e50e1e024470380dd004a1d82048c16d033206c46f78e110ac20ee4302858a80bb00440098dd52512385c29c8fe1004b0ee47ed8e10802f004c6ea81b31c2214c400b8e030c0a07c470492891c2e05240b6819b035e37bc70385610d0e16243f087e30e021e3c0128d6f0052016c94b81150e4237043ad8e0c802f004c0fb8dd48027170c29f81ef03d2380c0098d17002e01261b281b50485005e09f872b03de07a470180131a2e14f42e186510a7e074c1c38017009202443ab805d0e861e541c684570cc501760a2943902da062c6f78e11212a00b48ea80cb00ba0f540794091802e02440a29439031637bc708909523aa430474f40918e821c7c2a98017194a044c1f984d70c7e199c22b80ad0122025470282d71f8501260f485c30a7a07bc70180131a2e04fc39581d30092383c1c380170d0202bc151863d03161a1c30181450e8a1f142c4855b0ac24f046f740af83d2170c29f86810a7a07bc70181d3070e005c09f875708da11641c687930f2a386438f874306d202bca1d829b17b90a8e74f81b9079e4a5c0304049870e012434080170ca214fc09f8113194a0fdc1f8875709ae11643ad87930de61c7c70280ad05ae1914048825c80930e1c65286510a7e044c1f884d70c7e19842a3863d002e062c0a2873d0e5e012423082fd1c0a0ae416987d704c6382a0e9c5c3022a14fa024c3691c31004e0f485c30a7e004c0248520806f099415183430491004e0f781e91c06170c29f8365002606dc0e940138b8604fc01b87570c7a0e5c34083b9031a004c29e83890f2a1d0c2a043978b8607bc0f48e030a7e0d9401b83970bea386433186ef0e1b045423343978b86)) (q (ReplayFast.packedGroup 6 0x403c8d0885b07de211420d91b084d7235c05088d3001209aca0d8079079a04a424486cb205109ae062800900b64cac46d85290a2e01dc2a991f10cbe09ac263887d110220c443d8877008615fc3298d64898f131c425932d1099131e82e87370e2e02f408083050842010c035861b1f1e464404685ff129909ae29485170cbe4cac417886510c62144430885d00d6456c3298db88143234c13593a70a520ae429286a92836154c22283ef01d6028443180b310a1028617684c7109625544a9887d04660282263c6851102220c43b830713c909ae46b88eb11b6107425188d304d613e43ea87890dee22fc41a9419204e231c18284c710d509ae46d841d09462284419888f0b0e0c0c13582291c36141c434458d8c62189c28045899e263cf40f28f608b0f2284a0c88a48ae701641ec4569896248b22add2892421155e08092d88aa712bc91645458d6a408c88243c3884e12a42bf839b078515066b488ae87af0dfc1c084b5088e0f5a159ce4f056638d229fc101260114ee97688348a7311448ff4531818e3732290c3070a171a742ea86c08a0f419c44c450186fe0e0c1fe44c7a0ce22aa15dc2bb116d11fe2738475820e1de2231d22f0ca6200c07dd02301f51186276810b0ef110c62528ce8877b14fc36243b389da034c94f4133817a04ca197c5b520d1019e197833305fe019c1de8b7500a61182033c43100ce0cac197833307662e0c5d28bb1135e2df480d882b20c23ddc2318a3888630ecc1998b75077a0cac19782ff16c62d845b589a10d3a19d424d9232877b019c5b643b387662dba033d3c90666019c5d7833300ce231c46283bd0a0228ea1dec32f0666019c5bf83b317561dec4d84067877a0ecc19782ff00ce2efc5be8b7b226619bc854847080cf0ecc0338ba90766019c45e88bb0862406c41387c7077a2e9c3298f830a0228d2033c4312036209c3e3867500ce15a45b840678862406c413879d0f8e19d41de849d065e11d45d6857f212e0a3403384b7236e26bc01e842d21e2100c5cd44758862406c41387c70cea0ef4238863b146d11c624e857f27690f0e32390f0877b0ef421883b3065e0ccc5cf8b79116e22d45d183c30a0228ca1e1c6752036209c3e3856917410ef61d9832f06660ef45bf89b1175e2eac231877b14750ef65b984310d3a01541b083b3065e0bfc5b89133077a209c5df89ab2102118c6a28a34877b3eec20d84af226612a4337857f104e20843e3879d0d1219249088385077a0f0c1cd803d236e11c45148043134511c614c843714610ece2878053076511be34e915120821bfa1d9cb6d144e0ecc5b9832f05fe11bc1ea8b7a88df0bfc23b446196c219d42d78a2688630cac5b143f3a78a11c489843d5894e49aa1e7c8b1083a22ca1d9c33316e90e861489406873b08ac0cd437b817e0dea1cbc2910526288a1c6c6750ce62d7a1c5d2c50c190e261ce8782870f438c850437b808612ac1488cc501cd0b463398293047a425c38287f8854723d4a068e4c852b0a7c147c0bd266909e61cd841f0baa1e6c8af424f808615fc21690971012202c7d8872d05b1092e14f8b3a848b05c47944225817a44ac59741fd853e435a0eac0a327bd074e15491c4839b12dc3729028837302f48f741b7890e40a20d9d1a721f5067e213819e836340fc3d185d5084e3e320d3c06521a1067e189819e834327944de419f8baa09e40359402833742cc36041998caa19341d04195a22a2cca0bec0411a950566321847f098e476a0abc4ab210d051e0358421073602f48cb90a0827f10848c841338956010c8c840f395422a8c2bf8a9e81bb1fec2b940a9834e419204ac0bf0529024612e828480e3010c1cd806d08420234877840880c70a3c850405d9dce061c770404f88aa113c26892a4809702fc403404980d644b49a8403982023e4201bc4a700820894212806d011a1c4c38b87a30f9e0eca012d2ad165d006602a8002802f151430985ce802b0b441698fe6802707f403d40018b86004c0008019193632743628de10226005c17e801505a63f9200ac5c300260064362801705fa00046f08113193a326c32780130032377c2e186c5002e0bf400a872b000237840898dd905d2098c82d83f71bda1bac1f784ff090e1224142940d1769005e00980190b861b1400b81e5004a375a00cc0150002005c0f280191f52388c72292891ce204546e3914f1cda1a1c0fb8d2301de037452640198002005c0f58fa91ca10056000801703ca07ac00985c3002a1b147288e1f0352053200ac015029e05242ab8f9e802b00546eb8de100320fdc6f140198092180c1b28531077600dc6b580390032374c0268de900960922026c55d0b161f8438082090fa500660ce8018807305b40c080191ba500de01e806500c6007c04080371bd2083c20085ad007201c201bcd131ad60eec01b8dd3033a0d94122804b8c3e37b201bc5610302162c77e8fb8802b005401b40398efa1c4200acfc11f52388a000c01703ca004c0488001002a00dc7e08fdb1c4d00de6eb8de506ca06dc0268244802b013c01e80010122005c0f2801301e6375c3958de5027e36f407780dd006e374c0d08fef1ad600546f1862f00b9005600f80150a760edc01c8081009500de6de80dd03ca375c00a853b070a0dec010817d006e378c1db8709007100de6de80dd0c5e) (q (ReplayFast.packedGroup 6 0x40da1ecc4610d260f621e1c8f307ae14a428b865f09de0e7c375891d1246194c1e188ae87b323cc32984db0cde129427a847720261f341a28cd287af0e7c48043c391b6149428f85db0be63dba1d6c5db06221b0a161c2c312510e7e351846086f33e0c235825085834eac9ca42bb800238a212fd41527c10976184905884730064467416b80de33aa055c6a309d611d200cc01923cd0296329893a81430dfc29485170dc241dc900407d9ada35bc1048d7c8033028400c850f057601f442f80a50202252411c91030e6642ac44e84e5117101f605284a500320aec08080ab00fa0b0426d87e910ce4cdc486407d85720034294825f01421494370807d05fe07743e0407d8572040408c88db0a4a147c004881703ba01f40b58e191b02380410388348157029400c82bb0142236c05582b90a4a14a400683790662077412e87c086f30b0426d90150fd21f244338fb70a7e213a055c6e101561f2480a82c190ca255c18f8a1681571b847db91a710ce4bb4463401985760294080801901562514430894f20660c6c45e40ab91b60b0421180a5094a006415d810102320e0400494170f921f2c3e68fb7234e408c3e3807701560de4417886700d6323c08d91b523b64ec433e8d77017611f425e886508923f7c858865310b90de621194170f923edc29f853a815746cc05542c1803223aa055c8570a7e20fa00cc0a1014a154c15d85290a2e197c16080190dc602ac33790d510ba194c43240ab9286194c4ab405f927a194c4a740198aa614a428b865f06fe00247398f972656114c742801900be34bc05583b90587194c49a42c181420aec05288db0a4a147c74886e30bd23a341608d3f12a10b0633785d521aa218215dc0a50232236c004807706fe2d6c25d880f053b20f40358d7e84df0aa43114239863622e2075cf091de607b475340a590de028400480a5066601e409440a589da0ae4081853881430294050911511d5031e11e8354814b03ac8f380a111a6236c0068009094a031c14e80a50a6213e43e487d50f1209bc11c887b10e220c411e827785260d52137cfb7060a46cc9f3883e814b0a7425284f90faa1e241d780a504de0a7c13b890b0602101c1aa823d058109de17784db057e4fe45df426f90ae37ec43240a5875e02942b48276814b1f2c811837909b2402c432890b053e136422587d50f121f3484087c70f921d9c25284e10ce60c0487980bf229a493c3de904906aa09bc1368193073e415c1f380a484ef241c42e82bf128108e6006800905fe0c048918870818f03ac8f380a111a6236c11c84b9230a129414e84f928321f544a8884f047a031c8bf8882847308e443291e7094a234c46d80eb053a13e43e48fb728320a7c82e8276853b1094211884884ef08e4075894f23ce129446988db084613e43ea878904ee21ac46991e7094a236c21184f90faa1e2413b9067118d09de18190548473479c46980a10166136c177869906fe404c13b86490ca60f7443b9067128503ae8f380a111a6236c1bf845107020b0c11c80eb09722d6c3b1829d0d320bbc26d901304ee194c4a1429d86fe2d6c14e89bd1be6213a14ecf87094a109427c94190faa22341eb8789272e031c182888281d7236c46980a123ce0b0c11c84a501d620bc21284f928321f243e58fb720460aec258885d09b2402c43240eb81d60b0c08184ed20ce0ae429c40eb91a6479c059823911a6479c14f88db094a20c421284f90faa1e2407593d3110108e605083c30586479c05088d308a20e0425c91931f0e1d8c444884712960a7411c92ae8587479c05088d305860f0c8c98f8712122c6c4448847047214c41d68878878709ac47542c3a3ce028446988db0786232c2fa83af07b205b41608425105e0afc42642c186020a4c33984a509c20de427c87c90f9a1f543b387c721021e249a0868f1bf60d442998865017e4534927826f04e209b4008856105860b042058199089613641f284ce87bb12c483143d985260dfc1c08009056a016422384b107b20f743158e4c8787479c05088d311b60dfc5ad8f870786111e223878720c23dfca0b84c7884a26f2223c29306020d546fd884d07af08e444543c386fe2d6c0068009120e221c41f84d9084a08e427b87d50f12031c9cb830510e10ece17784dd093e1a641cac6530a890aee43384eb0cfa4a7c1d980bb20422142135c37f0702002425a83d7088e15ca063c103018e448c09282ff00ca0e5207dc69d060e17540cd40a191e614a428b826b11a6028437783c30cbe4cac07d8cb51292483c49d40fb8a52145c13588db11a6028437783c301f6197c99582bb126a15fc4078f6a8577236c46980a104d60f0c07d842318d20bbc26d84f30f961f54811878920a6194c15d40fb925a25344a2894f127a10747ba865301f61f2a1e1c8ef11b60f0c4a3892f12a6108c3df84db0f96408c96588a087870f0c904885487870a7c47586f511ad09ae27382b908a209ac1e1810323fd0f0e13580a111a6236c1e1887b129a2544930882b201e40ec42443c384d6234c46d83c3125e255443e839b083e14842ea88290f521024035884a878709ac46988db098e21d444192610baa209c414879d0f521fcc1e18830898f234c29280a10a3e09ac2f4932b11b6131c46d800900ee15fc7408d790baa01ac42744c792724984414882b0f52) (ReplayFast.packedGroup 6 0x1b8470582090b62005c2a085cf1cc214442a785ed1cba024c6fc817502f604bc1da873d1cbe14242068d7481270cb4730863d1cd21a8c049864306ce09d416f46438c1a2cea049caa9012605b4016817b07723482104c32d0c7a1a8c9c08e65164e08241078df9197635d22dbc32d0c7a39a437086a30aa216dc2e78e0b0b624e047328b27041207ec6fc8e21032e2aa231ec643065a18f48f58e628c870cb46ef86431c1607840f382730c5d190e196863d01d2398a31ec32d000218f43218ddf03e609cc7de92f08c8718ec000463f865a0da4734463d800207bc6ef863b9ee6076a317c32d1cd10bd608382e4823f0c6c08f414185ea0502306ce431cc21a1c73345c580aa1d6405c42bd8fde1832159c2df1fd20b9212ac2b304aa171415e8e048c5710bc90d411f80d2040408f904d282d0246048909e8c47010c690461b8ce64aa20c7c61b0312063c75c461b9e520614761461380da0422305c6e90a050ab68fa901480a30ab402880ee8c0b1f343e387cb0b1e128c9ec83b90d11180e8bd90e90c1517e626e8695053e19bc329910d245d17c61a9877f0f0e40fc83083f28bd708a418490e48bc308a42eec3110ae342cc89945698bf2180471443978ad20e5c5a3454991ba039a23fc33908fd02060408083010a3402040cd19010235c21e2c3c506220c4c55743c5972a0c3c57543158a920f142ce4167885e39f2067c315279a2ae2048c69f0d4619f406793b30ae2059c00280d50121171612a8e328b5f0e0400c84bb0bce1062064c0c9276516b67b28f4d06ce3d5a2d5c101266d151e7d086b084df15242a3906281930aa4064826f200a0dd404d900101dd163660d8587853e293a1f1c3e3134208f45b7440b8022102a2b9c43707d245d22b1c56319f115a614f83971435158e67e868719dd15163b8874c8a8316c48a1448f891e120407b453f8cb61d0a0bcc1ff02f114ee59d8653166914c630b85b10bd914864e1822916e1141e13288c889ef13dc66c81eb199513de0f981e719bd120e240848289a7158c7e6938b0bb90a6e14d8b14899f144428985ea898f113c26b44bb801201d225ccae700862832147c28f17210b76002807485b70b7416d447f8216478a23ac4db094a49dc8b0425b8626096a0bdc01b02f509462568250814312ac050446b86564a4a064c0cb0191005e2d8801687db0fb42f04451a3ba0062225d16f003111268848018888f08a410f8b30850312a484641618502058220ec49f215d101e253908287cf4e1458643e583ae380a1eec6bd07b3428c02b43cf820247cc18d8ca0848b0aa41b6417f8202136c177927e82f7150c933812e82ef0cf4033834080bb0174122817b02ee05fc75c405d879e01740c1818b1dc90f3e74b8e9503223a6a122c16f02ea09121e1c4ed09ae123c093429d9d1e39f42fc8e8a84d7426424a906e84730c4426940a585f648d203bc3270fcd00fe0528948803300fc11c8019023223cc46d800904d60a7405580770786252442f894b108e02f4337869522ba22e21e1c0ab20e6028c1e18855202a1f3484090730146129405582fb2556094414688cb21260ca41b8858d0dcd0f0e2528865109a01ac21280a11aee360449a84430dcd0a7629488f30a2e08e4a16865f0032046446d800900ee487414e426b84720bec47985250a52147c28b847f0aa61a8c32f826b07de073490e85e91cb23a341fc814f11363a240f98dea84d7154c11c82fb020e003495240a18842466201fc2390032046447988db0a52145c00480a1007e248c48f847f0aa61a8c32f891d0ca601dc421806b1b761ba422283ef1b6a09ac210891a858708cc05840a1807e006427782390232236c0048077108601ac6c080ab0dd500fe00c80b311e5006600c88cf007e0284475403f90de40d4437810b078623cc46d83cf09120f64814847f245a13fc34986a308361ba492b907300ca028c01f88651216255c4a78941095a1754225919d0736445449a403f87ba0b0c01f88670f662172161c90d0f66241a01fc4ad0ce60a6492a89430baa171401f839b222a0b0a1eecc2b177e017c49e88610532137486943d9879e122482843cf90de002403c923e878714c4437439f8f4e209c13c40a190de0e7c29888f30032236c1e783d910b2243c1e1904b120619cc14c88ad083a245c26d85f11ad215fc48c80a112250f0e46d83cf00320f64487841d0736216447984a509c224442258f750f920f0c33980bf0f790f66195800900f24a0a1ebc48924590f3e47983cf0ad248721e7c569047223cc46d82fb079e21744329245105e028c2128cda879f412c47988db079e241c4a086730532136c263926e879f08e447982fb094a44e405192448787412c481439f90de006446788f311b60e7c1e183cf124a19bc49184db245a12c42a0891a879f0f0ca0d869311e648b4258848906fe2d6c1cf84a511b600241e7842500f213e4868812b0f920bfc81f915110ce24e4470890c879f0f0c479922d09621224277839f0dd60dfc5ad83cf10ce0a7c81a936a879f506c34988f3094a236c33783d709b60f641e79121206d0f666b4884487af1494294851f0a2e24d467b88c0878723cc25288db0a4a14a428f851708c21a4c1eb866f07860f644a084d911820c4481b842510990f66479866f08c21a4c25288db09b60f6445b8311098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6146af47db8aa246fa3ecc74915911f5e9a68ad88fa74b0c5f847cf94920a445de47c192c229a40228a148f7f3e9c4ac406f8f7e41b4034806f13bd1efe4bc8adb00da2ab21c3c0bf05220e1c1a847bd93c231540a38c5a850f040414347b78ca64b1a139c237063e09ca3d8c5150a46173a1cac66f0d2a0e523d7ca6d0ca629ba3d3c0011cad1e9610f8b6c8a9b1534394479b864646e20b5c32702d6176c903478d864e01bc3c64797a5f22f523cad1f3164d011e3ca8987008e27723cac04300822c7a3c9c24f08fa3fea3c8d3cf22e51e3e1b58e5a8d6319345b785d516d119362eb85db17f5138e25586750baa0e6c3264491887a124497b43c18afe12a4216866f0d620e7c1cd82790f3a01fc1e0427d8cde1754271839b04f9138e33784e30afe0e7c1cd91c68f1b176c9f546b7a7561ada3bec1e123d637723bdc6530edd195e21691aa8ae7175432b44cf899e15ca3bcc41f04f315fc13c47718ce60a4c7d947698ed227123b7c29322024d023b2c4270ec91da65e18a4f00962dca3b2c57f03751d8e329857f085a1edc1c283fd0b8649323b0c59b16491a369dc868c8c1f25dc887898084f3175430787ef0f4640fc13c470586a21c14a09417f860a05fa3adc96515910fb61b2944885d31a8c1744379887a0fb206dc4a901b50d269968348850312b41bc4181885a0a02026c181009904ce21081328eaf02cc4b9474d816625623a4c29f13fd1d1e1a182b1273639023a2c0af12e11d0e0578aaa89a72a6485d8a648923124433c91668427100410984d28e830a4c55c426f84de4ca22adcfa90ab51cf69838733956601b4576472f80da1c462ed831104521c54388819b0efe11e426493328cff0ffc212806d00f635dc6c086311ae10ea6274867f075110661c0838308310a1e182811c81ab03540af82868e130c4455a4405861a10122f8c709135d16e618885f0813f027c2dc472d88260062395c4ab02a91ca62da85ce8e131a74384427f884a09fa16ac31106262aca167c30f043a10ca0d9c31303650a1616782d505091c869648a388e3f0c24157471586220aba388d0b307591c3e9ab899f043a26c21e4c3110bb60eb41e48eea8be308a42f846558522195215ec4270baa06c415e445fa226117a1cec5d706221a541ce47098bae0c441ce47018dbe4222111c3090446450237cc67d0676401a37bcda51e723bba37ac3391f310ba619c810b05d116be1c185ae8bd740949e245078a0e3682259c22b275109c67fe84d50f7105561488729249d02be3378311273d012e11484ad053e0c2405f867306f60d542f58fb30efe1e0c3b387c7210209c4954924f0096055429980af09651bce0218421011913ee24090cc815f02bc3b24497817a4ae2220c30d06f5103e216839f0f3a12b402190ce83770e6c0dd42178676034c33e84eb08821ee410b812b09a213542078ffd09f6125a365c47922a9032619880c88d8b1b2c3628c770bae2e5a365cc7b19051b162ed85d5173d1b062bf8602840311dc100916087b332642ed806d07b11af668d82e11f011ac62ea83dc8d3f396c1b18e1e837708b40dd4693885e2c82340c303055d1946328923c8ccf072c206465d863a11ba32dd00d2681106620c80188cb3176c8b04657884650520e2c6730532071232ac30d094e0d4410a84bf239d131684c8495230509f6262827c8ca308f4835464f847a4382261c5db07b9101681e829121fd09fe036840484fb130c8cd40dd84fe09f406e4109864e01bc084464da336130c8ce464b863e142a323c647190217645d846478bae41fa321d40505f60cac9b7405d9faa017231ec4a70fbd0f9e1f38f7a85370f9c526829b17c518be0f08f1081d703ac31e81e70c5d18f631e8ec88c7f35340f38d4084073c3c1018d988c7b03ac0f18eb68c5f3c240f08f328c1b4bec30693451e79183693281e31d7910461c08383082200622f6c64b0bda18340f181f11d55183675d81eb1d3917b63258f0d03e63bda2dbcfbd0821153e2a78ec11dfe0784792454f8a9e3bb40f68ea08a9f079c0f18eb08a833a4c74a81e31d3114f629e8edf03c23b8a29ec1ed03ce3b72284cb1914262c4454d8a17162906469d18e2e828306440a04175800239220a0c1411d6105be0b7817486e7000420683731c5110360008e1286e707846f342758d3a072c18e93ad2449089e59f8b2f20be2a72104c20916c60c645b04209863a0c8c5d9417582ea3ad20c8cf031d42079476241759e7e07a4778416f82de3b4c0f08f1482df079475241419e563bb2097cb3d046e2712052ce8b06d238a2049c32d0c7a024c731812f1bbe0294727863f1cd23884370836702824a247334141967a192459d8b390a7618342fd854b1cca11946b040a5865a024c731863d02820cb40978ddf25b60292097c32d025e0bec72741419cce1abc59e412f865a024c731853d028205b431e812e828318f419681411bbe06447108b0102de061c0c2817483230cb40a08ddf0c7a18bc1b58e431602062c0b8818902eb39846fc90651a4105060a0862f065a086413980931cc618f459e86af02e9050631e832d1c4205047218b011f8e06447304141865a05041b38e6882830cb471080931cc6393c1b986e1028205d63a38e6682831abc58b8c17044e2dca097c34305720502049c0e9065a16dc6ef863d1cd2) (ReplayFast.packedGroup 6 0x4a042f78647049238aa2f8c9fb0be227621c9c393183518463f886108ce3092470e42d9853e15fc021842d05b10f4e338898087270e4c04384f107a61c863518107067206741f883c287a7445452789c5182e2b2c1e98bf289e30d0c17e449195222994507896b150a10ee08084f087270d0c143c0870dd1068605e828682d70e4c24840af888a112430a8410810f02bc3728be3015e1b7c3728be7042602bc36f86e5010e0bac222819d1f760bfc0b581a1088a067417f8fbb232610ea043c087015e1b9455e4087888a02bc04386e505d6464c7dd84010e411c9e516832702d51c8653889e318ae2e2c223908e88034d3c200466d94e2278c62b8c5d0086108469240af815e19b436f8c1c8cdb084c39080af149a19b434a80af0dca0bac10a8dc505f91c86057870e8e2311147dd470f93862b24175841716e119b660d80af815e014c33646978d2e26f44ed825311f2118a34bc70f0e6519b634b866d015e021c36f86e5088a43b47dd93270cc60bf481a82b10e1e3cb234bc66d015e0bac22286951f76067417f89e5041a291a336c0af010e1b942228fbb0b0e0bf459e9035056219b2338c96b0d0a2762057c0af0dbe17860598acc815f02bc109c44507dd02be36f80870bc2464c17580b30e9202bc3ab87110425178659e919305d6178433882331c4e34642228fbb0cc638b4712896507761ffc53d4671839e25aa336c6631c3a392c119870288bf127c32984dd08bd069614f93d30f0642043e387812046163c256865309ba1c9c91784cd22f21acc22d80a70ce219b434b90a10b920692345c29f0e4e029c26e8653095a0d5c2a4868d0f021e0c338866d0b1e408c3e3845b099a1a2c29a83b90d2e0692388c233164d134e2c384d30e222bfc3428c508e2342ec5ea45e185d615e42f0829f039e08cc1ab87830f8e4204954847d0cde428483c876118e917864b58a99141e08cc2c392ba839f0a7c4c089fb017a4d2a043c0870c62189c37281ce88770bac17e86fd0cc640d41588401263e315c0218d58880344cc34a8825204613345ee41cf89fe12047dd84e716621bf433180f900023a220d0c1a113c505ae5398a7113ca29b2043c16b0c3e18c431686df0dca073c8c983ef010e27e454b8c730086349440687f4810f021c8c9819d08760fbc20082eb00ca178434a82ff04320d3c3bf8783207e420491086bf08fa1c4485082fd066a309a388c77f207e1e8c4d683c9101a27aa2f0cbad13ee1c444068c7c88770fbc526440185fa0b5619a940c810f0fbc032821900f610ec043873915f9021e10c82eb05aa10044e1808706a5073e318862d0c4e187c36f86e5039e0fbc8c985e10e420fbc8c98fbb2352067417f821905d60d4c3c090230e9a0a7c17e8335264e198c3fe8e4a8e9b0bfc5468653221e1dbc533833514b11cce17f896d137a0a7c329834f0ede1e044e69023066a443c4ed472193f631d454c80431a4a10844068c808bc3067417f821905d615c410c83ef1f76067417f9193235217842fa8b3d0cde13fc240819d05fe3eec1f784e705d60d4c3bf903f24c203e40008e7f1cee34a41dd87e114f630fc635829f0e0a012c19a92408bc30bac4de89e512d60a7c1a787830f8e1c0c8f441cf8c620fbc0b580650c5a086436f82eb00f610ec0e7821301662844575829f00860d5c043c7850e2e021a2eec2951531084e17582130bba178455345dd85d6084c3378ab515d2283c18887150952010c14f8fb30f06192484089650f32037a0e7c3ef039d067693a8f7c82d718c430f86df0dca06740b544cd89ba4cea0b5c3ef097205ac5c48c6318ca2b745378695017a01dc1628c5a82d72f9c4db84b907de17740b58695157a19bc98a8b6482d719bc5c58adf262a1334754816b18b917763378a71145a280c34a86bd22ba132c23d8ea90b4f1e3453544b9a09e13fa20bd2c90efe1c520cec6310c3e086436f82eb07de06747dd9193082e13fc24483cd0b4e10064e184010971169e3a680b30b4e28440218aea8b4f1efc021829f155e4af457444018ff63072109c7ff06260d4c2b887210efd073e17585dd0fee271a0cec63107de1f8c313861f04321b7c2fa82eb1f76105c27f8489079a06741758d251a021ce439981ce833b1d340b68d2b1a4a34a468084010b4e084c68a819d1a3a0a7c2dd8a308e730bac4e187fb175e2a5c034830f0e724de23fdc2eb05aa0d4c3bf92c916e11efe3df89fd0e22281a2eec971130617744c04549895a0a7c05e85488fef1ffc189857112d51fd66398c7f084227e20e7c9eb13f225fc0e784011a011d363a689bd0166260c2fc8980882f49c420b47ef800234a23f3cadb15c2176c55647e585fe27923f1c6e504851f865c78b91172a2e4c1f785f9145d1f7e26e8653093e2052396c49f072901661548058813b027412c46f787020e0c39646d9801602e20c3c1870ded06160c28eb31a9a063479a43b78086347a108cfbd25e2075a105c2111eb20eec6ae42078416081a108c3b5076e357a105c20b1b2608146cc420b8422082c76f42079b523ba41038f068a2314447ad46d58daa50042df45f39f3216fc36c45778d222ad2288cf0903d23b22101c5110a263e542f940f589da03d20fdd135079905a60b4892083f31214243857723f1061e10181fb03f236ca0c2c1851a6e064c7654185830e)) (q (ReplayFast.packedGroup 6 0x267c2168272850f1b5c1f7841b04de027c17d86e3010e00f4175932704e6171c359911510361fcc14389bd18da15fc9db4287903245145fa4273832a2d345ac91450d322064266426f813e1b8c60e40f7895e156c88a826e813f0bec1ae8087013e09cc07b8c1a84fb4c7c52740f7a22a03dc5658797149d09ce13983ef0836027c25b911508062ffc13e8bf284e7306c04fc2fb0dca1b8c1b3836906ba021c175809f04e60a1c88a84e701ee0af45e68ac30fd6291a162c57f0c810a1e34a84570fbe1334409903f22c2445414385d101ee20341e0427386ba1b8c04f82fb010e0bac88a80f704e50af6257855b04dd03de7be802b00b5027e17d82eb013e0fbc20d9123096e445420186d701ee1ee45f5409f85f60bac1f7841b224612dc201809f0dae311c4de8c7916ae2bd411b85c7063e0af204fc4b70806137459d85c7013e4e544eb8ad51882204c0359428813f4b2c409881b207e1fcc162809f12fd0b1665e864b173109be227806100b646b4015826e81ef137407b413fa28a206207bc695093e13341ca88130afe40fc8bb8ae325ca30e204fc2c515d9021e88a809f01ee0e4c043840f195a1ba40be8be120ce29042568abd136e2f643b080bd085a15fc692813f086e2f6a207c09f07262f8a077cb2f063e2a7204fc6e305f60d7407b828d010e445407785ad0d72094c04f86230e1a0f044e38bf5159a30047d7813287830f045ff8bf3081e27121e0c66f0782264c4dd89b90b8e175420f86c087831a543b187eb157e0f04560476397920f045e5462386ba1ae4129808701ee0bec37185ad222a1d8c4f88c6f03a6188a3b1c2eb06ba0bec37186b904a63074139c9c317a62cec1398ac88d73021c07b835d05f60da437185ad051a03bc88a86b9259a0a6498f8b2d13662edc11b85c7008615fc6aa935b1aa51ae604380f706ba0bec1b486e3051a03bc88a8c1d182a270c5e98b3b1782343418c82371a9d16b614680ef222a0bac14384af08060b0412983250b5a2a444b58a9914f629942b7c56f150916b67dd841b0b5a282c5498a8114ee4bfc1cd8109146916b63368325951e25a454b8a23152a2a0c192876f0b590b0616092cd149e19b65218a5112be29141cec69507810b065478969152e298c5118a9514ae2a0c3b783190b590a1e88a82c104a62934527870d050e291a04fc4e708062034240848709124bcc144809f1fe90b0652692cd148e293c143c287148610b44af4287948629444af8a190afe0a1a077c11501dd05f68e68f7a81ef0b0407b817d0e420bf2160c0f70726021c5f0839301ee26dc043839301ee05f4062839d020e0b0435184e7022a19b425791a48cdb2cc411b85c705d61bf43318763166208dc2e384e7222a19b435c8bd88cdb0fe467e8582873b03dc17e42c195be29c488a82c1073a19b23b1ca6f0f5e44543598a69103610b42bf925a8e631edc26645ad8b8e0af22b7c69d078115b6289856e8a9b1a749d642c1a22a10dc62b8c5d028e278a143c5c709ba0b049db417d81ee0a1a097c44f0a9903de04384e706ba0bec1b483670dc604bc07b81030a7215b40be811508d103de043835d06d20d9c371812f01ee0bec2d6870d9832305c5258ac70fd62f422d6c08706ba0da41b386e3025e0bec0e98e428adb198c3328e4a83a73224625831f15f106f660a8c19182e1f7c602417d96a20f42097c12f095e154c07b82fb037a05f408a857b0a560f420bec2eb03a605f42b641bd8ab63eec0de870c8adb271c3988a5082fb0bac2b684ad02fa1cc44da931d130905f64b98a9d153608dc0be456d947e15b44ff43258ec62832097c0f705d6198c09781d3217e26f43988a4683a7270c3988a4c825f04bc9fe40f785f60bac25b912303a603bc05b866301ee2efc33285ad158e0c5c1928c4c81ef445425b81d305f6448c3cc924901ee02ec07780b701460fbc20d87e108061efa3f0cbf517d61ecc5f947bf8f7249541e58bfe8f73302c13e8bf68f332f044118e428f1b408c2664761948244540218bd88e634ff43b08d1c8adb0c7c72143cb89c21cc20dec1c7037a0f2c2b68d488edf25a411b8a228ec308dc3b04763952e0c7c53146b785561e0c6fd450b89ba1d8a271c673223112369b09009091904762e3823524ba0474260907c84af0404960830504ae28c2204c6950d6e142c412882920461ea4965819513320e6c2ea84e30812463c4ca450b860e08e428589a88d6f1a544e889970baa171c35b8b2a8ec3010c0ca46b9885a010c1248d5087e326d4996897287332b240d08bd287270d0c17e8343010e1ba439083930686021c37486a3020e0e6465684e70e5e445435c8c8d09ae32342738fe707e234a47dd85c70cc614ec696472f93fe02cc52646b99a1a02cc4b98043157d0e661a180870dd20d0c6568a4b182a0a7c25682eb01662b1c08187b90e422efc5e883010ce6055438280a30731120e083839d87d210dc201880d0c161b2424143998c9211a433242158732014c81a839d042a2d82162c5d5084e1ae20cdc69513822b1c59c831304660d4c0cd877f0ba23edc81f913108fa0484032806b058a2fea10ac695042a4fec11e895e8733040c52589c1042a2efc069812516de0194397871517f61e14940871707322fba39cca4b158e46845e8439387260d0c0438cac83672b240d98bd28e67) (ReplayFast.packedGroup 6 0x15c3d68789281a0d3a0d0c57f0eca28ac51c8a33145219cc1d9419b94f629e45298a5d242e29d20a3c083047a01c400a8f9705d6051c0cd81b1041a04cc5418a8503422a1a106ca0d141e281c21b83e90a0a142c50441b194fa29ec5028a7903430c4c2b8419b847a109c00a8f97033606845088279141906860cf8a50833729f40cf8a04828f020c038801505d6140c8148103086e122424c84af024e0bfc0a38a83150a2a1c4f28a7e828f0bac17f823d06a60bfc11e877f0f0206c48118a990e9a2a5a041c08300e2068452582eb002a051c0998f97033608541398445041a297c9608a3084e7066c5428a91088a083210aca7b14ba4b0451741a1802a020c7ff824f0545066e00a8f97141e28345028a0b140e111421085051ece28220a3c5032052085c2628445095e2efc5488a8f14c22a2c33982930249020e099801500aa01c40d082eb01062a0c5428a8704e629fa041c071028e10840d0806b05d600540cd8083088a4fb2041ca911526020c510420d884201ac00a93ec83430bac00a819b141a283c5088a0b088a141450487d90fbd066e28190290206111424484af024e2a445498a8b0fca2a3a0a3c0151f2e491c53b4071833601c400a8147008604cc12786630dfa359c77a806f1b75051e00a81468337005481484af042a01c40cd80430cc61bf46b3419b802a01c40a3cf9717b1049632984dd245e0a0c0114071841a04940a3801505d600b40cd813303422bb40388ab2834300b411e80bd03420a1c7bd8fff17a5066e175802d0bea2b2405e8c1b050e30740cd824a850f010c25590f726f500b602184ab053e00b2127c01500a9083600a8f97028e1f4c106823d0bea0bf47ff82b10ce1083609280151f2e2fcc1758055041a093a092c015042a051c990801520521224081812705fe04940328503083608f47cb82eb0fa60d343c28717011509be158940d1ea5069603584210db60692127cb5315d631b4639893704661a2a106c6950fa62fc43ef820d06262b920d2c7130de5056657f8c8b010e32020abcc6318ba021c56f4147802a140c2229029095e04fe332924a80e308b42ec807082670054088c4370a05039654c8a65152215bc53d40d7817a055a04fc557135d021e1cd842109c212b405e806b028e04cc8ab868302b1018e14880bf0602018a024c66f07b100b6216937b049e15fc3658782802b012404f8015005a0314520402f805e3eaa016c02d0092005404f808705d61b7c22283ef14de29cc06b87110e4d035e10a8a028093069406b8015013e021c01e84e70dd209bc02484af245a445402d9189000e00bc1438fab0cd61b1c33e867b0cee05f42bd87bd0146044407284c70c921e42024c015013e26dc00a809f17c6021c01e809f002a01240d2826f17c21bf41758289222a2f1c5ee8bd90d3210b409f84cc8513012400a809f010e00f417584831662171c11b86b3103a1c6407b8bda84df021c06b8215002a027c55e41a5810e035c14486df0092005404f871117ce2f8c55e82eb0801012604f8be5002b0694062801512be012400a89c283671a144da404985d6021c01e81b304de00544b9936d0a9100560d981a5018a1cbc137823d0366069400a809f010e00f417582cd05ae0e645648483017a2cec5fe811d084e012418585d127022f0216bc23d053e15249bd87830f8e1e7484082d90aea037c55f917901461aac35642cd98361524565426f802a09bc4e042bd81663052137c015036606940628087007a0bac5638c15149615241198b388367021c0d280c50429069604f86e9002b005436f8c1d002a1b7c0598acd00a61c4415e81b30dbe0054043803d05d606945468af7137a2d641378c84834b0bac47e8a51138e2cfc0d28c1c857b021c144d19303a509be11985488367005436f8c1e805b027c37440158d76027c374821304de00b400a82eb0a4206ca137c087042b44540e9419b8626020c4af80bd023a2702041c3130d2a40b43bf903f0d7e11f408e819a805b00b400a870e805b021c17581d3096a464c01684ff08361a5410a402d810e074c8c98015013e321c1d78195046a1aec3994015802a12dc35d809f1479005600a826f0d760bac26980b30e9242ec3a140158d76027c3748711002900ae95e8b26802b021c04f86bb0dd2464c02d802904de19bc17586632352111400a80b30e921d6c3ef8e7b0d1a35fc04189bc802b027c35d86e92326021c0839051090e120402d802b005a0024002806104de139c59e80f9057a0a24166833f002a4a6c0da81af06e50a262c3806121d60a2414581b5035e0b5c7f3816e857b0c4c3844287805600bc7d6427386262792137c0530d76027c04381d323261ba20e9c1d30012016a0e9c05b000e00a40fd41bd895a0a7c8878463103a11f48f040f7884e404204fc6e5013e305c0e9809f0dc61b9417d836706d2021c175826f037a139c07b41bd8e1a412c96681bc84df1b9460a41d3813e1b8c3728c190dae198c372809f0cca0d7489186e305f64bfc17581d304de3114579831f1ccd09be22f84cd0146204c757903f177e4a2c8a841d38dae198c372809f0cca0d7489182fb0dc6074c733409f8dc6027c60f82870dca0d9c1b4808709ce03dc143826f013e0bec3718087007a0bac13993270b8e1acc40c87c7103a1e8488a8a51138e06045fa4273832a))) (q (q (ReplayFast.packedGroup 6 0x20b41e441d58cc614ec74841bb86362c9a0dcc31f0a9a454a0bcc4a724d602fc14886552816406c1aa80e705f21ddc0bc415f847e1baa093c30f27e90376170940280fb109425394150e1500b6212831104be12fc25e861308f2174a012c025166900ae9ba908b104e192484081d508d100964c986d7032a00aca088a19166212bc59e829f004a15fc216802d047a1e4c32b86af0c2100962578b31008600ac1d7807d004a1c045504025802a074c39080251a3d00ae1d7807d167a005406e8a19008600ac5ae8aa506e62cc40e993591a3d00ae06e8a1916722cf41b98b31053e00aa06ecb3d0afe10b406e8a250cde0e6459340dd967a12bc20180dd16aa19bc0938827059a2c9a06ec57f03762c9a03ec4af167a02cc5989411032a01f436b840301ba15fc0af8043010e45645a2415f944a0e7450f40dd81662cc436b807d06e650442578a2116ba06e45df407d81662cc40ca83af0ab63eec1b984af2052139c22790c3080601f458080610b4a2c0c1f680451aae0dac06e407d81662cc423380b5095e100c7dd8373282248b408c83f720c62d448e99309001e17a40ed8b2700f626440af807c88cf3eec1fb8466893f1dfc3c387a320c23de2248c33105f6120e9888fbd2701118e2c481e303e23c820e8c1d108c63b6c0f58eac88c7079c0f98f2088b730741068ac888a70aec0f1840c887737b4a1b81e11c3110a621481ed03e638a2214cdd703e2379a20fc993167e2a749648b26881f3cec76781d70c5d102e2e086a509ad10260eb85ec8803075c5a743eda61a2cea1ecc23708510f5e34a81b287ab2934528931b148d0f4e60e8ac91782165452643cd90da21bc007439b86620e5206dcfc501b62afa084c39b084204221e0cc1f1786165456543b38df24e043a590d08733175c7ec90e922f50e5600a93bc8727127c6df838b052e2b421c5c66f0ca64cbc899438997ae2f4c3af8bb286e71b9402a435989b647b452840dd81ba0d7a1a9c31907a90cfe337858082cb2a6c58283271631058e0b281630a3a1cfa04ac09506461db48dc4325a10a0f5c32142d9894e02f4383929085af16ac5e2414397fe050c5f942d5976647f45b142d1a5a23062166c5d722f5097e036825e85830fb414142659c9a38fc1328e0084df432c5f741c5890e19dc2bd4151838a054413742a3887a0f6a144c44f2199097e21285db04bd0a1e624808e85071e3c70f41c5817e071213cc26b04e73ef43a8413f89b604fa137c29909c505f6a06817c84b7005408b425796020904598424f817e0e22048c331012108b600a8e1e837710b40dd421b8a7a150202ec16d00b9085e0008e62841b0c4c10642158c6e45347bf840a83eb1d540fa420d8efe096c7db903f098212fc8cf41cf86b64efa0d9c4db0bd5008e26d802282af04040ab40238ad6008a06dc04301b506c6180829306a1069680a904727a50686324921e81cb0c5c080806901ca13920cdc4db0c564fc20c0c1cb04360b8c77681711db90566021842b01b5055e18d84e4828f020c705413fa7b64052099c0011d15049e21680430f8e1e7484080db0301048e98993f0813f027c62b40e5a22e048a04fc9e302ae29c2041c1df0be501c61c5835680af198c3818e90809340d46164015802a1d6400a8f9700ae143c2818055086e198c024870300e225a44b1896712d6027c4ae4071802a0bec0388083138601543818663138226e44c9809f8afe171c7b5935b1ed9020e4c089e913b227b44f980bd013d01c600a80550e06198c8148489020644bc09380670bde271c3268f6e8093005402b8503086e143c7cb804900e2292c5268a43148a1d945134071a25e005402a9029090e01c4041813315922fc459d80e517f904ce3318e910eb6194c29d8bf717d6039611b81a4810744bc60d8acb17e6021c5ff4071a25e30545638bfb010e2fba024c01500ae140c21b902909120bec2878f9700e2012404183250cda0392041c2fb2096040c09382c105fe019c116835880932a3c5498a8114ee29840248a3480e3005402b8503086e143c7cb80152052122402a82fb027e01c400a80550cc60bac748875b010614ec11b85c7286e0fb4052851b267e114c5e983cf063e2eba041cb3d046e50dc041831f02b231d2041cc3f189e021c621407185d6040c09382ff00ce08b4a1b405780e2015c4db407180ae257c099807100ae00547cb82eb0106051c12789bd138612840d98653053e13744bd89770c1e1a640de881d0e621e2c1dc845a828f0f4c4fb408380ae00547ff824f010504ce00a9029095e140c038821700ae020e331870304dd01c602b807105d6020c175824f137a270c2fc89c68107073c4fb4071802a015c281844500e240a42578499086e106c1758083026626f426e840913f20a7c34b413385d617c2041c015205212240818127095e40d416a8703056232ba038c015205212bc4de82eb13ea27c42fc89f280af015c0388a4080af01c452680151f2e01c4041814700ae04cc52185f505d615fc0cd8491034206c412b8a5e83631d9421d8a2a8343015c50081a1049e28220d0c69905d61f64398419b802a3ffc1278663281a0ac47a9875b05a24b9a02bc0151f2e140c8148103042e131421b8489093212bc09383cd03360bfc032823d05d6015c52a8a83150a1dec53f4057847a0bac0d08a370bb2) (ReplayFast.packedGroup 6 0x14a428b865f002203fc9eb405f807e14a428b865f00be05fc7a3405f8dd61894225403f80be02244a3803f0a52145c32f80190a4a147c0cd85cf0a0210d490940899292004400c83810b8e04d44a2405f833623ec00880ab0dce149428b85cf0a52197c00c8501083610d40dd85c712a221244a6893d125a19bc23a805f1eea18142e887cb0faa1064811871b00ca0ec40f880888157149428b819b0b9e23ec00880190a0202ac20d8435039a171c4a6893d12263dd434c82f10f1a1f2a0e6c4db039a253449e891300be3dd434c8546839b073449f884b026224520e6c4db094a13cc3e5902327e2243c1ec88408377203c7b6419b80320e0409ad20d003213a421c86f70822140425d81790c2a04d20cac2ef0d0105fe3148617082105e600c837f07023e5430b93ba82d3114c3d34135820611ac29c41318936066a08fc2f327f503fe0b48237046a210a079c4630b123be40f58f4481df006422884390ded038e0008e571c121df470f409387d616d41fe402589d60e9a008cb3b0022038c596809300a62a74175802524762cc417d8b3d27ee2cba071cb3d0022024c02982eb004a0e5c59d8b31094a0bec8618b2f0a76008a049c093004a28645978b3b094e038c5988b3d278a1f247db80ef165a412c0e68a9c81df2cf40778b3f004a16ac11340e3804a004450c84a71676024c59782eb0d0a092c0798b2d060206c4339904902aa1e0c3c38705166a028c3e3908120c219247e290f3229a13e41dd8b32812700940088b3d05f62cc41758a19094e092c9e287d50f1206541ab40118022264a028c4a50cb64052008c01100a60142008c179023e004424880e28023024c5a38a9d023e00445118107004a40e459a8f7f0f923edc07f4093953a047c0bc81311662024c5968321164d04c659690b7164d047e54e8025023e2cbc59e8b3b202a47dc596411f80a22cbc0128131085e047c59d413182f22cf459c80c9166202cc09840c98dc20322098c0250a4205fa08fc11f164d03fe8fe8b2680a32864008c0ef167e014400880fd866e120a071c3971661014602881bb165d014600880e300a22cc2071cb2f01c600440128b3d193e03ce0bc90671539039e3e893c481c71eac59740ad861e47ea008c0111659007e098813504d100460128b3d00223fb459d401181e62cc414880bf004a129c0088103022e028c0ea80e280232a740798b31052202fc01284a706161c9420380e700222cf49e290330f9203fc07e8fb7015a4e0c38e801f1122225437841d5a1021f340ea40f381de03cc59f41cda5da2c9a079c0f3039a2d0414b81bb967a00940dd8c9e839b073414bcb3b165a089e54e8025094e41d42448b3d278a3fb43e682ab166907360798025165e16ac59e417981de2cfa079cb3d1676009425393c50f9a420483980a304a22cb2077c17901de2cd40e680f321862862079c1cd02f203cc0778b350d762864596942d044d095e1209092844b08341a841cd844a07340128a17167508960798a9c839b03cc9158a9c81e7073408c80f2839b040c0bc904b039a0bec839832b0c8611343528460839b2cbc0bc904b112e224c01284a70d3a07344ca8b29063a08945a18d310f9240fc8a98b46844b03bc59a844f096208943e4903f1dd61afc5a2866b074603d2112c02503ab4f1459e41cd804a129c18c926b167906564c98447164d05e659e8b31167600948738476820b12948ef40f386e62862077c17914320414079903501dd05e602980f281df00940778b31165a126c26c84f50faa1e243e690810f9240fc3b3830d0cea05e43614105804a126c26c84f50f9240fc0778b31165e498459d40ef81de412c079c0250936136435d84f5083e1f22077cb3d165a03bc3e4903f0f362c9a077cf7f004901468258a9c804b2cdc00a8b3d05c22cc40ca8b3b004a194c26e805101460e64337931b0f6649cc20e82ff051a16141b68257164e0c9c19192e31541014659b8b3b004a0e741708b31032a075459e801520e6045c08180ef154a2d342878b5d085a01445128043228a1cd43ca405183aa03bc1708b31166e2cec00a811702062a942878b5d114622940828025032a12dc757805108062d245808b55071a030c14b83ca81df2cdc1708b31002a045c08181cd20e62cf459d8025073e06541d7822501e603bc1c54225966e0b842878b30839b2cdc1708b3120e60734112850f058908961128b3a839b2cdc00a839f16760b845988b3d1126045c0829073004a06540e68eaf199e0e4c1c58b010afe227c02842c5966e2cf459d80250ca60e7c0ca8a21058a28721cfcb37032a127425484ab166a1b5c511439d966e0b84598819503aa2cf4287899f133a266c3378695004a11c440087c7207e0e7c8af920513310b861708b3a8733075459f42e183aa0e6414f839d07922d341e382e1133d0f1e0838b37004a075459e8015154a40d408b83c716910f261ce8399053e2cdc01281d5167a005495f910f154a2074081878b1f16045a1cec399053e2cdc59e802521ce36fa1ccca1901660dce0298a9c83ab2cdc0ea8b3106e60e5e59d80b315390dce0628b3d002a1c840819067032a045c1cb80a306e62d2c5a3877506021cac5114373967a009458492590f6a2d0417cc819221d0b8614a8b2683ab2cdc59e94110dc60752166c653248508fe39b873b0f52)) (q (ReplayFast.packedGroup 6 0xd6c0b08059119102ae09b81390156064444240ab804e001c1ba82ff026e0bac008813b0875016609c813d04c9001e00380110a4e04ec09b85190b9e0ef2003c8f7002204f40038839114e087c02c88cd0e460ca419588c910da01d403480ab02a6221401382410a0e368a055c13b026e04e46c88d9303ce360a02cc8390022229c10f813b026e04e400382f103963b7c7518eef048222140a9817102e6232477f80591a8501ae035924503ae00b4008904b01420ccc0bb835d039d028600483d080d70024068802d0022412c19981770396088402988e903ae01ac60e8c1b014232f2035c2ff002201ac13e930f2266028617885c703ea2092035ceed06c63c12016c00911da00b4606801500d62b1c0508a4b01de02dc068809b00225014971836103ae4a1460a8c1717a20a641788efe813702845258be100d62b1c4e0809b015630645b783e30e2a09745df9035015903be00480a1149601ac563802d181a23b47cb8bef03f6462499089c081af30140168c0d00d62b1c0508a4b0156306460b80b725c63054051829924e502860358053158d01ae03580a1149501ae0558c19005a303460a866f096e305c34a9115080627045f78bfb00d61ac41ee40a1938200b460680a11f2e2fbc28180ef182902ae0168c0d01562f8437180d7158e270460a80c51f2e140c5258bef01df021c21b8bfa815702ac06bc009005a303400a88ed225e2f8406280b720ce0344a0682b106723904056d2ad17a1028606b802d181a005460b80ad17a2041c08b80a30dc63064968802d181a3054899931b104e30143e39081095e3eec36b80a107ee292c1408bbe814300b4606911517de270425790c30806292c0508bfa815b00b46068015015a0af45f080110dc60bc460c831f1c9d02b6080802d181a005415e8be100221b8c1b182f1182a306407181c90371026e04d8be1005a303460a80ad0166028c05b8ac6815b00b460680ad01362f840778c19018a292c17f8783210209449ef8bbf04a62b1a077c31116dd026e3c0858f182a03fc051809b089e03ba07fc02d181a02b43bf8fb7002a02dc07f811720e62b1c26a8bd10e72048204dc009015a0bfc47680d1158e0b44056810f005a303417f8015018a504496f86a101722f4404d825482430c5c60c9303177d02b6056877f1f6e00b46068015016e2b1c07f8a4b223a440a07fc02d181a02dc563825b018a041c60c91a717a102de00a9244815b1e042c780a3182a02b452580b701df30145848c16815b02b45f0802d181a30544e080a30f0642043bf923104a22c4c5df92e3004e2b1c1cd92b1183102b60168c0d015a292c02983ef158e106c4e087850e2e165c5b740ad82fe270405187832102037c0168c0d008644545f7402d81fe2f845b783e3015a292c0168c190622066c5b780ff17c200b460c83110efe1e1c81f906107e6305a016c121158e040c0168bfb026a301422780ef17a21a8c86640ef81fe2f840568a4b094e0f8c5b78303068e305a056c9c116de03fc5f08053158e02b45e892c1182d00b607f8be107c627040168bbf16de03fc5f0806d084a03bc24f825d149500b65b780ff17c200b45258053158e0c3c9fa89c0805b129c1ff8b6f01fe2f844e0802d00da109460c84f90faa1c6c8b28bef02f2049c5634179826a301425884eb01fe2f842278b6f0206034c1d290dd02f24e041818bd082f303fc5f087d50f12014c0cd8a4a826b03fc5f083e316de03fc5f0813518320c440bc8ac700a6292c7bf87d50f12066e1aa817f853e305209ac0ff17c205e4563805314963dfc3ea878916de0f8c09a41799efe1f247db8b6f015a2f448f989c0826b097417b40ff81fe305c0908ac725c627045258c15017e0a647f6867311c209bc6024121815a2f444e08011182e0f3c5b740ff802227040298ac7015a2f440778bbf218630143328c17093602ba077c053158e02b45e88101062e46cc8938fb7180a1f2469880ee815b02b44e040d7857a2f82056c0d7183202b460b82fb09de3054373875f08ee2efc17f907306e2028c14682a92796292a06bc0ad05f60cb411740ad97c2305c26d80d7017a4a443e48fb7015a2dba077c38f17dd035e525805301570af456340898efe1e1c7db906108e6048201fc69d252e00441789133104a408c2668bbb20be2b0a00cc0bf05320852006c29f2579002600680090a4a145c00885cf03b604ca006c009007e48b4244801909d20e0c1c08517241a10e42db801101de12ec0bc8103283614e47c482d3029e1832004c03f0aa6002400c83810dde48343754009801a00fc1bf85250a3e145c0048b5b245a154c044885f096224ac0cd884700b6173c2ce8cb50086358a006c03f06fe2d6c42a80ab007e0dfc006800901fe1f34840813509be11b4051883d01ae0f3209ad223007d03fe07f901511e503fe01f922d096224d407f8d31109903fe01f922d096224d41bf8b5b10ca00444798525001a147c28b80090f9203fc485904b10fe04d44ab81db0b5e00044a785cf0b3a4dc209ad03f11e64b3c45440ff807e48b4258893506fe2d6c43288f311c22132057c2f1004502ae01f922d09121494294832520ea1aa4a0d403f807e149428b84490b9e02bc923405f862244ca01fc8a9007e004402f821f043a210a02fc019015610e4280880f00bd02ae407803f0dde) (ReplayFast.packedGroup 6 0x2ae055826281ff3f145e440ab820613c40ba834305d6096c25280ab01fe026c003801104660d5c3c3906126a634c4a0b8bf3084a05c45ff41758156096c13180530022069452740ab84b60bac0ba80ab021a26d418290d9020241244af875d25aa26f2055c0ab138e014c4af81b120ce26ca0d8c175136a096c25282eb017e0afc180867302aa06c4382904901461dfc3c187870c9226f47e287670f8e420483089b904da186c2be801882eb02cc08680530022096c1a18015206a23a49ae8e4d04d61bbc30a8fbd02e902ae12d8343002a1aec05580b3021a014c81a88e926b902ae12d82eb01560994029810d10e60892055c25b05d6195467190bb021a2ecc06980ab1ef9099612d82eb217628fa12dc29f04c6014c1328a5104b6293a132c2630686014c833817c84c702cc086425b85d6289c2dc895e8497049c00042278936129c523420985d6293c32a8bc2821b082423c80af002a089c17e82eb158a2b2c564810d044204c45668fff2702057c5608aa7202a404c3e484c90f4609fc4b94209815e0054113801105fa0bac5628acb157a2b24086822102622b347ff938104121bbc30a861f0cfa1294065868d051a0a1415d4131894a0f5a086c0af002a043456240af802a2b140988acd015e06cc5644131844e005456282fb15760044565824b21860324561802d026225ca125c015158a27fc253822706620bec55d801115960bac9ee85c7005a1b8455380830c7104360868ac8844f2b2c11389ff157200545628ac912e623847f68abf15122b0a113cab9002a2b1417580af157a089c1c78973157e34c43ea87890e3e2a9a113c0af157a004400a8ac515863dfc3ea8789159625cc9e98741159102be0088acb002a2b141138ac309360bec55d875b015d089e11382fb1575089e5658015158a0bac34c92971592192480942218c924a5c3ad410d84422f945658a4f053e02f4086422184421cbc52042218366088480a87c91f6e136c00a8227157a26dc85386a316ca08be8fe8bb51ffe19f49c091af02be2f6a113c0b3202a1f543c482eb053e0d5c008821d154d08862f08be68367129400a82eb0d7619bc0d986eb0442085434a93c508ee04fc3e487cd0faa0c4c2e1903f0f8e1e244ff87d922f64aa41ab85d10af217fc10c8633013506ce17d8011094a06cc4ff8acb1576405405787cd0c921d6c3ce908112e611940ac8abe83670bec33781b317aa435452741b385f6129417584db0d2a40543f481b30f9a28fc32492eb0f3a420423289b502b22f22110cabd14824d3c50b42159596307c5278ce31835082617d820916ca111c4db4209802208745b8903503e302cc55341a38412068c79f81e31e29068e0f881a284133d5478381e51e6107f67ea814b0a9618d20fdc535076a157494741f9802a1f3c5ef41f58782293a044c30f00d2022415741d589f6100a0e7c4d908dd073669d8d1a837f08cc176835683770c2413b41b98336387c6eb81d903ce380a087c10f1fcd068e0f58ef082270524089419f947e0bc4527419b8852395c6ee81ef1c3d009697885df03b50026004802482d700240b54191801207e207ac00901e9060e00481fa82ff0024a0241798012190a0bbc0090a5905ce00483e082e300241c8416f801242420b3c0090bc9034600480d082c3002495a4153801246ea0a2c0091f49003e004800e828316640dc412185e22c2a08ac51925b9044e204801081af0024018800e812708245e2401b81d247ac1fd83f901ae024c8a190690b9e14bc08a801b1c46375c7128e1d027a389a00dc011024205040f08e0f0036044c780401b83c2060c00d813d1ba1006e00d813d028a14fc78f41419bc600b43048de48243048476b81131da904860f08f1b1e32044e304802c81270fec1fc80d70242044c6558ca9012504862d985b123d60fec1fa83f901ae004408991490022024c65181e1005a04843008cdc827b150c00d818b076a499c29b40d78f6204f42b283691d220fe409e80d706d2004400a82fb0e0605040b3937e828300546038c0f183604c45e9413d8f620fec08a86fb08d904ee1e287d68273065c0a54137802210ec09acded03ce3862093c2fb03ad048666a8cd709ad039e09980108017000473b4007800e002c46840ab85fe4e62005c00b0156233409088ff01ce21b4080901911ed039e05588cd024223fc183800b00a6214c253812701ce23da093c05310a60a7c478412181562334005812710da02b402988c910a60afc47b40ab824202aa093c0b311e1048647b800b027604f4174805311fe214c34a84a7278a1f2481f903d206a232207fc64f0bc5002e00588e6815b19f409c813d0676034c145400b8016005407780c5015a214c47b88cd11e20bbc996886d20ce1d1a077c6a305cd002e003800b11a102b600388d0801702b447388ff00160864003886d11e21ffc41c8853096e0fbc201844511b2067c04d400b800e02dc02986d91f76002c2e286310136214c45381fd11e102b6473813b026e005402c800700ba12dc25786d9016e2344055c8f1016621b202ec3f909fd01662f68010800f149c003805906ce14641b48137027202ac2e78621037e017444240ab8012149c005800700b20d9c28c852b06ba05841b48011027604dc09e8141034605bc13188c880b30024293800b000e02ac1b285190a56)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c179841680e329cc5168a6b14d21a5433784c280c31a5405e80768047008c556405980b201846838da31b2a06bc0f38d8480c301846cb8d0903ce06ac6c34061835206d468181e71a0901666d28d0b036a369a023c691198100ce34c829f099a06f440f808521bd00ae2dd937d13f9008e5c389a5010e2e1200ed051096a0184242850f088a00549d385030022090c039803300b218549dd80470c42007481a802b00460612023c015056a0f9c2a7402b8486018403d8071005500ce0a6814b1faa080c0fe401d8022143c1218015088a414425a80730a064e9c0308485090217d42738059169e03ac2e583fb0c2a4eec01980b709720674087942b00f21b44007833d2616007410d835f04c215840ad874f0f8a011c04983b50776351c0f38d3881272c7459182ef163d011e105840f0a66162a019c24300c201ec0498187030a082c583402380c20a6c15b8033008e008c1798b16808f011c3e040938126027c1768ad713b2313c5328c43010e30fa049c2f305e230cc61a8ad3139e30c40438a5a810302040f681f319cd020667981ef19c101fe27b8ca319e607a4668407389ce03e4240905080e302047128d7700fe349202dd3770c323e5a019cd3503da352a017c3e90b9a05ba015c98d130e256c4b7898b131e00ac9af908a801f00cc007402980b600a4017403f81ee1c4c7db87a31009008e0c78023031a3ac2011c193031d006e0118015181e008c00a801b17be00fc031c0b3158900fe00a802300362f7c0298a49137e024c0fc8bbd017e0bac01f806317f22db41148309069a1e0c8408073000e303c12880a30efe1d9c339826d049a43d40074063802a008c6088015004626fc00d8bdf013600b411e8071179e0bac07d8c13181e1bbc138806280e3026c01680150046006c5ef80111822171c4df8427047a014c52482eb181e1bbc14f80710ba2175437a8c128137008c00a801b17be014c52489bf0bea024c5de809b0572303c0258b6c8137006c00a802317be26fc9c38023002a2f3c0498c11181e018e1758023002a006c5ef8053149226fc5de830103f20d343c1908100c62fb42568673024a09443b881a11805024e011801500362f7c0298a4905d6034c607829f20ce304c85d81b1179d00fe00381828037008c00a8011182200fc01685c701260d9c00d836925fa38a201fc09306ba008c00a803f1492304400386e1181e304c17d8bcf0fd6028408640938046005417d8bcf01262b1497a809a8127008c00a82fb179e024c008904b024e2db478b8bbc813739a4049c35b1c5e008c00a80110f4a26fa01fc015004626fc01f8093182100fe00a8023007e304c0298ac505f62f3c080801105d60504607403f804600540298ac505f62f3c4df8011182203245de80e516d9008e01f80ab17c602ac01f809d17ce008c00382eb17ca405434a87c9027e404c81f86fd22c21744057810d021600442e38b65013619649e88bda815f00fc0558be505d602745f38695202604642c981b2813b02ac01f89b7004600543518b65013a04345f18be509b640543e48fb7045d02968d78bda813b02ac01f8b65015600fc4db8023088e005404e918320de1bbc0af861d0c3e2f6c2128e24813b008c19c84951ef900fe17d8023807e2f4c17e8bd5004640543e69081013a04340299075147e02ec052409d85fa00fc5ea8bd3202a1f348408023013a28fc05e80a5936a00445ea907901262c2c37082410f8638ba04ec2fd007e2f4c5ea90150f923edc01189b50126032416a409380220bac04e403f85fa004401f8c1b1386024c05783cf16e1027601682370b8e0b0400d80a4812700fc17e801118360bac0298a4d024e129c049403f80460bf401f810d2096014c199907511d2049c04e80f504fa38c207ac2fd024e129400882eb012700049ee403f807e008c17e8011138a2dcc18d81cb043e0f941ad8369028d020e212842b028500fe17e8101094a008c00882eb0d3240549ee87c90b8e00043b9802d03921b8416582ff0105008e17e82eb012602bc01f817501ea307460f84a5138e405401187cd0c924c9c3ce908108ca430c5fa815906b103d60ba82fd012602bc07a8175007e0bf404980af25ca06cc41590c320c203c437f4175807e0bf404982eb17a62f545eb81b30d2a430c9759012807f0bf404980af07120bf404980af034a00fc07ad045183500fe17e8011012602bc0d2810105d6492413a8b7305fa024c0578175034a4b94412902305d61a7407a84db0d6a192401f41a581ea040460e8c1f055a2f120bac2fd012602bc0fa83d303662f5c16b8a5081270bf4029904b01262f4c60d8c1d17820d4c526409385fa0044175809317aa2f5c34a824b027d024e17e8053209623a400882eb01264c3c4e393fd043e2dd2049c2fd209649240ba846f0fba024a0bac01105d6130426d827516e503d618b831f178902ae00880ab1836136c07a810d05d60694603849b02e906960558c1b01ea043400882eb09b605d425184a717e20e3c5264175859e2dc207ac0ab138602ac0298a4d094e05d41a182eb16e208a48338bc102fa0c241a6878720c24f1460d4035889e05840c1803501e905d62788053034a05d20d8c3351ef906960088053034a29449a987d50f1240d45e28b75043a09720d2c05301560bac52686551b8905d660f90350411) (ReplayFast.packedGroup 6 0x14c513807700e22dac324846516ce0a1c698406f81d2076c07c85130102053c666402f800e00bc5b690350e4200340bf8b6116ea00b45b28237023e2dca017c053144e042c276801b00ce2d94119802f16ea1a8c00e875116c2170414884c716d62dcc179910a805f014c513806716ca08cc253810b00e600b40178b69084a13e43ea87890e3601bc5b090d100ca022a017c06716ca006c003817302e210e43538fa916e62d9c01782f30856076c288407380ce2d94119842f1eee1f243ea87890e3601bc5b090d100ca45942b98b6728122da2038c07300e22d9a039c06716ca10ac69880430faa1e2438d801104660134046806f154e01945b0807321a22d8a038c01100e202145b54071809a2a9c03b807116e102160338b6508ca1aac32480a3010a1f1c84083bf16e102163e6935316e501de7bf87d50f122d8c00880739342019c5b28053144e06fc14f8b7080e3019c5b281f100e240d45b0407180ce2d940288b72809b019c026406f96ca0a441ab806d85e62dca033c00700da2a9c03380a080db01b45b8801b00de2d8c03884eb0d460cb408382f50b82131c331827b198603e2038c06f16c613bc00d8b750ebe2d8419489a100e20aa4959407186522dd4016801b144e0cfc58286e7054e0dc2037c011005a048c5b9406d80da2dd4370801100362dcc72d82f116c64bc42e885e71342046c5b4406d96e21d7c5b089a116e201b45b191ed25f2136451390c316d501b60308b0500da0a341548a2700820b6426d8b7280db2dc40308b050652006c84983710c5a18c45b990150f9a420496b8a27285a0524331936516d637ac7258e831cf604f42c84061854e095a026c9a1009a2d9202dc30b01861fb43fc404d809a2dd49aa8b73041a40b2026c1190093012404d8049009a016c0598b7080b702cc04489c2809b013456440598036396a026c0490036013455380fd202a1f543c487cd21021f1c3e4876715720c240dd8051044608641108a9b11d205444ff404d809240543ea87890f96408c26d8abb20a608843a4834b154d012656580b31835011e1bc844f09624bdc1d4867902d605dc40840298bfa07ea00ec0ad2135004e179811c801f1cf44f593e912fd0036287800f001a26da007c00d1386004c007800d00220a7c337801d0052125c3a2898080530bcc4c0913d0ffd0076009800d088a02dc0ce8fbb01460bfc4de931b1389004e00693a7138d003e109895f001b00442228fbb274e00342878cb7001e004c5368a7114de29cc00e8a5b05e2117c05180b6803b11147dd93a7001a143c65b800f002629c4539905109123e2417f801c8027003c22293a7001a143c0098fbb0022067417f8be5016e028c178801d18ca30dc630903509ba194c61192a30532434a00ec0b717c6028c98d8bdc8027003c88a84451f764e9c006850f196e005405b819d03a6028c17f83b718b2315c62a931b18a5003e92390510932120488a84451f764e9c006850f196e17d400a84e7002200740ce8103046605b417f800f0026387c313840b0f4d004e11982f305da004c6288c75206a0dec6174013816e028c0098c71189e11040244013853e19bc1aa8fb51f661dfc3c1903f21022c3c35f80df0aba1a6c021893112660664635400f816e293c05183d4801b003422283ef248e11141f48015001e105430f86151f2a00447de8fa90bd9003e222804700520fa400993f305ba187c30a8619001e3e5400e8fa90381011e22284b51f360e8c02d932307bd008e0b086aa801b008c006802b00f61114026804717162e6c37284fd1b6e10845c9404da74e11146338c810dca13f46db842118e9011e011800d0056143c56f8c6318ba19bc19385db01ba1b0a011c445274e0034011802b07de011c54a8afb175a31f405e823f2429011e015804716e619bc18885db075a33d4415829f201e500c507404797362bbc14a8a848057011c2bb402397622bfc64583ef0bb900360088061088a0fbc00e92470dca01ec9d3801500e60134011800d14222b845788ab700860a7c119806d00b10036011807b0d2a19bc037823305e600342108dad1e6600ac31380430a2206ac692400d940e0034558406f80de1f9c1ee8ada80470ebc03d80770d2a19bc161806f00e24c540114077875e4f9403b8087084201c41798dac80ef317c5438295173901360398061088a0fbc00e924700f64e9c00a8077010a08cc04980b127ca3694316804c81270214119807700e611141f7801d248e01ec9d3801501262bc45758ab70b3601b40264093810a08cc03b8061248e1b949d39193027615c2042c07700e6018422283ef003a491c372807b274e0054037809d010a2b640498aac813b2e3462c8093843e166c0264085802a01cc6cc844507de007437293a7010a166c02681e503c236c48f58d88810b19bc34a8071262a2e1203bd2470dca0bcc030844507de4e9c5f38abd16ca1a5433786bd22ba4c54265847b0b4d018622283ef003a491c372807b274e005439e8085002201cc03b859b013a01341798c6518b629bc56e8061171101362fa8d991b5e369430f86271b6636c42e481e91b1206ac0cb8093009a364a04ec233088e2e22049cd0b03d63412042c0850126026e179801081270ebc39e807b1b5a1fd42108b99082e2bb2042cc6518b62b745c48695021101de62a8b9118e6)) (q (ReplayFast.packedGroup 6 0x10c0208abf1536166c1518241004e3ea40e3404781762b04003805f008e2b0a02fcac900be03642188aca80c702f405d80092096001c564805f1586018c5608047809a011c55f4063801202f48258033084a2b2c05e847d202a4f0c3e686490f3a036a02fc0bd0012412c564847d0066115c02f842515961d6c9e1405f89b2115c004904b1592129c560805b159a1bfc3e687c70eb647a202dc6e1241501360198d310faa1c6c026802e80a3048458b404d8022087c0474009801201340048be300b62ed40288abd20ce00245f1805b176a014455e80531482034c017803317ce018c17f812b00ca019c02f8bda80cf002402d8bb517c6014455e80d317ce018c17f812b00ca014c520802f00662f9480a87c90faa40fc38d820122c245942e8937717b1018e004847717c9017e2ed807c80a300bc019800900be2f9c193805080bf002401780330cfa2f9426d90150f923edc8f98bc70d464e4c052405b80122f8c252802f0066016c55e91fd1f6e1f242af405b80122f8c0298009006629044708bd915122f747f68be4809b00345ef403f983e2b2c527859f183500ce026803312e6006c00489b700a600fc06689b5248a02d44de89c7209626cc4af89c5059a270a026c009136e00cc4b9817903ae00244db8011006625cc017801b02f226d40e5904b04b226cc029803f138e19d44af89c50a1a025417889851df6009c1638299138500fe0038333014100ce4e28033001a26fa019c009136e006c01989c70dc200940178011003626d417881cb03ae3c4a012c6e1020e1a8c196802505c900ce017832708ee270a004c04d1386002402689c7138a00cc01f847680a34b243e486ff098212fc0e6404d809a00cc00480511592307422d8c1b0626017a028c05b00a200cc004804d01662b34565822108ee0d140984051806613bc00483430dd6013400d82150136396a026c00900a6016c02687c90faa40fc3c4858d00a23074017831100bf40b400840518012017c876404d80ce014c019806b00b6013406980071efe018c9e2805080cf019c02d8053009a00cc00487d31a621f243ea903f0f121c6c038806521a200bc0368195183e498460d40718066014c02d87d31a621f5438d87c9207e0024033807122ca2944526805f80be00ba038ca4f22ca2fca036c05300da29345e981a722c901b614f8a3e80c701ac27c842500c60a7c522406380d63c8c5fe405b806600bc114800900b6307c60e90150faa1e249e9801080b70c441aa877f0f0e45c481f906107e6306a028c04718110136004804d178a00fc0268bc100122f14019847717850136008804d04660024019805100b60c34031917108b5018e119811f061a0d541498c1a80b7307456684a500b50146008804d04660d0c004803300a605f40358051183a29449248019061200ba00cc0bf06aa1dc43bf87830f0e1d9c3e3908120c209b434793c50a660062028c30d06aa1dfc3c3903f20c249e481e404d8022002401989c71366270c186829322e20d5410e802e8097014c4af40499cb63a2c0f98dec807f0c440174033806600340048c11181e26fc609805314920a7c95e802e806700240068c0f137e304c562801105863042011c01b022d00760068ac48013003401f8c0f00c600fc00689bf0012006c00e8009001a00fc15c804d1492303c2fa804b1779002601f800d181e0134524829f182201245e782ef137e00245f6803300462ef2019c301070d008e52489bf17da010c069833b0256462400d80711ab5002601f800d009a29245e78c0f000e110c0198a89004600245de403398220bbc607801b0cc6300c9bf80331eb90136006803f00a62b140598c0e8093292456292bf179d00fe0248053007e23a48338048807f0124029803f009a01ac9e287d50f1201b451f89b517a60a7c028806706ad01b60368071860600ba028c03f009a0bbc4da804900a628fc03593c50f9a4204028906717650146028825111c2192497580a301fd01b6026804900a601ac9e287d50f1200fc03682ef147e26d45e9829f00ce0d52036c04d0092014c03593c50faa1e2426d843306a201b414f804d0092014c03593c50faa1e2401f8bd313860654017406d8092014c033895e80d7129c2528a4c809b0124026833b01a604ac0328053149e129c4e2808309f21f5438d808b00cf08a4017404d978601240298a4f094e271404184f9138a00bc114804900a6293c01f8bd506020a44852403f8092014c2fa82b9009a00fc3b48c1a8097012c017403f803601243a8847f067200fc02680671f7a4722033c6771ee20712026c3390cfa4e4c033403f80920ce426d822709ea00fc02691c880cf43441d98fd100f1013600d8272807f1f343e3801b08fe093419c8343092a19ac33e9295025a05f4002803f00f21f543c487c90ece179c017830904d20d540ff8f4a807f2f049178bba805f2684008804d001a00fc553802f16c6006c0038053144e060c88a806b23122d9c5b282ed076d00fe026806716ca01b40168237007e1b8c5ba8b7116e619bc2e3911516ce10b43bc857f16d24814301403f80da00b411b804d1f2e1d645b38a27008602f401f811116d101b60338b65009a1b943ac8f97087e289c5b38b71010e2da2033c06d04660d0c026800d049208b2026cb6d00ce0134553406796da019c5b28233005e) (ReplayFast.packedGroup 6 0xc0a4400d836e003401d851301ce46040ee403b87f2140a006c007001a00541bb8041007604e48a78191205100ee0218041237e00dc89784eb2052140c12390b5032e00ec0a2858280871b4c1ca40418082004400a850307f20742020d18103be1b5201ec2ef179100e64af80bd017e25d200cc29f094a0c2400c403783ee3f042278455091e02e400d84d1022d00c600d802b807a003c1b840218036005a00ec00f0036004400bc01d01c5003e010836306d60da4008800f006e00e401586e1002e3df4249810307d219a436483c2802f13a400b83bd022a0fa411d84130d92122c1d5810f02a5005e12384e900ea4c8c1be80310756070c1f486690ace005c366807f062a0ff201cc03700420da400883f9077900de008800f09d20da40748021006d003e008802106d2003c0748038801f0d8c008836900561b840078021077a017c28d83f90a6200443d89311005a0104864804d04aa2f3c2118bca808300bc9888129022e135436e80411c1639941078d74805700ac0108369002200e61de8cb3006f03e465f8c9b03e632c2015c00f0c4e1b9a007c6e50dc6003c0159281086e20347dd84ce8057146c7e9880c801f1b9401686e300420d8c1b58369002217bc88a805f025200dc074805d07f20fec9ad84af0ea60184015800f00c6010c36286530071010e0218f1d03ce3b62031c5ef00c63d247b186871ebd018e2d486c480c317bc030806303ce36ac6d78da7027a36b2031cd8f1b1a17f46c540619b3e36742fe8d9a80bf01ec36880a0806f0da41b1802109ce004409483bd006e03e40078c95192207cc649402b80561a444c0402186d60d8c31d814923d6065c0d581ad02da4a2400883430002392410b87ef1bfa103473f845d04ce00842b08205054a15140ae405b88ba003c6bd4051982210bc4e2404d9c1e394c0f38de2808f378c73b81f31ca501162df84d680771214244803a8087010c0f38de90bfa378a021ce150bfa383a01cce1703ce37aa01bc0e91f7a20341b59115001a1b8c016801109ce00dc0ed80f90a26148c2b686610ac6171c3238cfb0d0e33fa01bc36b222a003401684e71f7a076c07c856d19de33c42fb8cec8067034405b40298b820b6c0eb4009801200cc01c8011003600760b4801d03da078c8f58dd4803b380c0f391eb1bad00260148039003600dc16f80090c8a0bd2004c01b005200e401b82df003a3dc48398008806f0024120814900120d8c17f8039026d00ce0148039006e0074004801b00660864120802f0d3e0b7c0b1820705ba041c1594033803600e407180108053004401c8033005e087c021801b0051010e8f58009002200e4021801b003a00dc02081a304820524019802f043e00a2021c039006e0074004801100360d0437080f3001200e4008801b048205241de4041805e033c55d8321176500fe00d819a80730024008803f0482052400d80e90072002400e801b03b6148c0eb925f1ee241ca01fc63b002200cc017821f003603a4461806f002100f600d836c80730d8c0244037803600240bc8011006600bc10f81d70052052412091eb02d100a61de81b90c4e009609a8e5a803b00248258025003a0024019802f00d21b9421f901c804b00740148037149202f40178c0f18220024008803300360f3c5e78025244e304a01bc029181e304400e8009002203248618c13180600bc7c08327104a4c6c85580a302ae41cc5e74029803a002401480c9218600bc01980f10072004410f867f006d00e627a8f7f094a301a01bc033000e1f243e58fb72592163c8f98c1d183e4c9c6058c0117ae4f64083838502e500a6019801d0012004400d806b005e087c034803d051a009c14180290dc24ba402d93b300a2067c2e88041006e00e45e54029805e00a40b28508807b00bc0358033003a0024008801b007a431401f83cf278a1f249648b1900c22f5a01ec02f003a0024019816d00521b84048402980d600fc9e287c90f9a4b248408a5125ae307200ec01d006600240148a9b007a0a3415489ff0082011a01ec029153600f40318009007a017c1948abb06622b3417f90c31586073c564403d801200f4021802f0022013419483631576072c0eb8f04807b00a454d8033007a010402289ff246e2afa02fc0291536017c031c9ff05422b2202fc009008600a454d801100360324861814906e22b3456180f10c5a189c5658ac90442198c6f5818b0e5a07cc7b4404d8012010c01480110036011c4ff80c9218605241b88acd1586189c5658ac90442198c7a887df03e63b1a023c02915362b245658033094e011a021c009006600440148a9b0462006c021824513fe2b24035804105422b2c023c4db278a18f43e680a32102018c83c40439536004400d83291576044c0a4802f0396076477682e3030206240c5863f01521002014c0090066006c120802706de2b340218ac5005227fc12285a12186032c4c482ff15762afc0788ac908560412021c01b0012009c12086e506ed00a60148ac9158600bc004801b004e09041b78acd159600cc00384db0cba097c55d8ac1020e059a014c02f0066006c004802704820dbc5668ac91efe1f3484087c70f9240fc26c84570cde129c0b68011043e017c12f8ac1008e010c070804d014e11645658663157e1a248bd843d00523d0a02fc5911595010e0048033007a))) (q (q (ReplayFast.packedGroup 5 0xea00ec02317da001400e805100060314158402397e6013400f803d0602136c15f82ef0ca203b44b1401f957e00745db8023009a007c0608bf0803f00145f680c5009a0c2c0118963052201049b0822b0efe1d9c00f89e710760d244f44041934e008e002804d004600f40208bed018a29e485b8a2e808300f45b393ef0d2500f600e8bb68047013411e801d004600f461e8c2702020a4485c403d809a08f400e876b052a4d1c6104023809a007415c8023053e0a5401e80c7049e2dda01ec04d00460a5400e830b16ed008e026801d184e0a44147401d803a00160028bf4803b01345f880b320ce2afa002c003000a041c00e80230146010c0048bf30d76013437480550fa62fac9398bf0803b2fcc5f6804d003a00b452193530f9240fc023401d800a0104026400580061aec004803d09ce182c37490290902018c001810300220fe400e82490009018e00186bb00121ba455f804d0166019402c403d97e6013401e806280cb013463882ef1879018e00180090d761bb402c404d80062f62020cbed00822fcc7bf87c9207e00b4023c23916cd0106083805b17d500ee1488a78806f000c124403185de0162015c0b70146419c0158c25120a2c2402087b505f23082015c003016e028c14f804323524964493803300820bfc61d82ef02a9003e01584af025d000e0078002804f002437340038022009c0018011004e03a401240298012091a013c149002200540138031007600dc2738029001e039a018c63b0482003c008804d020e00dc66481330aa21ca2013c0270061006e00d804680c3006c077405f803609e202dc01b2071014600d8e40809f2f3c1788c10809b003c026801b002200b42e38e8b1cb647ac0ec8134809b2f54016801103ae00bc3338051003647ac1fc804c804b006c01240198ce60062024c9770d6e25d2022c00f0dd100ae00d8e56802f006c02640158036053c28981db002d003600d8168800b006c079400380360122000c043002200040a7800f007600540244001801e0044022855b00560524001800d0aaa15442a58513000e139c2e2800508aa02640ed85030b0610dc98b807902fe000402d402b801a0054022855b0a2a001c3ac9029090e017c05b90730292054c00180d5068200aa022c0450077003c01d4045801e018402a80150eb2013c331855900120112030c3f70a05011600780551f2e004400a84e70b46000c0158029077900767df8044801f00740078011003603a431d819a80bf343c9318116801b1b8c006405d805e08ac016c0090059010e0048cac8083010404b909880830ce484c80d70251003601d800d0022005410883bd00aa) (ReplayFast.packedGroup 4 0x27bc059897d206a419c4e98027006100060008007003a004c011805880030184000895f053e004c00480031c9a3ffc4744013801e004a000c10700b6198c38180011d22008e00480028027270c3ab801e801f00cc4e1800112be007c14f8023005a003c4c080bd0026276408386a3135e12340ea89ec802701743b5400f803e270c011800f066e270c00083f112bd003e01682ff0002257c015879f0002257c01c800f137a12bc024400f853e004c007402b85fe1a8c01589bd005e194c000803912be12b411580130ee225d2009c013002100ae08380010072257c14f802b12ea268c2468289139500ae000895f005e08ac4b9883b106e0d22011c00112be270c00f829f00120cec19c802b137a008c5df89d5059227ca011c0b713860bfc00f800112be0a7c19d8339014600ac4de8023138900d625a8004805702dc25780550d9e00d2011cb0924b21eec25989c90f120bbc1a7400380061bba00fc003136d00769c689c4802b005401f401987b60012007c975059225da002c02d00220014029801e800b007c0268235003a00f4002805f187a29740078bed00322e02007c103003a001427585f5009a30fc01585c705e6003a00ec03d000a008c5f680c50076007c05b80a30572013400e82ef00ca29ec5c9940721c6094201dc04d0526)) (q (ReplayFast.packedGroup 3 0x17f42de8e8e801f0a747de8132801739cc00c81ab1bda00940bd4003801e000c00b80108007003c006801100161f6c8a783fb1cea34940018e6a801f003c006c00d0021003e7de8e79002203a473b801b229e004c73a400d801a03a4010400d801a00b47de800f0ad238ac3038e86802717dc016400387b6000a007ce771cf217ec7124007801200da002c3f90029000e1dc80048003270c00f80b312e6007c0018001000e003a000c9bf138a014c4af8001005a4d4c3ea8789074200ba001c04b138e2714000869500ba1012000c9b31386419c00f825305fe27140008477138d000600180090002011402a80568007) (q (ReplayFast.packedGroup 1 0x1c002400389fe000c21680348013003400080110a0633246638059000600a40b68009005a10b4217804f020e003c28d8fe7065e0fec3518e850016) (ReplayFast.packedGroup 0 0x1000a0022000c02d0046000400180058022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29585 : (runProg 6 (evenMask 217) (s29585,get4 s29585 0) p29585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29585 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1157,Z4926,Z1157,Z1157⟩,⟨Z2006,(R (R Z5637 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2850,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z360,(R Z4248 u126 126),Z360,Z360⟩,⟨Z1407,Z5038,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R Z5852 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3047 u124 124),(R (R Z7389 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4468 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1573,Z1573⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6732 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3328,Z7592,Z3328,Z3328⟩⟩,⟨⟨Z999,(R (R Z4782 u72 72) u126 126),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5533 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2646,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2646,Z2646⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1205,(R Z4962 u86 86),Z1205,Z1205⟩,⟨Z2056,Z5654,Z2056,Z2056⟩,⟨Z2877,(R (R Z7335 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z455,(R (R Z4360 u86 86) u124 124),Z455,Z455⟩,⟨Z1433,(R Z5218 u86 86),Z1433,Z1433⟩,⟨(R u43 Z2246 43),(R (R Z6240 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),Z7413,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4576,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1589,Z5384,Z1589,Z1589⟩,⟨(R u113 Z2514 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3418,(R Z7629 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z1022,(R (R (R (R Z4813 u26 26) u72 72) u87 87) u90 90),Z1022,Z1022⟩,⟨Z1807,(R (R Z5574 u87 87) u124 124),Z1807,Z1807⟩,⟨(R Z2678 u124 124),Z7107,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3658⟩⟩,⟨⟨⟨Z158,(R Z4008 u72 72),Z158,Z158⟩,⟨Z1245,(R (R Z4981 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u102 Z2086 102),(R Z5735 u124 124),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2928 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4414 u87 87) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1472,(R (R Z5240 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u45 Z2301 45),(R (R Z6280 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),Z7444,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4688 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1624 u87 87),(R Z5443 u86 86),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2531 49),Z6806,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3493,(R Z7666 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z1038,(R (R (R Z4834 u26 26) u72 72) u90 90),Z1038,Z1038⟩,⟨Z1862,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4108,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1360,Z5008,Z1360,Z1360⟩,⟨Z2195,Z5778,Z2195,Z2195⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7372 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4447 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1514,Z5276,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6458,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3299,Z7502,Z3299,Z3299⟩⟩,⟨⟨Z982,(R Z4741 u72 72),Z982,Z982⟩,⟨Z1658,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1658,Z1658⟩,⟨(R u49 Z2579 49),Z6860,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3559,(R Z7793 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z1096,(R (R Z4865 u72 72) u124 124),Z1096,Z1096⟩,⟨Z1889,(R (R Z5613 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2816,(R (R Z7300 u16 16) u80 80),Z2816,Z2816⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z4931,Z1161,Z1161⟩,⟨Z2021,(R (R (R Z5641 u26 26) u90 90) u126 126),Z2021,Z2021⟩,⟨Z2859,(R (R Z7323 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z376 u6 6),Z4296,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z5870 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),(R (R Z7393 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4496,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1577,(R (R Z5340 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z6738,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨Z1003,(R Z4793 u72 72),Z1003,Z1003⟩,⟨(R Z1754 u38 38),(R (R Z5548 u87 87) u124 124),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2650,Z7073,Z2650,Z2650⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1209,(R Z4967 u87 87),Z1209,Z1209⟩,⟨Z2066,Z5701,Z2066,Z2066⟩,⟨Z2882,(R (R Z7339 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4372 u26 26) u87 87) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1445,(R Z5223 u87 87),Z1445,Z1445⟩,⟨(R u43 Z2250 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3153 u126 126),Z7418,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4600,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(R (R Z5419 u86 86) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2518 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z7647,Z3434,Z3434⟩⟩,⟨⟨Z1026,(R (R Z4819 u72 72) u87 87),Z1026,Z1026⟩,⟨(R u107 Z1827 107),(R (R Z5582 u87 87) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2687 49),Z7137,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3684⟩⟩,⟨⟨⟨Z162,(R Z4036 u72 72),Z162,Z162⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z4986 u26 26) u90 90),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R Z2100 u72 72),Z5742,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2946,(R (R Z7358 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4422 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1489,Z1489⟩,⟨(R u45 Z2309 45),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3239,Z7455,Z3239,Z3239⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z4704 u126 126),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1630,(R Z5453 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2551 113),Z6815,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,Z7738,Z3500,Z3500⟩⟩,⟨⟨Z1042,(R Z4838 u72 72),Z1042,Z1042⟩,⟨Z1869,(R (R Z5599 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2752,(R (R Z7182 u16 16) u80 80),Z2752,Z2752⟩,Z3758⟩⟩,⟨⟨⟨Z308,(R Z4196 u86 86),Z308,Z308⟩,⟨Z1381,Z5012,Z1381,Z1381⟩,⟨(R Z2204 u110 110),Z5802,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4451 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1518,(R Z5283 u126 126),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6480,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7531,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z986,(R (R Z4748 u72 72) u124 124),Z986,Z986⟩,⟨Z1666,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1666,Z1666⟩,⟨(R u113 Z2603 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,Z7844,Z3575,Z3575⟩⟩,⟨⟨Z1102,(R (R Z4874 u72 72) u126 126),Z1102,Z1102⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5618 u26 26) u90 90),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2834,(R (R Z7304 u16 16) u80 80),Z2834,Z2834⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,Z4936,Z1165,Z1165⟩,⟨Z2043,(R (R (R Z5645 u26 26) u90 90) u126 126),Z2043,Z2043⟩,⟨(R Z2866 u64 64),(R (R Z7327 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z406,(R (R (R Z4317 u26 26) u86 86) u90 90),Z406,Z406⟩,⟨Z1419,(R Z5052 u126 126),Z1419,Z1419⟩,⟨(R u107 Z2238 107),Z6110,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3078 u64 64),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4532,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1581,(R (R Z5347 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u113 Z2506 113),(R (R Z6748 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3390,Z7603,Z3390,Z3390⟩⟩,⟨⟨Z1007,(R (R (R Z4799 u72 72) u86 86) u87 87),Z1007,Z1007⟩,⟨(R u102 Z1769 102),(R (R Z5556 u87 87) u124 124),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2654,Z7082,Z2654,Z2654⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3984 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1213,(R Z4972 u87 87),Z1213,Z1213⟩,⟨(R Z2070 u38 38),Z5708,(R Z2070 u38 38),(R Z2070 u38 38)⟩,⟨Z2886,(R (R Z7343 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z486 78),(R Z4388 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5228 u87 87),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R (R Z6258 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3179 u64 64),Z7424,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4613 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,(R (R (R Z5433 u26 26) u86 86) u90 90),Z1605,Z1605⟩,⟨(R u49 Z2523 49),Z6779,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7652,Z3460,Z3460⟩⟩,⟨⟨Z1030,(R (R Z4825 u72 72) u87 87),Z1030,Z1030⟩,⟨Z1843,(R (R Z5586 u87 87) u126 126),Z1843,Z1843⟩,⟨(R u113 Z2708 113),Z7141,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩⟩,⟨⟨⟨Z175,Z4056,Z175,Z175⟩,⟨(R Z1275 u26 26),(R (R Z4990 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5752 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2957,(R (R Z7363 u16 16) u80 80),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4430 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1495,(R Z5255 u124 124),Z1495,Z1495⟩,⟨(R u109 Z2324 109),Z6314,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,(R Z7460 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z936,Z4720,Z936,Z936⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5478 u86 86) u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6823,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3517,Z7764,Z3517,Z3517⟩⟩,⟨⟨Z1064,(R Z4852 u72 72),Z1064,Z1064⟩,⟨Z1880,(R (R Z5604 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2787,Z7222,Z2787,Z2787⟩,Z3762⟩⟩,⟨⟨⟨Z323,Z4206,Z323,Z323⟩,⟨Z1385,(R Z5019 u126 126),Z1385,Z1385⟩,⟨(R u43 Z2213 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3007 43),(R (R Z7381 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1528,Z5297,Z1528,Z1528⟩,⟨(R Z2456 u64 64),Z6558,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,Z7570,Z3317,Z3317⟩⟩,⟨⟨Z991,(R (R Z4770 u72 72) u87 87),Z991,Z991⟩,⟨(R Z1674 u80 80),(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3585⟩,⟨⟨Z1110,(R (R Z4898 u72 72) u124 124),Z1110,Z1110⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R Z2838 u87 87),(R (R Z7308 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,(R (R (R Z4953 u26 26) u86 86) u90 90),Z1201,Z1201⟩,⟨Z2048,(R (R Z5649 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2871,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),(R Z4324 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1423,(R Z5056 u126 126),Z1423,Z1423⟩,⟨Z2242,(R (R Z6172 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u45 Z3115 45),Z7402,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1585,(R (R Z5351 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3397,Z7612,Z3397,Z3397⟩⟩,⟨⟨Z1017,(R (R Z4806 u72 72) u86 86),Z1017,Z1017⟩,⟨Z1784,(R (R Z5569 u87 87) u124 124),Z1784,Z1784⟩,⟨Z2667,Z7098,Z2667,Z2667⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3998 u26 26) u72 72) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1218,(R (R Z4977 u87 87) u126 126),Z1218,Z1218⟩,⟨(R u102 Z2078 102),Z5718,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2892,(R (R Z7347 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4404 u87 87),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1466,(R (R Z5235 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R (R Z6263 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3184 u64 64),Z7429,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1614,Z1614⟩,⟨(R u49 Z2527 49),Z6786,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z7657,Z3465,Z3465⟩⟩,⟨⟨Z1034,(R (R (R Z4829 u26 26) u72 72) u90 90),Z1034,Z1034⟩,⟨Z1853,(R (R Z5591 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z7165,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4080,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1301 u90 90),Z5001,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,Z5760,Z2175,Z2175⟩,⟨(R Z2970 u26 26),(R (R Z7368 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z568,(R (R Z4442 u26 26) u90 90),Z568,Z568⟩,⟨Z1505,Z5268,Z1505,Z1505⟩,⟨(R u45 Z2330 45),Z6334,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,Z7480,Z3261,Z3261⟩⟩,⟨⟨Z959,(R Z4734 u72 72),Z959,Z959⟩,⟨Z1652,(R Z5498 u86 86),Z1652,Z1652⟩,⟨Z2574,Z6846,Z2574,Z2574⟩,⟨Z3545,Z7777,Z3545,Z3545⟩⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R Z4857 u72 72) u126 126),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1885,(R (R Z5608 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2797,(R (R Z7296 u16 16) u80 80),Z2797,Z2797⟩,Z3767⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),Z4236,(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨Z1391,(R Z5026 u124 124),Z1391,Z1391⟩,⟨(R u43 Z2222 43),(R Z5840 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R (R Z7385 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4463 u26 26) u90 90) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5307 u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6674,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3324,(R Z7577 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z995,(R Z4774 u72 72),Z995,Z995⟩,⟨Z1678,(R Z5526 u87 87),Z1678,Z1678⟩,⟨Z2628,(R (R Z7063 u16 16) u80 80),Z2628,Z2628⟩,Z3601⟩,⟨⟨Z1151,(R (R Z4902 u72 72) u124 124),Z1151,Z1151⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z5633 u26 26) u90 90),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2843,(R (R Z7312 u16 16) u80 80),Z2843,Z2843⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,Z4927,Z1158,Z1158⟩,⟨Z2017,(R (R Z5638 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2852,(R (R Z7320 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z363,Z4252,Z363,Z363⟩,⟨Z1408,(R Z5039 u124 124),Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z5859,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3061,(R (R Z7390 u16 16) u80 80),Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4472,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1574,(R (R Z5324 u86 86) u124 124),Z1574,Z1574⟩,⟨(R (R Z2485 u80 80) u110 110),Z6733,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3335,Z7593,Z3335,Z3335⟩⟩,⟨⟨Z1000,(R Z4783 u72 72),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5540 u87 87) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,Z7068,Z2647,Z2647⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1206,(R (R Z4963 u86 86) u124 124),Z1206,Z1206⟩,⟨Z2057,Z5671,Z2057,Z2057⟩,⟨Z2879,(R (R Z7336 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z459,(R Z4366 u86 86),Z459,Z459⟩,⟨(R Z1434 u26 26),(R (R Z5219 u86 86) u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2247 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),Z7414,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z750,(R Z4584 u126 126),Z750,Z750⟩,⟨Z1590,(R Z5388 u126 126),Z1590,Z1590⟩,⟨(R u113 Z2515 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3420,Z7639,Z3420,Z3420⟩⟩,⟨⟨Z1023,(R (R Z4814 u72 72) u87 87),Z1023,Z1023⟩,⟨(R u107 Z1815 107),(R Z5576 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2679 u124 124),Z7108,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨Z159,(R Z4012 u72 72),Z159,Z159⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z4982 u26 26) u90 90),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u102 Z2087 102),(R Z5736 u126 126),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u113 Z2934 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4416 u87 87) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1473,(R (R Z5241 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u45 Z2306 45),(R (R Z6286 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3236 u64 64),Z7448,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z906,Z4692,Z906,Z906⟩,⟨Z1625,(R Z5445 u86 86),Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,Z7676,Z3495,Z3495⟩⟩,⟨⟨Z1039,(R (R (R (R Z4835 u26 26) u72 72) u90 90) u124 124),Z1039,Z1039⟩,⟨Z1863,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1863,Z1863⟩,⟨Z2734,(R (R Z7176 u16 16) u80 80),Z2734,Z2734⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4112 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1361,(R Z5009 u124 124),Z1361,Z1361⟩,⟨Z2196,(R (R Z5786 u124 124) u126 126),Z2196,Z2196⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7373 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4448 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1515,Z5278,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6460,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3300,Z7503,Z3300,Z3300⟩⟩,⟨⟨(R Z983 u87 87),(R Z4742 u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1660,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1660,Z1660⟩,⟨(R u49 Z2588 49),Z6874,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3560,Z7794,Z3560,Z3560⟩⟩,⟨⟨Z1097,(R (R Z4866 u72 72) u126 126),Z1097,Z1097⟩,⟨Z1890,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1890,Z1890⟩,⟨Z2818,(R (R Z7301 u16 16) u80 80),Z2818,Z2818⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,Z4933,Z1162,Z1162⟩,⟨Z2022,(R (R Z5642 u26 26) u90 90),Z2022,Z2022⟩,⟨(R Z2861 u64 64),(R (R Z7324 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4308 u126 126),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1412,Z5043,Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R (R Z5872 u124 124) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3074 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4508 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R (R Z5341 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z6739,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,Z7600,Z3352,Z3352⟩⟩,⟨⟨Z1004,(R (R Z4796 u72 72) u124 124),Z1004,Z1004⟩,⟨Z1755,(R (R Z5549 u87 87) u126 126),Z1755,Z1755⟩,⟨Z2651,Z7076,Z2651,Z2651⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1210,(R Z4968 u87 87),Z1210,Z1210⟩,⟨Z2067,Z5704,Z2067,Z2067⟩,⟨Z2883,(R (R Z7340 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z483 u26 26),(R Z4376 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,(R Z5224 u87 87),Z1447,Z1447⟩,⟨(R u43 Z2251 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3163,Z7419,Z3163,Z3163⟩⟩,⟨⟨(R Z775 u80 80),Z4604,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,(R (R Z5424 u86 86) u87 87),Z1601,Z1601⟩,⟨(R u113 Z2519 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3436,Z7648,Z3436,Z3436⟩⟩,⟨⟨Z1027,(R (R Z4822 u72 72) u87 87),Z1027,Z1027⟩,⟨(R u107 Z1828 107),(R Z5583 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z7138,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3686⟩⟩,⟨⟨⟨Z163,(R (R Z4040 u72 72) u124 124),Z163,Z163⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4987 u26 26) u90 90),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5747 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2947,(R (R Z7360 u16 16) u80 80),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4424 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1490,Z1490⟩,⟨(R u45 Z2310 45),Z6298,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3241,Z7456,Z3241,Z3241⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4708,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1636,(R (R Z5461 u86 86) u124 124),Z1636,Z1636⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,Z7745,Z3501,Z3501⟩⟩,⟨⟨Z1044,(R Z4842 u72 72),Z1044,Z1044⟩,⟨Z1875,(R (R Z5601 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u102 Z2763 102),(R (R Z7183 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3759⟩⟩,⟨⟨⟨Z309,(R Z4200 u87 87),Z309,Z309⟩,⟨Z1382,Z5014,Z1382,Z1382⟩,⟨Z2205,(R Z5805 u126 126),Z2205,Z2205⟩,⟨Z2999,(R (R Z7377 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z599,(R (R Z4452 u26 26) u90 90),Z599,Z599⟩,⟨Z1519,Z5284,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6482,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7567,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4749 u72 72) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1669,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1669,Z1669⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3578,(R Z7848 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z1104,(R (R Z4886 u72 72) u124 124),Z1104,Z1104⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5619 u26 26) u90 90),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2835 u87 87),(R (R Z7305 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z4939 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2044,(R (R Z5646 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2867,(R (R Z7328 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4318 u26 26) u86 86) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1420,Z5053,Z1420,Z1420⟩,⟨(R u107 Z2239 107),Z6134,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z7398,Z3105,Z3105⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4540,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1582,(R (R Z5348 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R Z7604 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1008,(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90),Z1008,Z1008⟩,⟨Z1771,(R (R Z5557 u87 87) u126 126),Z1771,Z1771⟩,⟨Z2660,Z7086,Z2660,Z2660⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3992 u72 72) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1215,(R Z4973 u87 87),Z1215,Z1215⟩,⟨(R Z2072 u38 38),Z5710,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2888,(R (R Z7344 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z489,(R Z4396 u87 87),Z489,Z489⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5232 u87 87) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),(R (R Z6260 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3180 u64 64),Z7425,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4615 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1608,Z1608⟩,⟨(R u49 Z2524 49),Z6781,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7654,Z3462,Z3462⟩⟩,⟨⟨Z1031,(R (R (R Z4826 u26 26) u72 72) u90 90),Z1031,Z1031⟩,⟨Z1847,(R (R Z5587 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2712 113),Z7142,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3708⟩⟩,⟨⟨⟨Z176,(R (R Z4070 u26 26) u90 90),Z176,Z176⟩,⟨(R Z1278 u26 26),Z4993,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5755,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,(R (R Z7364 u16 16) u80 80),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4432 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1496,Z5258,Z1496,Z1496⟩,⟨(R u109 Z2325 109),Z6316,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3252,Z7464,Z3252,Z3252⟩⟩,⟨⟨Z941,(R (R Z4724 u124 124) u126 126),Z941,Z941⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5480 u86 86),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6824,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3521,(R Z7768 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z1065,(R Z4854 u72 72),Z1065,Z1065⟩,⟨Z1882,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1882,Z1882⟩,⟨Z2791,(R (R Z7293 u16 16) u80 80),Z2791,Z2791⟩,Z3763⟩⟩,⟨⟨⟨Z344,Z4208,Z344,Z344⟩,⟨Z1387,Z5020,Z1387,Z1387⟩,⟨(R u43 Z2214 43),(R Z5815 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1534,Z5299,Z1534,Z1534⟩,⟨(R Z2457 u16 16),Z6586,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z7572,Z3318,Z3318⟩⟩,⟨⟨Z992,(R (R (R Z4771 u26 26) u72 72) u90 90),Z992,Z992⟩,⟨(R Z1675 u80 80),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩,⟨⟨Z1113,(R (R Z4899 u72 72) u126 126),Z1113,Z1113⟩,⟨(R u102 (R u70 Z1976 70) 102),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R Z2839 u87 87),(R (R Z7309 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1202,(R Z4954 u86 86),Z1202,Z1202⟩,⟨Z2049,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z2049,Z2049⟩,⟨Z2873,(R (R Z7332 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,(R (R Z5195 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2243 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),Z7406,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4556,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1586,Z5358,Z1586,Z1586⟩,⟨(R u113 Z2511 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,Z7613,Z3399,Z3399⟩⟩,⟨⟨Z1018,(R (R Z4809 u72 72) u86 86),Z1018,Z1018⟩,⟨(R u43 Z1789 43),(R (R Z5570 u87 87) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,Z7101,Z2673,Z2673⟩,Z3644⟩⟩,⟨⟨⟨Z139,(R (R (R Z3999 u26 26) u72 72) u90 90),Z139,Z139⟩,⟨Z1219,(R Z4978 u87 87),Z1219,Z1219⟩,⟨Z2080,Z5719,Z2080,Z2080⟩,⟨Z2893,(R (R Z7349 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z4406 u87 87),Z512,Z512⟩,⟨Z1467,(R (R Z5236 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u45 Z2298 45),(R (R Z6265 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7430,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2528 49),Z6788,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,Z7658,Z3467,Z3467⟩⟩,⟨⟨Z1035,(R (R (R Z4831 u26 26) u72 72) u90 90),Z1035,Z1035⟩,⟨Z1856,(R (R Z5592 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7172 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4088,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R Z1304 u90 90),Z5002,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,(R Z5771 u124 124),Z2176,Z2176⟩,⟨(R Z2971 u26 26),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z573,(R (R Z4444 u26 26) u90 90),Z573,Z573⟩,⟨Z1506,Z5270,Z1506,Z1506⟩,⟨(R u45 Z2332 45),Z6336,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3262,(R Z7485 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z960,(R Z4735 u72 72),Z960,Z960⟩,⟨Z1653,(R (R Z5503 u86 86) u124 124),Z1653,Z1653⟩,⟨Z2575,Z6848,Z2575,Z2575⟩,⟨Z3553,Z7783,Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R Z4858 u72 72),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨Z1886,(R (R Z5610 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2807,(R (R Z7297 u16 16) u80 80),Z2807,Z2807⟩,Z3771⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),Z4240,(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨Z1393,(R Z5027 u126 126),Z1393,Z1393⟩,⟨(R u43 Z2223 43),Z5842,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),(R (R Z7386 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,(R (R (R Z4464 u26 26) u90 90) u126 126),Z618,Z618⟩,⟨(R u78 Z1548 78),(R (R Z5310 u124 124) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2478,Z6678,Z2478,Z2478⟩,⟨Z3325,Z7579,Z3325,Z3325⟩⟩,⟨⟨Z996,(R Z4775 u72 72),Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5529 u87 87) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2633,(R (R Z7064 u16 16) u80 80),Z2633,Z2633⟩,Z3604⟩,⟨⟨Z1152,(R (R Z4903 u72 72) u126 126),Z1152,Z1152⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (R Z5634 u26 26) u90 90),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2844,(R (R Z7313 u16 16) u80 80),Z2844,Z2844⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,Z4928,Z1159,Z1159⟩,⟨Z2018,(R (R Z5639 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2853,(R (R Z7321 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z372,(R (R Z4262 u26 26) u90 90),Z372,Z372⟩,⟨Z1409,(R Z5040 u126 126),Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z5861 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3066,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4478,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1575,Z1575⟩,⟨(R Z2486 u80 80),Z6735,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3337,(R Z7596 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1001,(R (R (R Z4786 u26 26) u72 72) u90 90),Z1001,Z1001⟩,⟨Z1731,(R Z5542 u87 87),Z1731,Z1731⟩,⟨Z2648,Z7070,Z2648,Z2648⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1207,(R Z4965 u86 86),Z1207,Z1207⟩,⟨Z2058,Z5674,Z2058,Z2058⟩,⟨Z2880,(R (R Z7337 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z463,(R Z4368 u86 86),Z463,Z463⟩,⟨(R Z1435 u26 26),(R Z5221 u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z6244 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3150 109),Z7415,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4588,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R Z5417 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2516 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,Z7643,Z3432,Z3432⟩⟩,⟨⟨Z1024,(R (R Z4816 u72 72) u87 87),Z1024,Z1024⟩,⟨(R u107 Z1818 107),(R (R Z5579 u87 87) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2680 u124 124),Z7109,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨Z160,(R Z4016 u72 72),Z160,Z160⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R Z4984 u26 26) u90 90),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u102 Z2089 102),Z5739,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u113 Z2937 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4418 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R (R Z5242 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R (R Z6288 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3237,Z7449,Z3237,Z3237⟩⟩,⟨⟨(R Z907 u26 26),Z4696,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,(R Z5447 u86 86),Z1626,Z1626⟩,⟨(R u113 Z2549 113),Z6810,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,(R Z7684 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z1040,(R (R (R (R Z4836 u26 26) u72 72) u90 90) u126 126),Z1040,Z1040⟩,⟨Z1866,(R (R Z5597 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2736,(R (R Z7177 u16 16) u80 80),Z2736,Z2736⟩,Z3735⟩⟩,⟨⟨⟨Z300,(R Z4116 u126 126),Z300,Z300⟩,⟨Z1362,(R Z5010 u126 126),Z1362,Z1362⟩,⟨(R Z2202 u110 110),(R Z5787 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7374 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z589,(R (R Z4449 u26 26) u90 90),Z589,Z589⟩,⟨Z1516,Z5279,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6474,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3310,Z7507,Z3310,Z3310⟩⟩,⟨⟨(R Z984 u87 87),(R Z4745 u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1662,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1662,Z1662⟩,⟨(R u49 Z2591 49),Z6876,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3561,(R Z7817 u64 64),Z3561,Z3561⟩⟩,⟨⟨Z1099,(R Z4870 u72 72),Z1099,Z1099⟩,⟨(R u45 Z1904 45),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2819,(R (R Z7302 u16 16) u80 80),Z2819,Z2819⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R Z4934 u124 124),Z1163,Z1163⟩,⟨Z2032,(R (R Z5643 u26 26) u90 90),Z2032,Z2032⟩,⟨(R Z2864 u64 64),(R (R Z7325 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4312,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R (R Z5966 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3075 u64 64),(R (R Z7395 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4512,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1579,(R (R Z5342 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u49 Z2502 49),Z6740,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3357,Z7601,Z3357,Z3357⟩⟩,⟨⟨Z1005,(R (R Z4797 u72 72) u126 126),Z1005,Z1005⟩,⟨(R Z1756 u38 38),(R Z5550 u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2652,Z7077,Z2652,Z2652⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1211,(R Z4969 u87 87),Z1211,Z1211⟩,⟨Z2068,(R (R Z5705 u124 124) u126 126),Z2068,Z2068⟩,⟨Z2884,(R (R Z7341 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4380 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1456,(R Z5225 u87 87),Z1456,Z1456⟩,⟨(R u43 Z2252 43),(R (R Z6250 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3175,(R Z7422 u64 64),Z3175,Z3175⟩⟩,⟨⟨Z776,Z4608,Z776,Z776⟩,⟨Z1602,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1602,Z1602⟩,⟨(R u113 Z2521 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3437,Z7650,Z3437,Z3437⟩⟩,⟨⟨Z1028,(R (R (R Z4823 u72 72) u87 87) u124 124),Z1028,Z1028⟩,⟨Z1833,(R (R (R Z5584 u87 87) u124 124) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z7139,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3688⟩⟩,⟨⟨⟨Z164,(R (R Z4044 u72 72) u126 126),Z164,Z164⟩,⟨Z1254,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5749,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2949,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4426 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,(R (R Z5246 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u45 Z2311 45),Z6302,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3242,Z7457,Z3242,Z3242⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4712 u124 124),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R Z1646 u16 16),(R Z5463 u86 86),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2553 113),Z6820,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3503,Z7746,Z3503,Z3503⟩⟩,⟨⟨Z1045,(R Z4848 u72 72),Z1045,Z1045⟩,⟨Z1877,(R (R Z5602 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u102 Z2772 102),(R (R Z7184 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3760⟩⟩,⟨⟨⟨Z310,(R (R Z4202 u26 26) u90 90),Z310,Z310⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨(R Z2206 u110 110),Z5806,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3002 43),(R (R Z7378 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z605,(R (R Z4454 u26 26) u90 90),Z605,Z605⟩,⟨Z1521,(R Z5295 u124 124),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6550,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3314 u126 126),Z7568,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z989,(R Z4750 u72 72),Z989,Z989⟩,⟨(R Z1672 u80 80),(R (R (R Z5516 u26 26) u87 87) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3579,(R Z7851 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z1106,(R (R Z4887 u72 72) u126 126),Z1106,Z1106⟩,⟨(R u109 Z1930 109),(R (R Z5620 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2836 u87 87),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,Z4942,Z1168,Z1168⟩,⟨Z2046,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2046,Z2046⟩,⟨Z2868,(R (R Z7329 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4319 u26 26) u86 86) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R (R Z5054 u124 124) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2240 107),Z6154,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),Z7399,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4544 u124 124),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1583,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1583,Z1583⟩,⟨(R u113 Z2508 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3394,Z7608,Z3394,Z3394⟩⟩,⟨⟨Z1009,(R (R Z4801 u72 72) u86 86),Z1009,Z1009⟩,⟨(R u102 Z1774 102),(R Z5558 u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2661,Z7095,Z2661,Z2661⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3996 u72 72) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1216,(R Z4975 u87 87),Z1216,Z1216⟩,⟨(R u102 Z2076 102),(R Z5714 u124 124),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2889,(R (R Z7345 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z492 78),(R Z4398 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1464 u124 124),(R (R Z5233 u87 87) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2273 107),(R (R Z6261 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3181 u64 64),Z7426,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4616 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1610,Z1610⟩,⟨(R u49 Z2525 49),Z6783,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,Z7655,Z3463,Z3463⟩⟩,⟨⟨Z1032,(R (R (R Z4827 u26 26) u72 72) u90 90),Z1032,Z1032⟩,⟨Z1849,(R (R Z5588 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2713 113),Z7161,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩⟩,⟨⟨⟨Z177,(R (R Z4072 u26 26) u90 90),Z177,Z177⟩,⟨(R Z1279 u26 26),Z4995,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5758 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2960,(R (R Z7365 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4434 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1497,(R Z5265 u124 124),Z1497,Z1497⟩,⟨(R u109 Z2327 109),Z6326,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3258,Z7468,Z3258,Z3258⟩⟩,⟨⟨Z954,(R Z4728 u124 124),Z954,Z954⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5493 u86 86),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6825,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,Z7772,Z3528,Z3528⟩⟩,⟨⟨Z1068,(R Z4855 u72 72),Z1068,Z1068⟩,⟨Z1883,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1883,Z1883⟩,⟨Z2795,(R (R Z7294 u16 16) u80 80),Z2795,Z2795⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),Z4220,(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨Z1388,Z5023,Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R Z5816 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3018 43),(R (R Z7383 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z615,(R (R (R Z4461 u26 26) u90 90) u126 126),Z615,Z615⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5300 u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6588,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,Z7573,Z3319,Z3319⟩⟩,⟨⟨Z993,(R Z4772 u72 72),Z993,Z993⟩,⟨(R Z1676 u80 80),(R (R (R Z5520 u26 26) u87 87) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2617 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩,⟨⟨(R Z1119 u6 6),(R Z4900 u72 72),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R (R Z5624 u26 26) u90 90),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨Z2840,(R (R Z7310 u16 16) u80 80),Z2840,Z2840⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1203,(R Z4955 u86 86),Z1203,Z1203⟩,⟨Z2054,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨Z2874,(R (R Z7333 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z446 65),(R Z4352 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1431,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2244 43),(R (R Z6236 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),Z7411,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1587,Z5364,Z1587,Z1587⟩,⟨(R u113 Z2512 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3412,Z7624,Z3412,Z3412⟩⟩,⟨⟨Z1020,(R (R (R Z4810 u72 72) u86 86) u124 124),Z1020,Z1020⟩,⟨(R u43 Z1801 43),(R Z5571 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2675 u124 124),Z7102,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R (R (R Z4000 u26 26) u72 72) u90 90),Z141,Z141⟩,⟨Z1221,(R (R Z4979 u26 26) u90 90),Z1221,Z1221⟩,⟨Z2081,(R Z5722 u124 124),Z2081,Z2081⟩,⟨(R u49 Z2902 49),(R (R Z7350 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4408 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1468,(R (R Z5237 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R (R Z6269 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R Z7433 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4680,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1620 u87 87),(R (R (R (R Z5441 u26 26) u86 86) u90 90) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2529 49),Z6794,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,(R Z7659 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1036,(R (R (R Z4832 u26 26) u72 72) u90 90),Z1036,Z1036⟩,⟨Z1858,(R (R Z5593 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4100,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1305 u90 90),Z5003,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,(R Z5772 u126 126),Z2177,Z2177⟩,⟨(R Z2972 u26 26),(R (R Z7370 u16 16) u80 80),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z579,(R (R Z4445 u26 26) u90 90),Z579,Z579⟩,⟨Z1507,(R Z5274 u124 124),Z1507,Z1507⟩,⟨(R u45 Z2335 45),Z6338,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,Z7489,Z3263,Z3263⟩⟩,⟨⟨Z962,(R (R Z4736 u72 72) u86 86),Z962,Z962⟩,⟨Z1655,(R Z5505 u86 86),Z1655,Z1655⟩,⟨(R u49 Z2576 49),Z6849,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3555,Z7785,Z3555,Z3555⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z4859 u72 72),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1887,(R (R Z5611 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2810,(R (R Z7298 u16 16) u80 80),Z2810,Z2810⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),(R Z4244 u124 124),(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨Z1394,Z5028,Z1394,Z1394⟩,⟨(R u43 Z2224 43),(R (R Z5850 u124 124) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4465 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z5311 u124 124),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R Z2482 u110 110),Z6694,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3326,Z7584,Z3326,Z3326⟩⟩,⟨⟨Z997,(R Z4779 u72 72),Z997,Z997⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5530 u87 87) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2642,(R (R Z7065 u16 16) u80 80),Z2642,Z2642⟩,Z3613⟩,⟨⟨Z1154,(R Z4923 u87 87),Z1154,Z1154⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2846,(R (R Z7316 u16 16) u80 80),Z2846,Z2846⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z4930,Z1160,Z1160⟩,⟨Z2020,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2020,Z2020⟩,⟨Z2856,(R (R Z7322 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4268,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1410,Z5041,Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R (R Z5869 u124 124) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,(R (R Z7392 u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4492,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1576,(R Z5331 u87 87),Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z6736,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,Z7597,Z3339,Z3339⟩⟩,⟨⟨Z1002,(R Z4789 u72 72),Z1002,Z1002⟩,⟨(R Z1753 u38 38),(R Z5544 u87 87),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨Z2649,Z7072,Z2649,Z2649⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1208,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1208,Z1208⟩,⟨Z2059,(R Z5677 u124 124),Z2059,Z2059⟩,⟨Z2881,(R (R Z7338 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z474,(R (R (R Z4370 u26 26) u87 87) u90 90),Z474,Z474⟩,⟨Z1444,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2249 43),(R (R Z6245 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),Z7417,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4598,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90),Z1592,Z1592⟩,⟨(R u113 Z2517 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩,⟨⟨Z1025,(R (R Z4817 u72 72) u87 87),Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R (R Z5581 u87 87) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z7128,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3683⟩⟩,⟨⟨⟨Z161,(R Z4032 u72 72),Z161,Z161⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z4985 u26 26) u90 90),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2092,(R Z5740 u124 124),Z2092,Z2092⟩,⟨Z2942,(R (R Z7357 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R Z4420 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1483,(R (R Z5243 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u45 Z2308 45),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3238,Z7451,Z3238,Z3238⟩⟩,⟨⟨(R Z908 u26 26),(R Z4700 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1627,(R (R Z5451 u86 86) u124 124),Z1627,Z1627⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R Z7687 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1041,(R (R (R Z4837 u26 26) u72 72) u90 90),Z1041,Z1041⟩,⟨Z1867,(R (R Z5598 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2749,(R (R Z7181 u16 16) u80 80),Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨Z304,Z4120,Z304,Z304⟩,⟨Z1365,Z5011,Z1365,Z1365⟩,⟨(R Z2203 u110 110),(R Z5788 u126 126),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7375 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4450 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1517,(R Z5282 u124 124),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6478,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7526,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4747 u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1664,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2602 113),(R Z6883 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,(R Z7842 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1100,(R (R Z4873 u72 72) u124 124),Z1100,Z1100⟩,⟨(R u45 Z1905 45),(R (R Z5616 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2821,(R (R Z7303 u16 16) u80 80),Z2821,Z2821⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3866,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1164,(R Z4935 u126 126),Z1164,Z1164⟩,⟨Z2041,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2041,Z2041⟩,⟨(R Z2865 u64 64),(R (R Z7326 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4316 u86 86) u87 87),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1418,(R Z5051 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R (R Z6108 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4520,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R (R Z5343 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z6745,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩,⟨⟨Z1006,(R Z4798 u72 72),Z1006,Z1006⟩,⟨(R u102 Z1768 102),(R Z5553 u87 87),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2653,Z7079,Z2653,Z2653⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1212,(R Z4970 u87 87),Z1212,Z1212⟩,⟨Z2069,(R Z5707 u126 126),Z2069,Z2069⟩,⟨Z2885,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4384 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5226 u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R (R Z6252 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3176,Z7423,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4612 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R (R Z5432 u26 26) u86 86) u90 90),Z1604,Z1604⟩,⟨Z2522,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2522,Z2522⟩,⟨Z3439,(R Z7651 u64 64),Z3439,Z3439⟩⟩,⟨⟨Z1029,(R (R (R Z4824 u72 72) u87 87) u126 126),Z1029,Z1029⟩,⟨Z1837,(R (R Z5585 u87 87) u124 124),Z1837,Z1837⟩,⟨Z2705,Z7140,Z2705,Z2705⟩,Z3691⟩⟩,⟨⟨⟨Z165,(R Z4048 u72 72),Z165,Z165⟩,⟨Z1270,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1270,Z1270⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5750 u124 124) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2952,(R (R Z7362 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4428 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1494,Z5247,Z1494,Z1494⟩,⟨(R u45 Z2312 45),Z6304,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3244,Z7459,Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z4716 u126 126),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R Z1647 u64 64),(R Z5477 u86 86),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,(R Z7747 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1056,(R Z4849 u72 72),Z1056,Z1056⟩,⟨Z1879,(R (R Z5603 u26 26) u90 90),Z1879,Z1879⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7185 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3761⟩⟩,⟨⟨⟨Z320,(R (R Z4204 u26 26) u90 90),Z320,Z320⟩,⟨Z1384,(R Z5018 u124 124),Z1384,Z1384⟩,⟨(R u43 Z2212 43),(R Z5811 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3005 43),(R (R Z7379 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4456 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1523,(R Z5296 u126 126),Z1523,Z1523⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,⟨(R (R Z3316 u124 124) u126 126),Z7569,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z990,(R Z4768 u72 72),Z990,Z990⟩,⟨Z1673,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1673,Z1673⟩,⟨(R u113 Z2613 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3581,(R Z7852 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z1108,(R (R Z4896 u72 72) u126 126),Z1108,Z1108⟩,⟨(R u102 Z1970 102),(R (R Z5621 u26 26) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2837 u87 87),(R (R Z7307 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1173,Z4946,Z1173,Z1173⟩,⟨Z2047,(R (R (R Z5648 u26 26) u90 90) u126 126),Z2047,Z2047⟩,⟨Z2870,(R (R Z7330 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4320 u26 26) u86 86) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R Z5055 u124 124),Z1422,Z1422⟩,⟨(R u107 Z2241 107),(R (R Z6170 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3113 45),Z7401,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4548 u126 126),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1584,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R Z7611 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1016,(R (R Z4802 u72 72) u86 86),Z1016,Z1016⟩,⟨(R Z1781 u66 66),(R Z5566 u87 87),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2666,Z7097,Z2666,Z2666⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3997 u26 26) u72 72) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1217,(R (R Z4976 u87 87) u124 124),Z1217,Z1217⟩,⟨(R u102 Z2077 102),Z5716,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2891,(R (R Z7346 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z498 78),(R Z4400 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5234 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z6262 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3182 u64 64),Z7428,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4617,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1611,Z1611⟩,⟨(R u49 Z2526 49),Z6784,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,Z7656,Z3464,Z3464⟩⟩,⟨⟨Z1033,(R (R (R Z4828 u26 26) u72 72) u90 90),Z1033,Z1033⟩,⟨Z1850,(R (R Z5589 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7162 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3712⟩⟩,⟨⟨⟨Z187,Z4076,Z187,Z187⟩,⟨Z1293,(R Z4999 u124 124),Z1293,Z1293⟩,⟨Z2155,(R Z5759 u126 126),Z2155,Z2155⟩,⟨(R Z2968 u26 26),(R (R Z7366 u16 16) u80 80),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z565,(R (R Z4436 u26 26) u90 90),Z565,Z565⟩,⟨Z1499,(R Z5266 u126 126),Z1499,Z1499⟩,⟨(R (R u109 Z2328 109) u110 110),Z6328,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3260,Z7469,Z3260,Z3260⟩⟩,⟨⟨Z958,(R Z4732 u126 126),Z958,Z958⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5496 u86 86) u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6843,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3540,Z7774,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R Z4856 u72 72) u124 124),(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨Z1884,(R (R Z5607 u26 26) u90 90),Z1884,Z1884⟩,⟨Z2796,(R (R Z7295 u16 16) u80 80),Z2796,Z2796⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4232,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1389,Z5025,Z1389,Z1389⟩,⟨(R u43 Z2221 43),Z5839,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),(R (R Z7384 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5302,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6649 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3322,Z7574,Z3322,Z3322⟩⟩,⟨⟨Z994,(R Z4773 u72 72),Z994,Z994⟩,⟨(R Z1677 u80 80),(R Z5523 u87 87),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2626,(R (R Z7062 u16 16) u80 80),Z2626,Z2626⟩,Z3599⟩,⟨⟨Z1149,(R (R (R Z4901 u72 72) u124 124) u126 126),Z1149,Z1149⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (R Z5632 u26 26) u90 90),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2841,(R (R Z7311 u16 16) u80 80),Z2841,Z2841⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1204,(R Z4959 u86 86),Z1204,Z1204⟩,⟨Z2055,(R (R (R Z5652 u26 26) u90 90) u126 126),Z2055,Z2055⟩,⟨Z2875,(R (R Z7334 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),(R Z4356 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1432,(R Z5213 u86 86),Z1432,Z1432⟩,⟨(R u43 Z2245 43),(R (R Z6238 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3143 109),Z7412,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4572,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1588,Z5373,Z1588,Z1588⟩,⟨(R u113 Z2513 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,Z7625,Z3417,Z3417⟩⟩,⟨⟨Z1021,(R (R Z4812 u72 72) u86 86),Z1021,Z1021⟩,⟨(R u43 Z1802 43),(R Z5573 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2676 u124 124),Z7104,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3656⟩⟩,⟨⟨⟨Z152,(R Z4004 u72 72),Z152,Z152⟩,⟨Z1224,(R (R Z4980 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2083,(R Z5723 u126 126),Z2083,Z2083⟩,⟨(R u113 Z2924 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4412 u87 87) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1471,(R (R Z5238 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u45 Z2300 45),(R (R Z6278 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3234 u64 64),Z7440,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,(R Z4684 u124 124),Z883,Z883⟩,⟨(R Z1623 u87 87),(R (R (R Z5442 u26 26) u86 86) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩,⟨⟨Z1037,(R (R (R Z4833 u26 26) u72 72) u90 90),Z1037,Z1037⟩,⟨Z1859,(R (R Z5594 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1306,Z5005,Z1306,Z1306⟩,⟨Z2178,Z5773,Z2178,Z2178⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7371 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4446 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1513,(R Z5275 u126 126),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6434,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3298,Z7492,Z3298,Z3298⟩⟩,⟨⟨Z970,(R (R (R Z4738 u26 26) u72 72) u90 90),Z970,Z970⟩,⟨Z1656,(R (R Z5507 u86 86) u124 124),Z1656,Z1656⟩,⟨(R u49 Z2578 49),Z6851,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3557,Z7788,Z3557,Z3557⟩⟩,⟨⟨(R (R Z1094 u69 69) u87 87),(R Z4861 u72 72),(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨Z1888,(R (R Z5612 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2815,(R (R Z7299 u16 16) u80 80),Z2815,Z2815⟩,Z3774⟩⟩,⟨⟨⟨Z359,(R Z4246 u126 126),Z359,Z359⟩,⟨Z1395,Z5036,Z1395,Z1395⟩,⟨(R u43 Z2225 43),(R Z5851 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),(R (R Z7388 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4466 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,(R Z5312 u126 126),Z1572,Z1572⟩,⟨(R (R Z2483 u80 80) u110 110),Z6702,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3327,Z7588,Z3327,Z3327⟩⟩,⟨⟨Z998,(R (R Z4781 u72 72) u124 124),Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5531 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2645,(R (R Z7066 u16 16) u80 80),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z1155,(R (R Z4924 u26 26) u90 90),Z1155,Z1155⟩,⟨Z1996,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1996,Z1996⟩,⟨Z2847,(R (R Z7318 u16 16) u80 80),Z2847,Z2847⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29585 ok29585)
