import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s11398 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 31339772715033) (lf 7584211049) (lf 109955995140136)) (node (lf 927820697673220230) (lf 5302198343) (lf 3195197) (lf 8781587002582412951560)) (node (lf 1946329101) (lf 114912858284177) (lf 13086556188) (lf 1946329101)) (node (lf 909351) (lf 778319) (lf 810727102059282448) (lf 909351))) (node (node (lf 4630618117) (lf 9224227823600260169882) (lf 16443662517) (lf 954862085371232308)) (node (lf 46732801187861) (lf 128106595131529) (lf 3318163) (lf 1099008062188847212)) (node (lf 10805772432) (lf 8117540287063797563540) (lf 107212987236382) (lf 10805772432)) (node (lf 92487031301390908245950482) (lf 1892547) (lf 83570400428056) (lf 92487031301390908245950482))) (node (node (lf 11208417415) (lf 1564735) (lf 16846315707) (lf 112157702848576)) (node (lf 2080579607) (lf 59928551661581) (lf 3457393) (lf 2080579607)) (node (lf 126456052375714) (lf 6510288981) (lf 954870335600754742) (lf 126456052375714)) (node (lf 7852171285) (lf 7449944167) (lf 98964368424988) (lf 7852171285))) (node (node (lf 1155085) (lf 1630403) (lf 3227925) (lf 1062965523287736382)) (node (lf 6789122479188201341064) (lf 936862535504150670) (lf 878300893047848976) (lf 6789122479188201341064)) (node (lf 1053944578863022218) (lf 2056413) (lf 13087244352) (lf 1053944578863022218)) (node (lf 93694038668630720082395158) (lf 68726792478797) (lf 112157702848540) (lf 93694038668630720082395158)))) (node (node (node (lf 1597573) (lf 12416622745) (lf 8255348851) (lf 7516717096)) (node (lf 114908697043081) (lf 15503794375) (lf 3227973) (lf 720657313769357326)) (node (lf 10551960982613777399830) (lf 696403) (lf 107214866432028) (lf 10551960982613777399830)) (node (lf 925741) (lf 1585320401457348696) (lf 927820693310537744) (lf 925741))) (node (node (lf 13221568645) (lf 3959857181) (lf 16443416757) (lf 100063074844726)) (node (lf 99516071190675) (lf 1663051) (lf 3473761) (lf 99516071190675)) (node (lf 1368227) (lf 729159) (lf 107212987432990) (lf 1368227)) (node (lf 102816485367955) (lf 7852630117) (lf 94560953106460) (lf 102816485367955))) (node (node (lf 40133852274697) (lf 4228341815) (lf 8389566573) (lf 113258019799104)) (node (lf 10671562903) (lf 114912724033677) (lf 3228021) (lf 10671562903)) (node (lf 3825541159) (lf 5973286937) (lf 918841538850160698) (lf 3825541159)) (node (lf 134702322573477) (lf 16040911015) (lf 102262098051100) (lf 134702322573477))) (node (node (lf 1171471) (lf 97926681079912863791333380) (lf 3424537) (lf 7674512142180183867400)) (node (lf 7969822190145161560200) (lf 53331750412365) (lf 918841536031588368) (lf 7969822190145161560200)) (node (lf 892973) (lf 1126020867216195738) (lf 113262784905294) (lf 892973)) (node (lf 105015777091763) (lf 110016824881924623227781164) (lf 86865713889310) (lf 105015777091763)))) (node (node (node (lf 1204363) (lf 8254906427) (lf 68727329415253) (lf 8322416680)) (node (lf 10403094675) (lf 8486430125394151096454) (lf 3359055) (lf 8781587005880947834894)) (node (lf 855771900802187414) (lf 1728659) (lf 113262784528412) (lf 855771900802187414)) (node (lf 925761) (lf 942183) (lf 79173159223312) (lf 925761))) (node (node (lf 11074183301) (lf 8389140533) (lf 1908953) (lf 102262098100282)) (node (lf 117108257235077) (lf 13758980235) (lf 3162467) (lf 117108257235077)) (node (lf 88255274414894044227608610) (lf 974919) (lf 107212987826206) (lf 88255274414894044227608610)) (node (lf 8929043885775664726162) (lf 15906709733) (lf 116553870016540) (lf 8929043885775664726162))) (node (node (lf 110511187370119) (lf 12819325111) (lf 3219847) (lf 8322285632)) (node (lf 10671546503) (lf 8707854109071898083468) (lf 3449251) (lf 10671546503)) (node (lf 7046766629) (lf 1777865) (lf 109962102112320) (lf 7046766629)) (node (lf 134702322458773) (lf 13282160193960349040680) (lf 116553870213148) (lf 134702322458773))) (node (node (lf 5301854223) (lf 112713432342661) (lf 3473695) (lf 7674593206973476683784)) (node (lf 2080595987) (lf 62128917192783) (lf 878288798956634136) (lf 2080595987)) (node (lf 129753983303820) (lf 6510321693) (lf 8322416707) (lf 129753983303820)) (node (lf 855785096552530086) (lf 130307833036972) (lf 954857684640038952) (lf 855785096552530086)))) (node (node (node (lf 1089541) (lf 855786745484361882) (lf 13724904574675183108148) (lf 837768495059386420)) (node (lf 46730922074131) (lf 99135754527527676485877768) (lf 3359063) (lf 936853186835775550)) (node (lf 88521357598865) (lf 102762089264516544363790356) (lf 7516741660) (lf 88521357598865)) (node (lf 7583637521) (lf 1990885) (lf 83570400133144) (lf 7583637521))) (node (node (lf 9597689991) (lf 11658630516849915559964) (lf 2056315) (lf 954873077803057216)) (node (lf 954846693886673028) (lf 59928551710789) (lf 3244397) (lf 954846693886673028)) (node (lf 1026915284114751620) (lf 1777863) (lf 116561319460904) (lf 1026915284114751620)) (node (lf 3825639461) (lf 15906676933) (lf 837768490630152220) (lf 3825639461))) (node (node (lf 684626317392527492) (lf 4362592313) (lf 3293443) (lf 936823495659749384)) (node (lf 1253401) (lf 100949364644900102929432590) (lf 3383707) (lf 1253401)) (node (lf 102815948431499) (lf 761883) (lf 13087014976) (lf 102815948431499)) (node (lf 1499191) (lf 7449976939) (lf 927851479636181020) (lf 1499191))) (node (node (lf 113810124972175) (lf 125908377182341) (lf 3309875) (lf 7674701293364533772296)) (node (lf 10671579275) (lf 62128917192777) (lf 954870333587488792) (lf 10671579275)) (node (lf 352271) (lf 8389369933) (lf 954842291477118992) (lf 352271)) (node (lf 855784546461073558) (lf 16040943823) (lf 954862082686615592) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 11511056563710617616424) (lf 7584194665) (lf 112155286831144)) (node (lf 1187857) (lf 6912811079) (lf 3244349) (lf 9002947931467330224136)) (node (lf 10478164980977407000588) (lf 114912724066449) (lf 100066497314844) (lf 10478164980977407000588)) (node (lf 516111) (lf 778271) (lf 819734301314039824) (lf 516111))) (node (node (lf 2483200005) (lf 4362559541) (lf 134706483601589) (lf 98964368916532)) (node (lf 83417800140907063963435012) (lf 8560262142083443769540) (lf 3375457) (lf 83417800140907063963435012)) (node (lf 303139) (lf 9003002018649834406036) (lf 819744752982736926) (lf 303139)) (node (lf 92487031319405306755432466) (lf 1990891) (lf 83571205734424) (lf 92487031319405306755432466))) (node (node (lf 13356032135) (lf 35738356244511) (lf 16846250171) (lf 112158508154944)) (node (lf 3691192343) (lf 100344827939109294114947140) (lf 3482023) (lf 3691192343)) (node (lf 126455045701766) (lf 5973385241) (lf 102265520652346) (lf 126455045701766)) (node (lf 101716973740197) (lf 16040927463) (lf 100059853537308) (lf 101716973740197))) (node (node (lf 112709673787531) (lf 1663171) (lf 3277077) (lf 7674476113383164837896)) (node (lf 7969822190145161576596) (lf 1071971074416656526) (lf 878301992559493136) (lf 7969822190145161576596)) (node (lf 1417261) (lf 1810587) (lf 954873085252239432) (lf 1417261)) (node (lf 93696104730989123407855654) (lf 68727060930637) (lf 113257214492700) (lf 93696104730989123407855654)))) (node (node (node (lf 1138823) (lf 1531963) (lf 7852679219) (lf 8322023464)) (node (lf 1543675923) (lf 13490512007) (lf 3260741) (lf 747685508603494414)) (node (lf 10551960982613777399822) (lf 1745107) (lf 10939269148) (lf 10551960982613777399822)) (node (lf 532521) (lf 1585320401457348688) (lf 954842291477413904) (lf 532521))) (node (node (lf 10000375941) (lf 8389091381) (lf 7986896951) (lf 100063880151094)) (node (lf 117108257235091) (lf 5302231115) (lf 3490145) (lf 117108257235091)) (node (lf 1400995) (lf 974937) (lf 900827138461597726) (lf 1400995)) (node (lf 133603213615283) (lf 7315693605) (lf 98959536488476) (lf 133603213615283))) (node (node (lf 40134926082057) (lf 4228341791) (lf 1958079) (lf 116555749425216)) (node (lf 10268893319) (lf 130305886822541) (lf 3277173) (lf 10268893319)) (node (lf 7046766631) (lf 14564368585) (lf 107214866874426) (lf 7046766631)) (node (lf 134702322573461) (lf 15503777959) (lf 102262903357468) (lf 134702322573461))) (node (node (lf 2080514063) (lf 97926681115941660810297348) (lf 3522841) (lf 738678308946083848)) (node (lf 1269787) (lf 62127843434573) (lf 107212048302096) (lf 1269787)) (node (lf 7315234829) (lf 6510321749) (lf 116561319690324) (lf 7315234829)) (node (lf 101717107957927) (lf 130307900154029) (lf 900806791725056030) (lf 101717107957927)))) (node (node (node (lf 1597579) (lf 3959840811) (lf 68727329300565) (lf 94565516705836)) (node (lf 12013707411) (lf 1646665) (lf 3457359) (lf 1044925284241702948)) (node (lf 855771900802187406) (lf 1744981) (lf 13087014940) (lf 855771900802187406)) (node (lf 925713) (lf 942187) (lf 954842294161932304) (lf 925713))) (node (node (lf 13221798021) (lf 8389140509) (lf 1908921) (lf 102262903406650)) (node (lf 117110136316053) (lf 13893197963) (lf 3309923) (lf 117110136316053)) (node (lf 99517413499013) (lf 581655) (lf 107212987924510) (lf 99517413499013)) (node (lf 8929061901273685835922) (lf 15638241477) (lf 7516520476) (lf 8929061901273685835922))) (node (node (lf 84122371432581) (lf 12819325087) (lf 3252619) (lf 8322416704)) (node (lf 12282224791) (lf 100949364644900102929465414) (lf 3187075) (lf 12282224791)) (node (lf 57728185999397) (lf 14564270233) (lf 109964249595968) (lf 57728185999397)) (node (lf 1098979476296319140) (lf 15638257865) (lf 7516717084) (lf 1098979476296319140))) (node (node (lf 87420906365067) (lf 117111478853765) (lf 3522847) (lf 7674611221371986198536)) (node (lf 2080595979) (lf 53331750412305) (lf 878300893584719896) (lf 2080595979)) (node (lf 129753983254668) (lf 6241820749) (lf 13087244400) (lf 129753983254668)) (node (lf 855785096552530070) (lf 130307430383788) (lf 94565516541992) (lf 855785096552530070)))) (node (node (node (lf 1409359877) (lf 1126004372998078634) (lf 112434676543674628493180980) (lf 900818886352961588)) (node (lf 29139004497941) (lf 99135754527527676485861384) (lf 3359067) (lf 1098986071956291652)) (node (lf 88521290481808) (lf 102762974726248130400632852) (lf 13087146012) (lf 88521290481808)) (node (lf 7583834129) (lf 1876163) (lf 83567179005976) (lf 7583834129))) (node (node (lf 10134610055) (lf 11658900736126495391788) (lf 2056435) (lf 109957605818432)) (node (lf 954862087250813074) (lf 42336231399437) (lf 3260781) (lf 954862087250813074)) (node (lf 1026919682161262724) (lf 1777815) (lf 107214598045750) (lf 1026919682161262724)) (node (lf 3825639445) (lf 15906676901) (lf 98960341893148) (lf 3825639445))) (node (node (lf 7379382255801213173892) (lf 532537) (lf 3318163) (lf 950373880517230612)) (node (lf 10330573011789929414664) (lf 131405666967695) (lf 878285499884830736) (lf 10330573011789929414664)) (node (lf 129205167038635) (lf 614427) (lf 10939662400) (lf 129205167038635)) (node (lf 31339772796967) (lf 16040960235) (lf 109957605818396) (lf 31339772796967))) (node (node (lf 113810124955787) (lf 8412634141899923931268) (lf 3359031) (lf 7674728314962298044424)) (node (lf 12550660251) (lf 53331750363153) (lf 107212585173016) (lf 12550660251)) (node (lf 909355) (lf 8389369885) (lf 79172353622032) (lf 909355)) (node (lf 1515577) (lf 16040911055) (lf 98963563118632) (lf 1515577))))) (node (node (node (node (lf 1138821) (lf 101717107974297) (lf 13577312605488510992464) (lf 116553870213160)) (node (lf 88520417992845) (lf 4899528711) (lf 3277117) (lf 1098966279404814348)) (node (lf 1302559) (lf 114912791199888) (lf 107214597963804) (lf 1302559)) (node (lf 909375) (lf 12986944728738600517712) (lf 837748699823554576) (lf 909375))) (node (node (lf 4630814725) (lf 4362559517) (lf 16443547861) (lf 900819985864589366)) (node (lf 83418980840616371454885892) (lf 7969930299079227113608) (lf 3408225) (lf 83418980840616371454885892)) (node (lf 417827) (lf 9002984002601856041108) (lf 878301993499017246) (lf 417827)) (node (lf 102816619602099) (lf 1925315) (lf 900806791724777500) (lf 102816619602099))) (node (node (lf 1122313) (lf 35738356211743) (lf 8389615733) (lf 113256140750912)) (node (lf 3691241495) (lf 100344827885064449117683724) (lf 3506545) (lf 3691241495)) (node (lf 1035927981061849222) (lf 6510288969) (lf 107214866481210) (lf 1035927981061849222)) (node (lf 101716973740181) (lf 15638257831) (lf 100063074762780) (lf 101716973740181))) (node (node (lf 112709673787525) (lf 1613893) (lf 3293461) (lf 7674485120582419595272)) (node (lf 7969822186296669536392) (lf 1071971074416623758) (lf 878304191582781456) (lf 7969822186296669536392)) (node (lf 368677) (lf 1663131) (lf 109964249923656) (lf 368677)) (node (lf 93696104703966975552176150) (lf 110016824881924623630630956) (lf 116555749425180) (lf 93696104703966975552176150)))) (node (node (node (lf 1204359) (lf 4228341811) (lf 1126034063570387122) (lf 116556554731560)) (node (lf 1812111379) (lf 13893165191) (lf 3424585) (lf 1062937482520002574)) (node (lf 10551960982613777367054) (lf 1728707) (lf 13086752796) (lf 10551960982613777367054)) (node (lf 925737) (lf 1585320401457315920) (lf 79171280175120) (lf 925737))) (node (node (lf 11074117765) (lf 8389091357) (lf 2007273) (lf 100063880544310)) (node (lf 117110136283283) (lf 13893214411) (lf 3514795) (lf 117110136283283)) (node (lf 1466531) (lf 729111) (lf 918841536971112478) (lf 1466531)) (node (lf 133603213631667) (lf 7852564549) (lf 100059182333980) (lf 133603213631667))) (node (node (lf 84122371432583) (lf 4228309023) (lf 16779165886) (lf 116556554731584)) (node (lf 12282175639) (lf 8117504253868195217548) (lf 3309941) (lf 12282175639)) (node (lf 3825541157) (lf 1777877) (lf 102265521143866) (lf 3825541157)) (node (lf 101716973625493) (lf 1908841) (lf 109955995140124) (lf 101716973625493))) (node (node (lf 43432789811215) (lf 97926681115943859833552900) (lf 3391773) (lf 1044923083607834632)) (node (lf 2080612379) (lf 53331750412361) (lf 107212048400400) (lf 2080612379)) (node (lf 95119232770189) (lf 6510321741) (lf 13087244384) (lf 95119232770189)) (node (lf 105015642841255) (lf 130307497500845) (lf 86868935311390) (lf 105015642841255)))) (node (node (node (lf 1597587) (lf 8254873651) (lf 68727329169461) (lf 94566322405420)) (node (lf 7748434236364146507923) (lf 57729259970569) (lf 3539279) (lf 1062939682751217700)) (node (lf 855771900802154638) (lf 64327135043605) (lf 7516479516) (lf 855771900802154638)) (node (lf 4362412049) (lf 106994141370981130044981282) (lf 79172354179088) (lf 4362412049))) (node (node (lf 7231862348606289805445) (lf 8389042205) (lf 1777849) (lf 918844280247222336)) (node (lf 117110136283269) (lf 1679437) (lf 3211625) (lf 117110136283269)) (node (lf 125906229502117) (lf 974871) (lf 10939269160) (lf 125906229502117)) (node (lf 1482805) (lf 15638241445) (lf 918828887084204060) (lf 1482805))) (node (node (lf 110511187370117) (lf 12819292319) (lf 3260675) (lf 936823494854443016)) (node (lf 12282159239) (lf 100948774286038799349235726) (lf 3219847) (lf 12282159239)) (node (lf 7046897705) (lf 1777817) (lf 112163272884288) (lf 7046897705)) (node (lf 1098979476296319124) (lf 128108541542600) (lf 8322023452) (lf 1098979476296319124))) (node (node (lf 113809185431691) (lf 125908377247941) (lf 3195173) (lf 7674647250169005228040)) (node (lf 3959676955) (lf 53331750395977) (lf 878301993096364056) (lf 3959676955)) (node (lf 352295) (lf 8389369941) (lf 79169132396560) (lf 352295)) (node (lf 828762948696850582) (lf 1957999) (lf 94566321848360) (lf 828762948696850582)))) (node (node (node (lf 1409392645) (lf 1126004372998078618) (lf 13724936101521842143284) (lf 98963563216948)) (node (lf 46731190542357) (lf 128107132035269) (lf 3391835) (lf 1062963872007028816)) (node (lf 10805821592) (lf 134704470204565) (lf 10939760668) (lf 10805821592)) (node (lf 1466419) (lf 1925351) (lf 837753097870065688) (lf 1466419))) (node (node (lf 11208351879) (lf 11658900732827557789724) (lf 2056427) (lf 109958679560256)) (node (lf 954862087250813060) (lf 59928551710733) (lf 3285391) (lf 954862087250813060)) (node (lf 3691323431) (lf 1630359) (lf 900827140072210486) (lf 3691323431)) (node (lf 7852204085) (lf 16443547813) (lf 918833285130780700) (lf 7852204085))) (node (node (lf 11476787339) (lf 565315) (lf 3547567) (lf 129753110380627)) (node (lf 10330573028832560988180) (lf 131405532684431) (lf 107212047613968) (lf 10330573028832560988180)) (node (lf 837764100167843978) (lf 104576584825608356753915930) (lf 13087146048) (lf 837764100167843978)) (node (lf 65424767508531) (lf 15906726059) (lf 109958679560220) (lf 65424767508531))) (node (node (lf 113810124955783) (lf 8412670172895966150788) (lf 3211577) (lf 8560226073697495678984)) (node (lf 12550627475) (lf 62128917192721) (lf 107212987154460) (lf 12550627475)) (node (lf 516135) (lf 14832804045) (lf 79169132494864) (lf 516135)) (node (lf 31339772813337) (lf 131407344877774) (lf 100059853537320) (lf 31339772813337))))) (node (node (node (node (lf 1204357) (lf 12416639157) (lf 1990771) (lf 6442975272)) (node (lf 114909770817679) (lf 13893181639) (lf 3547567) (lf 8707601870102859120652)) (node (lf 10551960965571011592206) (lf 114912791167120) (lf 102265520603164) (lf 10551960965571011592206)) (node (lf 909327) (lf 12986944728738600517712) (lf 900799095143661584) (lf 909327))) (node (node (lf 10000343173) (lf 8389140539) (lf 16443547829) (lf 918834384642506806)) (node (lf 83418980840616371656237060) (lf 8560262138234951729288) (lf 3440993) (lf 83418980840616371656237060)) (node (lf 1351843) (lf 9003002017000365523092) (lf 878304192522305566) (lf 1351843)) (node (lf 133602945179827) (lf 8929278100447367282850) (lf 86868935032860) (lf 133602945179827))) (node (node (lf 22541666230281) (lf 4362592287) (lf 8389615725) (lf 113257214492736)) (node (lf 10268893331) (lf 100344827939109294114897932) (lf 3178869) (lf 10268893331)) (node (lf 1035927981061849222) (lf 6510288921) (lf 900827140340645946) (lf 1035927981061849222)) (node (lf 99517816152213) (lf 16040911047) (lf 102258876825628) (lf 99517816152213))) (node (node (lf 112711552868493) (lf 46734412161093) (lf 3375385) (lf 720657313366704136)) (node (lf 7969822190145161576584) (lf 1712209) (lf 107212047908880) (lf 7969822190145161576584)) (node (lf 368653) (lf 2056347) (lf 112163273179212) (lf 368653)) (node (lf 93696104730989123407757334) (lf 110016824868412175078228012) (lf 7516979228) (lf 93696104730989123407757334)))) (node (node (node (lf 1597575) (lf 4228341803) (lf 2007157) (lf 7516979240)) (node (lf 3422724115) (lf 15503777927) (lf 3391821) (lf 8707800029585975410702)) (node (lf 720663361889681550) (lf 1990867) (lf 109964249595932) (lf 720663361889681550)) (node (lf 532497) (lf 942181) (lf 79172353916944) (lf 532497))) (node (node (lf 13221601413) (lf 4362510365) (lf 2007225) (lf 900822184887844922)) (node (lf 99516071190661) (lf 15772262603) (lf 3539297) (lf 99516071190661)) (node (lf 88253503491431971867082756) (lf 974931) (lf 954870333990141982) (lf 88253503491431971867082756)) (node (lf 6863008549520194945170) (lf 7852564517) (lf 4295295004) (lf 6863008549520194945170))) (node (node (lf 110510650499207) (lf 105015911309471) (lf 3187075) (lf 7516979264)) (node (lf 10671546515) (lf 8707800064226900869260) (lf 3252619) (lf 10671546515)) (node (lf 2751766537) (lf 14564368537) (lf 107214866972730) (lf 2751766537)) (node (lf 134702591025317) (lf 62129453998121) (lf 113254932676636) (lf 134702591025317))) (node (node (lf 5301739535) (lf 117111747322053) (lf 3359007) (lf 7674584199774221926408)) (node (lf 3959660571) (lf 62127843434569) (lf 107212584484888) (lf 3959660571)) (node (lf 130303739125925) (lf 8389402717) (lf 8322416675) (lf 130303739125925)) (node (lf 105015642742935) (lf 130307833233612) (lf 94562295316520) (lf 105015642742935)))) (node (node (node (lf 7158066364012550996100) (lf 105015911276715) (lf 13724936101522781798452) (lf 837768491032854580)) (node (lf 1220629) (lf 99135754527527676485877828) (lf 3391829) (lf 936839992696242214)) (node (lf 855771350710796430) (lf 102762974726248130400632900) (lf 10939662364) (lf 855771350710796430)) (node (lf 7583834153) (lf 1925349) (lf 83567178907672) (lf 7583834153))) (node (node (lf 1006706695) (lf 8388976669) (lf 134155989614776) (lf 927851479636181056)) (node (lf 810731505810817156) (lf 59928820162635) (lf 3178861) (lf 810731505810817156)) (node (lf 1026919682631049378) (lf 103367511432038938879508502) (lf 13086752808) (lf 1026919682631049378)) (node (lf 7852171315) (lf 16443613413) (lf 94565516541980) (lf 7852171315))) (node (node (lf 110511187435657) (lf 532543) (lf 3285391) (lf 950373879711924232)) (node (lf 6715326495144419672198) (lf 100949364644900102929465358) (lf 3416479) (lf 6715326495144419672198)) (node (lf 7046766601) (lf 761931) (lf 113262784528448) (lf 7046766601)) (node (lf 1098979476296204436) (lf 1925227) (lf 918844280247222300) (lf 1098979476296204436))) (node (node (lf 113809185431687) (lf 117111747289221) (lf 3162419) (lf 7674674271766769500168)) (node (lf 10671579283) (lf 62128917192781) (lf 107212584779800) (lf 10671579283)) (node (lf 516139) (lf 6241820701) (lf 900799095143366672) (lf 516139)) (node (lf 855785096552431766) (lf 7584211023) (lf 98960341893160) (lf 855785096552431766)))) (node (node (node (lf 2483134469) (lf 1126004372998013082) (lf 16443662549) (lf 98964368523316)) (node (lf 46732801155093) (lf 114912455598217) (lf 3539291) (lf 1098992669026058320)) (node (lf 10805821584) (lf 9003002018649834406084) (lf 13087244316) (lf 10805821584)) (node (lf 92484965266054652776169490) (lf 1990887) (lf 900803493190172696) (lf 92484965266054652776169490))) (node (node (lf 13355835527) (lf 11658900736126092673052) (lf 2056379) (lf 109959484866624)) (node (lf 1237015) (lf 51132458639373) (lf 3375473) (lf 1237015)) (node (lf 100066766635142) (lf 118761350283414) (lf 918841538581725238) (lf 100066766635142)) (node (lf 7852171301) (lf 15369543845) (lf 98963563118620) (lf 7852171301))) (node (node (lf 7453250302387237781643) (lf 1614019) (lf 3178773) (lf 134151156957267)) (node (lf 10330573028832560988168) (lf 1071971074416656582) (lf 878288798419763216) (lf 10330573028832560988168)) (node (lf 1053936882281627786) (lf 1810635) (lf 10939760704) (lf 1053936882281627786)) (node (lf 34638441930791) (lf 16040943787) (lf 109959484866588) (lf 34638441930791))) (node (node (lf 7600770206283894702214) (lf 1630279) (lf 3178813) (lf 8707800026287440527368)) (node (lf 12550627467) (lf 114912858316945) (lf 10939072540) (lf 12550627467)) (node (lf 319503) (lf 794719) (lf 79171279978512) (lf 319503)) (node (lf 35737953558553) (lf 7584211053) (lf 102258876825640) (lf 35737953558553))))))
set_option maxRecDepth 524288 in
private def p11398 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1433f401f8086050a008c28b002d003600c800d03d604b4008814707921a040bd8673042e061433c4011807a19940bc8673042e060c33c400d803207ac096800b801a002c0088147073e06ca006c12d003e051c006803d036619941d181790041007e1ce83c902c21a040bd8672803304b4338817f02ea06040be86650d0219e402e85b4800b0edc001866f00320094011801f0cf619a4331825f063a0012016c123075e06fc098402182c219ca00ec0ff01fa005a002c2cb04f9000e093800302c6001409c802d02ce198a002c003077605a433f400380061a0c00e80a3000e006401680330062198c33d86690116112433f83bb00061a0c00e80a3000e00640168663006619ec01886690116112433f8677024e0014205867503860082002c0a3006219a40018683006619ec18a802d0cc6040400c8005003a19dc049808d0266070c33a8125011e029422f844f08ee068c109815d0ce502360018683003a028c0038019005a198c019867b006219a404584490cfe049c010c021026d022e18a83ad020219dc04981270cb21954045823f047a095c1058679011a04ec0478675038607a40d7408d824e101c2058675038607a40d8408b862a0eb412e848308a6118424484c9014a029c135826d0836022c0468349057e0aec204835d093e037c22e846a814703a4051413b8836029422d84cc81d3049c1dd80210271028e0518669003a19dc0018683012619fc1d48449029219f420180e90ae218542b786110ae6070c09a814b0cea19c4205808f028a1a0409d8477089e12dc26383e908360ad40b5413b8792024c093813a828b0f641e08144829300742198676828b0f941ca84b709a612c209dc2d1034103a6334801d0cee000c34180930cae057c33d83150c4210d419240a3803a19dc09381cd02760ed41dd867d00061a0c33f84490806007433b81cd0126188a00ec0030d06007405183ad0cf6008435740a38cae024c0018683014600c433480330cf60c540aa867d02da198c080825d0032002400e83bb04b6049c0b781490ce205141e283d5052609ac244848b01d2114c22b86750906132c0f68239083219e4203820f074e0f74339416f806200cc0b781330b5505be2f8839706fa0c9a0aac031006605540b78133030d05be23285f88147028c00e4145878a0514020804308620cfa0b5c313062a09f433d40a3837600860b781b6803b05b4331825b00061a0c04981270cae19fc1d4844902d606f4010825f0066057c0b881c9056a09f435883130696073c0e386750816106c2648453090608ec105820d033e19e433880a3003a050c0f78043067d073e189868308920ea43348101083a08fa0e4c02102be096c00186830cfe11241d4816d0cc6024c0e48675038e19a4080823f090612142298457099212ec1f38393082d072601080030d0619fc224816b037a0ea4049819d0816072425c84530992105a0e4c25f00061a0c33f84490752049c32b83e707d20f5c20183ff0cfa0f0c1d381c188761032010c25b00061a0c33f844902d606f41d4816d0cc6024c093867b04ba008416081c10cd200c409d81c70cea102c0e782690526072422b84bb07d2100c1ff867d07860f520e4c67b02da198c33f80030d060ea412d844902d606f404981c10cd2049c018813b038e19d420581c8839f000c341867f08920ea4049848b08ae0726265841683830b04010825d08920ea40808315047e09b4267848282d705b435781bb006205aa0b6c02d037605b40db41bd8cfe024c1da81350cfa100c0aa85fa8377049c09c83b5077619f433f840302aa17ca0c3c4650be103a6205848b08ae132c20c4003836e049c001820b033e19c40518143001600f40748665030e1a020cfc127030205fc09fc6810cca017407440a3824e0e741e481610d0201740c38664803b04fc0a0800b073a0582001c1b7000605b433183bd02de10b40498127037604ec0e881cf039219a433b86750202007412d8125011e08e423f84810906113c228845308ee12d4230819f0346028c0ec81db071e0e44100867107a205041e2867c8377198c33f8093006604cc018867b059e19a416081010b79000e0db83bd0126049c09b813903a2073c0e48005005a19a433b86750cc6040412d812502ba08e423f844f000611dc33881db033d0576093820b02b906de339817502f206dc01e8664836f19cc093817502f6050c1e4868082bf049c01983bf0275024e0dd8683036a049c0de81b7038219dc33a8669006204ec1cc809303d607a40af41bb836a049c1de813b006206ec334415f82be19e2216c67f080610b433e41bb837610bc33b429184c200fc16e83c70521057e0be86708007000c0028143073a057a20ec48308a6132420e419f811e067a358c25f00660efc13d45b5842e03a2232c34d0649116e22d846482d7198c33481010cf619fc16782c102d616d2168c1d902810b3e168835f059d133e26784888d5f049c01983bf02710fce01e814287e301741efc3df02bd0e5e1f8839707e51ab626c846e82eb19c40ba867288870f7c1fe4441888611041d346ab86a6039224bc4a505cb135c24b405f81f2017a10dc28705c903a61ef816081c303a419d80e08433086c1b382188d5303ec08846a786fe0d041b583888d4b031408443ff8d020ffc33f46a3868e0e12049c0930361) (ReplayFast.packedGroup 6 0x4a40fc421988961a620f7c12d0256086203bc0770039076e128831d03f2076c110414987720edc07c4107892a052408341a9830e06a207ec2ff04b50256181826f059900d607e80948063111c0f7402b8bca065c2d8402784e6009c015803100690d2e0c585b2809f09bc1a58011009e0a921d4c36f037908be11785ca84fb0ba413e4195832a183a175c251063900461308010858f062c162c1910c1d086e180821a83530bac03881a8853b0b141ab82c684db0a7413643a380da090a1cac2e900f502960ac821e80030294000428785d2191a03ac28700e908f617a8267047a07aa0fec39503fa0fba1c3c36d06d506a61fb8386818f0984186833e812b06a4063809483eb04b409481f486e70c241b981ee864f1414281801685af148c292801682730c0416b40bb818602ea088c251064d039e0698110813f0d0c04f408d835604e2026c1190192039c046804c873f0c341308355067d0e76181839984be098402b835305490e5e1a681ce819b0d541868261019a0cfa159c0d303ed01d603a82b305c1023e11d808f02150da61a28638866b0fac1d342a1840e10a415041e986820da20f1c3c903d107860f1833503c10a7e14f86b0872b0f6c1f742a186aa02cc09382a103990e4e1a8843687230d140d1403d807a08321c7c329066607ac0478108854303340e4c43701ca00a601483b3054207221c6c21300fb0d5c0f5407b86da07aa019c07d00f6005a018c0310066073a1c5c3a1074a0ff2106c14707921132052c20d0149002e1a5800a805700ac01781ce86d70d1c0de411381f6044a1aec6ad03750a361ae81ec80ef0a3403b82e0803f105400f423f86d608fa0a2c0c302890e2617483878556084a067c0d1019d07f621e844c81bb030c06e40bd85fa08ea05dc09b03f9028e06280a2800f02f400380ba870b02740a24375863208e20fec1fd01b90da61b581ea86bb023c35340a3849a028a07ac0f50496042a19bc3db074d0c9e0d2821d887e087214cc06d0532084a192c06d020d0c8e02381c086430fec1fc83a6863f03b4084431d887e113215fc2ab04050ad61b5834105ea099c15a423f857e08fa18dc08f03d50c660ba84a8862b0ba4134429986b6041a088c2550221057614d8299062a057204fc375013e105411f431784aa1132189c17508e107460d381d0833f01740cf42d984ca0b3a16bc28705c10b561fb806f0d210b4e15882cc855f0abc1b4423d892e08f2168c371037a03b4165c4a30d5a041a15fc2e5094a06f215ac1b105ca12940f54295852a1012067c0cf002d0a2e140823884fb0aac121427b86b6090a13ac6b103ad08160d0820484db0ecc0e4426b87c61012134c2ab042d09760d281f084b70ab417041c184020702013c0270052073a12cc27501f1095e04b81cc8127184c0c6809283870e040e1414586fe051200fc36b003d05361bf814c82170e0c08541a386fe0e32092c1250345090e1c082d4847f0c2418d423d86120c5a11dc37f0715041e1c18106821b0e0c086423987020b6210bc38105a5084e1c082d683df135c0f7420f89ae123a101c4d90405083625e8462840b12cc1ca420389360d720f7c49d06b9000622a800082bf0dfc0af41ed818a04261c1810883d70dfc1c340ff86960df407f41e982520fca0edc3c908850746187840c812b0c4404a41478252051a0a1c129028505060948140839f0c2c19041cd86160c920e4c25f04f5000e00186748303093c0c041c3820e0d6c16a41c181860d1c1bf80df027e1a8a0b7c37f040205ba012c37f004906fe0648162837b0dfc1c441bb81da05b20dcc383018204220dbc4d1091906ce1a480de825f0a1c180812e83630c2418c41af85020a620d0c00109421162006c2510019052e1b880ed0706052a0cfc12b07bd05b61c1816c830f136424840ff861603fa005c30b0015061626184c082df030c0a2400d834a00320b5c16b0261043e1a1816e81c7032408c810f01ce038c03980a900990036102800c82c30c2c0b0416b887e094407d816b030102b605a80ad002d0606069817d81f6045a0bdc2ad06d1014e1b0836304390136029804d002d05e626c847a82ef136424c833682eb130c24941718092037a0b7c09d01b905b612686a482d70fc410f416384a61aa20b0c0b30645057e1a282f90709057619980da82ab012406d414d868a0bec1c3402586e200920a5c025018212bc0848149890e11ca0a2c371068e009406e813f894e04ee2688468811f023c2374139861e070209bc30b08c904c621f8253089904be03c82e0824f0c2c1be832282470c2c19140ff84de0c7a07cc30b063d03a625684aa8047030401140a781a20a2c19f40a3870601ac08640938b5217bc11985f4811f1364251408d81f201cc087408b81a6010e0d2820703e500b612780d30d5100961a3838880470e0c12180f50211007e18483410636125c353401989ae11b2006c0cd03e5002e1be826f06410016094833f0796007a001c019000604b4002867903da002a002c00502ee19ca002c003025a06140c1813e8007003433b80030cde053409680230cf209640dc8165000a11d426a847d02fa06140c186710d0219941e4803d028e07641014005801a19dc001866f029a06e40024023842e19cc225817b0d0100861aa8436800b000c3378123026200b409783ab0d06)) (q (ReplayFast.packedGroup 6 0x1c4175831d0a7e09040134013800600240098014804f0a8c0554015855e0ba41b6800f0596152c2ae823b09461ab41c582eb00e207e40274013855e0ba41b6800f035208ea007c531055e0fdc00782af0a5a14c402482e904be098405480e90a5610141a883cd01ae015c153400f874a0e84165852707fa0baa004c00300120c14007801300fe0abc00a82f305960e941cd83ef004e10fc037868f00b214c42b3836d05310166179804903860b5407140498a5a0f8c299402787360e941f785490a9e149c2a5806d07c61a3a004c0030596097c0048261001e0c1416482930a8e0d44152827100b1005627582af09d20ba41d2839b060a13b41f783e30d3a047c13881208007000c07c84ed01f2005426f82af06de139c038824709ba0c7c047401585da03e4273827109b60d1c276825f0752129425382e50276005427180c301ba07fc04b831302e2043c26e401581a6031c0838055013e1382001c0f9000609c408f800f01f2004c138807f055e002400a83a100de03340a3868b073e02fc01382d7027a1482013c2af00de0bcc0138009002a004c00782cd02ca0c9a013c2f3049a070a001c003004e011e16482ec804f0abc17980b709f207a425186ad0012005405c84ef05da03e4009800f00fe13c408d806d051203b43448241064a028405f80c509e6010c27a4003808e03e400782ed00fa004c1a98347055e0bcc16681eb094e04ec0db84a3030e002400a80b7017203e4007805b0702085c183821f018606bc18481550a1e0a04024802702ee077400141af8ac60a0402481af00de08e20aac0c3094e04ec04e815501ba154a10fc009002a004c007853d064e1504024809d0cd1085e027834705e60b340f584a70276146c10b809d0ad5085e06181550ac9011e02380f90241011e03e8351042e0d1c15782f301f2002400a8013001e0b3405b81eb0172129c09d821f06b20c9c023850086b302742a080470a71087e009800f01020abc037868880fb0bb407c82af059a02dc03e8351043e035a16ac3f504820c7203ec34705e607ac25186ad0012005405c811b001e016c16a80c1064a01f4076850e85ab14ac27e852f00920d62149c2cb055e13941798293060e0b5211cc40104710b56165854b09ca0abc009800f01020e2c16a4359813a199a07cc0f905db0b2c28485450466153a07cc2c905da13f429982330a5102de12f8009002a0d341be80f9016e0c4e1be839685db0b34157838b063a0bac120807106b20bc418982ed029615941ce84fa86b3002400a8013001e023c11d850d064e128c35681f886af08dc04943538102060218fc2f305e213aa11ec34104790c4e178851a85970b2c189431b86360c7a166c2cd0a260dec2b642cd86de0b32189c561045a1432169c4a304f50b361b8851e8597089c112851e816f10a405b40c7869a031a157c2af0ad10b261c58130855f155c119851084e303241cf424f8852084a10fc38b05d5084e1a78212842f034c063421381660732035c06b05a1083605980f682ab0d240aa40d7801e005406b80c68367012c0d94047868e030c023413f827e03720dfc2c904d9039e0738367062d05f6090811f019205f20d1c0cf067d067e04e81b082070d4415240f788520eda072c377013a040a052c0ad024502561aa820901c902461aa804c80c710a40b0404f8c5a18a411985c4801701941b283630606002c04a8011012203dc031804f015901961b28363060609c403282cc811703ec21f8253043d0156127808a80a3014402a8017802e00740524119823206fa0b8c1070b1505a617b823a82cf0abc1d341078b2608cc2bc407b85d201ec08384a281bb07fc06e40ab80e203140864027869205c2008c05706a60df4137800b0606009c15280ab0022018c169416581da0b2c11d408f81da023a08bc16502cd034607d843f0262067c10f403d841a00f4068811682c30d3c0b0416782d2059c34340e9897e13140c380e90476068c1ab8329042d041e1c0836d057d03de04880b681c70bcc18984a30426041a026c20901c603dc026432d86e206f206ac0d503e5042e086810b065a0e42189c1870d5a0eb2151c471071a05d41948238820f08ec0d18357020d09ee1b7823a838709ec25181c284b310941a6825882bb0d240ae41c380da0bcc0e181a306b20d5c194810b06260e8a083c32d020d084e1ac823a820f01b40838212853301b417981c304760904251844d0d5a061c1fa829885130bcc13d41c385e608ec13d84a2829b0f4c14482a280fb0bcc0368345029a0a04251807d030e070a14ec1fb086d06e6233813b0d5a129c0dc42438632090a12dc29d04b618f214ec2f90539011e02383b286470bf419141b986d60d640dc43b7869a049a0e0c04b03810ece10080de84f7061c356806d021a042c199827a875f030408643ab868e0ea203ac30100e90bee17d858705fa18f217dc2fb05f2163a171c0510d5509de17f82ad05c5073e13b81ce85330eac1798298875b01b414c83ab866608e203ec4710d5a05d4251807d04850e461ac81ea871b11c4356817509460e3212dc2f904b50a761788636850f0bdc14341a98352128a125c24b02950406080829c86e70aec1b9431585f20bdc31a425b85da191a054c2810722128c0c38314806b02a401a41f9818a0914086402786a602c40134129825a) (ReplayFast.packedGroup 6 0x50c0038347004b0094253813b01760152003c143007a015a002c05f030201e40168085010e01a407d8005016e0c5c12a80d30252015c024816b035a0114003830b00ca0532003c025094a0b9404d800307ea050c003803b02aa00ac11a805b0c86044c13282f1059e196c032810e80bf015c0a1802680af050c002861d031a17da02ac2350c5501160a1803d846a168a01dc143046a1922013c229046a18ca004c1430c5e08b431f400583120014045815900fe06ac21f805501f6094c01e820b028602d403a80090242004c09881630076017401f833b017e0b6c0138045005610a402b81cd00fa02b202bc25f019e09e41904045804a129c09d84a505ca0d1c0a1809d00b60e1406d8265008a040c17d821903be1a5a013c5830326013a004c005031201540a1807500ae017c0048653031a182a004c20b028602d403f819d02620fd4004834d085200942548185094a083c29b8609004e180c17b83e301020f3421b81fb038a05140e68265020100261a6842901860094253813b094605e41a3814302de080404b80df01ee048c025835f027a07940c686410c7a0024097864680bf062400280750416050c05a805500fe06ac045815b0262015c030802b018602740b78025013a0e140fd8015081e0fd425481850286182402f81cf01020ad41e683930c01017e0a18537004a1294172805b04ca0d1c253813b013a036c1fa806700be04541e183fd021e039a02fc1430c12009425282e500b60054254818506720d44074825b0c02112414a40578286013c0c685fc804f0d34214830b01f6017c1db802700ae02b414781a280eb050c2d0818d0b3500160a181e902ce001411681430c56194c1b8806100ea1644191860a80eb009407781430ca6128c0bc808f0c860d34185862b0492030c2b0855f068e076c305813d02ca079c0f0863f065e0854053807b00ea1922047c429028618ac1b880ff0c7e0be40e0860a80c3050c31580c30c9a076c1c24005840e034c0b38025094e04ec0db84a505ca0064251834703120dc41bf814303d6194c31980ef04aa041c052864d002a02740d880e5081e001432180610242035a002c64d0612081c083825501a607d416082bb011e080c1a88439042205dc0028317013e1982030c2e506e202741a381b104ca081c0d381430ac207d4030863f02ba182a030c30300e6043c03041eb828608b40f4c631028606342ff40a5840e041c06980a482cf050c2ce8143045a168a02bc42906160df402b808d02cd078e329822d0c6106260a1809303c6062432941e382860d5a0d3c1a703e50186172801901ca018402d407386a201ca06bc25501ad05561b6815481af034c06b41dd832216da048c5430a8a02420cfc1430b4d04b60cf85a082570d041b440b5825a04ac05a854282bb012c17c83cf02b90296185834d000901d6097807506be02920e8c42103a1050614d814101b5076e30582010c55044e08986528147028c02741cf8c4e080430141c98bd6050c2d241c38b0e050c2bb41bf81820d1c168416586da05920d7c1430bb9051e1308263028d06a62bd81430b1d067e0a18598833318240a185b2832b193c0a185e681730c2c05c417b8696174a07ec0fd0af6063c2e94127858e181c0c6864e814302840ca864f0332181a050c5950142163207ec193032215d203bc2ff055a01dc0bd406180c20b62070c1270d6102d621f80fc80b70ddc02d40b1869e02c2017c02f037d01460f78050804f02d4013402984120d5421480b3041a093c01480e08337071421b40b18162009a052c34d085202920cac19b0329065e1a684290166093c1048196805300a421b4197841a072201fc03f05ba01720c5c30b00ae0df40b3c44102cd05561748155071105f61788375047505de103843682cb0bd40e04155863208ea0a6c4430115051e1708002828708cc0c881128283099412b40738606053202fc06700e60ac40ac805e82370e0415f4115802a0e14207829c8227062c308410f87da0cd2083c255056503f612980fb044102860cd81970afd007e050801e81f30f4c1fe40e980f203f2032c3c707920cfc21a81f680630dec018401384a6004a00ec065003902f61b880bc81cf0bfc16740a9876a02a206ac1a5040e0352015c0e700561742073c0e70466192c0c6860481cf19340c5860c81c70d7425140dd81ba141c2a682330a85037606e851d044a157a06ec227045a142a06ac1f10792035206bc0e703c6045206ac14101aa050a065c0cb05c5031e11682330bfd020617b826a80ff094c03f405d80ba020205cc34d067d02de06380b9045a02dc21f8617017208d4063c0b9016e10fc063822b0b8d034617c81c0818f02dc2dd40b9817202dc2ea40b9817202dc21f82290c6502e630f80b7817202dc2e0843f044a186205bc43f016e02e6118843f044608ba05bc233044e16e2055c2270b9102a61de8436813f0f0c187830d07620cda047c63f04ce193203fc0fb043901f603e855d0326139a03ec191031e13aa037c25301a101b61b88164802b0d0400a405b8686067a02cc36d0479015e1be8258809310fc0ed404786e20c6a013c37d039d005604e823e802705f408940038006003e2ac856d0466144a001c04700050026174836d06560cc40f5831904d1000e0048003001e004c157856705e20b2c2a483f70716))) (q (q (ReplayFast.packedGroup 6 0xdac25186ad0046172402481b5048e04241d780eb01e203cc088804f00e607fc007801b006e012c0004011807e005402e81130ba608d4023803b046e10fc07680c101b20e0c0828005007a0de40228429069a065408e8387068e052c0df84a3094a129c1208069036e04ec226801900561114224865d0236080c00582a902720144001801100be0bd40d9802702a61a52015c005007a0de4022865f0d42111c018811b056e0ae415e800b0d3e1a6c3428051005e01841df803480330d3421481fd02920ee41d88053033604da00ac5d301da0e0c0898005007a0d0c01c8195094a00542228018803b067c2f6400b811a191a002c005003a00aa002c041000a0114005401d808200242e9807f0bda00140ca80450d4e128c3568113046a011c00e802c8083002401fc0850ba5007612882070086044412e8041003900e602a8194800b00240ca8003068a00142e985ed065a128c356802d007e174c032863104a2044c06a803880cb082c042403f800a17b401f806900e209dc32340558752044a026c14303f203d402782eb0b9100fe0ca8003068a00142e985ed065a0b4425180c50d5a013c07a82eb0c6100f62f081430c8100d601a8010800b00240328005045a01f2002c00900ca049c0028075007a0024129831d07ea0dbc002800300fe0be40af84a3030e01340c0803e809b01a403c828b0b9d00fe001807f06de001408c85970b860344008403d8b8e00260a180088067044c00fc18d0021002603b80108007000c0d781910007022c0e485cd00121894126800280130764004801f0b3d000e01e85510006052c2cf401f8b9a022c0e4803d0aa218fc00f825105d610fc0df823500e2186c0368207008606940e88051067600ca00fc08b0392173401e824b0c5d002601e85cd0c4a002431c802500aa186a004c0090c36007c31f4009801a0022001c0030d5a022c2e681bb0391000e251863d007a17341b886a7017a08ec31c81c3009a021c185802506fa02c431f861b045618bc05b8002807b022431d401183320644033859b0022023c2d7860b046a17dc00680c68023019c2cd85af007a17a4076807b06e200fc0b6824d051a1ab430284a3047606f41a28601033201bc17e8603002215f2033c03d0bd216bc03d814b030606fa032c0650ba9015602a823100cd023e2d681430bf9021e18a82f705f2021a046c1430bc5022e31d80050b9902260a185da810f050c2eb406181120a7c03040858286078a040c209004101fe0ca80050ba501f603b85ae80f70b14303403d807a181a03bc18d02f501d6050800501f901ce1a3813f075501ae15582e9048e01c4035810d02160ccc121406f86da05a2030c11700c101b631b81430bb1019e2ef81430c7d01562e682350c7d00f600285ae801700f4033800b00a901ae35684a308e205d41ca832904f9019e20f80fe80cb050c0028650806702a421381d2802f005c019406182e600ca02fc135006501762f281430c95015e02b80390225015e02485d28027004c02b85ed00b700140ca4039846a00e202bc5d30027050c2d3804900ae044c0a18517002602aa02bc113028604640554003800601da02ac00303150076001801c8017000c005405180060c82026c25b0c761914177864e808f16fc01cc1430c39003e1a380c1048a07fc0dc80de800701f4001803905fe051c034826101d2003c028855d0a1a14a4026839f073202fc2a982f900d900e602380cd04e20144007855d0aaa14342b08529007214ea023c07d0006011c0a3806900f20144026c055001d011e026800f00fa000c1738301008e01a403c805100ab14a427b81bf0a19011e007839b074a0fbc028855d0aaa13dc2a9850d0ac20f8c1a480050d1a14a40c180c1008d01460a18050809b003c08e8005009901460c8851a809b146c0c8850c809700dc04c801b02f2030c0d0847902fe079c0f0842b024900ce0198143012500ce0ee8092802700cc00940498286044c11885be808b156c0a18516807f14d40a184fe80330b9400c80e506e6016a01ec26f00e500d601a866b02ae1a4a01ac151029e19b200bc03501660d3c0b0821303ae07541b0825f026600f406581ef002d00f60e380e1039900ee211808c80730bdc071827a805b06ec027402780960502003c347018201aa002c03d005a020c00280c9000e004c09880b9007e022a003c03d005a020c00380050286004c05a80330076009a019c13101920e7c01a820900fe022c03781ab007200cc19080af0266109c0eb403984120d54221805d078600e421b81cb012900f60a180070c6200ee0c9802d800a001c01d802d01920dc40a18119002604c405c858f00d20fd416e827f02fa162201dc00506aa03240038143005a0e7c1298119002610fc05a8131007605c42c8801f0b0200d4104807f011601bc028815b0d5602bc0e5803301f210da01dc14302560014003802d06aa03241b8839f0232004c05a81310b22161c17d806907ea0a440de8235067e128c2c08311061e061c104828b0b120c8401980a9084e02bc0eb402d828618cc2c28091046a185a013c64b0c3a007c329402581660824214824f041a09d2003c007028608b408981930b21001e002820b02860374116822906aa187c2b0804c800b001c1a3800500ae050c012400580ae00140a18121005a009a002c00500ae) (ReplayFast.packedGroup 3 0x34027824d051a08dc02e8429002d000e02b8001025a001401e811306f20904225800f032a050c28a85190022017435383410946129425386ad041e06dc026806900d6002c10d800305ea0ad402c8267081e104c2088081079a0a5c14d8285071e0a0c00d835b01e203cc10283e1058500460ca8209000a00f40128063049e065c214827306be0cf4010826d05be01ac005400f8ba603b42258241025a001401e8209032a003c02e80250542018c1278197085209cc027835f067a008413681ed05be1ab414382d2801f174c0ca80ed04820a34027825103c50006002803d02260de400881430a3214540608113032a)) (q (ReplayFast.packedGroup 2 0x7c096801f032a007c000801f0286001c2f6400380ae001400981950002020c082811f0ba600a402e86a709461ab40018084800b004c08281950286015c0008083023e00cc014805d0d4e128c35680ab0007003405140018352000400e800900fd00060018057000204b40898209032a00242e980ed0082) (ReplayFast.packedGroup 0 0x7c001818f0001000e2e9801f0006001400f805a800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11398 : (runProg 5 (evenMask 217) (s11398,get4 s11398 0) p11398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h64 h78 h84 h87 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s11398 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1421,(R u24 Z2847 24),(R (R Z5373 u84 84) u96 96)⟩,⟨(R Z349 u87 87),(R u43 Z1789 43),Z3599,Z6871⟩,⟨(R u30 Z688 30),Z2082,(R (R Z4128 u78 78) u84 84),(R u30 Z688 30)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u45 (R u43 Z2393 43) 45),(R Z4828 u96 96),(R u24 (R u23 Z1155 23) 24)⟩⟩,⟨⟨(R u1 Z42 1),Z1518,(R u124 Z2976 124),(R Z5641 u126 126)⟩,⟨Z478,Z1879,Z3756,(R Z7393 u16 16)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z2203,(R Z4192 u84 84),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1278,(R u113 Z2513 113),(R (R Z5017 u96 96) u120 120),Z1278⟩⟩,⟨⟨(R u65 Z128 65),Z1572,(R u109 Z3150 109),(R (R Z5764 u96 96) u120 120)⟩,⟨(R u43 Z519 43),Z1962,Z3829,(R u43 Z519 43)⟩,⟨(R (R Z984 u84 84) u87 87),(R u43 Z2243 43),Z4492,(R (R Z984 u84 84) u87 87)⟩,⟨(R u30 Z1326 30),(R u49 Z2576 49),(R (R Z5125 u78 78) u126 126),(R u30 Z1326 30)⟩⟩,⟨⟨Z247,(R u113 (R u65 Z1720 65) 113),Z3415,Z6614⟩,⟨Z612,(R Z2044 u111 111),Z4000,Z612⟩,⟨(R Z1094 u87 87),(R u109 Z2316 109),(R (R Z4584 u96 96) u126 126),(R Z1094 u87 87)⟩,⟨Z1381,Z2742,(R (R Z5168 u78 78) u120 120),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u124 Z1455 124),(R u49 Z2898 49),(R (R (R Z5378 u84 84) u96 96) u120 120)⟩,⟨Z392,(R u107 Z1818 107),Z3635,(R Z7037 u16 16)⟩,⟨(R Z747 u16 16),(R u45 (R u43 Z2103 43) 45),(R Z4148 u78 78),(R Z747 u16 16)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z2458 u16 16) u64 64),(R Z4861 u96 96),(R u24 (R u23 Z1205 23) 24)⟩⟩,⟨⟨(R u65 Z65 65),(R u30 Z1525 30),(R u124 Z2988 124),(R (R Z5668 u96 96) u120 120)⟩,⟨Z488,Z1890,Z3761,Z488⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2212 43),(R Z4216 u96 96),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1286,(R u49 Z2527 49),(R (R Z5073 u78 78) u84 84),Z1286⟩⟩,⟨⟨Z159,(R u23 Z1583 23),(R u30 Z3176 30),(R (R Z5772 u96 96) u126 126)⟩,⟨(R u107 Z545 107),Z1982,Z3845,(R u107 Z545 107)⟩,⟨(R u24 Z994 24),(R u43 Z2251 43),Z4524,(R u24 Z994 24)⟩,⟨Z1342,(R u113 Z2614 113),(R (R Z5144 u78 78) u120 120),Z1342⟩⟩,⟨⟨Z300,Z1754,Z3434,Z6758⟩,⟨Z617,Z2051,Z4020,Z617⟩,⟨(R u30 (R u24 Z1110 24) 30),(R (R u109 Z2328 109) u111 111),(R Z4668 u126 126),(R u30 (R u24 Z1110 24) 30)⟩,⟨Z1387,Z2760,(R (R Z5198 u84 84) u96 96),Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u30 Z1470 30),Z2952,(R (R (R Z5413 u84 84) u120 120) u126 126)⟩,⟨(R u65 Z437 65),Z1833,Z3680,Z7160⟩,⟨(R Z773 u111 111),(R u109 (R u107 Z2141 107) 109),(R Z4164 u78 78),(R Z773 u111 111)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R u49 Z2496 49),(R (R Z4866 u96 96) u126 126),(R u24 (R u23 Z1210 23) 24)⟩⟩,⟨⟨(R u65 Z69 65),(R u30 Z1532 30),(R u128 (R u124 Z3095 124) 128),(R (R Z5713 u96 96) u120 120)⟩,⟨Z500,(R u109 Z1925 109),Z3765,Z500⟩,⟨Z905,(R u43 Z2222 43),(R Z4240 u120 120),Z905⟩,⟨Z1304,(R u113 Z2549 113),(R (R Z5082 u78 78) u84 84),Z1304⟩⟩,⟨⟨Z176,(R u127 Z1611 127),Z3320,(R (R (R Z5781 u96 96) u112 112) u126 126)⟩,⟨(R u107 Z556 107),Z1995,Z3861,(R u107 Z556 107)⟩,⟨(R u24 Z1002 24),(R u124 (R u107 Z2276 107) 124),(R Z4554 u96 96),(R u24 Z1002 24)⟩,⟨Z1353,(R Z2650 u60 60),(R (R Z5151 u78 78) u96 96),Z1353⟩⟩,⟨⟨(R u23 Z320 23),Z1770,Z3464,Z6800⟩,⟨(R u45 Z631 45),Z2057,Z4056,(R u45 Z631 45)⟩,⟨(R (R Z1145 u88 88) u94 94),(R u45 Z2333 45),(R (R Z4715 u120 120) u126 126),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1408 u123 123),(R (R Z2784 u120 120) u126 126),(R Z5321 u84 84),(R Z1408 u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R Z1513 u94 94),(R Z2970 u60 60),(R Z5606 u126 126)⟩,⟨Z463,Z1862,Z3716,(R Z7371 u16 16)⟩,⟨Z808,Z2177,(R (R Z4175 u78 78) u120 120),Z808⟩,⟨(R u24 Z1220 24),(R u113 Z2508 113),(R (R Z4917 u78 78) u120 120),(R u24 Z1220 24)⟩⟩,⟨⟨(R u65 Z115 65),(R u30 Z1540 30),Z3105,(R Z5755 u96 96)⟩,⟨(R Z507 u78 78),Z1949,Z3813,(R Z507 u78 78)⟩,⟨(R Z932 u84 84),(R u107 Z2228 107),(R Z4292 u84 84),(R Z932 u84 84)⟩,⟨(R u30 Z1318 30),(R u113 Z2554 113),(R Z5116 u78 78),(R u30 Z1318 30)⟩⟩,⟨⟨(R Z188 u84 84),(R u24 Z1630 24),Z3325,Z6007⟩,⟨Z565,Z2021,Z3881,Z565⟩,⟨Z1076,(R u45 Z2301 45),(R (R Z4572 u96 96) u112 112),Z1076⟩,⟨Z1360,(R u49 Z2682 49),(R Z5158 u78 78),Z1360⟩⟩,⟨⟨Z335,Z1777,Z3560,Z6857⟩,⟨(R u109 Z659 109),Z2066,Z4100,(R u109 Z659 109)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u45 Z2337 45),(R Z4762 u78 78),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R Z1412 u123 123),(R u127 Z2827 127),(R Z5346 u84 84),(R Z1412 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1435 u60 60),(R u24 Z2853 24),(R (R Z5374 u84 84) u96 96)⟩,⟨Z353,(R u43 Z1792 43),Z3601,Z6872⟩,⟨(R Z693 u16 16),Z2088,(R Z4142 u78 78),(R Z693 u16 16)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u45 (R u43 Z2395 43) 45),(R Z4839 u96 96),(R u24 (R u23 Z1156 23) 24)⟩⟩,⟨⟨(R u1 Z43 1),(R u30 Z1520 30),Z2982,(R (R Z5648 u120 120) u126 126)⟩,⟨Z480,Z1884,Z3758,Z480⟩,⟨(R u49 (R u1 Z840 1) 49),Z2204,Z4206,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1279,(R u113 Z2515 113),(R (R Z5019 u96 96) u126 126),Z1279⟩⟩,⟨⟨(R u65 Z130 65),Z1575,(R u109 Z3151 109),(R (R Z5766 u96 96) u126 126)⟩,⟨(R u43 Z522 43),Z1964,Z3830,(R u43 Z522 43)⟩,⟨(R (R Z985 u84 84) u87 87),(R u43 Z2246 43),(R Z4514 u96 96),(R (R Z985 u84 84) u87 87)⟩,⟨Z1335,(R u113 Z2602 113),(R (R Z5128 u78 78) u96 96),Z1335⟩⟩,⟨⟨Z277,(R u113 (R u65 Z1723 65) 113),Z3417,Z6725⟩,⟨Z614,(R Z2046 u111 111),Z4004,Z614⟩,⟨Z1095,(R u109 Z2317 109),Z4600,Z1095⟩,⟨Z1382,Z2748,(R (R Z5174 u78 78) u120 120),Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1466,(R u49 Z2902 49),(R (R (R Z5380 u84 84) u96 96) u126 126)⟩,⟨(R u1 Z408 1),(R u107 Z1819 107),Z3637,(R Z7054 u16 16)⟩,⟨(R Z748 u16 16),(R u109 (R u107 Z2129 107) 109),(R (R Z4150 u78 78) u96 96),(R Z748 u16 16)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z2459 u16 16) u64 64),(R Z4862 u96 96),(R u24 (R u23 Z1206 23) 24)⟩⟩,⟨⟨(R u65 Z66 65),(R u30 Z1526 30),(R u43 Z3015 43),(R (R Z5670 u96 96) u126 126)⟩,⟨Z489,(R u45 Z1892 45),Z3762,Z489⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2213 43),Z4220,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1287,(R u49 Z2529 49),(R (R Z5075 u78 78) u84 84),Z1287⟩⟩,⟨⟨Z161,(R u23 Z1586 23),(R u128 (R u127 Z3246 127) 128),(R (R Z5775 u96 96) u120 120)⟩,⟨(R u107 Z547 107),Z1988,Z3847,(R u107 Z547 107)⟩,⟨(R u24 Z996 24),(R u107 Z2270 107),(R Z4540 u120 120),(R u24 Z996 24)⟩,⟨Z1343,(R u113 Z2617 113),(R (R Z5146 u78 78) u126 126),Z1343⟩⟩,⟨⟨(R u23 Z308 23),Z1755,Z3439,(R Z6764 u16 16)⟩,⟨Z618,Z2052,(R Z4036 u120 120),Z618⟩,⟨(R u30 Z1115 30),(R u45 Z2330 45),(R Z4680 u120 120),(R u30 Z1115 30)⟩,⟨Z1388,Z2770,(R Z5268 u96 96),Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u30 Z1471 30),Z2963,(R (R Z5469 u96 96) u120 120)⟩,⟨(R u65 Z440 65),Z1837,Z3684,(R Z7302 u16 16)⟩,⟨(R Z774 u111 111),Z2155,(R (R Z4172 u78 78) u112 112),(R Z774 u111 111)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R u49 Z2499 49),(R Z4892 u126 126),(R u24 (R u23 Z1211 23) 24)⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1535 30),(R u128 (R u124 Z3096 124) 128),(R (R Z5715 u96 96) u126 126)⟩,⟨Z501,(R u109 Z1931 109),Z3773,Z501⟩,⟨Z926,(R u43 Z2223 43),(R Z4248 u126 126),Z926⟩,⟨Z1306,(R u113 Z2551 113),(R (R (R Z5084 u78 78) u84 84) u120 120),Z1306⟩⟩,⟨⟨Z178,(R u127 Z1614 127),Z3322,(R (R (R Z5784 u96 96) u120 120) u126 126)⟩,⟨(R u107 Z557 107),Z2017,Z3866,(R u107 Z557 107)⟩,⟨Z1004,(R u107 Z2277 107),(R Z4556 u96 96),Z1004⟩,⟨(R Z1355 u94 94),(R u124 Z2662 124),(R (R (R Z5153 u78 78) u96 96) u120 120),(R Z1355 u94 94)⟩⟩,⟨⟨Z328,Z1772,Z3467,Z6812⟩,⟨(R u45 Z633 45),Z2058,Z4072,(R u45 Z633 45)⟩,⟨(R (R Z1147 u88 88) u94 94),(R u45 Z2334 45),(R (R Z4716 u120 120) u126 126),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1409 u123 123),(R (R Z2786 u120 120) u126 126),(R (R Z5323 u84 84) u120 120),(R Z1409 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1514 u94 94),Z2971,(R Z5608 u96 96)⟩,⟨Z471,Z1863,Z3733,(R Z7381 u16 16)⟩,⟨(R (R Z825 u78 78) u112 112),Z2178,(R (R Z4176 u78 78) u120 120),(R (R Z825 u78 78) u112 112)⟩,⟨(R u24 Z1221 24),(R u113 Z2509 113),(R (R Z4942 u84 84) u96 96),(R u24 Z1221 24)⟩⟩,⟨⟨(R u65 Z125 65),(R u30 Z1541 30),(R u127 (R u109 Z3143 109) 127),(R (R Z5756 u96 96) u112 112)⟩,⟨(R Z508 u78 78),Z1950,Z3814,(R Z508 u78 78)⟩,⟨(R Z933 u84 84),(R u107 Z2230 107),(R Z4476 u96 96),(R Z933 u84 84)⟩,⟨(R u30 Z1319 30),(R u113 Z2555 113),(R (R Z5117 u78 78) u96 96),(R u30 Z1319 30)⟩⟩,⟨⟨Z189,(R u30 (R u24 Z1636 24) 30),Z3326,Z6210⟩,⟨(R Z587 u16 16),Z2032,Z3976,(R Z587 u16 16)⟩,⟨Z1077,(R u45 Z2310 45),(R (R Z4574 u96 96) u120 120),Z1077⟩,⟨Z1362,(R u113 Z2708 113),(R (R Z5160 u78 78) u112 112),Z1362⟩⟩,⟨⟨Z341,Z1780,Z3572,Z6863⟩,⟨(R u109 Z660 109),Z2067,(R Z4108 u120 120),(R u109 Z660 109)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R u45 Z2339 45),(R (R Z4764 u78 78) u120 120),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z1413,(R u127 Z2830 127),(R (R Z5348 u84 84) u120 120),Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1442,(R Z2861 u64 64),(R (R Z5376 u84 84) u96 96)⟩,⟨Z381,(R u43 Z1793 43),Z3602,(R Z6930 u16 16)⟩,⟨Z724,(R (R Z2099 u112 112) u120 120),(R Z4144 u78 78),Z724⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z2456 u64 64),(R Z4849 u96 96),(R u24 (R u23 Z1157 23) 24)⟩⟩,⟨⟨(R u1 Z45 1),(R u30 Z1522 30),(R u124 Z2986 124),(R Z5663 u96 96)⟩,⟨Z484,Z1885,Z3759,Z484⟩,⟨(R u49 (R u1 Z850 1) 49),Z2205,Z4208,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1281,(R u113 Z2516 113),(R Z5064 u78 78),Z1281⟩⟩,⟨⟨Z141,Z1578,(R u30 Z3165 30),(R (R Z5769 u96 96) u112 112)⟩,⟨(R u43 Z531 43),Z1966,Z3831,(R u43 Z531 43)⟩,⟨(R Z986 u84 84),(R u43 Z2247 43),(R Z4516 u96 96),(R Z986 u84 84)⟩,⟨Z1336,(R u113 Z2605 113),(R (R Z5134 u78 78) u120 120),Z1336⟩⟩,⟨⟨Z286,Z1731,Z3418,Z6742⟩,⟨Z615,(R Z2047 u111 111),Z4008,Z615⟩,⟨(R u30 (R u24 Z1106 24) 30),(R u109 Z2326 109),(R Z4608 u120 120),(R u30 (R u24 Z1106 24) 30)⟩,⟨Z1384,Z2756,(R (R Z5179 u78 78) u120 120),Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u30 Z1467 30),(R Z2942 u123 123),(R (R Z5406 u84 84) u126 126)⟩,⟨(R u1 Z411 1),(R u107 Z1828 107),Z3654,(R Z7064 u16 16)⟩,⟨(R Z749 u16 16),(R u109 (R u107 Z2139 107) 109),(R (R Z4152 u78 78) u96 96),(R Z749 u16 16)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z2460 u16 16) u64 64),(R (R Z4863 u96 96) u112 112),(R u24 (R u23 Z1208 23) 24)⟩⟩,⟨⟨(R u65 Z67 65),(R u30 Z1529 30),(R u128 (R u124 Z3089 124) 128),(R (R Z5703 u120 120) u126 126)⟩,⟨Z495,(R u109 Z1918 109),Z3763,Z495⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2214 43),Z4224,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1293,(R u49 Z2530 49),(R (R Z5076 u78 78) u84 84),Z1293⟩⟩,⟨⟨Z172,(R u23 Z1589 23),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R Z5777 u96 96) u126 126)⟩,⟨(R u107 Z548 107),Z1991,Z3848,(R u107 Z548 107)⟩,⟨(R u24 Z1000 24),(R u124 (R u107 Z2271 107) 124),(R Z4546 u126 126),(R u24 Z1000 24)⟩,⟨Z1347,Z2628,(R (R Z5148 u78 78) u96 96),Z1347⟩⟩,⟨⟨Z309,Z1756,Z3452,(R Z6774 u16 16)⟩,⟨(R u45 Z622 45),Z2054,(R Z4044 u126 126),(R u45 Z622 45)⟩,⟨Z1127,(R u45 Z2331 45),(R (R Z4704 u112 112) u126 126),Z1127⟩,⟨Z1397,Z2779,(R (R Z5273 u96 96) u120 120),Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u30 Z1473 30),Z2965,(R (R Z5504 u120 120) u126 126)⟩,⟨Z455,Z1853,Z3688,(R Z7303 u16 16)⟩,⟨(R Z775 u111 111),Z2175,(R (R Z4173 u78 78) u120 120),(R Z775 u111 111)⟩,⟨(R u24 Z1218 24),(R u49 Z2505 49),(R (R Z4894 u112 112) u120 120),(R u24 Z1218 24)⟩⟩,⟨⟨Z87,(R u30 Z1538 30),(R u128 (R u124 Z3097 124) 128),(R Z5753 u96 96)⟩,⟨Z505,Z1943,Z3794,Z505⟩,⟨Z927,(R u43 Z2224 43),(R (R Z4274 u84 84) u96 96),Z927⟩,⟨Z1307,(R u113 Z2552 113),(R Z5094 u78 78),Z1307⟩⟩,⟨⟨Z182,(R u127 Z1617 127),Z3323,Z6005⟩,⟨(R u107 Z558 107),Z2018,Z3868,(R u107 Z558 107)⟩,⟨(R u24 Z1007 24),(R u124 (R u107 Z2278 107) 124),(R Z4560 u96 96),(R u24 Z1007 24)⟩,⟨(R Z1356 u94 94),(R (R Z2677 u84 84) u120 120),(R (R (R Z5155 u78 78) u96 96) u126 126),(R Z1356 u94 94)⟩⟩,⟨⟨Z330,Z1774,Z3489,Z6833⟩,⟨(R u45 Z634 45),Z2060,Z4076,(R u45 Z634 45)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u45 Z2335 45),(R (R Z4758 u78 78) u96 96),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R Z1410 u123 123),Z2787,(R (R Z5325 u84 84) u126 126),(R Z1410 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1515 u94 94),(R Z2972 u60 60),(R (R Z5613 u96 96) u120 120)⟩,⟨Z472,Z1875,Z3735,(R Z7384 u16 16)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z2201,(R (R Z4182 u78 78) u126 126),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1254,(R u113 Z2511 113),(R Z5002 u96 96),Z1254⟩⟩,⟨⟨(R u65 Z126 65),(R u30 Z1544 30),(R u127 (R u109 Z3145 109) 127),(R (R Z5757 u96 96) u120 120)⟩,⟨(R Z511 u78 78),Z1953,Z3823,(R Z511 u78 78)⟩,⟨(R u23 Z941 23),(R u107 Z2239 107),Z4480,(R u23 Z941 23)⟩,⟨(R u30 Z1320 30),(R u113 Z2557 113),(R Z5119 u78 78),(R u30 Z1320 30)⟩⟩,⟨⟨(R u65 Z232 65),(R u49 (R u1 Z1688 1) 49),Z3339,(R Z6277 u16 16)⟩,⟨(R Z588 u16 16),Z2041,(R Z3980 u78 78),(R Z588 u16 16)⟩,⟨(R Z1089 u87 87),(R u45 Z2312 45),(R (R Z4576 u96 96) u120 120),(R Z1089 u87 87)⟩,⟨Z1364,(R u113 Z2714 113),(R (R Z5161 u78 78) u120 120),Z1364⟩⟩,⟨⟨Z344,Z1782,Z3582,Z6869⟩,⟨(R u109 Z663 109),Z2069,(R Z4124 u78 78),(R u109 Z663 109)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R u109 Z2360 109),(R (R Z4789 u84 84) u96 96),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z1416,(R (R Z2836 u87 87) u120 120),(R (R Z5353 u84 84) u96 96),Z1416⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z1443 124),Z2893,(R (R (R Z5377 u84 84) u96 96) u112 112)⟩,⟨Z388,(R u107 Z1815 107),Z3620,Z6942⟩,⟨(R Z746 u16 16),(R (R Z2100 u112 112) u120 120),(R Z4146 u78 78),(R Z746 u16 16)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z2457 u16 16),(R Z4859 u96 96),(R u24 (R u23 Z1158 23) 24)⟩⟩,⟨⟨(R u65 Z63 65),(R u30 Z1523 30),(R u124 Z2987 124),(R Z5664 u96 96)⟩,⟨Z485,Z1887,Z3760,Z485⟩,⟨(R u113 (R u65 Z866 65) 113),Z2206,Z4212,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1284,(R u113 Z2521 113),(R (R Z5069 u78 78) u120 120),Z1284⟩⟩,⟨⟨Z158,(R u23 Z1580 23),(R u30 Z3167 30),(R (R Z5770 u96 96) u120 120)⟩,⟨(R u107 Z542 107),Z1969,Z3842,(R u107 Z542 107)⟩,⟨(R Z988 u87 87),(R u43 Z2249 43),Z4520,(R Z988 u87 87)⟩,⟨Z1341,(R u113 Z2613 113),(R (R Z5138 u78 78) u96 96),Z1341⟩⟩,⟨⟨Z289,Z1742,Z3432,(R Z6748 u16 16)⟩,⟨Z616,Z2049,(R Z4012 u96 96),Z616⟩,⟨(R u30 (R u24 Z1109 24) 30),(R u109 Z2327 109),(R Z4636 u120 120),(R u30 (R u24 Z1109 24) 30)⟩,⟨Z1385,Z2759,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u30 Z1468 30),Z2946,(R (R (R Z5408 u84 84) u112 112) u120 120)⟩,⟨(R u1 Z414 1),(R u107 Z1830 107),Z3672,Z7159⟩,⟨(R Z772 u111 111),(R u109 (R u107 Z2140 107) 109),(R Z4156 u78 78),(R Z772 u111 111)⟩,⟨(R u24 (R u23 Z1209 23) 24),(R u49 Z2492 49),(R (R Z4864 u96 96) u120 120),(R u24 (R u23 Z1209 23) 24)⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1531 30),(R u128 (R u124 Z3091 124) 128),(R Z5708 u96 96)⟩,⟨Z499,(R u109 Z1924 109),Z3764,Z499⟩,⟨Z904,(R u43 Z2217 43),Z4232,Z904⟩,⟨Z1301,(R u49 Z2531 49),(R (R (R Z5078 u78 78) u84 84) u96 96),Z1301⟩⟩,⟨⟨Z174,Z1610,Z3318,(R (R (R Z5779 u96 96) u112 112) u120 120)⟩,⟨(R u107 Z551 107),Z1992,Z3854,(R u107 Z551 107)⟩,⟨(R u24 Z1001 24),(R u107 Z2272 107),(R Z4548 u126 126),(R u24 Z1001 24)⟩,⟨Z1348,Z2647,(R (R Z5150 u78 78) u96 96),Z1348⟩⟩,⟨⟨(R u23 Z310 23),Z1768,Z3460,Z6787⟩,⟨(R u45 Z628 45),Z2055,(R Z4052 u78 78),(R u45 Z628 45)⟩,⟨Z1128,(R u45 Z2332 45),(R (R Z4713 u120 120) u126 126),Z1128⟩,⟨Z1403,(R (R Z2781 u120 120) u126 126),(R (R Z5317 u84 84) u96 96),Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1503,(R Z2968 u60 60),(R Z5598 u96 96)⟩,⟨Z459,Z1858,Z3708,(R Z7314 u16 16)⟩,⟨(R Z776 u111 111),Z2176,(R (R Z4174 u78 78) u120 120),(R Z776 u111 111)⟩,⟨(R u24 Z1219 24),(R u113 Z2507 113),(R (R Z4911 u78 78) u96 96),(R u24 Z1219 24)⟩⟩,⟨⟨(R u1 Z89 1),(R u30 Z1539 30),(R u124 (R Z3102 u123 123) 124),(R Z5754 u96 96)⟩,⟨(R Z506 u78 78),Z1946,Z3810,(R Z506 u78 78)⟩,⟨(R Z931 u84 84),(R u43 Z2225 43),(R (R Z4276 u84 84) u96 96),(R Z931 u84 84)⟩,⟨(R u30 Z1314 30),(R u113 Z2553 113),(R (R Z5098 u78 78) u120 120),(R u30 Z1314 30)⟩⟩,⟨⟨Z185,(R u30 (R u24 Z1627 24) 30),Z3324,Z6006⟩,⟨Z559,Z2020,Z3875,Z559⟩,⟨(R u24 Z1008 24),(R u45 Z2299 45),(R Z4564 u96 96),(R u24 Z1008 24)⟩,⟨(R Z1359 u94 94),Z2681,(R Z5157 u78 78),(R Z1359 u94 94)⟩⟩,⟨⟨Z333,Z1775,Z3553,Z6842⟩,⟨(R u109 Z657 109),Z2063,(R Z4084 u96 96),(R u109 Z657 109)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u45 Z2336 45),(R Z4759 u78 78),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R Z1411 u123 123),(R u23 Z2797 23),(R (R Z5342 u84 84) u96 96),(R Z1411 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1516 u94 94),(R u124 Z2975 124),(R (R Z5615 u96 96) u126 126)⟩,⟨Z475,Z1876,Z3741,(R Z7386 u16 16)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z2202,(R (R Z4184 u78 78) u126 126),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1275,(R u113 Z2512 113),(R Z5012 u96 96),Z1275⟩⟩,⟨⟨(R u65 Z127 65),(R u30 Z1545 30),(R u127 (R u109 Z3147 109) 127),(R (R Z5759 u96 96) u126 126)⟩,⟨Z512,Z1961,Z3826,Z512⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R u107 Z2241 107) u111 111) u123 123),Z4484,(R (R Z983 u84 84) u87 87)⟩,⟨(R u30 Z1325 30),(R u113 Z2558 113),(R (R Z5123 u78 78) u120 120),(R u30 Z1325 30)⟩⟩,⟨⟨Z244,(R u113 (R u65 Z1714 65) 113),Z3412,(R Z6285 u16 16)⟩,⟨(R Z590 u16 16),(R Z2043 u111 111),Z3984,(R Z590 u16 16)⟩,⟨(R Z1091 u87 87),(R u109 Z2315 109),(R (R Z4582 u96 96) u126 126),(R Z1091 u87 87)⟩,⟨Z1365,(R u113 Z2720 113),(R (R Z5163 u78 78) u126 126),Z1365⟩⟩,⟨⟨Z348,Z1784,Z3598,Z6870⟩,⟨(R u109 Z664 109),Z2079,(R (R Z4126 u78 78) u84 84),(R u109 Z664 109)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R u45 (R u43 Z2383 43) 45),(R (R Z4794 u84 84) u112 112),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z1419,(R u24 Z2844 24),(R (R Z5363 u84 84) u96 96),Z1419⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11398 ok11398)
