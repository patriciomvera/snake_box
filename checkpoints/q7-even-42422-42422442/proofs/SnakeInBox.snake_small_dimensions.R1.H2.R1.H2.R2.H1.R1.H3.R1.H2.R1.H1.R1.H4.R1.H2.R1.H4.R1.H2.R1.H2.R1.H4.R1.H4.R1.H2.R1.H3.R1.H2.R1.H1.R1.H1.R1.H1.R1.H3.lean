import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8120967233) (lf 90117) (lf 90117)) (node (lf 999886538786652302) (lf 11543904272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1531963) (lf 13423181896) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 1071979318672736304) (lf 614427) (lf 614427))) (node (node (lf 92919001325703) (lf 3424567) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241189) (lf 123155503644696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581216) (lf 102266795671606) (lf 1581216) (lf 1581216)) (node (lf 1892547) (lf 6493920523659648335884) (lf 1892547) (lf 1892547))) (node (node (lf 6420178585566483398790) (lf 3162479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 7822176178857304195102) (lf 26941189316623) (lf 26941189316623)) (node (lf 8634004080183119200394) (lf 13691224140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449960491)) (node (node (lf 954846693886673028) (lf 12215148598) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213631667) (lf 9371765736944066543656) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 1004393985898496014) (lf 1745107) (lf 1745107)) (lf 1117027414004367540))) (node (node (node (lf 1597579) (lf 3375377) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 837748703850086416) (lf 303139) (lf 303139)) (node (lf 1126002723126591642) (lf 7600878309163263246382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956932425629850) (lf 129757338239038) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3178821) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 92367298560028) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 12214829110) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 747675607630135310) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035244958226898321416) (lf 3359103) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 91277957943850287122169870) (lf 98966650126366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 136354475212896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029)) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 64325255864357) (lf 7527172394363048755240) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 122606553661476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2039929))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 711652312329994264) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 9371810776238875213870) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 7674485120582419595272) (lf 794719) (lf 794719))) (node (node (lf 42333143965709) (lf 3408207) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218878664843) (lf 12080021532) (lf 96218878664843) (lf 96218878664843)) (node (lf 8486430125394151096454) (lf 139650460008506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1071984265401319528) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 107212585271320) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416622121) (lf 113260301500446) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405532717199) (lf 1004396184519131144) (lf 131405532717199) (lf 131405532717199)) (lf 140203773255855)) (node (node (lf 972865490711134356) (lf 1015843) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93696104703966975552176150) (lf 9150593959243499175976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827015) (lf 122606552858660) (lf 1827015) (lf 1827015)) (lf 8523833451))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216607263) (lf 7527109350565335220276) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976446263456) (lf 74770951897096) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 43433863553039) (lf 3375457) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390243469) (lf 14227767324) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 12885917760) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1044928579018096682) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29139004497941) (lf 1008913530189774888) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 11544100904) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 1004392886252634124) (lf 53331750363153) (lf 53331750363153)) (lf 68727597867093)) (node (node (lf 15944730714125) (lf 86871082516496) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023607) (lf 954862088592457780) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 122606955462698) (lf 5973286937) (lf 5973286937)) (lf 69826975227967)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 106113677910161) (lf 95667175669776) (lf 106113677910161) (lf 106113677910161)) (node (lf 8254906427) (lf 14228488276) (lf 8254906427) (lf 8254906427)) (node (lf 1810643) (lf 1004410480989077554) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325701) (lf 3227961) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 1116976278794076184) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 87970325970956) (lf 1990851) (lf 1990851))) (node (node (lf 7600842271574581174406) (lf 3482023) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026184060943) (lf 9371702681051725103134) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 116562057658446) (lf 59928820162629) (lf 59928820162629)) (lf 15906726091)) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8264979106917989695528) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 116008006696974) (lf 1744981) (lf 1744981)) (lf 8121147447))) (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 927820696397660176) (lf 1351843) (lf 1351843)) (node (lf 8389091381) (lf 7084387489496965791790) (lf 8389091381) (lf 8389091381)) (node (lf 6510321693) (lf 1099000917779185732) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885902347) (lf 3293509) (lf 2885902347) (lf 2885902347)) (node (lf 792726454291169416) (lf 112161729380380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 125907840311429) (lf 105565599039546) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 81368021663764) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605734408) (lf 3539327) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131403519221931) (lf 100066161770526) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854107422429315212) (lf 1144037459111149664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307833036972)) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 134702322573461) (lf 9150485872852442087464) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 122607493185586) (lf 729111) (lf 729111)) (lf 66528306077753))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 92369177608216) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356146207) (lf 927837189072076846) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843423) (lf 87970057535496) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167055019) (lf 1144014369366392860) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 918839885421969472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 801730897383931940) (lf 15638257863) (lf 15638257863))) (node (node (lf 114909770817673) (lf 107215269134364) (lf 114909770817673) (lf 114909770817673)) (node (lf 1369129474381430824) (lf 123155906297886) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8781650092566125265038) (lf 122604673810440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696787118)) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 100617260679318) (lf 11275305000) (lf 100617260679318) (lf 100617260679318)) (node (lf 1630359) (lf 1062972118612672548) (lf 1630359) (lf 1630359)) (lf 17114816699))) (node (node (node (lf 13356032135) (lf 3309867) (lf 13356032135) (lf 13356032135)) (node (lf 100616656707719) (lf 100065759117336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 864790092823658548) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1071931485487300616) (lf 827427) (lf 827427))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 792728653582860428) (lf 1117015860944044060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560226109437932765320) (lf 8265069196502723313736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 1044942872669356088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 98967589773364) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912512144) (lf 7600842277067709333544) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912858284177) (lf 1004400582834143244) (lf 114912858284177) (lf 114912858284177)) (lf 112434676557187077582389300)) (node (node (lf 1302559) (lf 6715371526736136437776) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 837769597792239670) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711885013) (lf 1044957720505810986) (lf 16711885013) (lf 16711885013)) (lf 140204511707358)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 98965710602256) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638576115755) (lf 1409148) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 127558314950712) (lf 1827019) (lf 1827019))) (node (node (lf 110511187435657) (lf 3244349) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 1116979577059786780) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1071944681640542220) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854093) (lf 3228021) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770743823) (lf 11544018974) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344237589254090412032012) (lf 13825441870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943787)) (node (node (lf 3691192343) (lf 12483584058) (lf 3691192343) (lf 3691192343)) (node (lf 3557187621) (lf 7379562412976084877352) (lf 3557187621) (lf 3557187621)) (node (lf 102762089264516544363790356) (lf 1062972117136277518) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9664692240) (lf 1351717) (lf 1351717)) (node (lf 8389042205) (lf 837765196524503086) (lf 8389042205) (lf 8389042205)) (node (lf 8389369933) (lf 1071984269629177960) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 1044931881915941000) (lf 927837185984806940) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8412670170696942895236) (lf 918836586887086138) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 792724804620124198) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 878307490117713936) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 8264979101420431556638) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 1144050653250683000) (lf 61028331806735) (lf 61028331806735)) (lf 69826438291535)) (node (node (lf 10330573011789929414664) (lf 112163273277516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134152566751380) (lf 9371864816135868874792) (lf 134152566751380) (lf 134152566751380)) (node (lf 103367511432038938879508502) (lf 127558315409512) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531563521933528))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 837764098891923480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148511) (lf 9371954891426951331886) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401546) (lf 3539285) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633913990596238000266) (lf 1008911876090232860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 9371873836529263165504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 1044925280483262500) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 10939760668) (lf 3422724115) (lf 3422724115)) (node (lf 97318524526761) (lf 139648580960286) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412365) (lf 1004417075240370184) (lf 53331750412365) (lf 53331750412365)) (lf 7852679219)) (node (node (lf 3959660571) (lf 83572547584016) (lf 3959660571) (lf 3959660571)) (node (lf 135252212498582) (lf 810743601981456430) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510288981) (lf 122606687027238) (lf 6510288981) (lf 6510288981)) (lf 1024117))) (node (node (node (lf 22541666230281) (lf 3244337) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 102264782405656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356228145) (lf 123157382692916) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938927759) (lf 3228009) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062944631225090188) (lf 17046683676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (lf 1117020816129425576)) (node (node (lf 83418980840616371656237060) (lf 878307492130979886) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 92487031301390908245950482) (lf 98967321215016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085524113) (lf 1004410478438940684) (lf 123709085524113) (lf 123709085524113)) (lf 136905641320629)) (node (node (lf 10551960982613777367054) (lf 7600815242275805528080) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524816023593) (lf 12215222326) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272217) (lf 1004400585250062384) (lf 15101272217) (lf 15101272217)) (lf 8523849825)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 9150404794865009737744) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 137451504287914) (lf 810743598760230958) (lf 137451504287914) (lf 137451504287914)) (node (lf 1728667) (lf 122608700391486) (lf 1728667) (lf 1728667))) (node (node (lf 7379382255801213173892) (lf 3244351) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 864783491727163420) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 954863184882860086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 747685508603494414) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123585063) (lf 8264925058224903012382) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323589) (lf 14228095060) (lf 130306155323589) (lf 130306155323589)) (lf 1639378441399517284)) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 3825639461) (lf 105564391079976) (lf 3825639461) (lf 3825639461)) (node (lf 134704470204565) (lf 122605479116820) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975))) (node (node (node (lf 4630814725) (lf 3391773) (lf 4630814725) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 810731499300290584) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1423205656265392156) (lf 7600923345159537033262) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 1144009971319816220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893181639) (lf 116560715481146) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 107762877497400) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817679) (lf 878307490654584856) (lf 114909770817679) (lf 114909770817679)) (node (lf 792729753094504590) (lf 8265006123018195828766) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100949364644900102929465358) (lf 1004384089891045384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485263)) (node (node (lf 10330573028832560971784) (lf 15033983072) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772796967) (lf 9371873823335123632168) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 1004393987374891044) (lf 1777815) (lf 1777815)) (lf 136905708339416))) (node (node (node (lf 4764852231) (lf 3162407) (lf 4764852231) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 7084333434206809341976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705567) (lf 1116988373421981742) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 7674611221371986198536) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43431850270731) (lf 3391835) (lf 43431850270731) (lf 43431850270731)) (node (lf 130304007577771) (lf 1144019866924613660) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 9150593972437638709312) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1098969576328593446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 878294296917508126) (lf 12013707411) (lf 12013707411)) (node (lf 97318524493969) (lf 819749701456150568) (lf 97318524493969) (lf 97318524493969)) (node (lf 53331750412305) (lf 1099000913752653832) (lf 53331750412305) (lf 53331750412305)) (lf 16577880243)) (node (node (lf 12550660251) (lf 9663905808) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 11678351406) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1062972118746890278) (lf 6510288969) (lf 6510288969)) (lf 8523833455))) (node (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 9150449835259330035736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 532537) (lf 9372062981116543303732) (lf 532537) (lf 532537)) (node (lf 1876163) (lf 9002947931467330224136) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3195245) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994347) (lf 6862945487022662680606) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893214411) (lf 1144024264971616328) (lf 13893214411) (lf 13893214411)) (lf 1925227)) (node (node (lf 117108257235077) (lf 878304194132918326) (lf 117108257235077) (lf 117108257235077)) (node (lf 133602945179827) (lf 7600878305864728363048) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322190992) (lf 1071979316256817164) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905641074869)) (node (node (lf 8191075032088930599054) (lf 9150341744470226436112) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94300641436780481776877608) (lf 1116994973712973882) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 761931) (lf 1004410480854859824) (lf 761931) (lf 761931)) (lf 8523620417))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 6641611572038928285712) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341811) (lf 13691617356) (lf 4228341811) (lf 4228341811)) (node (lf 1007643) (lf 1099000916437008432) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061863) (lf 136349643374616) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953452704) (lf 9150422830154240180278) (lf 12953452704) (lf 12953452704)) (node (lf 1990891) (lf 7674512144379207122956) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3211631) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 8264898036627138740254) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (lf 7181262891)) (node (node (lf 954862087250813074) (lf 12214362166) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8929043885775664726162) (lf 7084387486198430908456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 1004396184921784334) (lf 1728707) (lf 1728707)) (lf 1103514964915290292))) (node (node (node (lf 1335443) (lf 3408145) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 9371783738148436525072) (lf 319523) (lf 319523)) (node (lf 4362559517) (lf 100067235512366) (lf 4362559517) (lf 4362559517)) (node (lf 6510321749) (lf 130856849883198) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 128104984289447) (lf 1144006672784883740) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111478853765) (lf 139650191573046) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1071934784022233102) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389073414974177288) (lf 3383707) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 91277957943850287122137102) (lf 6863008537417445982238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 15033401440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307497500845)) (node (node (lf 12282224791) (lf 107215269625920) (lf 12282224791) (lf 12282224791)) (node (lf 7852171301) (lf 7600959370658021179432) (lf 7852171301) (lf 7852171301)) (node (lf 9003002017000365523092) (lf 122606687879206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528440295481))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 6715371531134182948888) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356211759) (lf 918829989817319470) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 666607515399782408) (lf 778319) (lf 778319))) (node (node (lf 9887797112474035109892) (lf 3440975) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 129204361732267) (lf 98964368424988) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1099005863165591656) (lf 6912794663) (lf 6912794663))) (node (node (lf 97317584773261) (lf 98966985670684) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941189333009) (lf 9371873817837565493278) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405532684431) (lf 1004399483054063624) (lf 131405532684431) (lf 131405532684431)) (lf 1144045712696983758)) (node (node (lf 972861642219094152) (lf 1335420) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407757334) (lf 1008898683830009896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 1004410480049553444) (lf 2023647) (lf 2023647)) (lf 8523833403))) (node (node (node (lf 11208351879) (lf 3195179) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 810731504132325400) (lf 100617059377319) (lf 100617059377319)) (node (lf 96114251527134608856891438) (lf 102266661453876) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 843877) (lf 936823494652919816) (lf 843877) (lf 843877))) (node (node (lf 43432789794827) (lf 3408225) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304007577765) (lf 1117009263874179100) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 139650862661696) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 96761184452656) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751733905) (lf 6715398561528040243240) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858317001) (lf 1004393985764278284) (lf 114912858317001) (lf 114912858317001)) (lf 68727597867061)) (node (node (lf 1946378261) (lf 711647914283483152) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 12081004596) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 122606955511850) (lf 8120901657) (lf 8120901657)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 783705508321542160) (lf 123705863954577) (lf 123705863954577)) (node (lf 3959840811) (lf 116559776284756) (lf 3959840811) (lf 3959840811)) (node (lf 1810635) (lf 14965784632) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3277113) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061861) (lf 1143997876692549656) (lf 31339370061861) (lf 31339370061861)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 882793497290637324) (lf 1990819) (lf 1990819))) (node (node (lf 7600842271574514024582) (lf 3424627) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770743847) (lf 783720903766032414) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 9150539936938691559502) (lf 44535388872717) (lf 44535388872717)) (lf 15906726059)) (node (node (lf 1677910035) (lf 918841538850160698) (lf 1677910035) (lf 1677910035)) (node (lf 3825639475) (lf 102265856147496) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045589) (lf 122605076463630) (lf 64327672045589) (lf 64327672045589)) (lf 8523800631))) (node (node (node (lf 1409359877) (lf 3227925) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 8389091357) (lf 7600896323561772761134) (lf 8389091357) (lf 8389091357)) (node (lf 6241820749) (lf 1044957723055947856) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033517067) (lf 3342661) (lf 5033517067) (lf 5033517067)) (node (lf 1044931881915957412) (lf 1409052) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412670172896167502018) (lf 864793391358541882) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1098959680723943444) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 756683904920084496) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 819742001921966110) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 16644014200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130307430383788)) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 112161460944936) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 14966587448) (lf 680007) (lf 680007)) (lf 8121032761))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 9150341748868272947224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956079) (lf 9371873826633658515502) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 936836692550746120) (lf 1827023) (lf 1827023))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 864793387331960860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 9002812838871671652388) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844690577) (lf 1335324) (lf 114910844690577) (lf 114910844690577)) (node (lf 1369121227842846736) (lf 1008893186271871006) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781650092016033906830) (lf 936823494854443016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144045712428351662)) (node (node (lf 2080612379) (lf 17047249022) (lf 2080612379) (lf 2080612379)) (node (lf 135252212596902) (lf 139649252048936) (lf 135252212596902) (lf 135252212596902)) (node (lf 2023575) (lf 1071979317867429924) (lf 2023575) (lf 2023575)) (lf 16846315707))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 9150404799263056248856) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592313) (lf 116560312827956) (lf 4362592313) (lf 4362592313)) (node (lf 876647) (lf 1098953083654176776) (lf 876647) (lf 876647))) (node (node (lf 87420906365067) (lf 3162467) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062946280693907620) (lf 123153624596508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 116561655005256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 1062977062656868408) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83417800140907063963435012) (lf 107214867365946) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 8264925063722461151272) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 122604942196748) (lf 123709085573265) (lf 123709085573265)) (lf 112434676543674628493180980)) (node (node (lf 10551960965571011592206) (lf 6862945479326081286160) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339638497305) (lf 864791195556511798) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 1062972119015325738) (lf 14564368537) (lf 14564368537)) (lf 140204243271902)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 810727106085814288) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816351084699) (lf 17047060606) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 129757338239032) (lf 2056415) (lf 2056415))) (node (node (lf 110512261177481) (lf 3277117) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999397) (lf 1144001175226662940) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 113261912113206) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1098966279404814348) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585067) (lf 6715398556030482104350) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827885064449117683724) (lf 139651802185806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16846250155)) (node (node (lf 3691241495) (lf 13087752250) (lf 3691241495) (lf 3691241495)) (node (lf 3557187605) (lf 7527136365566029725736) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726248130400632852) (lf 1071979316391034894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743))) (node (node (node (lf 4630618117) (lf 3473689) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 139647641436176) (lf 55528894308389) (lf 55528894308389)) (node (lf 1423172670513905692) (lf 9371783754641110941742) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6241755165) (lf 1099005867393450088) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624254603) (lf 3457353) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 11677319196) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 8265069188806141919290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 91270202982438) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417992841) (lf 900827137522073616) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403384971431) (lf 102265185058846) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 122607358337072) (lf 61028197556239) (lf 61028197556239)) (lf 69826438094895)) (node (node (lf 10330573028832560988180) (lf 13826023502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134152566636692) (lf 8265069178910537269288) (lf 134152566636692) (lf 134152566636692)) (node (lf 1827033) (lf 129757338665068) (lf 1827033) (lf 1827033)) (lf 136905708437736))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 864785696656195608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 136351119769646) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 747672308692598792) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8633913991695749628042) (lf 12885426204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877768) (lf 116561118134336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 8781442903887011250214) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422773267) (lf 13087244316) (lf 3422773267) (lf 3422773267)) (node (lf 106114751783085) (lf 1144001175227432990) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523155985) (lf 1044957718224109576) (lf 44535523155985) (lf 44535523155985)) (lf 111830139851395719213236274)) (node (node (lf 3959676955) (lf 756683904920027152) (lf 3959676955) (lf 3959676955)) (node (lf 1107986125593821334) (lf 819750801236213806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 122606687076390) (lf 5973385289) (lf 5973385289)) (lf 1024109))) (node (node (node (lf 40133852274697) (lf 3260721) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 9150422813661565763608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592313) (lf 136351522422836) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3260777) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062946280693858444) (lf 136347764326428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302231115) (lf 136352864600136) (lf 5302231115) (lf 5302231115)) (lf 1049465172316979368)) (node (node (lf 99516071190675) (lf 1008913530592428078) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031319405306755432466) (lf 6863008542915004121128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322191048) (lf 1004417075508805644) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 134706483601589)) (node (node (lf 86441664369572064459407374) (lf 7822176171160722800656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524816023577) (lf 864793394579767354) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885001) (lf 122607358115888) (lf 16711885001) (lf 16711885001)) (lf 8523849793)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 819734305340571664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 137451504287898) (lf 9371756733043346669614) (lf 137451504287898) (lf 137451504287898)) (node (lf 2056395) (lf 122609505796158) (lf 2056395) (lf 2056395))) (node (node (lf 7379454313395251101828) (lf 3277119) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 1008898681950502940) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 123157516910646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 792721504877281294) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3187075) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 139652204838996) (lf 114912724033677) (lf 114912724033677)) (lf 1639370194860933196)) (node (node (lf 12282175639) (lf 954870336271843392) (lf 12282175639) (lf 12282175639)) (node (lf 3825639445) (lf 9150449844055423057960) (lf 3825639445) (lf 3825639445)) (node (lf 9003002018649834406084) (lf 1004410478975811604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783927))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 10200776728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356244535) (lf 8265006131814288850990) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3440973) (lf 1155085) (lf 1155085)) (node (lf 10994736881380117200906) (lf 837768490630152220) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503794375) (lf 123157785346106) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 127554087092280) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559503) (lf 900827138058944536) (lf 114910844559503) (lf 114910844559503)) (node (lf 1071953480082866342) (lf 105563719991326) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 100949364644900102929432590) (lf 122606285029384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773485231)) (node (node (lf 88520954929301) (lf 123158389555296) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638441930791) (lf 954855488301465640) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 1004396186398179364) (lf 1728711) (lf 1728711)) (lf 136905574121688))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952419553314) (lf 95667712540696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638307647519) (lf 1144009971320455214) (lf 34638307647519) (lf 34638307647519)) (node (lf 8302034753247350751392) (lf 792708304966385672) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43431850270727) (lf 3440987) (lf 43431850270727) (lf 43431850270727)) (node (lf 95119232770189) (lf 13422362652) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1008911877969543232) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004648) (lf 1062940778772807718) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783057) (lf 837764099965665320) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395977) (lf 1004380791624548364) (lf 53331750395977) (lf 53331750395977)) (lf 16846315699)) (node (node (lf 12550627475) (lf 6198817656675055681552) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 819754099771097140) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 1071979318001647654) (lf 8120967257) (lf 8120967257)) (lf 8523800687))) (node (node (node (lf 79791760605864921497911300) (lf 3227955) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 864774699660869656) (lf 1384489) (lf 1384489)) (node (lf 532529) (lf 1144013269855338548) (lf 532529) (lf 532529)) (node (lf 1876131) (lf 720654015100207116) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189349391) (lf 7084306415907579953182) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 116561923440716) (lf 15772262603) (lf 15772262603)) (lf 7449976939)) (node (node (lf 117110136316053) (lf 878307492667850806) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816485367955) (lf 100066832859176) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322158224) (lf 1099000914021089292) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 134705544077493)) (node (node (lf 999887088878043286) (lf 756683910557270032) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94300641436780481776877592) (lf 12886310976) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 680011) (lf 1004417077924724784) (lf 680011) (lf 680011)) (lf 8389599329))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 106113677910169) (lf 6715398548333900709904) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341803) (lf 1117004869317623884) (lf 4228341803) (lf 4228341803)) (node (lf 104576584825608356753915930) (lf 122607492333618) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261111943) (lf 3178809) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174537) (lf 10201563160) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953452704) (lf 837769594571014198) (lf 12953452704) (lf 12953452704)) (node (lf 1925315) (lf 792721504743063564) (lf 1925315) (lf 1925315))) (node (node (lf 7600842263877932630150) (lf 3244399) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 92369580261406) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921869) (lf 9372062994310682837068) (lf 44535388921869) (lf 44535388921869)) (lf 16040960235)) (node (node (lf 954862087049461892) (lf 13087719478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8929061900174174208146) (lf 7527109343968265453608) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990867) (lf 1004399483456716814) (lf 1990867) (lf 1990867)) (lf 1117027413064843444))) (node (node (node (lf 1597587) (lf 3457297) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 7379562399781945344016) (lf 352291) (lf 352291)) (node (lf 8389140539) (lf 819750798014988334) (lf 8389140539) (lf 8389140539)) (node (lf 6510321741) (lf 134155384815678) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3227973) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 95669054717980) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 1144014369366966326) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1071944682177413140) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750796) (lf 3473791) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524510375) (lf 7084369466302363254814) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 139653010145376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307833233612)) (node (node (lf 12282159239) (lf 1144019869408149568) (lf 12282159239) (lf 12282159239)) (node (lf 99517816152213) (lf 8265042157312772997160) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 122606956314666) (lf 729159) (lf 729159)) (lf 8121131113))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 6862945483724127797272) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356211743) (lf 9371864819434403758126) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 666607515802435592) (lf 1040479) (lf 1040479))) (node (node (lf 95117487743115) (lf 3457359) (lf 95117487743115) (lf 95117487743115)) (node (lf 102815948431499) (lf 12214255644) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120453701) (lf 9371846814931498893376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1071986464424575084) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817677) (lf 102265520603164) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622097) (lf 116558836432926) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125297862) (lf 116007603994632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144045712696983726)) (node (node (lf 972865490711134344) (lf 1015875) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617327796375) (lf 9371954888128416448552) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 1004417077119418404) (lf 1826967) (lf 1826967)) (lf 17114816755))) (node (node (node (lf 13355835527) (lf 3244331) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 6863008534118911098904) (lf 96218610196615) (lf 96218610196615)) (node (lf 96114251527134608856891422) (lf 837768495059386420) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 876645) (lf 1044909887320424456) (lf 876645) (lf 876645))) (node (node (lf 43432789794823) (lf 3440993) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304007577741) (lf 1144030862041055260) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 9372062987713613070400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 1098976173398360114) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801155093) (lf 107213659013160) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 6862972514117985091624) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 1004396184787566604) (lf 123709085573325) (lf 123709085573325)) (lf 66528305913909)) (node (node (lf 1946329101) (lf 774711504548462608) (lf 1946329101) (lf 1946329101)) (node (lf 66524279136297) (lf 98967590240308) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 1004410480452206634) (lf 15101272277) (lf 15101272277)) (lf 1148555360443678942)))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 9371729694952907980816) (lf 123708011454623) (lf 123708011454623)) (node (lf 3959775259) (lf 15033794656) (lf 3959775259) (lf 3959775259)) (node (lf 2056413) (lf 122608700391480) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111941) (lf 3178813) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786647049) (lf 756691601501437980) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 936836692819181580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 810742501530304542) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 954876379022393422) (lf 59928820162573) (lf 59928820162573)) (lf 16846282987)) (node (node (lf 2080579607) (lf 954870335869190202) (lf 2080579607) (lf 2080579607)) (node (lf 31339638579237) (lf 837761897989619752) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1004417075643023374) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803))) (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 4362510365) (lf 102266258800686) (lf 4362510365) (lf 4362510365)) (node (lf 8389369941) (lf 1071979320820219984) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 3375433) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 810743593928343580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7822338331541218279556) (lf 9371810782835944980538) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 9002893894868871446548) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992845) (lf 756683906732064784) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403519221927) (lf 9371765731446508404766) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 139654620758136) (lf 1695823) (lf 1695823)) (lf 1957999)) (node (node (lf 31337759285257) (lf 109964250021960) (lf 31337759285257) (lf 31337759285257)) (node (lf 99517749035156) (lf 9150503887250951602216) (lf 99517749035156) (lf 99517749035156)) (node (lf 974931) (lf 14966587454) (lf 974931) (lf 974931)) (lf 113643491687329514818043960))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 756688308603781144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823350956063) (lf 116559910174766) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 738665109437841416) (lf 2089183) (lf 2089183))) (node (node (lf 774698310208405636) (lf 3424597) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913991695816810658) (lf 1008908577555300380) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 8265069192104676802624) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1044925280483213348) (lf 16577847527) (lf 16577847527))) (node (node (lf 6493974569610265067656) (lf 1597468) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1369129474381430800) (lf 136350046027806) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712209) (lf 950373879711924232) (lf 1712209) (lf 1712209)) (lf 9372022478413690945710)) (node (node (lf 1946378259) (lf 139651063988348) (lf 1946378259) (lf 1946378259)) (node (lf 135252212596886) (lf 9372062974519473537064) (lf 135252212596886) (lf 135252212596886)) (node (lf 9076798002143725928598) (lf 1004396186532397094) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171))) (node (node (node (lf 13745036271623) (lf 3178801) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 819738703387082776) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592305) (lf 954862085371232308) (lf 4362592305) (lf 4362592305)) (node (lf 942183) (lf 936823494652968968) (lf 942183) (lf 942183))) (node (node (lf 96216999387275) (lf 3178857) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 16643981340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 9150539933640156676168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 1071964470836232254) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840614172431630340) (lf 107215270019136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 95668786282536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085556937) (lf 116007872479244) (lf 123709085556937) (lf 123709085556937)) (lf 112434676557187076642734132)) (node (node (lf 10551960982613777399830) (lf 7084306408210998558736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524279119897) (lf 918834391085056054) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272265) (lf 1071979318270083114) (lf 15101272265) (lf 15101272265)) (lf 1148555360443678942)))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 6863008529720864587792) (lf 123708011454609) (lf 123708011454609)) (node (lf 138001260109995) (lf 7527082325669036064814) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 130856849883192) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3162431) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 819747494782369820) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412161093) (lf 9371873831031705026614) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 936825693676175372) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854089) (lf 3252619) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810447) (lf 6862972508620426952734) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 123159530176596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224444023324234301610)) (node (node (lf 10268893331) (lf 107214866972730) (lf 10268893331) (lf 10268893331)) (node (lf 7852171315) (lf 7600923341861002149928) (lf 7852171315) (lf 7852171315)) (node (lf 134704738771093) (lf 1004396185324437524) (lf 134704738771093) (lf 134704738771093)) (lf 17114783987))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 1116971880747565072) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1423205656265441332) (lf 7379562416274619760686) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 8389369885) (lf 1071986468652433516) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476787339) (lf 3293515) (lf 11476787339) (lf 11476787339)) (node (lf 10994520702000933650442) (lf 1116988373152940060) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1071947981517602854) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015049) (lf 13087408144) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384971407) (lf 837756400431480862) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 1004379691844468744) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503584176538450182190)) (node (node (lf 84628054252196339615170568) (lf 14228676692) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 113260972589096) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 130856850292846) (lf 1777863) (lf 1777863)) (lf 136905708437720))) (node (node (node (lf 2617319431) (lf 3309861) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 11543969816) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 11677958190) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890896033) (lf 747672309095251976) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 1116998268757737500) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 9371900858127027437632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 91263626313766) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 139648916504604) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526737) (lf 783720904437121064) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412361) (lf 1062972116733624328) (lf 53331750412361) (lf 53331750412361)) (lf 16577896691)) (node (node (lf 10671579283) (lf 783705503086903312) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 837765199745728558) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 1004417077253636134) (lf 8120901717) (lf 8120901717)) (lf 8389566573))) (node (node (node (lf 40134926016521) (lf 3309873) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 7379562404179991855128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592305) (lf 12080611380) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3342697) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433647) (lf 6420223629252828135454) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 13422788680) (lf 5302214667) (lf 5302214667)) (lf 1117020816129196200)) (node (node (lf 117110136283283) (lf 13087653934) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816619602099) (lf 7084369471799921393704) (lf 102816619602099) (lf 102816619602099)) (node (lf 8265082710607389065360) (lf 1044957718492545036) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136905641205973)) (node (node (lf 88521357615247) (lf 8264898028930557345808) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279021593) (lf 954865387127341114) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 122607358165040) (lf 14564270233) (lf 14564270233)) (lf 8523817057)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 9371765723749927010320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 137451504222362) (lf 6863008546213539004462) (lf 137451504222362) (lf 137451504222362)) (node (lf 1663131) (lf 127558314950718) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3350935) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 11274616860) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 1008906380411404342) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1071944681774759950) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3219847) (lf 44531361882121) (lf 44531361882121)) (node (lf 61027123585039) (lf 783713204902936606) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323533) (lf 1117009264142909524) (lf 130306155323533) (lf 130306155323533)) (lf 13429788191944845590604)) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 7852204085) (lf 864783495753891880) (lf 7852204085) (lf 7852204085)) (node (lf 8117540287063797563540) (lf 1044957719029415956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781943))) (node (node (node (lf 10000343173) (lf 3473693) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1143997876691763224) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356244527) (lf 105564793733166) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160135106764) (lf 8707493781512778776584) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 15944059559947) (lf 3457357) (lf 15944059559947) (lf 15944059559947)) (node (lf 90068884532267569981440010) (lf 864790088797028380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503843527) (lf 136351925076026) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 134151156957240) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417976457) (lf 918841536568459288) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071953480082866318) (lf 864777998195752990) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 131405666967695) (lf 1004392885984198664) (lf 131405666967695) (lf 131405666967695)) (lf 140203773452495)) (node (node (lf 88520954912905) (lf 1144037463741677664) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307680295) (lf 9371900844932887904296) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 1004399484933111844) (lf 2023635) (lf 2023635)) (lf 2056315))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 9150368770466037219352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 100067638165556) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764448) (lf 7674638242969750470664) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 25840603766799) (lf 3539291) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 13690830876) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 9371954901322555981888) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 1071947978161766438) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 864785697729937448) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388905489) (lf 1004384090159480844) (lf 44535388905489) (lf 44535388905489)) (lf 9224480056519836713138)) (node (node (lf 12550627467) (lf 6641539514444890226704) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558569) (lf 864790096044884020) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 1004399485335765034) (lf 6510288921) (lf 6510288921)) (lf 8523800639))) (node (node (node (lf 84122371432583) (lf 3277107) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663461) (lf 9371810764144247308312) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953452704) (lf 7600896327959819272246) (lf 12953452704) (lf 12953452704)) (node (lf 1925351) (lf 639588116658765836) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955783) (lf 3260781) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026184060971) (lf 7527028273677414498334) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (lf 7315742763)) (node (node (lf 117110136283269) (lf 1008913531129298998) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213615283) (lf 9150404808059149271080) (lf 133603213615283) (lf 133603213615283)) (node (lf 1008921229187940496) (lf 122606285078542) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1117027414004498644)) (node (node (lf 999887088878043278) (lf 9371702673355143708688) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 94300641436780481776779288) (lf 1116998272247857216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007699) (lf 1044957720908464176) (lf 1007699) (lf 1007699)) (lf 8389599297))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 6862972500923845558288) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341787) (lf 13825835086) (lf 4228341787) (lf 4228341787)) (node (lf 1827037) (lf 122607492382770) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3211577) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 139648178307096) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953452704) (lf 9371783759039157452854) (lf 12953452704) (lf 12953452704)) (node (lf 1925283) (lf 87970325921804) (lf 1925283) (lf 1925283))) (node (node (lf 7600842271574581174410) (lf 3285391) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123601455) (lf 756691607138664478) (lf 61027123601455) (lf 61027123601455)) (node (lf 42336231399437) (lf 1144026463994871884) (lf 42336231399437) (lf 42336231399437)) (lf 16846266603)) (node (node (lf 954862087250813060) (lf 878307492936286266) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8929061901273685835922) (lf 7600896320263237877800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 122605076414478) (lf 1728659) (lf 1728659)) (lf 2023543))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 3959857181) (lf 9371765740242601426990) (lf 3959857181) (lf 3959857181)) (node (lf 8389402717) (lf 1062972120760156228) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885804043) (lf 3260741) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289445) (lf 98967589650460) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 8265006138411358617658) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1098966279941685268) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3506559) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524510351) (lf 7600878300367170224158) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1117015861212676192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307833233580)) (node (node (lf 6715326495144419672198) (lf 1144021520621748288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 109962437656616) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 122607358967856) (lf 974937) (lf 974937)) (lf 8121131065))) (node (node (node (lf 13221601413) (lf 3473695) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 7084306412609045069848) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956087) (lf 113261375242286) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 7674512142180183867400) (lf 778271) (lf 778271))) (node (node (lf 112711552835723) (lf 3539279) (lf 112711552835723) (lf 112711552835723)) (node (lf 129205167038635) (lf 1116992771199516700) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 747687702258040868) (lf 16577798375) (lf 16577798375))) (node (node (lf 97317584773257) (lf 107214866432028) (lf 97317584773257) (lf 97317584773257)) (node (lf 11215908654132681310224) (lf 954849990743326750) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8191291231262545068174) (lf 122604673761288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1076488969238724782)) (node (node (lf 972865490711117960) (lf 1597564) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135801968418983) (lf 136350717116456) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 1044957720103157796) (lf 2023623) (lf 2023623)) (lf 17114816747))) (node (node (node (lf 11208417415) (lf 3260715) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 7084369463003828371480) (lf 127005338443943) (lf 127005338443943)) (node (lf 96114251522628260181950494) (lf 105565196386356) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 942181) (lf 1062924286098341896) (lf 942181) (lf 942181))) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 15033171996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 1144019866925105216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 129749620342840) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190509573) (lf 1144021519011135528) (lf 46731190509573) (lf 46731190509573)) (node (lf 864788446912544912) (lf 7379481348182792060968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 1004399483322499084) (lf 123709085573321) (lf 123709085573321)) (lf 68727329169461)) (node (node (lf 10478164980977407000588) (lf 6420223621556246741008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136281) (lf 1144013272942362676) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 1004417077522071594) (lf 14564368585) (lf 14564368585)) (lf 140204511772894)))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1138821) (lf 1138821)) (node (lf 106113677861009) (lf 6715425569931664982032) (lf 106113677861009) (lf 106113677861009)) (node (lf 8254873643) (lf 16644407416) (lf 8254873643) (lf 8254873643)) (node (lf 1810587) (lf 122609505796152) (lf 1810587) (lf 1810587))) (node (node (lf 92919001391241) (lf 3195197) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128485) (lf 10603446300) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1062937482385784844) (lf 1876069) (lf 1876069))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 864785697058848798) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 123159127523406) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819)) (node (node (lf 1677910023) (lf 1008913531397734458) (lf 1677910023) (lf 1677910023)) (node (lf 64325255864371) (lf 9371783751342576058408) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 1044957718626762766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 136349106503696) (lf 1466531) (lf 1466531)) (node (lf 8389140509) (lf 9150422825756193669166) (lf 8389140509) (lf 8389140509)) (node (lf 6241820701) (lf 1062977070374420584) (lf 6241820701) (lf 6241820701))) (node (node (lf 10403029131) (lf 3408201) (lf 10403029131) (lf 10403029131)) (node (lf 1044931881915957384) (lf 837765192095219740) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412634141899923931268) (lf 109963645616186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 9003056024455457079316) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 878304191582781456) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 7084387480700872769566) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 17046683772) (lf 44535523106831) (lf 44535523106831)) (lf 69826438324271)) (node (node (lf 10330428896601853558792) (lf 13691805772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134152566751396) (lf 918826691282436136) (lf 134152566751396) (lf 134152566751396)) (node (lf 581655) (lf 122608701145156) (lf 581655) (lf 581655)) (lf 136905775554793))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 9371702677753190219800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 123156980039726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 738665109840494600) (lf 1826975) (lf 1826975))) (node (node (lf 918813498284261508) (lf 3473749) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633859947400709554314) (lf 12482723868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 113262583201856) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 1098968476816965668) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 136350381572124) (lf 1204243) (lf 1204243)) (node (lf 1369129474381381648) (lf 10604216350) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523156041) (lf 936823495659749384) (lf 44535523156041) (lf 44535523156041)) (lf 1990771)) (node (node (lf 1946378251) (lf 7084234350616960499728) (lf 1946378251) (lf 1946378251)) (node (lf 1107986125593821334) (lf 1144006672785571880) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 1004399485067329574) (lf 1777753) (lf 1777753)) (lf 1024123))) (node (node (node (lf 13745036271621) (lf 3211569) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875298439) (lf 8264979098121896673304) (lf 127005875298439) (lf 127005875298439)) (node (lf 532543) (lf 9371900851529957670964) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1044909887320473608) (lf 942187) (lf 942187))) (node (node (lf 96216999387271) (lf 3211625) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062946280693907596) (lf 1015836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443753096) (lf 954873080487510088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1117020816129425608)) (node (node (lf 83418980840616371454885892) (lf 1597612) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319406406334308386) (lf 9371729708147047514152) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085556881) (lf 122604942245900) (lf 123709085556881) (lf 123709085556881)) (lf 136905641320661)) (node (node (lf 10551960982613777399822) (lf 7527028265980833103888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953443865) (lf 954863188104085558) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711950553) (lf 1099000916034355242) (lf 16711950553) (lf 16711950553)) (lf 8523849849)))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1138823) (lf 1138823)) (node (lf 864779649745617040) (lf 100065222246416) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 102816283967642) (lf 98967723868206) (lf 102816283967642) (lf 102816283967642)) (node (lf 2056403) (lf 134155384815672) (lf 2056403) (lf 2056403))) (node (node (lf 6198790635083801870468) (lf 3211583) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 837761893560287260) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 116560447045686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9002947933666353479692) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 3408249) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770711055) (lf 7084333437505344225310) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 136353669906516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941613)) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 1004399483859370004) (lf 134705007206549) (lf 134705007206549)) (lf 16577880247))) (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927599102173218) (lf 1143993478646038544) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 11658900736126495391772) (lf 7527136368864564609070) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15101305045) (lf 1099008066416705644) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 95665833492508) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302198343) (lf 9371873833230728282170) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1071953479075741744) (lf 15369543845) (lf 15369543845))) (node (node (lf 97317584773263) (lf 878304192119652376) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403384938639) (lf 9371783745845017919518) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1004380791356112904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503584176538449985582)) (node (node (lf 10330573028832560988168) (lf 116561319788628) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638441930803) (lf 927833890537193512) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023641) (lf 134155385176180) (lf 2023641) (lf 2023641)) (lf 1121531563521933528))) (node (node (node (lf 2617368583) (lf 3326245) (lf 2617368583) (lf 2617368583)) (node (lf 30239724216359) (lf 6862972505321892069400) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705583) (lf 139649654702126) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 7674593206973476683784) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 17043571204107) (lf 3359067) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390292621) (lf 105561438289948) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 123158187999296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1062940778772758566) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 756691601501478942) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 810742502201393192) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523123217) (lf 1071979315988381704) (lf 44535523123217) (lf 44535523123217)) (lf 16443662515)) (node (node (lf 10671579275) (lf 927820693310242832) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 864786797510000686) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1044957720237375526) (lf 5973385241) (lf 5973385241)) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 105563317338136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362543153) (lf 139650057355316) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 8781587002582412951560) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 3178861) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189349415) (lf 6715371534432717832222) (lf 26941189349415) (lf 26941189349415)) (node (lf 99740291179273090748661770) (lf 139651399532616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1117020815994978472)) (node (node (lf 99516071190661) (lf 864790095440904244) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617462112403) (lf 7527091329569755938856) (lf 100617462112403) (lf 100617462112403)) (node (lf 941365585509941392) (lf 1062972117002059788) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905641205941)) (node (node (lf 88521357582479) (lf 92368640737296) (lf 88521357582479) (lf 88521357582479)) (node (lf 94298575369917379513745432) (lf 12483657786) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16711884953) (lf 950367285326413872) (lf 16711884953) (lf 16711884953)) (lf 8523817025)))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 1204363) (lf 1204363)) (node (lf 1008911880453030032) (lf 102264245534736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1126002723126591642) (lf 7084369475098456277038) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 129749620514878) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 1116985074618007580) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 136351656640566) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1098966279539032078) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398537) (lf 3416479) (lf 44533509398537) (lf 44533509398537)) (node (lf 91276186993368266130636814) (lf 9371729702649489375262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 1144030862041382996) (lf 130305886822541) (lf 130305886822541)) (lf 1639378441399468108)) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 31339638464533) (lf 9371810772940340330536) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 1062972117538930708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372063017957968363702))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 86871619387416) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244511) (lf 9150449847353957941294) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 639585917635510280) (lf 1826911) (lf 1826911))) (node (node (lf 15944059559941) (lf 3359055) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816082665643) (lf 918833285130780700) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165191) (lf 12483264570) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 1098992669026058320) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 13087473688) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 9371810767442782191646) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1004393985495842824) (lf 113813078204559) (lf 113813078204559)) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 16644595832) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123407855638) (lf 123156577386536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 122606552809508) (lf 1728663) (lf 1728663)) (lf 8523849851))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 783709906368053272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672799) (lf 7084387492795500675124) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714698912) (lf 7674647250169005228040) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125901) (lf 13825064988) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 136352327729216) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 1098969576328642598) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46731190509587) (lf 878304193193394216) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318390276241) (lf 918828893258481704) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 122606285062156) (lf 53331750395921) (lf 53331750395921)) (lf 2007157)) (node (node (lf 837756402512576650) (lf 6715326490739862650896) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953558553) (lf 918833291573428276) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 1004400584847409194) (lf 8120901705) (lf 8120901705)) (lf 8523735103))) (node (node (node (lf 92918464454791) (lf 3359031) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174565) (lf 116558433779736) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581232) (lf 8264979114614571089974) (lf 1581232) (lf 1581232)) (node (lf 1990887) (lf 720657313635139596) (lf 1990887) (lf 1990887))) (node (node (lf 113811198828687) (lf 3342701) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 7600815249972386922526) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 136353133035596) (lf 13893197963) (lf 13893197963)) (lf 7449960523)) (node (node (lf 810731505810817156) (lf 12214255651) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816619585683) (lf 819747499480105000) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 1004392886386851854) (lf 696403) (lf 696403)) (lf 1117027414004498612)) (node (node (lf 999887088878010510) (lf 810742500590780432) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 94300641436780481642561560) (lf 1144019870012129344) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 679963) (lf 1062972119417978928) (lf 679963) (lf 679963)) (lf 8389402689))))))
set_option maxRecDepth 524288 in
private def p27061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe423482431c951496349852486cb053c7318f651ce21a7c40d8e730f521af414386df1cc60a1c35e822304b6097c17a80571c823d841b2481b800e391c0a78f651ce2163411486ab049e011471d81e510350d9e71d8e4703ca0d9c73848299236218240dc69f1cc63cfc3e8838f8f4e1db44888809112210e21b3ce7502de143c5544243826e0d9a003c14f045201241218e750d62093c12982a707120e941d58e731cbe39e434987d1000d0b4642d891d10f1090e024814f1cc608a41218e3b071e0e241d283ab1cbe39e43ea82270ea21a64003824f0cea1aac73987a90ed22434402887710320dbc200840b1cb202c41684819876e39b2003c751044e001c731438f848638ec024814f1cc608a4129824b0d1e1aac35a829d1ce6395c1c78e591cf21ea413d8819019a050c72548198d7a02b47208f470dbf2164402852591da1b6a1c7c14f0452012477b824b048638ec05882cf06b23caa121c38f0a4a3964024814f1cc60e241d283ab1cbe39e43ea82270ea21a641218f65000f09ec14e82a71cae39cc1dc87a90ed22434402885910ee097c0038370848739e472f80bb0e2e053c73182291ce205bc2878243049e0a741538e571ce60ee43d48bed180a1e4c1e785b90f6d090e0a78e63045219cc33a86ab048639cc5af82871cae0c9434dc2750a57005c1674525814a206c1c7c0bb0e2e01240a78e630452094c12586770d561adc35a829d1ce639c473c850f0f5205bc5ef8c05071e397c77987930f6e16e41e8416f8a56182c292414f84520b8c17082d51cea38ec72c86fd014a3da434d8e710d6e05bc128827b06a20a741538e571cc639cc35e88191c8e053c0c28691091a16242cc8e790faa0e743d4876d121e2444403880911de23ec36f871d0986140c257414f844a053c0ac8e5f08160ee415d8865122a0e2c43d836c9033398c71d81e507362ab41858e6c82df1a6c73886b705c639d41708e3b05aa39647b480a50dfa0e2440d8e4702de397c1d38e790d3239e43ea8e631c8e029437e82251032201443082bb080a39b240cc02f03ca123440c8829111a243406184390a0612cc2c4817107e61db20b7c02f03ca123405282250816054415d8861100a206441480c302de140c2c484b290370e2437e8225074a0eac7318e5f1cf2102c34c87d50ea20aec4308865100a2024446890d10f610d43b483e106dd1a6e1708e3b05aa396405282e31cea1bf4112869b0a1e00cc7a6881b1cbe102c15d8861100a206447b80c30e3a07943ea8e47075639e240dc03309120e941d38e471cf207942c680c30936206c452c91511493d361708e3b00660b8c73a850f0d36122416a8e591ed2029437e822504523dac12886770d6a39e43ea871d11ee23ec402880910c2229415d849b0802102c2c68e5f1e9a391a7b5c2e11c760b8c73a850f0d360b5472c86fd045209ec1a8829d054e0d7c72b8e631ce61af47b5880511ee1c6a7b5ce751c76143c34d84930912029437e822510b221844758f4705720aec3388e41061e1004205874f1cee397c1c28019003e05640828e470a8207941cd8525157d3da605286fd044a08a40088029009a09140248e711c8e122434d850f03ca030c40c881b100a202443088a50576126c200840b0b1a397c73c8f678eae0e12124c0491c8e011471d80290022003c24482290cea19dc34786ab0d621ad41248e731cea39e4287858d09362284452880510122164475881b1ece396405281e501853d9e16782f506520c9c1928e771c82395c37d86bb00ae088c33882610ea20ed41c18e5e9ecb08a402686b7049d3d8e48a88509ec304dc7254f5f8d3a00d411e4f559eaa3d767238f5b8736398a7acc6b51eaf1d5c1c2801104a53d560248f5384a61ad47a8ce631e9f0e7473c4f4d82b20e127a5ce411cee3d2605a8711059d1cae31b85e50cb51ca639486750e553d1e1128057061a09727a2c8211e87248c4204f418d521bba084c5b1108a246446a4107820e005c0844a4387e20f841f98a4294cf0f941fa8a669e7f11e47314f3d8fde1ff46714f3b80aa1af412e4f39855e0aa435586ee9e6f1d5c353877c9e6b02d438582d29e671b44382874c9167242445946f79cae397417b8e588deb1bdc33986f49e6319242c085e50b993cbe32485ef0cb93cb6324856509f2151a795c0b105ae033226fc3331bf1135e26f84d70b9937e638887469bef37e46fb85cc9adb35b46b785cc8e271c4c16744ef8f9a1f2c34641d79e0608040eb802684bf1af412f44e989de16d4274470f891a166435984b28e1b1c3c38686209e5317d40e14f278bea0712792c91f11953c8e31785911e43079c78fc8cd1e3b246441d4f1b8c52079c3298839123e238a78cc4f30a213c5e2f686490ace3c4430586589e2b05ec0e14f138c9612e427c85630a8d3c4625c8f0f8c92159c2a34f0d8f921fa2785c6490ada18e432c4f098c9a1e6c3e487ed066a1072783c71105a51d2e33f86830eb61d1c3f647498e9619f43a44f05836e249e4208923105910662fb81c4838f21244738926837f071c2dc81be882f106430f84169e0706740ea82009e030cdc13c4eff8d4e1bba77dc64703963bea77ec1d903f53bee2228ef9832607b2059c0af0166188277bc6870cea01241294ef5844a0c4c20282b69de705641c14ef1844208e2777c043019d) (q (ReplayFast.packedGroup 6 0x48c1a64009800e397423b804502d60b9c0a88e791cea1f5434c82db1cb21bf411288110736206438c88f711f6201440488611056244415c876d000200241fa816c9033054473c8e750faa1a6437e80071cba1c641a48b5f11f10c5e1cd80071cba1aac1238e73052e2dc20b5c0071cba08a412786ab1ce60a5c5b041519036206416e82db1c7623bc7aa8151182a0afc63041518736001c72e83ab074e391c7318e5f03ca00bc23b822702a210cc446888f11222014403880910ee21bc415831706920f8c0b54c619c7639d41cd86b71ce205bc2878c609eab1ad411484011eae09440088f671ea93d5e1d38f5591fe397a60ace3b1cea0e6c35b8e7102de143c60a4f5180c609d25afc91d10dd23be40d80071cba08a417a88ef08023d4472b8b5f04ea005c0318f071c820c2473b4f5185ea001c72e822906060c047a7ce771c8202d47834b5f85ea001c72e82290cfa1b441698e77016a0c247204aa99cae09c413980170cfa0b4a477c2f51036206416d8e3b000e1ad416e839b1cba08a4554825107560e9c7238e631cbe07940178477044e0544219888d111e22444028807101221dc477882b062e0dcc0b583b50772199c33683e307ce395c36d8273157f1b2c7394aa99c7639d41cd804d048a0124738816f1c8e143c0f28abe90331ad41cd80071cba08a4126824f07560e9c0228e471cc6397c71d81e508ee206447fc4031cd920661138433111a201443b8819062d206e35a839b000e39741148e59044a204447f824d049e0eac1d380451c8e398c72f8e3b08ee102c40d48ff9022396411286b50736001c72e822911fe39d437e82ef1552011421b825110c221941d583a7100a20247238e631cbe21b447b887b02a211dc1a6831706e60d2408683b50772199c14b8e570e3639cc28186cb019e005c13b4aa99cb21ad4003822908160bbc72f8045074e094247fce590d6a08a447f84010816397c1d38f670022094247fc2e71c76204472c82250736001c72e88ff0756391c73184771035204672c80071cba1bdc17d881100c6390247fc2e71c76396411286b50736001c72e822904a200340248e47102211ec40d48119cb2001c72e822905ea1bdc17e82750da239da2cac2291eb10e6e1cd85948b2f204447f439b873605647ae439b87362aa4200838904522d7a209c91b10b10e6e1c48229044a089c72c8e5f1ea2398c7a7824107360e747238e7902b23d9c3ab82c5058e105420985969e9f398c1c482291eb6391c02482530d6a3d3a554caa91ea11ade114804d0d6e09427a9c699091200cc287849b0ece1c727a8cf51071208a435a825100923d727a6c80910b92aa655485959cbe150e1c58e6289d316542cc85cd09d2123c03285430d9e1302554c38904523d6c723804915523d4a7a5c6fd056d2aa65548e629def2184402886d06912fb639287070e121882554caa91cb2001c77b843710c22014436827b17d93d1e23b83489def396472e8c0585f239b25f6ce5d029e39b2554cf5b1c8e05641c4822915522d7e7b38f509553090420a8413058a0b1c55487571ea12ab642c891b10d92aa61c485971ea1243e1ce8e628b2f08a47798159009235346a8826f092218842cb818484df1a34013826f0d1a009c3ce81a507a123b600f82c507092266436834a8d3711ec1a4443786da0adc71d86fd05ce39d21b6c0a50569053e2388348800f08a40a7800707123d52124c85b0487247443140079cda090c124836d000d0a7614e8229064a10dc12786730cea1a6a124c29d0492053c1148225044e396472f8325086e093c339867504e60dd41254437801a003c13a867d059d0db614e814f045210042028e59064a092c1658675001e093a125c325059909260a78f651ce208a412682490495001e0038e47029e090c14e8f651ce20db473c858d0d3e398c1148437001e005c050824f0ce61aac35882751ce639d417a83250f52396437e82bd10c2201448687d50ed910de003814f04860a747b28e7106da39e47318229086e011412786ab0d6239cc73a87a91c8e163434f803709121f543b689131016229c24d8e4b0a06050c06744379c76001c723814f04860a747b28e7106da39e42c6869f1cc611ac1b381e50d621f4421b8891101224443b687a10f5239cc36586f086db090c14e80071c8e053c73182290d6a093c1268045074e38ec72f81e502a2100c1db846b06da21dc402888d08650c5e0a8836c854f0c2c18b8e58848739b41218e790d6a053c11482a70802100c72f83a71ead0a9e114814f1cae39b44768e59062e398c23583bb0446001c72382a71c7607944878329064e39dc72086c100ae098442e880911322a963ef8462921f08a47368aa5062f0bd418c83171e950a9e72b814f1cc639b41dd82431cf21ad411180071c8e08a402280b1049e094c13d82a7074e39cc72f86bd02a20db443c880710b6096c17a831911e70b3c3888e7691db053c7318e6d08d6395c1dd82431cf21ad411180071c8e08a41858405103638ec022824f04a609ec15383a71ce6397c35e815104b60b441b6481b83ca029421982b50dbf20a444645258e161c9a121ce571cc6090c1b2c3bb1cd9097e246804d0d6e12ba121ce5706ca0a9c73986bd029e398c3d4869304f6088c292880510b2096c12f82f500ae3904121888b101623cc36d42439cc6) (ReplayFast.packedGroup 6 0x1bec16983291ced103e0ac82d91cea0b5c71d888f000e3944110869d0062398c1cc823d10a6241c489822f070a3d9c3a78e790faa103a447c0071ca2088434e80311cc60e6411e885511be22a4428891511221004736846b086a10cc3ea81e51cf2391c1d4815902fe060c025888e90332164430881891df001c728822110060ad473b80a7065e3902452c66b04c1223e73885890912143c24d48859052213243bc8df115120ae3e88e78903b1a8473c481b80ae098240cc30b080a0adc15a866b000a0982408c6fd0e39202e3ea87188b2b0bec0538594901308bc33e868304f200641c348079cee201673688038e023bd23ddc84f16be0d223d9c017003e09e433f83868f5f001c7288029007200d47388e470b3205640c241518d5a001c7288029007200d40188e711c8e38ec246859902a11c3e11086a1074608da37bc6fb0e3112ce4288915112212ca337c86110b20adc15a866b000a09722cac22105690abe05280071ca239b411082af080a0ad2157c865101221ec1578e5710c6201c42d884d000e39440188e6d000e394411085951de2198c12d83bb1cc516560038e510a8709fc73144378bce1732157c8a1109a001c72880311cda0abc73986cb086e397c26b83890a863bc43378e710dee39d42ca8e7104f61d5c35284890de6130c24c85890f051bde24480071ca221340188ef104f623dc45086fd0a1e3d4c24b8e7909861a9c379466f8712001c728890f1cf2398c1cf8e4702b2012c2cc81848b2b39e41d08e628a870e240038e510d1e1a843518e791ce21d5c3c185991cc60e7c72344d78d9608ac0038e51044235346a8823d046a1a3c35086a304f639e473886f10de61ebc26b83c500ce09da21bc84d000e394401882210822150c11e866707370dbc1c7c3b71cc50e361c68e62855f21340038e5100621a5c77882931cc50a860348276808b012c38740098eae3bca003c38f1cb2001c72e8c05000e39747318477008a0abc335866500120a847398e6304f6001c72e834910e220243d588f10db50d963d985b70f750abe1578e6c862f245447842af871e39640038e5d05f2101400480071cba398c23b838f1cb2089413d81dd9dee0ada0a7c1dd03b6009a022c38f000e1bdc72b8e59044a002413d839b1cc6053c0228e5f0772096c42d880710c621e420583170cde0ada022c14f1cc60e3c00386f71cae3964112800904f639b41dd825b10b6201c4318045080a10da022c00904f60e3c72c82251cae001c37b814f1cc639b41dd825b10b220144468e5d08e20e6c02283a7080a19a2022c00904f6398c72b8e6d07760e6c0038e5d08e20e3c72c82250dee053c12d8859100a22141fc87a110b6201c43188a1055e1aac114896917a2094c19d8029008a013402486c51c7639c47238f39014a0db426182b9080219942ca84990b1a39e20a7ce631cae0d940048e57000e398c1c786f71cb2089413d8e5d029e001412c8859100a21b47a3414f9cda0e3c00386f71cb20894004827b0cd60ae4430880510da398c0a78e5c8edb1c0473b476b9006002a1c7c0071cba398c1c784711cd91c7e5ec826317e10e3e1c7800708fe2fea358c33100c60b3c33e82788cd339e4259c7d108690e3e1cd8009047e0b7473a87d318e90d9e0ed841a862f088c1dc836e82e31d5c73c416d922a22420b5c2f504460eec12d82590d82015c73b83351c81054628f84b28187122434f858d093500be48d88768013398c0a88e79000e397423b80091c7605c401786650cd21a7c7388f650d6e0b7472c8811014a0ae44308805111a030c72383a50fa205b2061ce3b1cf20e6c0f287d1087100be0a88e790fa205c435880091c76001c72e847702a239e41cd822902da0c5c0b5825105ba0e9472c88111c8e089405281e5005e10e4446889111262014404880b10c2244440e82b9018619bc281876b0b121634738834d891a12ca18bc0091c76001c72e847702a239e41cd804d009239c472381e50b1a0e3a126c7a70ed905b60b886b102a208a472f816d02d6093402483b082db089c0b880071cba11dc1cd82dd1cb220440b64171801238ec0038e5d08ee054473c839b1cea1a643ea834d062e0d9c246804d0d6e1c7c28184b30b1205c41d28e5f0ea21dac4888809112223fc21a481380d217320b8c5891cf21f5434c8e4703ca00bc21c8aa111222024415891102e20fd43b6471f86ce1adc0038e5d08ee054473c8e750faa1a640048e3b07361c7c72f83a51c8e079421c881311251c7e0a88e791cea1f5434c839b0ea21c7c47d88091222103a38fc1511cf239d43ea86990e3d0d9e0a88e791cea1f5434c80091c7639c428783671027202c47e871e8b171b1437943679ce2002471d8e7502a239e434c80071cba11dc3ea834d062e0e6c1b38e470452012412883a51cbe1d44489840f8f4e1da2206c6c50de10d9e287803309121f5434c81e50b1a10e424d88a511210d360048f6502d601241b34009800e397423b81511cf20e6c114804502d60b6c1738e59102239d411287d5062e09440048e47074a397c0b6c40b086e1b7c21a4009800e397423b804502d60b9c0a88e791cea1f5418b869905b6396437e8225102202ec6a78d4b001216242c6858b1ce2123425985030e3a23dc47c8805100e218443784370572103420780ab014e181446b88131042))) (q (q (ReplayFast.packedGroup 6 0x1b44388852b04f105ae73681711cc608bc0038d51055e0fec13d816b055a11ac402884d123621641668bf312da101472c874f04960b2c5eb8809002e003c05a8455078a075c58742cd855e09ec1178805109a246c4308e6308d6001c0b582ad1ce605c47288357081e39d41668e59080a200c5ea8e7706221b4472080631e020ed4487440f855e09ec4028851122a2244731846b081e23f472c440f86ae001c0b582ad02e208bc12582cb0e22202405a8e77076a390418e871e859b1c2c125416b84f60a8c72b822f02e20a9c73183bb055e001c7288221100a213448d88591032096c72c86c102d639dc38882cc87f70fec73681711cc608bc0038e510442201c13f8293081e395c7398e5918c2390418880a708d6101452882b517aa0f8c431832d123a39dc44b8aa4900f39b40b888071cb210145ad48079cda0abc0b88e63045e201c3a7885912362134402480796aa0b2c16682a7002e19f413a8e5687f70abc73683fb100e3964476840f82e2398c11780071ca209fc1498e571ce61b2c2074807845e398c2358171000e39441108d4d1aa210145ad827f0526395c73986cb18c2390418880a717aa0ad419688631cee247444b8807076a2a92403cb5b045e2fa413b83e5003201a40338bf9070e17dc3ac85cc87f7201c1178e631cda11ac0d482af02e209ec1ab8805109a213c48d891d10b2218444383f707f60ed41dd8e591cae10144018bd51cee0c443688aa99c8224460318278900f398c736846b055e05c45f984051cb2201c13d88ed900a2134427891b123a216444383fa900f398c2358171045e2fcc2028e59000e39445ae880704fe0b3472b867d081d201e23580071ca22d745f9827f080a395c1928e58881f0c94165801704e90fee0d482af1cda05c4731822f1aa21d3c16582cd002e003c00f8021016a1a0c38883871c8239dc1da819b063a0fdc0eb8bd5087e2c2a157ce63000e39441cf83a11c8e0fec73c41719cc6001c728822107320abc72c82d905ae39d471d869d006208f4428891511f605c473b86fb081e202c73c440f9cc60abc72c80071ca208841cc82d91cea1a7416b8e3b006208f4426891b10b21d3c42889151122103c1638f3f100d103e1578e59081e0fee117891082e3398c1578e59000e3944110839905b239d434e82d71c7600c411e884d123621643a78851122a22440b881a90e220fec73c8e6d08d6201e3e9880687f7001c72882211cc60e6434e8031047a214448a8891109e2474443822f0faa3cfc3d3843507fe0fec200827b04fe0ed455448078eae398c0038e51073208bc21c843503ca100472382d3075223b2157ce63055e2d7c72b44d78e0a0bc2157ce63000e39441cc822f0442135c40382931ce631847208e6d014e0c442358405056a218448d888d055e10d471d82e50fa639d2403ce63000e39441cc817103522014426884f123624744308887049a3bc419688069de308bc0038e5104423bd4139801900c619fc36883871c8239dc20080a70e020c5415e44d79cc6001c7288399044209ec1a88805109a246c43084d70da23bc473b8e41182b1c0418a80a70571135e0b881a904f6398c0038e5107322014427891d110e09341a8822f04f2018c7208e6d014e0c4426b424d9cc6001c7288399076a0fdc2358e6c82e308bc60a8e5702e23184739806306562afc1268e591cc6001c72883991de209e41da8e6d08d6243a778c063157e398c0038e5107322014426891b10c23bc277acabf1cc6001c7288399100a213448d8861045e09d4778c6d1100d318619586cb05463d4255fce63045e001c728827b05262afc13a4171849a39647208171062239b24b4c7d319c105c61268e59014e398c0038e51073205c426b4805800e3944110896889af001c72882211cda101415a886510c2245448d8851055e08dc71d869d05ca39d20b8ce63000e39441cc8c151cae20141268e59045e08841498e730d9639b42358405056a219443089151236214444682af09ae10d471d803905ca39c473a848d0d521f540b8868c982b093472c8b5f1cc5301602b830d0442301412e86630cd608dc44288fe980b088442c885b123624744268863046e199447f4b5f800e394413f82211cda0eec1cc8819123621344b4c2370e1e08d434e8e7902a239d240ec3a91039224e483889292271b143a2491182b20ea47b3490f84421a5c3d5823707f2213c48e888691ff029c18682b8900b398c0038e51100a38ec1cc82e51cea1a7437c824d1cb2088447f823d1ebe00a40008e4702b239b423584050576218448d888d086a1f5473c83a902fd23fe42889151122398c0038e5107320b9473a8e6d08d623f6202888f8fa610d2402c24d1cb2398c0038e510062223c73a87051cee0e6426b884d1236218440244d79cc6001c7288221047a08d434b827f1ce6135c72b488f849a001c05d871705e1143e31b859e849b0934207c2d71c76391c0f282d91cea1f4c0038e5104421a740188e63073208f4428891511223cfc21c424d9cc6001c728822105b239d434e82d71c7600c41cc823d111e214448a88fb045e103c1d48e790faa143c3ea8159000e3944110869d0062398c1cc823d10a6241c48981810b120932478c22104fe0c6412d474f800e39441928e571cda09fc0b5450f800e394434e800f009639c4287871d0df2) (ReplayFast.packedGroup 6 0x1c0437d8e591cea0b64356872682a30c94196876d1cb1030e73680091cbe030c1c78e6d05ea002472f80071ca208840a88e7706520cb41978e591cae39042088057014e0af4432891510ba150c12c41518cda39b417a80091cbe001c72882210d82395c192832b1cb2390420880a7057a219448a887b071a0dba061c0c31cea05ac0a88e7682d739b417a80091cbe001c728822106520cb41978e591cae39040ee83bd00ae21947a6826082a3030c73a8e6d05ea002472f80071ca208840b5891d10c6077472c8327064a390472b8057077a054413041dd844210447a541d79cda0bd40048e5f076e1d3c2398e590822118a0b5ce6d05ea240c3ef873482a321743ef8915120a1cd2061c1510012397c0038e51072239b420182f5044208f4426891b10b2218415b80c31cb2395c19383bd10363902069c261000a0af2004ce6d01a60bd473180091cba11c400381d71ca1034e73180091cba11c40038e51051605ac72c82f901a505ae73180091cba11c40b58e63000e39440048e5d03af0a2c069c7bb01a505ae0b580091cba08bc18383051e9d05ae73180071ca2002472e828b045e1004736847102d639641cc80d3109a213c428891b123a245444a8887112210cc21a81d705ea0bfc18383051cae39dc72086d1016a018c78083b5049a0fe42f181dd0fde11920eece4b1c82353c0f481cb031a04040f5812d108238ec49181e5105a06c20ebc0071ca2002472e80d3109e24744378e631cda11c4145834882e30eec36088f082db1b2c488416b9cc6002472e8e6d08e210040038e51051608bc11082f902d6034c426884f1236247443088950cde21bc15a82b71cae0d1c05080a70df21b440868e41066e018c3a28f0102021f5c1da81e908cd05ae73680091cba0be40038e511cc611c4200828b044239dc38081dc81a7398c0038e510012397414583991009034611787b2819b034400780d28013398c0038e51073205ac0048375076a075c2348e6d02e2398c11780071ca203345ab835717a20a9c72b82a3121e39ca066c16b00120dd41da81d7080239b40b88e63045e001c728822104fe0a4c72b8e7318c2390406682f5064a0cb472c8e77014e05b415a889b120e219a0b6c4691549033673180071ca209fc72b822f157e2f4400b8311063a23cc72c40c385ea0c944778e588013075c234816b080205c40f1827b018600241c48805086605b4428400980122a9a061c1d703c60d8c1ab827b02d639b40b88e63045e001c7288d51018638ec01882ad00122f6c4ff8bd10776030422e845b1cae2f7c5f38b0d0f9207640668383003e3c0c358841c819b08bc33f87590e9609e427c806300d2151a004ce63045e001c0048e508187030c0eb81e306c60d5c13d816b080239b40b88e63045e001c72882211e56033472c8017003e02840568e4106222f4c15a83bb10ca395c48a82a304f22144739867f0d2e0e0c1c482368187075c0f1836306ae09ec234816b080239b40b880071ca2088401482af071208d44288915112210cc15680c31c750abe008800d1cc608bc0038e51070619fc3ab82791cf2395c1d083bb17b50ab62348401000e39441108389046a21440f289151c8e22441d48668818700a4007800d08d2398c11780071ca20884021804701a2391c7388503073e12243518235109e215448e88df110e22a424d80c30b12058c73c83ff07ee1d5c3d083bb1cae09e4339877c83c7075c234816b080239b40b8833f1cc608bc6a780071a960ab45ac83bb1cae0abc1c48805109a214448d891510c2224421984350c6a0f1472383b303ca078c71d8e4b0286279409487cf0fa6208473a89230d5a235c30283c7001a09dc33e8726878f001c72882211e56033472c80a10e060aea1e2c3a910550abe731822f000e39440048b56855b10040b88e63045e001c7288d4d1aa209fc1498e571ce61b2c1398277064a0d6c0068017003201a40338e59055e219443089151236214444682ad070619dc3ac86f30de20b362f985cc855b11a420080071ca208841c48433019a38ec01881e5047a207472341d79cda05c4731822f000e39446a68d5103ae0ab42358beb16ba0f8c1dd83e50526294c72b8bfd1ce617dc365827304ee0cb403480671cee17343c787df17fd0b2e2fb81c2855f398c11780071ca2088413f82931cae39cc3658c6104e6390417a80a705690ab60b58e6d02e2398c1ba824b08e62f72125ce63000e0e6472841d782d6100473681711cc608bc0038e51044209ec0eb8e590496395c1dd82a70cde246c42682ad06ea0e640038e51044208dc11a86a10f5e39e2156ce6308e62faa125c27b03ae39640b584011cc608bc0038e5104420a8c739869704960bd4131832d1cee1c0415b8865122a214411b838900130e7c1d08e47001239e2125c0071ca239cc34b81d71cb205ac73681711cc608846a68d5104960ed41bf8375078a0f1c2398bdd17ae0e7c1d083110626391c73c8e411cee1ebc2748239109e247444387ab07fa06a40c1424b880239b4731822f000e3944110824b04f21b4473b870106260adc5eb8bd310ca0f5448a8851046d092e7368e6300c63904188846b17ad075e0b58e6d02e2398c11780071ca2354420a839908d620145ee884d06ea246c5f5885907761d3c72b8bd708ba2ffc0eb8e770fda0c743698aa883af)) (q (ReplayFast.packedGroup 6 0x236c30248b591ae1812407c8d90c0916c646a85b089ef22d427b400b901e002a5e9c19303db191c0f64bd18bba194e32086528b37179c31d859a8f5f19243d7496d8bee25b20b6c22b02d92d7e1128c1496bb08ac7a84b5b845a3cd226fc6d109bd1c4e116871296b319347864b57845a3c1a129c22904a5094611482508957123425544b1891a12c23aec5850eb9056e2c3815a849f08a41274277845609da13cc22b04f1197e324865e8cbb192432e465b8c92196a32cc6490cb109d6115827484e708ac1394271845609c22d1c5810b4516762c0859c8b4316042d0450189221402256c48d09592d560578eee895f123425745478c96151a330c6490cc1130624784c085a708b416942cf845a0b3a2a2c64b0a89152632585488a97192c2a547e58c9a1f923f4c64d0fd10e161178384870f08bc1c34383845e0e0a587c22f1de52c360cd841883ff193c0ff41f98c9e07e20fdc64f03f507f632781fc8fd719343f54a518bda2942585c22b18c10a7616a829c957f17b47854aa98c9e3c0a100c64f040112ee25d85cc954f07ac30085368e970644124c5dd0c8206dc3a58248954b06441e14a538c9612e42e643b787c606441db4a518c9218e42b6865a90a3066c0e147ad8bc61d8442f88510f59217e2f1863510bd27fe0cb87ba855f192410382ae90c705ec43149e58c8e06340f648b194aa058c604489f923222c241fc89f107d21ee48a887a92db1e4c3dc492581823a320b5c64f02d516462bf8590924318bc48bc163076d244636c8c00921f12dc269486b921221ac191487f8c6621fa481c5f70f6923f63c787b491e721143a783c2901b002c46f880c91e306340d948ef80e206da476c64708be3be20ebc64d03ad239e2bf815d0b25234e04881be919b191c22d8ef8904f227c41348bf924622fa0dcc6c50e8506be0dc85a9035d232e22e889a907319241038838918b16a42d383c28b3716042cd423b8b0208ea454c5b90b961ed2168c37505a122363cd888d0cdd2296078821e900f175c403489b84ae0f0a44bc90910d52256159841e8b3f16042cf488d8f920764440841d1e123d22418c1b10c6603044188f1d03cd217e2bf816310bd221e0be8175004d220632781a303b2080243fc0c103cd21f627c8620879719240eb43c98792172c1e548798c5e058c0c683b690c7066c2f581c090c31834307841a90bf1d842c943fb8c9e0fea42ec649107121660488f2690a33c9448b484b810e01f401348498afe12542c74841924621fa41cc5f10cb91cee39d882a906b248c46985b090571e543cc868c903b249440dc909118920660b18761076d202603981b6900f058c0d9459f82f6167a402c6cb0de51fb63c987b48fcf01cc0d847bb8c9e3bf22ecc5d90ac2194a287c5810a1d1ece44f884a8f5f18e42b7865a8edb21141df874f923222023a5c8e50e57246441847278f221e34346471f8b6220b449188d28e0719340fd861f0fcd1ac60c884510d61119e23388408d63177432081d3013e07b2343c7c70f8a1a32337c64d0f921fb2336c5810c76167a334c5810b3d166e24e859a8cc716042cd409f924e06ca04ec09d001a027a2a1c6d70f7114ae39d873f0d19149603984d089ff1dc43bb868c89d30dd420b447386ea106a238c5f70381119e49188e088cb193c0d181fa88c717dc1c643f98c920fe21dbc5d70afe0eda20ac9231241104608781e6881f1e4c0d183fd86ea0f321fdc1a31df90fe62f486370cb90f5625c84ec86b70d6c24243c789aa0f16465891f115d0ef648c88cc876f164c0d983a19196247c417439f8f920e6e3c783978c9a1f9a1c7c8cb123e210a1c6c19b03810dc6473884886df247c41c42d183360af63cd83cc855f065c77e42ad8c921caa153c78f05431de4126c5e90f69092e25b84d0849317743294239807208e211dc63b093a1672119c4ff1e21078e36a86d30b990776388874483af1f240b5c79b0fcd054611586d50541034e343867d00ba09d2004c8e71069001e12580091cba39b417a80071ca2398c14584710f762012061c6a50de1002673682f50012397c0038e510442030c73c83970d421d4406984111cb20c9c19283291c82395c73b8057077a1b04130885910b6246c48e884d10f20dc400185430475034e0048e5f018639e43a880071ca20e5c73682f5044205ac72c80d31cae0cac0a88e41014e0af4432891510f60e6a069c16b1cb2002472f80c31cf21d440038e51072e39b417a8221077a0dbc43e890710be219c0eb8e41065e39dc38086c101a5075e0538057114a0af20b5c0091cbe030c73c8751000e39441cb8e6d05ea088419383250652390472b8e77077a015c360836f05a20982061c0071ca205ac061868f0d3a39d40eb82d90a49075e0b580c31cda0bd40048e5f000e394472c841103ae39041958e5703c60ef4432891503b9078e73680091cbe104417a88ee83bb199c331822110ba21ec12d823306dd075e73680091cbe396420881dd1cee001c728816b05ea088405382bd10ca218c48a891d1cc6217444b87df03ad07760b580c30cc639b417a80091cbe001c728822106520cb41978e591cae390420883bd00ae029c1308249057905ae73682f50012397c0038e51044219ac0a88e57077a05ac73b8329065e3964720841100ae029c130885b123a218c15a416b8df2) (ReplayFast.packedGroup 6 0x228e1808eb4913b117429a481f8086011c2ce45358e6612dc27985350fc51cee07680ef004d190605681048a5f0e5c39d87e88a17158473b44c58dba227442b40e98412120a051c1d903f90166472891e806706443c486230afe177432081631de6072c04f882d105e1cac22d8f43106a0dbc79288e503d6079c2c88f7d0a5e016405180330226131428580e9092e228c40f41d583aa2fa20cec19d0f753f2629e85789f8f00ec0674fc5857e105a7e1c61b0fd13f060ed83829f7f1d6c1c1478583421e127dbc0f103f939ce31c8fb6813f058c2eb81cb013d1c0e739865d0b6e16e43814fbd9f7a28ca739c60f0c1a39cc1cb4fbd8fde28c27ddc5ed0ae2198248bc62f0322245a7dcc1cb13c93ede2b7865e9f6b178c0398d4c86e30dc44414bf98c5612545fc409f8326027c5e946c9896e1b227d9c60d072d094e02486b504a53ec67d78fb108c2115c5914fb19626116460e4faf9f5a114c22f8b149f5b116c227845d166d3eae0c6809f13c93ea6025834c9cef01cc12446c980e639da363c6c90d8e17320d9c19103653e9e24a85908e27106c38984169f4b0afc20e4fa386ba0bca7c6c2c70d193e26121886e8307060c6044f839f121392430c1611f19060e0c18a54830f0dd4430418397f63034555820d042a28045888c110fa21042008c1870022060a7bfc55f0182237a606cf831efe30327c1cbf71f0630325fbcbf715553e86365827897ef3044609839f08562fda7cfc38106ea1e0a7cec5ef0fd910460c681cb0bae058c3178bd50b2623244688f43107e10440f5438f83da0e3c2c94f9b924e23b27ccc8ab0015021604280269f2f0d8c23f4f95880610d27c9c6cb034a09d27c8c60b0cb13e3e1be868c9f1b0f640d948ef87ea23ba7c5c84110593e26020834c9f0f12443104f85913a002a7c1cc110ff6303a7c0c18907993dd62308f749eff1fc46084f7d8c46194a7bdc79311fa1ee41cb87eb0eee1b143434f798b9608023e2c3970fd623f43dc87c70f8a1b14353868c9eef116c7bac0dd03e13dce2dc85b707f93dc60e98f6f88aa07ba7b6c26305551b9637286eb0d193dae13282a89ed30d5c23f4f678dd6127c2724f6586ea3d863e4841a9e03037c78085389ebf1bb43dc4f5d8c0214527adc0df02453d6606f81ea9eaf1a1c1cb4e8d83a63a327aac0710e951ce639e87390d193d4e2e5839691db072c4764f51839607b27a7c4c10b992fe62c78bf90a2d3c2678481ea9cb301ac72c896c9e971acc2554545897215127a4c3351bf13d1e02384ac9e7f172c0e04923896e248a79dc2011e7303dc07d802686e7018c1b948f5896e23d279bc4670ca53cd604781be9e571e3c3f24f27811e0712791c5b50b92070a374c6e90d193c862af86529e3b0eb479b83b29e37172c0e24f0d832e0712785c5931e4a238c3294f098b5e14da783c49309d53c0e22881d317a53c0630081ea920f17944834efd80ba0aaa77cc6391e5d3bd62e3854a9caf030472b4ef383220f9c4034875896a21d2778c4930a210f1e24a862b078e1642746c45913c939de0c680df036239d639588c29ce7172c0fd4e71896e037c73888c297ab2f542c94e71913e134a736c5ed0cb90af60d182bc9a9f17843af85a3092613546a784d09cc71e6c3f2487580d613aa406c80d10e923d606f88f49cbf1f241cb4e5d9036211a473c75f11cd396636b84d29caf18cc1b788b903ce18042884e5189f61a323aec79706f21d72723c08d0946139a720c1d9040138ee01e8098878b0f142c7415b833e056a461c845118623d26a7c5af0f5206da2a0c5af09a1140638685410a0135360c883e7036d352e25b853698c301042564c15920202625ffc4fb0c4123e60d288f897fb17bc32c485f8c6a058c790885e903b06340e581ea8a6b207429a4bf9917a233a3c2c19d004d056e1bb815a8f031acc25746778f0a19dc3c04bf38bde19825f5c6010a6d2fa60ce815a97cf168c12f83b2922b18cc0b18807092a24525efc79b072d2f762f6865897b71aa42574bd78bc6058c42f8bd5874206c2553c26307a1299e31b85e50cb1248e2798534923f18a45e8491d86ea0f2248dc6630cd205f425749198b8e1ee248ac3a10b21242e31c8658921312e427249078c6e19723a5c3e30e95240601e80410b39017e0d2805f0b9923fe252866291f3067c01348f58c862a9a475c57f1e45237e3208f1a91971e2c46545d98c82176211cc6a304711bde34886f68447088c47f436d87e2299a144c2891e750896112836c91bb08947a548db8bd63c520f7c64703dd0966111825886e708ac7804227844e0dca12ec22304b90986111826084b7088c12d42b9844a0ae215ac22505690aee11282ba856f089415b44978912125a24cc4890931126e244849a846f088411b423d844208f229bc6430a6d164e2bf85928b1f15fc2c741f38c8e07ca0f5c64703d507c632381f08fc719143f1453b8c8614ea29ac6430a6914e63218538846b088411a4815922a2052444c9151111228e48e88a2909f247442748d9923a23e245ec9091179209648488248ea724643a945b1923216c2407c91f101d22e648f88b8916b248c45a489d913a23d2455c89d115513de46f84f6902f237c40b488b920e222a338c91b0ce11dae48d876a91af246c480475392161d4a338c8eb0ce1181646e860491ab)))) (q (q (ReplayFast.packedGroup 6 0x18543098fa481c7185430980e3080a117c20e8b7281c7350c2e285b301c6102c3f88df1074a37cc0e18d9712bf06b452640d985c23614056812d047e09144af80d9019d036e470850881af11646fa40c79abe035c06389d301b5122630a86130911274e11f89e913a6257c4f780d90c9619244f990250af2192c2e185c50c9e36340568107020609ac1e849ef8c962ed24f4c95f13d2192c0c9845f03e2211c7a1881b11c203644f78bb481b3032c06c49ef93e627bc812862509e6194c2d2853693e705140968d8d0aa22eaa4afc64b0c9a2ee44fe8145019604b44af8bb093d3192c3278aff13b60514065812d12be2bf24e9c64b13d22de40a280cb025a2ddc4afc5511b19036e11f8649177d031e06b802b047e036c063880d125a19245e1842b153524b63f88bc8901b074c325864d0c922f145dc855911122e0440688e11e8610140f7480d8c9a19245e28509177a20342ed85dd179a293c495c7791ff922263268649178a192c5dc85590b8a16cc78188471e862094470812300d614245de88890bba3c5452748898c9a19245e2864b17721564406c6530c4e2f3a284c5d11ef9031e11f86150c261934063841d171d031e11f86150c26170c32485b3018e2e2420f83a717861fbc3da8bc0818f043411f82450452192c30a86130b8619242e280e305f2117c20e8b65170e257c5b98559079a0f441bb826b004e02b406385791b1912261ba841e81c7038c3f88b8c81c7192c30a86130c0e16cc20f8375074a0e9c33487f1176e2dfc5dd8559032617447be846703e1036e11f815e81af00ac6af823f01ae04f406d80e302bf193c3248b030c9a057c58440e38c96193432480df01c62ee211dc64b0c9e2bd406f8b6882cf192c3278af901be2e1a0afc7f1160d038e5d987f1176d036e173864d0c9227f44fa80e30ff227b206bc02b014e0bec1738d5f01ae11a40af810d1b6e0d1c37e886d1052036c15a415f9abe00ac06b8469014e0bec173823f01c604546aa86fd1dee0ae2071c469014e0bec30a861313ce36dc7d286fd13d6036e2028e2081b31fc44fd40d78c92193c10e82e7047e091c324864f028a032c10d86150c2617142d981c307560e940bd841f1f52035c23b8e131c0a385c7078e0d08161f542848cb081af2a645ce842b170500ae1738d5f047e192c324864f204600ac06b8d4101b2360c08a80db043a05140658de11bce11dc5cb8b950aa22e4a06dcdeb0b8a16cc10781c3075637bc3ea89fa81b337ac32585c30b8a193c2d9812d015a040c0318dcd1bc2070c1d583a51bde377c1e787d507722dfa06bc02b035208fc12283890c961924327813d037a08746f08a8d018e035c8138d8281af192c32780db01ae276c07189f081af192c32780d701b22bfa06dc4690c96192406d809b00ba3734180815f023215ec6f3415f88d2193432489fd13ea0d1c43888890fea0ffa06dcd950c96193c2d9823b01b6276c49689f113a624ac4f980e701ca057c0b3880d068d036e325864f0232379c26e8de5091200dc06d8bb4951b04f47ea8d8312ae379c08c902492af1924325857881b7037c06d80e112ae2a34580834902be2032015cbaf00563652813c05b02054096325864913ea27c42a889ee80571924327821b043211a4086813d028a032c0968d411bce360c029802b069e21c440a807b0986132412f8de4975f0b9c6f5823f0c96192432783ab043237bc0a280cb0faa379c5e18bb70aa22eba811d0211bba0b846b2502185aa0b6c6b3501d8b82170c2e285b31ad93e263ea8aa09b6f3e241a34d5f847e357c16d82e705c236946d98da71b5611dc6db8db51b4e40846d584770dfa40726dbc6fd05fa0d24436886f1052236415b840b1b520e9c6db86991015408617a82fb05ee35f46d1901f8da22d7280ec34910da20a415b84051b59406e0188234a02f192c3279016a0330bd4325864f05f20c146f68d93202f02d4031810aa02b192c326864f17962c145da901188c21ccc711428fa02238446f9828f1b7d404e2fb87b8a02340446fe82931b79404614582971b8d3b466fa8ddd06263802737ced105260a447374ed19da20a6c727500f875e16641d64f899f120ae2805c0572015403619a82cea0171af41808aad86962ab412e50098be208443d75007896e155429b50058be2084c0e04fb784123eda801c0ff11013f5601d812b1fa94006382872489631384354804109613ff62fb817b0cda3ff42d04f5b8aa63d6a78fc5931e3e21fa5fcc5d317f13ffe0318fd09ffb1e4c0cd87b703863fee02086a909c212ba7fcc25708ba3b527fbc35308fd3fd64c2893f07ce26d44c2893f122e2532488cb611222303a7f9c3b302b20e1a7f8c46906c2083c0c14fef86160ada7f6c00d003206027f5c51d0af1006e00d801d10553fa61ae847e9e171744785448386c2120a7f3c82711d13f9610281fa9fc703040944fe186c211fa7efc5650cb13f7622d8a068103020401343738da20dca7edc5390bf2194a7ecc0fd01f2009a7ebc0471fab02b4067404d809201342ce4fd38d021a143a34fd184f21e6436887e49f9b211c40d88450c8e037c25b85b10bf717ec29b4fcb8e822d62587c5e50c6e3f2c3ab8b0f1f993f3e0ec82189f9b1dfc359859c9f9719a43318159009605fa779c60d0c1e107273bc0c10aba048a5f4c5e70475) (q (ReplayFast.packedGroup 6 0x368410c80cb028a04f46e284ed1a7a13345d28ba30aa22e8209cc02b1ac237241728dbd1b7e11dc09c82b10372023c324864f0dbb08746d041398c9619243278b97172a368410e80cb028a04e45c940d78e2e035a161c349111621ca0dcc6490c9e038e10d8da081af36ec30a861305d60d441a9841d1b82035c2028b8281af36ec30a86130c9e10746e08405089a2be201bc02b1ac20b5c6de803701ae0b0c07181b908ee36fa0dcc2df1b8e0b5c6de82c305ea06e2348c0570d7a097218bc7ab1b7d06e66e4834910e20c5c348864903721b6c3e982e78fea348a0dcc64b0c9a1ae435d87431b95038e0718db90666372c3ef8dc081c70bd4325864d05ce35fc07181b91b95038e36080e285cf0bd4058864b0c9e0cd46e08dcb08da1b041a488711e9a097402880550206051e0958d3c81af0b5c6de80b10c96193c0a3815f1b96035c6dc83030d82038c6bf8107021604340288aac81c7015c12e841310da1a6a06bc15f1b960b5c6de864b202e35fc18480d704762da407189e681af057c6e582d71b7a405c6bf8309054a34f408a8a0902be372c16b8dbd0612192c06b8dc50a62311a0a3c2d71b7a0b7c6e48dc7028e405c6bf82db1b960c24173810d069621bc46c85298fa61bda173cdc71b961aec6de83091b921bec50486910c96192408c8dc51b7e11dc1a4887110de0c5c46c86dd0e36130c281857485b7192c32682e6828f0b5c325864f028e35fc0838243825a36820a3cdb91b8e36f4180900b055608ea01bc02b1ac20b5c6de82df1b9202c4325864d006e05240a390171afe090c6e382db1b960b9e38886d10e990b6e325864d0c9e1bec18486bb163e312c39a80df11ae2262121d0171afe0b5c6de864b0c9a0a940af8d3d1b9604541848a0d1896038e29880e2828f36f46dc82ab02be372c37d8303028d057e325864d0e221b143a641498c961934324864f16122f145dc8b6f01ce35fc08380cb02622ec409cc5511b8900de0158d6105ae36f416f82bf006e19343278b091b8211b4072cfe9167d00de17a8dbd1b923584058864b0c9a00dc65b8b8f0272372c37d81471b720cc46bf80df0a6236840728a22828f192c32781468273192c3268cb7066a0ccc6bf80df1b42288c09e82a8806f0bd46e48d610c96170c32685c5006e04e46e58335066637046bf8db908a211b402b8259082621b41a380df07a2325209cc2f50162192c32786fb027236e40a3c6c10e6a241446b8f4d10da09741a5805100ae04340818d7e8273192c326833104c637046bf8451192a368406f8531143a03960a28dc4806f0bd46e48d610c9619345dc80371b961bec0728db9066235fc06f853113fa038e6e280d7828a368201bc5c30c9a171419981471b8100ae2e1864d0b8a193c11f8d5f00560b7416d9021006e10040718b090272035c6bc83331ade051e22883d11701035e200813905ea19343258bb90c9e2c246bb86fb01ca358c1988d6f1ab6100c06f85311ad227f46b9814901ad0396326864b1772193c58486c10e6a241446b8f4d10da097412d834b01ca222209cc64d0c962ee43278b0916de039c6ad80b5202e2d5c6b183031af1038e11f802b05b600dc49685c10b86193432485c50c9e16cc5e28b0308b235b2063c0b516ad00de01582db1abe08fc32585c10c9a192432785b3006e2f145d98b0317120b1c15f8b6b0e66039c6bc8d5b0e9a041c3628133027235d469a84ed1ae613345d2403780560b6c16e8d5f047e00dc15f815f0c961844326864f0c0e24b45dc8b6f01ce356c08381391ae6149c2a88bb0806f00dc06380d70c9a2e3c3278af90b8617146b7845f079a2dca06cc45f16e5031e325864f029227ac0b38d5b016a409a01bc64b170e18443038d730a4e090a015cd5f047e1854309864f0056359406c806b006e05741d281bd083e35a4063840b15f229140c685dd036220bc1b78a970123072c31481e6806f00ac06c8d651abe08fc2e085c30c92171432785b3012211a401b8219021a0d840998d671ab6029c17d834710da20a415a84051ad900de11f8d5f00560364303809108d235741c4864b0c2219240d4820f01c635cc01b85790af6137429440379ad6192c32485790af6140c28c84c309c635c46ba80370d2a125c453888b0f560ffa071c9f70c9619245df85591769024632586490c9e086c10e80910292051c6b58d731ace11dc5cb8b950aaa2e4206cc02b1aca08fc30a861301b2038c1d2841f1ad2102c5c640e39ad634d42e285b31aba070c4af40d981b21f446bd40d99a6a359430a86130b8a16cc1d383ab038635ac20f8d691aba06b42058a4481af35dc69a85c50b660e941d38d5d1af6070c06c8d6a818f359430a86130c92107c42d8d688057357c11f86150c26192417382e10056031c06b880d01c6107c6f8885b88162e22406c64f0c922c0c3258bb3027a27d406f8d85015a409a06bc2e705c2031c6ff802b1abe08fc325864f01ae20341d380e31c0604f43ea8b0713f6037c5db480d8c961854309841f1be2102c0b38b8713d605140658dfb048715445c240e39a8637fc2e285b3074a0e9c6cb8e031be6070c06cc7d512bd035e17382e1018e37fc0158d5f047e192c3278d85025a02b4083810305ea014402d80631b9e03640af89d3101a038c1da825910b6090c06b88dc901b19344068b8e93a7) (ReplayFast.packedGroup 6 0x3e8c59741678c9a193c0b3825b08ae110436e82699f462c5a12dc64d02ce193c58f8b09087a05c67d18b3e82cf116421f845501cb2dbc7d18c4081b319343278fad01b23ebc58f84511865036616b83251ac60eec6b5404380f200dc1c48d6705be37fc34e8237109a214c209888b008603646e780e5077637ca072c2f504b6096436080571c020cd46c240d987120b7c6ff869d046e213420988531116010c17a88570b2e235c058822d0442192c326864f06660cc47008d8502e20364131816701ca09a45a18453164d09a6325864d08b2114464a40e58c9a14c42998dfb01ca116422880df1b4e051450e40e59a6619343278269165a10ec07242698812100c20386fb0c7e193c22987e10e62256c338871b0e3218c43ea875311a9059e1c4869d046e215c2cb8855102e193432781670fbe2cda0b3c64d1b4e059c13480df142a117c51142698c96193465b845f18f9059e37d869d0c961924086813d028a350c6fd802d00a601ec298871b0ab632ca06cc64b01b209a40b38b8713d614c46d382b5828a37ea134c3b50712192c32684031be20ddc6f9846b07ee06a413484591772259c06f8027019227f2134c6490c9e2bec4ac847d004e032410c40d98df6193c13b80d90d721cd4229845915ed05c66ff86fb003209ac13280d9080637c41c387571016380a06cc64d0c9e2be406c8b8e808702c4116864d05a62d5c33e86830d0a38040b88dcf202e361418e86dd00860064134838710e637c42018c3280870e242e185c504f20ed41e68df306ee11ac1fb80270076010c6a181ad1b2d05c6325864f0d820c6412e805100ae042c6c24079806e00ac1c4864b0c9a01e46b382eb1bba10140b8884d082620a44018e010e920bd415b82b50cd60014053825d1b0a0cdc6e74171844217042e185c50b6608e411a870f1bee00d4701851f008a365a03cc037071201e4266833b109a215c20988290b2e1a4440181710a5237a20b8c6f70dba0a8c6f081711b991bde18c831d1b9a2c2c6c146dd8c9a193c5b28b6f08b22bd2348c8031aca0b946f5433b844208e411a8237005a00d434b86a10d3a0cec23a82e51ae234d46ae833d1af51336326864f06a20d4c1618405098f2e0c57c844d171d11d66aa8d9f1c6e389c19ec59909610b0e6b282e51bd6090e34e86fb046e04be42b859701af1f4c38c4079806e00ac1c4864b0c9a035c12180791bd21a5c11b884d08261d241978d8305ea0cb43488dcc80f304bc06a8c050622038c196807905ca358a03cc0790dfa3762097c64b0c9e0b0c19e82f11b2204bc1978106867b192c32682e51ab60cbc3a4433b9c5e0b946ba42c38e2e1bf407182f5065a0cbc03c42438c96193c6bc8ded1c620b9434b84051c6a08dc37e884d10520adc17a83111b2604fe097810681af00dc1c480d71af237b417284051c6a1bf434e8237109a20a415b8fef0622376c5858d9281af0e24325864d0d8a050c3a4874305ea0cb419786f900f237ac6e68d830d3a015c11b884d082609641dd8de080f301e46c88d810d3a10147f78885046d01e60538c0505723764432869d1ec608da01bc02b0c2a184c6b080371b7601e406b813f1b96090c6de835106aa0cbc20e8dc11afe10140b389ea8487050c19f82ea83731934324814799c633843f88cd682871b14325864d0e0a1d0a09fc0d71b7618543098dc1027e36f41a8841d080a2e2a09fc72d0c96193c19f833d067602b403182430205035e6dd813f1b7a038c6e58dc105fa1c043ef847501ad04fe0a3864b0c9a04fc16187491b9504fe2e285b3028604fc0e281b8858736ec325864f020e131c6bf8889062a12241ff84051b81051e6dd864b0c9a193c234814706c20d7408387491afe372c0a4c3150476279a0a3cdbb0c9619243278dbd05d6038c6e5870105fa051c0838d7f014e36dc08c8feb1b89051e17e87010c96193c08680c51b6e0d1c00280a710e235fc7a6810b00c636e409cc6c104b9035e325864d0c92035c08680cb1b6e31446258c45014e15446bf81311b89038e325864d0e91035e325864f020e35fc17d831680f301e401580e31ac101e606b803700563584324864f00f21b740a482f50352371c1c4846906a636f41618dbe80f300ac6b0803701ae052417a81a91b760d546de8079101a04e203cc10d0dfa0d2c438886d102a20a415c8001000a029c03c81471afd05260a484c706be023c15844c79b76192c32781071afe0c5c1888dc0862f192c326864f163e312c06f8a0c81af00ac6e380371b7635841c4864b0c9e035c07181a9099a11a46df84c7020e35fc18b8dbd05f60b0a263c5c50b66032c107836110b207140e08dbd011e04ac0a0817b1afe37147a382fb1b86131c5b344cd9b8e36ec2e086490c9e16cc6d0821d028604f40a2812d1b7a34f41588dc509da35fc17d84cd16cd038e324864f0dee038a444c6150c26370420e88738c9a193c7d846f79b42192432786f704320d7409e82b0862f371c2e185b306ba1ee418b8bc687ff192c3278b151856037c50340d7805600dc6b080d71b9204e430986151f4a0b94324864f07fe3db415582b10456099c01d8da1027a08640de83b3075a1ab43ab8387003e0094067885b8e421a321ffc4691b7a0bd46e383891b7e1bdc0d482c38f560b0c1ff480d841e368237bcdc70c961704324864f0b66))) (q (q (ReplayFast.packedGroup 6 0x40c085810d066e02841a340398072032c6c940478c9619346f681431bd20a246e68f33066e378c6c1846d022a0d1a021c64b0c9e0bd402380ad0216041c031812d1b460bdc6d240358006001419f803700560e24325864f006a0bac174804305ea011c05680530216350403182f71a7d011e17a864b0c9a011c799807b1b060bdc6c0407b85f60c046e640479bda0bec6c94043808e37b46ab804300a6364c6028ddb007601ec7188697046e213441480cb8b2a02a62028e2280f70174152809b09c638b408c89f680a7192c327807a808f192c3278143008e37a46a9805300f6363a029c143180a00e46eb40478d2e08dc427886f008e0d242368d48808f192c3278053008e01ee05680a8808f1a5c11b884f10de011c1a440538c96192428e81410af1011e34b8237109e21bc023834a80731c14325864d0da21d0a01ac003000a00dc1c4803505be35e469a81431aea1a5c11b884d082600e4022c0451ac60ccc16d40458c96193c35e825d00a2015c6ad80b5066a042a01cc64b0c9a193c17a8f331ac60c046ad80b5008900d60018005067e00dc015838905e602c401a884f10de00e417a807b1aae014c6c980a10c96193c1a780dd01c22d02050c4771c2901ee17a80e280a7192c327804580b6042a021c13d1b6900e61a4846d005311dc7054003806e0014021838902e2000c16f8029007204fc0224035844208e411a82370e1e00d434b869d01b1011e23b8e0f0232361a022c037000a010c1c4817100060b7c014803906920014324864f08d211dc10e8daa80730e2417a8303061200e41218d908073192c3278107202e04ac69f402985be0e240b8864b0c9e00a417a8303061200e40228107021a0d3a022c02d046a215c2cb80d71b2100e601c84771b0d00e6325864f020e04b480b8da280530e240b8802906920d2c08f846d1c3500a61c4802d046a215443b82df02e200a42618039027e255a01cc5030196146c01686490c9e00e410e8469069100e66d98daf0d3a125a014c64b0c9201ec065857a80070e2401b8005008605c419f802b05d6000c4268855082620a446b8877102e00a402286a30072011c02980a1099204c428e807a8263379c4018e1a81430964325864f092e140c03d834b021a045408f8d8d015a040c02880630272375203dc64b0c9215ca029c06b0c96170432485b30986139c28e8579021a0514098807b00a635f2023c04500721a8c38b8171008e096c24b82590c9619241a5810d04d202842ab85611a1d09a632586490a3a15d2050c64b0c9e028212dc2590c9619243278503069604342ba825b0143379c6a8870116be0ae46c680a1204d096e32586490abe154c2ae8ce8815304ac8134047808a130c24c84970afe18ac12c80470e022d7c15b82b9015602a431f834b04b6145445b88bf116a1f0c39b87350d7e14da12dc64b0c92157c2a98d0e808f0d2423b8de08053000c1c480470a3e1abc25784c304b600a2001c389046a000c11b402984b21abc023851f095e00a4380884d10520ae405080cf027f04341a540299bd204fc014425b8d2e1aec262823684b3192c32782f505fa0c0c1848dcd1b06018c056810a827f136c6f3811f069501166f288031c3100a66a084e11bd1000e35086970d46199c332868f071200a40008003005a00d409f82fd0572219443d80451b3638a41d48e090816089a022c51f095e09640228e331ff6356212ccd3909c236720b8c22110e221b47b18829047208d411b8001005a00d434786650d2e1a8434e80d905be04fc17e82b8827f37946ca8def0a3e16647d440d988ea38ba021c005006e0e2406c813f046a213c437847b06920bd4021413f8d4235ec34b8d750d4635c401680351a6a0cf46ae40438c96193c1a48043069d03661c4864b0c9e08dc427886f08f60d241a782f500870c2408681071ab500162e085c30b8a16cc02180d9000a0b5c6b640a780ae0c6c09c4005871200dc06c833b109a20a4021813f000a378c0538c051b160cbc71140a785ea05c405382b90dfa40741728e20800b0bd419d884d1052104c161870116be0ae4002813902e3362c1958dd2827f0e2401b80d90676213441480430c96193c6b78de301c6388c5af813f1b15059e3a48db481af1a7437d80d681b3010c6fa40798802223a021c03700560e2430a86130c9a192432780430802107420d82bf06ea01e46b382df1bfe1a7411b88531116224c06c8167184e2c4c2268c1f086a1f546f9847d1c060fdc1d481a91b2e08640d6813d1a85059e325864d02ce117c6258da71be60eec6e7901705b6361470083170a620ad20b3c3890c9a193c58f8447111d036606c8df30776373c80b82db1b0a0c7470040d98c96193432780d915ee2c9c59687331c02057c072c2db05550366325864d0c9e118464a80e71b0a369c096810680f3193416c82d700f20364072846108922e047d18c8c81cb0364326864f15ee2cb47d1844b16490366326864f08ba116c2218171161101e6326864f00f2036458f8af5088e09a206cc45f088a039203cc64d0c9e2d8c6138b131f46113460f4043806e00ac1c4807900860b6416b833b109a104c06c816705ea0c941938d631ab6015c12c41678c9a059c12d840318662e3c2248fa31959100e12d8167089a11846148fa30db9096e0b3864d0c9e2cdc58a8af90896) (ReplayFast.packedGroup 6 0x11a400183890c2a184c015840108360dd4029807903ca36641d283a91b823894259901a814f3f8410c40798086184c30a802b08360dd4029841d080200a42348003071210cc4488f632036370416e83a71c423e2471240538c9e01e40298af508be2d8a03cc64d0c9e2c2403c8b6e80fb014c584807988b62e02029c46108ba2bda022c1c70fc500ae02180530052192c327802b008a3f8408389e70476362a022c0530c96193432780451b1601f403c8aff1612276c39983611c4637d416d83011ba501f632580dd01ce3f844f840458c96193c08380b506c22d5c0228e2280f3192c32780e101ba2bfa015c0430052192c326864f00560d84083874900f21b7403d8d83063a37b203dc3130622364a03cc64f0c96041c6f18d8b0292388a015c043005211a400180bb0c96193c17482ef00f601f46f1802b00f2043411d81071b1500ae325864d05fa0bdc0158e2280fb192c32686dd05f20bfc1838dcd1e6637b203dc64b0c9a37d46ee86dd06163b447998dce80f30d1c43688290b8616cc6f18e0b014a36dc11287010816388c7038143074a0e9c70e8d990f6e38943d481e5153d015630385b3074a0e9c33440398b86171401c40439fee00a201cc3cd06ee0de413740298072010c02a8351008e00a202ac0430c2a184c02a8fa501610156021802906aa04b2014c0290071010e02180cb0071011e236846b1be5010e01c8043008e0d7c03e80e2808f1854309841d016204b408f8dac808700e4326804300fa0d7c03d87f91795010e16c80790006192c3268da102ce0e2480d88570b2e035c6d9403980f2000c1c4864b0c9a193c02a804300720d7c03e81070e9236846be8db52036213442b84131052165c0538b5f1b46369415182d91b6214a46d940398086015406c8079000602ec325864f05e60ba401c811b01a2011c00e80210216039208dcda702360dd46d6804505fe0c146da8da306e635f208dcb5b1b5a0c146be4039800602ec03c82e905e6010c02a80d9071225c40688039058a02846d640d18e1608bc324864f00fa086c04782a905621a94365868d06f20df406882d281cb011408d404782860392022c045060e011a022c0451be9046e6c98e23060a3802021c05501b201e400180bb0712192432782f506a20ba415f82c1007201f410d822f0b8a16cc04781c3055205640bb826304ca0e1c34480268073192c3278da11b4e406c427886f068e043408d8039204e010a096c07d1b59036606c805501b201e400180bb0c9a1924096807d06be0bcc174870b045a04d409b8cdd19b604e43f78cd88273192c3248ccd0c9a33744ce83af09fe1b8c15582670da2404461d413781b2193409b8ce701b21934325813719a2000c05d8079025a01f41af82e9045a0bcc385862702721fec6724139934e0eb41d7815d0ebe1de427f8cd50dc63c2c15885550126331209bc7f101b2338209ac0d90c9a19243278b3f02632ce43f88b3c825b03641c4800300f2368480d8853112604c430a86130c9204b421581350fe2106c65341358c2a184c326841b195904c66d483891f2a36b2096c64d0c922b6456887f10871036630a861301c601f406c841b023e00a4327812d089a111c2208b22825b1934327812d190e10fc596412d8c9a193c21d8445166d00a60148df4823f192c326835f029604dc1aa80b10e92388c70d8d8b0a622ed206cc5c30b8a0f32065c47908f637ca03ec6490c9e087203cc0d9019608fc114800301761854309807d083e0e941bd807901c711e46d540798c2a184432485c50c9e16cc10d821d0352070c08681330172038c03c407d81b2032c11f82450452192432782d5058a047c1d2837b0256086c10e807d03520434013807912c21fc44b2407d8c92171432785b30436087403e81c28257369c2368dac823f1854309841a823309d400e868c81b3032c30a861301b20e9c20d40d9847e19245cb85b30c9a2e7c2e180d8819708fc065805481b31fd43da8b9a819708fc06c80ca822304cc42582c10171038e32487f90fe62f0a06cc4230c9a192454d87f91545032e11f864d0c922e243fc8b8e8163193432784c70c9a193c0588afb08b22e7a058c64d0c9e10fc2208b08814319343278c29162e1164620407b8c9a19245e187f3178901e632685c50b6627f452789671096070a02ac64d0c922e745cf87f1172d014e325864d0e92405436e40518662405a023c2f5063a0c646c290171b9d011617a83090606362c80b8dd280871924327810d043a34ea01cc6490c9e0434088821d1af900de22a8457167d00d63688274805b192c3278135020d00ae7998dd2800b1934327844b089210f459b4003806e00ac1c4864b0c9a001419f8003006a00b411a884d109e104c414886f0072010c1798d79028635d402282f50e91010e0158037000a000c01a8389005a08d442684131052213c437803910a6224c325864f05be02c434d82f5008604341a28115020e36446c9807916ad010e0028035071200dc0168235109e21bc34d82f50c9619343a48005000600d41c48037005a08d4427886f01420d3a01cc33f04420bac1748043008e00e4029814300a20d2c08a8d8f05123602028c34b021a047c327864b015a040c02887050c9a19243a186b904ba375428e8fc880a7376c02a825d0cd602a415b40398c96193c01c80ad00c6)) (q (ReplayFast.packedGroup 6 0x442015cdd31a921b2c02e827680531bf415c400580520014015833f000609ec08d830705fe0be40168dd11bb6373414b815f1bad00b6183807b203100a60148c54800b00ac19f847f029200b412382290056000c13d85c30b8a03641e6800506f2382c14b82951c3a352406980d0805b00ac19f8053000500ae0158039000609ec2e185c501b200dc1e880051c16370414982911c3a02c46a4402b807200a400183890c2a184c0548037014a0014200841d05b20b5c23780a1086a04e44488f63005636fc7098d6b0d3a00c411e402b805635fc01680511a7a0a146dc402b84f609fc1498291005636040168d3e814b09ec7058dc104fe0a4c14880e4806f02a401c80290c2a184c16a82e105c610740028e0b1bc611e42e185b30b8217146b680a51c421bf41c480371c0e102c21a86df057500de2e185b30b8217146b683a5006e3662054c0390052000c30a861300a637cc6fa8135204211ac002841b074a365c01bc1e515ad0016326864f000a035c01b80a080f71b44139405788be309201cc47f00ae08ac08f8029000609ec1c4864b0c2a184432683610e9204bc096807b1c2a372c12282e1007202e4718829b1aae01741388275012e1a04013817302b500e6001827b0d9609d400e8017001a09cc325864d0e9208ac3098611048e0b8c38a803880f7047c02b812d0712000c014812f0c9619343a4836101520b840a18d831ab61c0409f807b1b15050e1c480030052047c02b8361025e050c18e83151bc502a66dd81c7015104b61c48003005204bc325864d0e920d8413d82310152059c0b8822105260a446f4802b062a12240968e1c844337840e3c315028505c6001864b0c9a1d240b3827b0d9609cc13a848900ba05c41488de1062a04b470541719a820c540968d4882cf09ec0b38e14825f192c326874906c209ec16a82d905ae02a40978e151b96059e14982911c6202c46ab412f825e370418e8c54825f192c324812f1c2635ac37d869d006208f442b85970e3a140c28685791c1d04be13d864b0c920a4c148812f00ba09d43658d751c5e00c437d869d047a215c2cb871d0a0614342bc8e2a825f192c3248d351aaa00c437d869d047a215c2cb871d0a0614342bc8d50815309ec6c38d7f05260a446c780b11a6d015e08f80030712192c326805706c21d2409780a905aa050c6c381671b0102a61c480030c9619343a4812f06c200a405481431b0e360c380813f1b0209fc6ad82e11afd04fe23480a50572219c4498435080a362a054c4691b26376c6f6813f05c638d437e822310ce224c0548434825f04bc0b88d931bb60c346f6417182e20c6c1878d8282e3360418a8dcc825f0b5416c82d7027e05c46dc8dd91ac61a7437d8031025e08f20b8c31b1b0e059e13f8d7e827f376c70a827f1b95015e08f80031b0a37cc6e782871bfa015c18d830d1c02057c6ee40578c96193402b87491c01015e08f8d851b9e015c6f9800300a600a4360813f16be408c0b38d9703ca2ada0b3cdcf1be6170c2e283a51be20f3c1dc8c24827f21947a68261077637d208fc0030c96193c06a810706c2047c6e78df3050a04fa014c029026d05262e185c507a105060318270805300a423f411f84f6192c327811f1b0a041c5ae86cb1bfa37cc14d813f9a8604cc6d3411f84f6047c09f8d8f0d9609d402e8d87052a34da09fc2971b0d047e13d864b0c9e041c5ae86cb023e04cc6d882971b55047e09f811f1aa504fe14c82951c2104d66fa86150c26377420e840501af035c002c0050269035e326864f01422cbc2308cac814319343278c410142036409f40298052192c326864f0e92035c09b8361020e364c3e98d9105b2360c1898d8a826f1934324813703721ffc69241378fe606e206bc64d0c92050462b40298c9200a409b80d706c2050418b41438c96193c5048b1b01be311a0a0c7f1189d035e09b864d01ae1fcc62b4137826e00a4325864d0286378c18a830d1c46374c799814082870b640a0c7d31c4104de014864b0c9a04dc18e83110e9237b416c87d31c6904e632781390896115c230845d165e036459241398c9a193c09c8b3f000a110c06c8b2c8273192c326844901ce334209bc0290c9a193c09c80d9026e04fc58f8c27088a310209fc13f162e111c589413f889a117c60f41378c960d8418b813708be308406f8a04826f0d8418b86490c9e04da09cc6490c9e04d4050836107fe0c5c22c81378fe22c6209ac64d0c9e04d4619844d162904d6326864f087e110458f412d8c9e0d841ff831708b22c6a014c029025a1854309841d026a011c23f80a0826b000c09a87d11c4904d602985c30b8a0e9c1e6811a825b04b418282fb1bc504b66fa83111bb9047e14b82991a8d046e13d8df51c160a0c14a829701cb00ac6e940e38c92193c10d4029800600a402940d78c9a192406b40d98c2a184c23940d798761fc462040d18d960462029c28f01ae03446f9827f0522014a06bc28f04f636f46df8283052a36e40588d3c81a309ec13e828b051a37440588d4680a709ec1478dcf0162350a021c05d04e900ae13982710d9601746a9402980060b7416a8053005200ac021827b052a0a5c068805d04ea1b2c3e98e2e81a31f4c6aa40b180ba01e6365827480a700ac14180438fa6384a015c7d31bfd00a63e98dd8800700a47f480430052) (ReplayFast.packedGroup 6 0x1dc3a5462787c606da311c01d0042123c08085468ad322fc7a180df03e207bc2d78bea84c715a4131443581ba10d2308c23f201d181e2c18f86856f08bc15b458f8c46163a2fcc55919251716325887c8b87129c2ce45c181ce28a22d9c0df1e0216bc29d454b83a6152a2cbc4f90ac615122cac073024d16360f78321112e211a2bac6251e4115ce27980df1e1115564238f43103623847ed454b81ba3dba0a6c3590e7605322a4c45b03962f4a29bc5b71e3514ce0b185928a6305740f345078a0e0a22294c6690b46179c12f45258d5e0d3225ec35509790cbe1978e628a3f0dd47e2451d839605847d5451b81aa3c4a131c4b904c5145e117822d082d137e3cd866f07a6137c21045138326116c44d450f8d5e1ab433145018326116c466825711e513de46387b303d50d7e11f835f05e50bae11f82bf05d51386464858e89b313cc77844cf8db22e62266c18d1e0a07aa264c7730eb9131e02d8026898b06340c98a6c897b0afc17443458182125447542a987e20f845bf41c598aa0d145184199811e0d7c0e282b1055206647d044b3811205dc0df44b18ce22432257cf45024d129662480df14150fde1fb81ee892f159c649448b903e033a027c4a31202207c026804e8913153c49144878a56398a23dc79b07a10fce1f98faa88ef12940984475889211146124473896a3c1a238c2bf1de510f624a843c88db209c468445399120f945cc43db99120f6c633444b89e6104a221c567198510f62ea862b0b1d10ee3cd866e829319340cd879b0292136479444398bda0eea21bc5531e3110d61a2812488670dd4052441f892621d2209c5530a6d0e3e2f2850e85870e3c1618c74881717b425c856709cd10262ae8524880f179440f8332880b125460444038ace12e42f68f8305350ffe35786a509c90fde7a28124878f1ce43f243c58c8e13cc06f8553053207ac2d5880f10850eee2b3865882730ecc3568138877319e4344877e871f0b0c3b28d18870f1a04344879f05250e1633c86810ddd05b6154816d05610dce3408274823f1a0424786850922047a1b1c05b02010d3e1ae8486869716c446a4049809209421a4c23f07650d1e7f983ae867b02b4080433b84e209cc03381e286671794287878100a90cc613a806707990cae26e8901095d0c9647c85cc80ff01fc7b5431785621b9418b431d8a2617e428b431785620aa43658efe862b0b7432e4313847e3e8a186c30d0d5e18843e687248623136c5ed430f8f921072186c6af0e121c92185c70b0e490c1e2db85b907990c1602d809686030f241e8819f07090bfe0c68f5885fb1e6c3f542fb858a107217cc6b504a10bde32584b902910b9622a800485c302d411f8efd01310b7e4c08985004d0b762db8e5e81431ab405042db93ee01cc5d342d387ea0fb45b842c38ec21d8c63542c18cd2179c5f342b988c2315215bc22907590ad606e81ee854b00340078100853717b42b383d4853313cc06f81eb1cba14da042c79d097a3cc2020c5ed0ace12e427284ed0082021214ac23f05510a4e24785830b99032656d86d91539031606280c9004d0a3e2db8f3e851b08bc11583ce851713b427386a906990a262bf862b101d0a1e2ef8631092a1d841e284ce850b066c79342838f36066c553427d87660eb43ab838684d71e6c3ca838284d317b42b3865a84cf068c0ff426381ea1d042a442618ad6196c2da85b90a8e18740fc425d8c563e9a08cc22b0231096e0c8886084b3178c47742538ba60f1a121c1931eed08ee2f38e468473178c6a64237891613da061c6c5018508d631c8fde8463065c7f242258bde23f2111c7590d0619fc3a3875b0fc9057e0cb815e80ab179402a4221841a1c0a0e3c3ab04a506f63678746837318d440c4171833640120b3c213120d057e10287ba8293160421b41438c4202dc280413f8f360ff209ec19b012a236a09cc3b3075a1d5c3be413789e6401a09ac363090d04c62f286370cc5024e246848f0d0219e42f6857109ca139c04986f0825f1e3c809412d891a1a2433c85eb0b3a198c0bd877e82571f0c3df8994823f1d142a5411b93960446399897481db15745fc40cb8c5e032a072c64d0b06123c069c79b01a5038e2f4859c81af17dc2c1848f0f26034e0cd85cc81a3065c23840cb82d2072c1c740b983460f4205ac23f06ba0ac2058c5f711f902a6277841a814b08fc1d740a1a0021c9438387e480ab18dc2ce40538dc61ba2028c5ef0f1e1f12023c0b50e22403201bcd211a561fc4696403180ba025a016c6cb04e500160e989e48007001400183530372001400183530c9a192409b802b9a5e1fe4691400388fe000c09581b88007038c06580030062011c13d8051005a382c1418295005500b600280030b86171401b822f06ee382c1e8828b052a09ac6e08d4900aa0e9c1d2802d0962266c7128d990b1a386201bc0050b86193432485c50b660f3c115826b00a6070c0b9803680a700142e285c3079e09ac11586150c9a19240de815b006f00dc0164051806237d2023cdf51c160a5c70e403987c6027a01bc9a713461fc44ce4031800a18543098fa5008e19243278031026200c4324845919561fc4653402d800a185430886490b8a193c2d9821b043a00b40e18177004e0b0407680c5017100b630a8611005900c63268ad9195a10ac673402d827a))))) (q (q (q (ReplayFast.packedGroup 6 0x165409181af03621ea427a853b052e1a4c35d86db017e062c0c78f84826f070c5348ac5123e23a441388e31172238445f80c109e610dc20981370246124c25a8c8f00d6179c2734519838629a456285f9123e2394395889f11c622e447088bf192617743af830d192210dc09b8493191e179c2d0430d8ebe070c534859b0c76196c6478c9f00e61ea2156c581051e193c3af8ac51302261431b8131071e012c41f8c89041a08841568ca3194210ac3ea870b190205d40ec87bb1e721e1461186b501f2324c3998ec50a320c32147c84f051d21ce3fe8ca090bb0834483484f90ba213a437c31106c921760ec876310b9219e39987e28813070c53484b50972323c2f08408849720f445e883b113e070c5348ac5086e32442cd8c8f0bc201cc2ab824a886f18cc060843690bb322441fcac5085e3282147cac5051e1bee37d8c808f53353c0ae81af03621ea40d5428f993639042e5828e901b06242dc8ac5038629a43318669092605740d88e5700e6202e648859b191d0a3e72f880c8387070c405828f194514c63f98ca289c721bc2b08c8e84ef084413b428f8fe632820e1c80b194632840e187ef193d070e0e18a171016328c644885d193632843df8ac50c6a084c2f888670c8a0fe464b87150cc215fc31c8c91018221cc6478567192613cc302883f0a6206fc14784e3202521ce0e18a17158a217464d8c890e2a18e464882130be219842a683f9192e3284129875f10e5094e1b289030dae094a439c0c10fa62fe20e1cc8910ba326c109848317e1022604481c290db037443648718ef20e42437c55f0bf23c4c648486d88c207ba435c6fb1589219e56281cb03a22ca40af8c8090cb057443f485d901620364068ca290af1a9c36386f283f7065c103885d0c1e07ea405cac51016322442b8423190121862b9883690b32afc64848578f92202c6448ca10ffa0e6c64f480b9016326c429c21309011fa63a087e89017202c42948558a96157c79b4853872e1f24427cca1190210ac56247038e06327a426c6c51ead212e3858ca0903332843ff8c8890171e3c4058c9e856b112415a40a381e2028a1e3c5f30f1e23f43dc87770ee216cc1e348178d521ec240ac7f1194520363f88ca090171fec650480999020e7c65146fb8856328235bc7bb190113b62f984ec8d6b14f43a440498d6a012420b8ef3074e1d5c35b86fa90071ad402447f58f1e3ecc79747e5845e08ac1e4430f83b20c3a3f0c63b093a1482196c47f065a0bf22dac0c11eba237a2bdc7930bee25b43da86a70b690c8e1a183228a6f337c3fd8ce084a70a3c29b815d00d6094a14ec375123a105c1d7829d08f915e608781b0884315e42cd857a815f02bc067422d845e08b42104767832e07e20f9c6cf03e502de05b81048e1b1a1c1e340d38c9a034a161c2c31a5631cc3b38d16837b173438681bc8f8b17840d947c38f260a821d1c5f104220a12166c6f30de21e4c166439587c601c40da42fb87463b22045c3950715020e041808b029f009c0a782fa8f6f404c35380b08f3f080c4ff4781840e09da3b1c20d03f91d763c983cc81530ff40cd891d0f260dd47b987ed09021ee43bb8fcf0d9602a2231c463161a00f40c245fd8f12140229ac647096e039c2fe853487fb1e4c1fe475b80d209d2199c63712020cca3acc1fb114a080218dc78f0fd509de2f8866082a3054413b80670b990c260e5850086070c0c75b88a31d390c0e181830906363ac2181ce9b06063a623a9cfd71faa139a3a5c61f040106ce1ef81b28e6f082c7dd41f1832607c239ac57117b91cc6108885c8e3b1784404471b8c4a157c5e847199192097238bc0ff03461e6c73183d10e7a2d7238ac21310b915ce45f8f43039615ca130c56b04c1006600c801f020914963878bbe89d71494275470f978e1fec5e4470b958a1c262188c5c8e0f1fec577470399421c063fd8c9a8dfb2d345a787fb16910ac610788d285570ac4155805d04f1011e0ec8e5f16b2172c02382008d571fec3f78d2484a31aac128459f8e663ad2024c3ab0091134e0a18f7887333f447ff81a1040106ae2f085af0356134a1c8c5eb0b3d013e2f3804e87170e2c76583991dc90e2e1c583911d9d0c8e12b83228df71e0c071877e8df3078c7a746f78f160f0a377c35308f91ba62b1890882af055c0bf42f794a60bdc2c287828dcf1bb404a829a8b2b15842ca46038abe3cdc12145c98f120f94289426181e60984105860b0c1e151c2e481f88bfb180c2fe810903e507fe0cb820703fd1b9622e82571db919fe0b18faa86630f2433f8797066106960d283cc8dc7066c3c9828c890f1a1c24345b38dce1b8434345a5917e3d0c2d94555908e155440d85a50a751b7e3ba85e911fd098610582608b1f17442c7425d8ba6097236ec62f1e3d00ce1f380328d9f155c7e645358a9e14d2360c78b11391afe2ab88f48d7b175c48a46b98bae2f52351cef50fd516d63ab87828a7316d448c40db8ab21a8c06d44f781be13dc29c46af8686095c352c86b108d1a8e2ac85688cdb19b454546a1800e12fc60a469b8dc21ee234bc2bf06aa0bba348c37f07991a3e4fc8073175112c625887688cfb338c3f88ce08ce331dc3f88c748cdb1fc4542466b87c6232a333ca850ccb1fc454343599a261fc4688407f86b201fa313c0710c4d196e2f4866c8c7f) (q (ReplayFast.packedGroup 6 0x1545f48c5d0926323c3bc84d50f56327a057ca17038629a403980ae816b070c53485e1015f2afc647409180162b1450b81c314d2001c2088c970c6e17940e5818d1eb207ac64980d501ba15947898f2d0d42308a027cac5142e070c534800700b22ca42088c97039606340058c910182013c64785e100e620c431b85e5038629a4562815d02c20e3c02a8333080e317435987791942327c3e987ef1c7a328c8008b58809f01645948a1719222b140e18a69000e104464b800b0c6e179402780910776324a048c0c10ae620847ad406f8c6e17941dd404f80b22ca4037804f038629a450b807116f601ac6488ac5000e104464b800b022e03040e5887f106e15cc64985670466102c25c823b019e1664741404f838629a450b807116f601ac648805916522b140038411192e002c08b80c10c6e26044c2815d02c206b402a804f18ba1de43b98bf1047e0d7405a831709b61f341638e95015e1072037ca17158a32440608633038629a40038411192e072c0c6800b01aa07ac421884706de22e4412887f024605740d6805509263f5c78c84971d2901660058007158a070c5348a17041a07643dd81fd03120354650863500b2325c0b185d70b261ae44678073104a323c5288c910182044c092405990ba002e5628c9b001631742138c8119421fec037400b8492001c0e18a69158a326c31485dd123e238c7928533192e002c648863b11d2209c472889f142e02442cd8059191e05740f280730496168c0948c9f0926129c19f84d50dae1b641478b7a8123001c0e18a69158a326c31485dd123e238c79285330122325a02cc059000e070c5348ac5193618a42ee891f11c63c942998c970016324431d88e50e56227c1b78a17130625fc2cd880d191e01cc0d881af0b5e062c0c781ab09a21b5c34a84930cc6168c2f4817d193e0fd45bd829701aa02f40f381c9040102f605f80bd0ed6228424d4297942e070c5348c8f00e609245628c9b123e23a44138127067e0a3e1708bf084971de432d42499032326a02cc00b1922070c5348ac51936247c474882711ca1cac4708f430bba285c5948219031a072c4f28f5903d6324c06a8f13191e01cc38e81b1158a079423580590251044e19f847c80172b140e18a691936247c47185dd0c52002c0038f250a66325c650870b01231de4381400b942e2b1406085031936001c0e18a6900162ca40488c8f0afa01cc74b8e79013300ec04c810f802e033a048cca1000e070c5348ac50c52177448f88e31e4a14cc64b8a17018222e41b780910c0203f63e9851481232b14060842b190207642f38981130a21fc0ae870b17e219a42d0860d0926128c20e841b1e320b141bd8c930f0a0b7c07e8e408017285c56280c10a06001c0e18a69193618a42ee891f11c63c942998c9706de23847a181e9031a072c048821903d605747498ebf01ba03342be8c230bce3284334842b08e23202003cac5038629a450b875f00162ca40c681cb0226001c0398c8f0492326c314891f11c2238c7a1836f11723d640f58c9301aa043c78981cf03ce324464b815d0bce16842498ca10faa0c72124ca17038629a40038073191e01ac089800b16521d7c42c8ac50396070c53480c1022e325c0b185d711d6073c2498837081615cc6494117958a030431981cb038629a40c68131071e124c0ae8e5710fe210c41e824b03d622f464980d50a2213c4788400782262b140058b290396070c534818d0ebe285c08b8c97000e324431980c1049204c41c7849302ba395c43f8843115e20bc41e824b03d606c445e8c9301aa17842888409191e13c47874249942e2b140038c910c66044c0058b290396070c534818d1936086448f824911c223a47a1882713ca3f8c2358059867e11f46444007942e002c5948113022e325c0e18a69031a1d7c562859b191e178400381b102ba0e3c1868c9b113e0162003ca1700162ca40898117192e1d7c2cd8ac50396070c534818d105a1cac7a188e51eb207ac48f8c9301aa037464d8f2d0aca308c1c784bf1c76001a08bcac50396070c534818d0c5e058c2eb81b1105a20bc3958f4306de3c944728f59039e21fc2c8891f192602ec6488493193613e431c85650a45044e562800b1652072c0e18a69031a1d7c50b8117051e325c0b185d7036220b44178f4306de07ac08981ce851f285c3af854d00da299c64d4117958a072c0e18a69031a01cc08e8117191e07ac421836f039e325c036859b19363244432838e839f18bc0b181e6839b1bb427641378bde0834330400b8016325c09b8c9b039a32243af8ca10ec2327c65082250a6107361068ac50ebe32843b08c9f115210ac35b41378016325c4358c8119421d84037cc9f073e2052005c28f01aa1d7c50b82ad193604dc07f8c23001601b62b0855f1015002e0e18a690bba16243af8ac5130625fc48f88e311ca23a444f872b104e002c64880c1024a048c1a1806f00e601b45bd8bf1039a05740b0834918b9073645c836f0c5216d472b887f0d3212640e681cf1f31002e2c4875f158a070c534898312fe140c2cd830d191e05740398123035e06c405f80bd0b5e062c0c781ab0016134434988ab093504de0e18a69193617743af8ac5142e260c4bf8c930bf2108448f88e111ca23a445f889f0e56209c28c815d026e32442cd863b191e01cc80384b7121e) (ReplayFast.packedGroup 6 0x18e4232872918221efc6018007019a280413087371f6e301c60086c117b1033608680c1019a1f4c7474115981e0454588409181be024208ac11503862fdc3228c0d0bde2954601818d0c722afc11a86591802301c2a6856f0bc212dc500829980e6037c73888c30dae1ee43c382538d9e16c42ff8f5883872fdc6088c0d0fe62fec2538c02822b2fdc3228c0d022a0a645fd8aab039618cc50080b5042a070c31b8bf31f7615342b58c110f7e30246008c070afe12542e9825309e622d43af84e083872aac3198bf70c8a303405a82150c6e2fcc7dd856b18221efc60488b11802301c2bf81c2853312fc5fb41c389e622d438c411595560b7c0d4810d181a04542a68a67080a2fca08acbf705be063414c80c10396140c1608843105e3a3447681eb10da3d445ec8bf7089a2fec0c681a9021a04540ae83490386101424041c3981a18dc2364115821a03340d48c0d0bde070c73f8e830caa101402a838f0d660cac71c8071022a2d841ab8e80838730342f7816103860e3c3bc8be28387058c0d48c0d080a070c5fa8bef030e1972160c0c10352140c606836f117221fc0e7815d02c20b043e9831d0926015445842c1981a302c5f286370ef20b0214cc63303961914279855305323d6427b85ab10861f6440742df821a0b7c26d8c0d0ace138a276c1cb10c221fa271cc07182201bc55544db97ee30345338bf3080a084c26a4405842e060e234818285bf30040868503019a2aac0608503181a295426d821302ce0b7c2028e8a89b72fdc26acbfb097f1fcc60844ab867e11fa1a4c5e10fcd0726226846a80b31f5c5fb805903922fea0d5c449055903f606f8557096e063473a871c80df18c427985530ae6030445b80fc80b31f5c5fb8c0f097e30341108b110692280403784d5180206ac2ef8a55031a1c744168f43117e1afc603874100b203542558aaa89ab28042348c0d09862afc6018aab019a030474382130306295431b85e30956037c23644ab839613340388f6916c101be1a48a01181a088458884bf08d22f6406e84ab157e300c55580cd01823a1c73e8213030601bc08344ab981a088458883491402037425f8c010bbe06ac52a8073099a072c55541ab9802303425f82130e2a059c31c8c09180612540d543498fae2fdc60682151ce63eec4838c031802302424a84ab14aa17c438a860d09aa0d2437a44d5981a08547398fbb120e0b7c38a860d0be212fc3eb8bf71dd224441a4cf5306910b7e16f8c61037d12ae60682151f7630044838c091ce6300c1108b11097e135455541ab9d723d2c25586a9035513560c686bc897f3034110846908fe0cfc24082150426060c533854d097e2c445558a5507ea2d841ab8bd9140206340e58c0d01ba07ac4238825024e049403980c118022afc60144bf8fae2fdc60744ad87ce001a253c6390e2912760608e7a893715ac13b44998ebe104224bc5e100e639c2236cc0d180210e4603446b88f20ab221bc8130df110861ef89168833058c039825d08da3f8a209c2130fe9102653381310d52136c37943098c5a0c22203c1910cd50eee312860286e318a40e58f3711990d261078f2686671de40bf4317803a00940d38292861b1e3c2f985b30f710c262e9859285ef07ac47085a90ca50b863c7884d06350b7e02584ac855b072c2eb867e8547177414bc1910c4d0a3e0c8866b06e23dd2133c51306e2090a03dc27300f61b4c3f542498f160c220efc021004a077c303423b8abe3d520e1c161038508ce472871a83cb01c40f241f3841a0fea0f2c1d30999072660887fd181d070e0b18be0836f072c7d541ad854620120d5c1ab1d7a1eac76141ab8f4e1e9475d418f811e10620c5c7fd1a0d02fe10580be82ab082c1fd412986a20ba208bc5ed0ace3e442a241138be61e4c7af40bd817a097205fc0f104cd027e22283df013d02460c9878b08be07ca036c4b70aae14ea005c1630b21001e6508ac5000e024464d40079942001c0058c9f0ffa322402dc2150901002e03686391922183c3068ac5038629a40058c9702c615fc6508635000e016c05f8ca30c8a1efc7dd8bf3191e15ac12e8c93119213cc45f88b5091207445f8873319023e9461140bf958a070c5348163000e3cac7dd8bf30e5a323c2b5825d192602f646488bf0911016e5628ca100b6001a05ac2151e5d01b65628ca1000e01b464f87fd0fde32246518215062a10ac640406d800e328456285ef0cba016e10a842f1911002e6508007158a002c31b873514ce241c2b7821519121fcc3fe8ca3193e1e3c38486370bca1de409888171235002e650884b19361c043f88c9f054e328a003c981130a285c005854d000e299c64d84e30ac2157c2fc806d191e324427c84b90b2e12742f38be90c761f8437484e70a461ab438286c51202016c056868d05be221c3aa815505ed001e5628c97000e326c65080918ff61fc42158809193d001e6508ac5142e070c534800708222ca4048842f193e32243f78221194502be31785328123002c2a68007142e070c5348ac5194210bc644813714ce2ca42088c968017002c644809110e6327a048c00b19122b1465087f30856202202ccfc30d45002e562800b0df5013e0b185d70db9002e027800b158a285c0e18a69000e01645948411192e063405a80af0122211444f872b036206dc0ae8161071e))) (q (q (ReplayFast.packedGroup 6 0x740f480210f42024c081848d02621d84012893501be3a7c1098ff4804b025c0678105129a005409a87a10126123409881710ec20c0a00ac097019e2534429848d026200540128181026e24ec08889a902c610447538215126504de24681310b4604d44e38015091a04c401281810f420e1449f818d02c62f5c75684cb1d5d04d62468131136904ae2ab86c8823717c410b41058a32264a067c1050a32025c4ae80cf131e046c4cb87ef1329046e11081a6820b033c4dc895d020a07cc08d87c902d5046e04b8f3d138d041604b895d02be063c0f081890b7207643d08021003a046c09a8763020a04ac00385a3129a26d449f83e7124104ae2468131026e04aa09ac2891341046e14489b3012e25740af818f03c2172c3d0809301463f4c337811b13421e841c281350b523b02144c0970a76063c118c5cb1cbd07862e5818903c2397c29d41e1841a24e44d1897b12920f9c0dc899b0c6e06143e48230831f25740ec8021003a063c3dd8e41041604142d7896e831f25740af864f012e1e841c385ed0bca063c0f087ba84631fbc4d341e1841608344988939134625ec4cd8999129201cc0c88bd6831f14ec04b415f92ba063c0af80cf012e0abc4ce87fd1375063e4ae80cf012e14644c7818f034f261c3fe8994831f08c43078714830f1e240c8883482cf198c1d5859c826f12340b3859d075204dc20b41679de604de193847c8257123400a802502fe0ee42d041118b2a26a2085c1d91cbe172c3ac40cf8b22025a05ec6850d022d6420b847f06521d1a05ac489118222e431984f30c86125405e828903c2144204bc13712ba025c0958341137d025e095818f137e005401086810cf202d4306860f0c6e18e40b380970216033c0888213030e069c14986f306ca1d7c4a689b5060724d4208893e852719e43428725062625ba0d3c689004a0e0c20d41878c6e1a2433c8f9d030e1e0a088c18f016a18e40858097137e15dc5f9410b831e059c05a86390c1e18343eb812b026e26cc342868900421a0433c801d042a1d0c39281111d8a25bc1b08fa5069e042c08c87d306063152088c1111f4a25ba04bc18f02ce025c10a8fba812f063c05a8639137e059c09b89b3002a008400e8103019e025c4a689af093a24d204bc5ef091a0054247801d04261954272809709cd02d605a81678716268205ac9bf031e1c5419989b5129a063c4df80b5126a072c0c789bf0e2a17bc32c854d1366059c0d38573018220dc0e7806f1281069e49e84110fa226c20b3c9b3031e24fc2eb81630d92136a095c38b137e063c2f78649026e14644d98987128e072c0d3899702ce24dc199898d0bae18bc0b1812b016a077c32c892f0f7a15341e286c913162afc4c4412b928e059c199898d0c5e24dc0e586390256262c1e2892f042a120c4b54167928e072c324864301ae1c540b3812b12f218e44c6898b09e60a2442188ec834f063c4df85190716261c09b84130f1e0a4c4a38025003a069c49b851306663e74306898d0ebe02d4208892e808b117c3c5804511d904de09b838b937e14644c984e306830e7c4e54137826e26fc0c78935002a00844d0820d1e5e18e406783f90a3200944c989af129a26d40af80c1127e06040b18e7e831f0e2c4dc4137871626fc28c89b30d0a1a0400e818f026e263c4ce81d9073e08242328fb7137a25f44b9874d04f21ccc372813512c104de28c81370682269c1cf8986868308844e541378bde082c3d7851913661a1434087d70e8626bc10581370146264a09bc137022225d41a08992826f153409b43418bde13541a08571026f04dc4d04341930a123422e89ab0d821ef43df81850c6e26dc24a8eec831f26fc28c89b30d0a1a042d987d70b6a13dc3a185ef09aa264c0518111130a25d400a8025031e0ccc0c0893f09ea3a940b189b4831f007434085ef09aa09e40ff818f12c60d0412b8ed302762fca27bc38b09ee16ca2dac38b0b66082c27b45b38a32272c4c9839f137d025e3768096871726fc28c838b132516be3e4864d0922160c238862087170e7c1c541b382c606ca2aac1d90ec50bde31481cb0ab2037c2aa85a505ed16ae10a89068b5326ac36c89628b4726d43b089c68b2b1d844d645918ff6271a2bec7fd138d03c607887668a771fdc3fe89cc8a63160c24785eb01a507962f183f503c9071e02a81c702610e760b581a30e950bfe0e982fe86b708241ad438b8a62272a17dc38b05f60e741c545339e6e3d42298c7f1138d127606f849c8a4710ac4db4519929a10ac4e345138bde19243c78bdf062d0f160c683c489ef1fcc4dd44f58fe6254a271c7f3138d1386101818e89b72afc4d54333891a00540128055066604c214ec7790495061632781d90c0d05c61098015004a05c414e8184825b18dc096424b8bd6092a149c6490bde0a4a26ac7930c9e068c14944bf8c2e184c2e644b19fce165224bc43f19810946026825088db063424b44059a5a1ff469742cf859e313a1abc5650cbd0cae45e8510863b1fbc62b42cf98aa1fc462b42238e260b3c3418382832f088c1c1418f832e063a16fc05f1202025a160c0af00161a7c258424b82f616820e1c17b0495045645b8514819b01cc2ef818d1ce21eac07e4059819a01643f78c1080b3016460940cd822a303c5fb84d5181a17bc5fb8aab026e08342a6865d0c1e) (ReplayFast.packedGroup 6 0x340874053851a014c0668cfb00b60884106855503e61eec0d0813b1456030453f8d1b000e30240c18099189a11747448fd51fae3924205807319d5026604c87490c823a420c1c20d0ddd04ee146805300b608343dd85b90aaa198409d80e8822b030431984f30ae6045204ccd1b061a342202dca7f051a014c0668cfb00b628ac04c8d19168a33ac03785ed1a1212e42b38439022e1984305860d0c1e060c2a38fa50ea60a941458363060a0b141ae82ef07fe400210ac5670cc102660668cfb00b628ac060828d00a6130c2ae8073072e121404c85771f960854797860d0c1e3e94604439780e62d1462680dd072e2072242cff70305016e02d805288e7131c242446d88c214d21cbc847104a048a186c7331899026649280991c950a3668c842b1971014e02980fd8afa3452029cae1197229fc68a80fd014e11b4239805300b2033467d8633002610ac1868c9880a711cc0d1875d06f21e4c14682fd072e187c3e3852300a511b623687f1037e134a236c42718d90c5614b8f8b080d0a661f68bde81fb14a468a40cd819a129c26540cd819a132c31c8ef901fa0c5410a40fd94fe03f426580cd1df20a645a3822104290a6606684cb1ce628ac07e86390cbe159477c8abf08da33ba07ec0cd09963be42c3822101fa32e2066c0cd09962afc67540cd819a143c26584e3046a16dc72f82158b0e3462066c4cb041a2d142658639019a2ff42a685ef042a28ac684829914fd0336265820d168a29fc265850f042a28ac23680cd0b0d11b62d18d0c819b08545158e5f0b6e033457181cb08d90a660c685e10c8e12dc14c45a388c634722c3cd170fde346a287cd19197210ac57040cd957e33ac48582350a9a0334684405383460f44029820085c31ddc17044cb8a1e3452236c18d042a28ac1cf87c9072e2afc2db878719da08d42f084cb1a150bfe1f2850081fb2afc31c8ef90cba197c73985cf0a9a15945158a7f168a33ac68b8d09031a11b417f80fd0f461b3a287c50f15c103962fb86e301ca161a2cec19104b116567fb80588b233fa402c40a780b2029c240450f8a1e10ac68c430d936e1e3c1cb84811fd20c341048a2b19de2eec2b0863e8b0f17dc7bd81be839b02540e6457b8af60f322c1c1c1012e3f1439187211f1d15f6294839f08e515b63398f9f06c911ce2398d1a8a7f06342248f508a770afc18745339a321ffc669450f8a1e14a668c87fb1a2d143e2398d1b073e32e2269cae518de10c468f44738fe23462029c6d1005213fc029423184621eea209c7c90825118e2ab80cc88973e6c11c441383b2193c72f84d316b10c2e348846285f3112c2398f1885e70e0c17c42e985e60ba4287830a8707097c0b342f9809a0e0c17c8528860718e42e240b780ca16ec3108303016d0d9e1b384131586108c632452f94c610bc51c436798be31a42158abc8683083c79a418186f60d9a011c62b0681004e009802303020ada28cc3e31ff1144e382891289ef1184557427d857e01620e0c73f0f3219ba0cac1c1032a09f20d2c91d08760dd436881a488071d241a7840284e7105c7df841c834b09cc13a879b0349139e5e584f717910b6e16d8a4887ab2efc2738bc8837f1e3c1f6839680fb01f41ea8b62810f083c04381be89ef1fbc5e344f5971610ac54e44e78fe22f2a271c5ef04690fc654a83f1158d134e2de84d280a7014c1b240d1840e034226fc4df148e290c52544df89be2dd41f38b9a89bf0f7c5218b7c89b718ec2e244d78ef619a226ac7fb15010b4e63982d314c1132e3678f5883cb03740f24327864e122224ec7fb18e50fb61f6849d0856132c1f684310939132e3e48c6287db1f245678ac108521272002c005159d05961f681650eca3aaa23ec47d0fd9131e1b08058893b127457744b18d521a9c33144a5884e32aa24ecc750f9212462138cbe891f1564688448d8962122631485d888fb1a9c3dc4467885632f2232c7ff0ffa348221ec735042d106e1748058882710bc2128aba87f317dc3f643f384223cd21eacb6f08be2bd21dccce319c21fbc66f43ab8fee0cda1d4c29f00850e2e2de85bf07990e1e1238058870b08fc02c413382660c12056c7050e8d00ee01d85830b0e02b4263438384be200c331418b8316332a1a7c6730cea1d12080c01d004204021a0c5d310910cde3f98d2a864f119c2a543138bea02541ea43038c9616ec29f86208317062c68242fb98e6319c3fe8c748117022c17d42eb8e8a077426b415982b20602149c1d91ec10a2625280dd0b810a163b0843c84df1f24297423b8c4a08ea11ec19b08f5002e2eb800a83df1e3c3db41e18d3a2042057c5d7015d04de2488136823f047c00a41a78c761b7a0ccc7e504dd063e142819882e3178c1f9415f8f92137a0a4c17b029104de3118014826b1e443659012825718a4299411184da0f42014c337203d000647b88fb10523d8c01480010479041631d85c2818f0cd406340cf847e1bca05ec00704ae2f2204bc35105d5024e073844903dd005604b80150afa268200ac015012e16444dc4025847e3c7200ac0970f421a2433c80150efa16ac3448679012e1e8400a877f091a1df402a83a902ba041409686370bca02f432c80cf012e26cc012856d1f7a24fc4d585df025500962a6894d019e025c4d98fbd09da26ba00ac9c71366025c0678015026a)) (q (ReplayFast.packedGroup 6 0x154249863707221dec1038b4f042228c44e187a1025a17942c080d30336075c0a48bdf096a32fc7918cf50d0e10fc03585df010a134468885691159006e1f4801b011e02dc07bc7f71a5d02de04784691e79006e31b808f0f4211a40b88217016e104c26581d90f9218dc2c0801b0b8a057c00c40b788d205c410b8637011e1e84209821703b204143e481d9045a18dc2f286490b0222043cd80f7034602da0b8c20b0516061403280fb150a18dc2f2808f14ce1cd44e38b4f1a02270c67a854d0ad6072c2228efb1a2205c442384f302ba206c6a584d701ce09bc62a418581f62a1407d8637011e1e8423482fb0e6a05840c38b4e81f71ff404740658bca0c12013c1930eda3bea00dc6490c6e16040ec87c90c4213ec27e822d030a179407d8785004e39040328f3100361dec23b415f83b218dc3e48185045a0abc0ec86370bca160432487c9020a188407d84fd0f0a3cec0ba837b03a904165878f6081f705f408240f7910203ec07b9003002a07640d1879b0f9210ec0e0815f065e2234192833506fe0e0428e82ed02fd0c962c08be9020a1304192431189ae1a32176c81f009a0bb2165c4f30835023e291802f872e00bc211808f12560b2c3f9843c8597111c4958336811f0b2c1cb802f084611e431b83110ef2023c0df829c811f11a422687f3150a31d4235808e88f32d3c24f877908f22c840eb84271665127e11284798fe62d42223c64901ae1b8c02843118f2617bc234838f0262012c4838a670f62085c2b7831088470e5c0178637084621c4217c42f087910d631b873088470e5c01782cb086a108c31b8469000e3bec422872b037e111c5428c7504b611ae2f081f319e9111e3f9843118ed061e67a8efb108a1cac3e28186886b0b2c2714423805e0e5c1658779071e05f409885ef08d2241c5338217060a21ba017c02f084310bc68c441b8a9e352a0e1c7790385106620b8fc10839070e45481c2859700bc1cb82cb07d10b7e2c082de866710ac66042cb883218dc41c8419059610f43bc8131071e05f419981d90c9e299c43789c30c6e16040d384150541006600c8aa888333464165c7f3073e0a762178d2e83871de40e1817b053a0b2c7fd8364882b1e4439384ef17fd0fce25185a0879f082c4834397805600bc1a884690a6634521c5c4a10b410d4615381be866f10b42178c7a805f0d44017833686a300bc1f98d2c869b0a941a643078aba10620e4c1c9075d04661ba84e907920c1c1c582c703c60462077c0ef0e76031412284bc8617095c76a42c18aba01d47f142bf872e329205bc0b70b99089e237846a805f00bc1f441e78ebe04763f68006820f06c408e81ce813f14740b78527093e3942017c52b013e0fcc017842f087a28c46978469055e2d3c0e5844d03ce071462a886d01ba211c44b810717920da4113850f000d089e2f786490f26066c1ba83cf04aa054c18f86170c322252083ca31055e2d3c0e58d2f03ce31544368847104a11342f781070dce08d41138cf4820f28c45a78c5501ba34bc6888749020e1ccc75142279a0203042ae843483cf113431781b7000e1e2c0c988ed108621141b7874f00b20afc0f38bc907ba0efc1b5841683cf064c3c5844d039608fc1a8841b0176079c0ae83ad06d611e41df40a5847e02940e4c8e7075906de0cd83fc82a717340f1875a825308fc15f8128805f027c1f9802f085e34bc5428a31087a175c0b1840f06ea2d3c22681b708220fbc3af8059014a2f22017c40107e615fc2178d2f150a27144e080070c8a175c223878b036606441ef8421105a20bc39583a11082105441a8f250d3e0efc37b86c3085a1d442eb86450c5e15fc16087690f8224343f1802f0dfe089c0a988d4835707647d2409f8846027c0d587f3197d06ae04f83f30846330204fc5890a56027c0d58211061506ae217852b013e05541f981ab0a3e0724542451f8a56027c0aa84e3885e2d3a0d5ca8b16a610b463d837509c2316c0d5853f00b20fbc4218bcf1e4a138c05244e18a3e0162185c19b0f260ff4185409f8a5617bc32483f30afe10bc1828007013e084424d87311f7618246978d1119ea174c25b8109169e060c27087490676315405e859e82131e2c32288ed0326042204fc09f0e6e2a14680852f19e90e5e6838a8b0a5e33e204fc09f088e0e5c542409f9516027c5a941b38bae06ca297c19107be1af2295c3f3005514a63c9819b0af500ae01587ff0fe63492232c4651a550fce1f98523885e34aa04cc5f1042202621a2c5d306891476391885a8a1f0f74771408982ee0222271c75f015d134e72f8b590f3237e2265c1a3027d0e8631788070742002a05cc79b0171131e3048a528967397c2e58e40822b154c08a44a782c60eda242c741002a14aa241c3ed02d510f62168c7487ff13d45e143f3873e0fa6211842f197d0e5e2358b4e861b108c65f41438c7a050a182c56f12150a362178d228517075c00342218ffe32fa0c3c42d0a5d053632185e31f6a155c25b882d117e17ec0c3408f87d2147203fc23f04220fcc047807f096605cc062814c83e710f4736418f81fe3c4a087c053021d060e10580a28277165c25c8f670e71043e6698d170ffa3462029c05315c103f612b8ede80a7014c146885301f9021e0bb8086819b083c2414099847e063a02dc20f0901014e0298ae0801b) (ReplayFast.packedGroup 6 0x167460e404786d60ec2004c0a9085a2a1411d830f086e1f240ec8f65073231541cf8d2b000e1e241f3829306d6002423f830f06ba011a004c00703222f2405e8eb3078208244418a3100120a8a11dc43d0b2210b41ad8a31150a18a45e483ef000e064411d83e31eaa142c680855919ea063c688443d885a32fc2c880a9085a31545428bc907de001c05e844f07c60fc221bc53b008d10be32882e6885b1654054842d03b23d94003830f0f920e7c1cc85910ca20b9c02c870f044e11fc3e983e304ae0b6476b442d80b23fa421180a90c521054153842b0fa20e740298b8b094e001a211c42b14e110563fd846687df0e74054432f8ef605f41d940a98ca21654054432987ce0ca214fc3ef065d000634e800080630a7c018424d8f1a093217cc55305f10f0e2de84148277158c09d4195871a06521d2c01b078502a60548c55150a34bc02c85dd01d228c401b83a5000e0c547f48bc8881f12242ba8cf50b2e34021d2ca31150a31540d1840f0f861d743c98fe9197e014c1e88bc908ae058c02180711c8a39841d28fed00f239ba054c2710cca00dc16780590fe210ac3e889c9139633040548fe9000e2f2c0d0842184ae0f8c48b8ed90ef2014a138c20908e506860a082710342390204cc7970131106e00d8a8e861b0c3453b44058fe23302148ced51d8e0a4472a43fb8c1214821cec39d01710fce2c085e902a50e7617e802907390fc603d8ed487bb16042f5817b07ba10da1f4c57f0c5a203a1f0c2f71a210f762f383f285cb310c1728cb08717179c1c543cd8fca3dea0b2c1a90b120592002c00514750f0e1f883dd07c22a7a1dcc4690ffa0a721d5c18d0bc2072c319864509e612dc1a586050fba1ecc7dc43a38a9a299c029432b919e180419543978ae209da108c7310c1208447dd85ef0c9225b41fc819b0746215a1bfc19306950596008867702c9094e25b85df0c8e064c3c4825311850b7616e8304866f0cdc670437786ee2a0a1b6c36d16990dee2d287df0ad10de600d8ce086ef2a143f78a8686db2d443f78b4e867b1ff419bc01b15dd0bbe31682ee8363175c0b181b0866b12b453b432f83520db41f18c8a83d7072c7c081ea86531e24552409986f20f3203fc07f01310176103805c85df18c467d41f586da137a02ec5f11e19010e02186d300ba01e40fa82ee864b338c00d8af080cf0adc27f400d801a0cf2016c067005909e66798cf50ff633c2033c6cb00f201a403341f592da04d413c40c783ea031a14ec29d0036337a165c2cb15a50c861cf80268623276400d8a2685d71b14175430d803628ea17dcb9900362a72166ccd700362b9a033c06705990bbe3dc85f301390b9e54184d515090a361788058844332ec1108ca8849b1dbc126410395da2bbc3f78af0807f0a3417388010ffa2baa018c03f0061009e081802708c90bb667f8cfd0ff63402173cae90ffe2bca165c7ff15dd0afe27a8aa0856b28cc51887f114590aa61dc83ab08090a765698aed0ffa2bba146cad515a21fec56b428b95da1c1c573426f95e22b9c3f88aee845b0bbc02c422798a6313c3fd8c54820714dc66b406180c2040a01bc0370d560b9c6974215946228b43fd8a2e840727641a18ab283eb0ca40ea86b50d9a397a0eac53d1e9107162f6821480eb273c53a8075148d039e0e289d701ce27520e2c0dd01be2ac20d9c1c50366125c67141c596762d442208b328367113422c8ca8822301cc2f0889f0e5604420c3c20907f506166618495198d02ce2c080b280ef06144f68077144906160398071172105ce0fa8f1082bf333c3998c3c82ab13bc0af41118a820d22074c36101d103ee3ce8110804f200401340f784820162052c17306ee075200dc0f70035023e25886f0810b1f1c30685310bd605ec188401b80360a32013c7fd1a45006e04787f707d2055400d80270e6200be2388058804f00bc07d8a30803703ec0aa81850396006c804821118aa340424d8fbb1a22021467a401b811e00bc07d8155030a34bc0e5801b0c5e17542168a1314160b442248a1b0f120f8477d80270a02210c1b580a513f5061607d8155055e2d3a0aac0fb003605541138a8482ab03ec0178155169e024c518415581f600bc51b8b5302aa03ec017801b146e2d4c10587371ce60afa049c20b046100be049802f053a0fa40478e5f03ae001c3c383e1088a009c1b581719f8a0162017c09300360a741f4808f0ffa072c31785d5085a00bc23481d708ea05c417d8c55000e0ad43c483e1004e210c1b580a5814a01620b8c1cb011e0aa45e48c550bfa001a052cf250149024e00d808f053a1ff40498b4f011e1ff4186853b00b1024e04787fd169e023c3fe810d038a0fa404787fd16b212cc0eb82af0e5a0354003846f061e0acc5428c5503660c8444b88328037006c21040858126039c042884680ab136402a415f9f1a10720a4c55309d9051e3128854825b1e4c23e402b8056051a082c5530ae503c610180f0801718bc00540f79002023a017c7a1005d020e28b8082816b153c05a401b8036241a059c0b3091502de3e584c8810b206c165401b811e006c07b8469011e3cf400dc01b040e023c3d0812d0c6e03ec4e18b4f085e0e443bd8085000e1e241f084451df6064c013884506d61d3c1e180b704de0fa205bc17b00aa315405e861100b10216533854d02f6)))) (q (q (q (ReplayFast.packedGroup 6 0x26a023c03306a2011c65f8405008f00cc02381c30445011e1118221019e10ac0198779054209343c38059068e08fc2628651000e19b41ea84511e060f8c42286b10e9e057402383be819f00cc3e182228007000c09b80ea8007061c0198003026e04ec06780d707da3cac39682f70c7619340ef81a707da3cac4c88cb5049a1ce209dc137197e101409bc137000608ca09bc003037e000c1114107884e127206bc187169e000c0c387fb169a061c0df823a8007033c019865101b6035c65f8059000604ec0bd8ff717d2089c19380fb8ca209e2001c7c30005034e32682b70f36034c11e885100be1b5438684c0819f033c07d8cbf046606fc11140fb8fe203ec21581bf198103ee3fd819718e5033e01986510412085415382b48007000c2c085e9034e1de42cd8365049a22a436380cf068d036e01987f108563304153841481af00cc0c3818f054e087a065c42b1665022607d84868067035c1c4803300a6194406d8089026e041c01b83ed03ae2d64003872d05ee032c11387e91a21032e0c983890ba2116c16180ca820f04dc02985d101ae05a4019808903963dfc06d8389073e041c33685290b2a05b2083c1cb0ba218a40c682710bb2247c2ac81071a0233d41ac851b103904ee08681870ca2093a09bc0d701b61242044c08901b710c406bc0db019a035a06dc0d7028e036c019813703922d647e5872d07c104de06b81470a2e08c4168839f01b600cc08680530ba2061c32881c9039a089c0038e5f06e20eec12185b70f2a15342b08d01108a04dc69582790e9e172409d870e839b19441138007091e0dc20e4c0db0111051e2ca80db046200cc02985d1028e05b60c38651169e00dc16780dd000e090c1b8845b108e3d0c2a685610ab2225c4708cf506b2103c25c872d064607341ea41478462035c0db80a281b716540a380d70462036c168839f006619440038059044e2d647f480dd0486116c39686af0e1d051e06b80db073e061c12d40db8462035c01980530ca208843f88059006e1f442fb81b7000e036c7fb8c5681b7194401b85d101ba090c1b8845b0776210c42385610ab2340c792889719ee0d642cb858f0e5a124c19186e90dda0f5206bc0d703fa19c206bc59504620a8c65f831501ae0b9c11882a30066043402985d1030e18a402c8c5501ba152c193814708aa210c4238f4301b63c9444b88e1039214242a68007026e33d46808d11081e0f1c789872d06461c3c11f835d012a05b218ac0d705ce08c4151803300a6194416780591fd20f5465f80dd0ba2152c22a88471e86036c44b88e106b2001c207872d0645035e17382310066035c072823d05fa11fc12a832d0e5a0cfc328822701d603742a584550d49035e2ca8651006e08c41fc87710ebe25b43c986e30bee066c17382a30066014c32882cf00b2000c06b8cbf0ba2152c193814708aa210c7a180db1e4a23841ac858f0a12124c2a68cf51a02294c37084f90a3a0fea173c23101120a8e0c387f108562ccc15182e70b2a03ac01980530ba226446168993000e116c1b880db0ac232d41e38cae85cf1fc419942a399820394075410782c6210c422836f0e56041a138c8e50e56238c1b788e11e86072c0b1818d103a15e40e7424f843212020c7c18701d610ac5a740cd8ce20e7c0c74033849e1944019821480b728744668a0c8067093c066805300b619440c3862904b6028c0eb8f97000e0b9c387819302c60f8c1db83a10fa21a7c0198d2a8073116c01c425b969a1fec5a7424f819a0e7c3288209056908ee3f88b50839308bc11481c88467109c0c740cd819a287c104cfe100b103362158059041208c2043c087041e03341a0824f032908c60c38651090208642408ff108fd088e21386708443061c10fcb510fe22d3a104c0cd146102260c38b4e810317ac46d80890101061e00d8187001214da0c3c187073e06720c3c1870012006c654419d801208ea0c3c42b00120de20b2c4cf198503ae65e87fb197d03a6227830a8147194401b4019845e19ec114868b0efa0eba008c7910975002600482050901002607486510146004410f8009003103a600d80110cf9006611880e88023028c004865101d6177400883ed037e06740ec8209042a2f7c02c8fa5052600642188d2b02ca001c029825b030e1cac11982ec8413002400881fd837e063a0cec009002206fc0c784910ff6065e2138cbc831f127463a407987d601c4721406380c62d7403c856c802306740cb80eb0bba028c00486290ca20ad40fe8d2f0022001c167819104b60f64395850b11ca33d45e8871b0ab234040c783588023194401b81610bba18a4003819104b60f6422e83150e56142c1ea88e519ea2f442f986ed1d52153429c83650022166427241fd8b2a194401b822303461e4c1e8888101aa028c15a80eb033a05840cb80090c9e07f40898cf5095612320fec2b5006e0f541f9804307d601c40088e42833b00243384197801210c433841878b02136a00cc019032d03ae3338009037e10ba051c651014609c41908271001203a600d836708621292051c01b0cfa0824004822303b203a40c380a3033a07f4075822084e71e2c22e886684470024338842719821fc465f4221844609ca004c2210012194401342218546002400d8651073e08841adc42b19c10a8e004823b803619f2054cc2f16ca) (ReplayFast.packedGroup 6 0x129c537403580120e7c7fb81a115020b3c01a8c9d0a3234a201ac00708621f442108c70803f001424080030432002469180050902000c10c800901b600142408003043200247fb847f086226e401b812b18e1000e01a8481040a001401b801f00060fe40db8ff70a52026404d401f9fee00d4002801f0007000c02bcd23006710ac02b401f806a0ad42408205000a007c019821f169500ce16780371a4600cc003816d0386169c33883d704cd007e01a8481040a007c10f8b48803f001421887cf080200d416782b5006e017c003801f08b6070c053805280bf017c0664035800a00d41cf800300c210ac6914061873e32ea01ac481040a001410a803503ae000c06d8d22806b01847fb8007044e00d406e854908b62114423874f112e17241918d270e5a2d6400140619fee001c113803501ba152422d8847112e0c8c3968b590006036a01ac0a3000604ec598400595de1204058821300ce28ec06f85ef006a1e4c3dc812d1f3a3fdc10689d900e22a3c23f8005013a06b42c583c900c20fac5608375074e2bc40348e5504fe393a030ce611ca639a43ef83191571001624080df00ce02c401a8ff7042628ec1068a8f0c8e276403882030bde1e4c3dc812d1f3a2afc0308af10f7e01a45598005159e2b7406e88470f66074c31883c5104a2b7c0938121022e141428685131c3e1812030c1530fca2a3c51d89d900e202642f787930f72192404480eb09de05545608783001e183c1f5808705be10e403080e71c7d00d624080b1041a084c0338a3b08fe0d4c4ec8007006a2a3c1478ab2816309bc033c0df09021e3c7fb80b1041a17bc3dc801500cd004e18b80128163120406f806701ca0e7410c406781be0e7c7fb8067159e01ec51d8ab3000e0f8c07440679fee037c24081ef025e02c42fb878f037e0e6c18d86170f8e162c362874714a606ec4a6806681bf037c0814035806a2b2206fc48102020a2c109820d1fee037c576410183ae3fdc145807b0426083451d8101158e2ad4548845b02dd04065598a8f0232001a055c09d06c63c5a02dc1cb00e230b402d8cbc802b17bc0968bdf05320bf41e6861b0b1600540808f10808f01c462d8b53015634c200ec089039610c40678375003a011c0298499075d063e3bc82a106ca1e44204417d943e10ac518417587ea0f8c50c40638c9e068c043879307a21d74031888082df0f8c18541538f2217cc34d414388b6117c62d412b840a193c7e7830f0f92397c28b818116b212cc16384d305ae0b6416a85bd0f3220ac0ea8fd9065e050c254816e823f04ac08f845b143610c450740eb87fa3e4c48e406988b213da01aca3d15722a4c07583e308b6090c422872b0e9e231414b402997be1f1c30d861705fa1e6c326847b005200d4368815300d21d1c32b8546802706fc17082a70025053e06e84ae819f01c463c83f5019d051e00e884500a61cac0d840df81be2b3a09ecfbd145d02ae0e5805b81ba0fd402d40a784ae029c32381cb1a4a037447680451086211c396872f0e660fa441288971a1e13c418f80ab057621a411b80c105820fdc678854d0a8904ee2158b4a826f0ffc00182be826b1e2417f412b93c610c44ee411f940610c4505411987ca041e12b845b1da903be3e4800e81a7063412c892703d9015e2028cba8073175c0b1803900ae034a054cb33039603bc05440fd8fa221e207dc45508a2309207aca21166a321461881cb08b602a613d8bd3108a1cac3a780f501520a5c2d3850081eb29cc2e48a5681df072c07780f5183a320c53280dd0bc601c426640f588b630b2077cfdd142903ae55c82571591037e4ec8a3b151e079455940db885632ea06ccc7f0856327206bc0f5002a03ba053c0a7189d034e4f18b2b163a01c40c884071f1606d202bc2ad08c2015a01ccca518b600e45a940cf983631e406e805b8bc61332010c1630bae0ab40e588f1105a3d0c02d88ed004102f606f8252816f20ac72f40a7868628b2042c45b01f90086502846113bd007e2188c70802f140460c400f8042005c007801f0109028e1cf86fc813702240cd8517010e1e4c3ba861507a204d40aa40998202047a044c3810661012616a8048810f1e4c1f983d080bf016404d81cb000600cc3288ff70386021c02f847f067e0d841ae8215000e089c2928b5901ba233412b845b0e5a1a92043c0330136070c05140858a2e053a00ec3750792021400e8372810b13a416382c506ea02dc02383ad075e05f40ba877b0331011e27482c501b2145c122824711f20462001c089030e2d3c04280470466029c04280470006194405e80990bb6021c10a800708a2064c0674087806605ec2f5820f0562065412f824b0ef6021a05ec0a7010a022402380030ca2131405e8d2b0bb608540038451019f0bb42af812a817b029c04484c5010a011c0018651006e001c02c84511e060d84422872b0e9e34ac2ed812b05da2a142a8855b04720ca468880fb00d609541318227052a02f2053c0470ca2029c14c8036814f026c02380330ca2017c01b409b830e194405340998112011c6954089808e036c0838085808e03aa02fc863041e05ec2f588510336160432685310f3608f402f809903c6021413a83a9027a0ecc3bd80d2810b066c04c817b056e17ac326858103c6021473188510f36017c298808905061d043bd838b07ba)) (q (ReplayFast.packedGroup 6 0x13615486370e620c340c68a670ad6241c0a5814503d207cc2c086490bde0c1419b87bf0fe62b4c6638cc3199e0eac2f085ad08da30f403c82f30706097c0e3804d0042038c120842702ae2fb434b8ca880f30ba402c407195c2006c669406980060b32033c23f0759007e00f809e80c7007c7ec4061803e02da02fc01f0101016e00f815480af007c28e4051803e0f0a024c01f00fd011e00f85828087007c0414041803e010201cc01f018900de00f8050806b007c39c4033803e13fa016c01f0d1900a60648aec802f1e6c115822f03460f4a009c02d003600a4001801312a2005c214878f1cbe2512016c029000608a4117897701161a2c33d81bf0efd00a6001899f005a006c014402d8006269400d895480531fcc4a840218042000c633402180362b0200fc01f0007000c02c401f9342006c4a6401d8c720d5a00bc01b12a21ff44a74015933e006c4a5401392ee006c4a140099e4a0dbc0e785070015000e7f08002800b06441ca40039fd2000c5e480090006120400a8213041a00140098f9d0ebe005c0c7805314922c1420889f6802f10c45b84013800a0054004800309ce0f2c00f400980062f24003800309020024106801309ce001400b8ff7160a01f40c881a91ea210c442287b30e5624a45e58b6d16e21efc022818f04e61cb40298bb5022e0b6c0d84013800a1204004820d0c92005c0d480031fee004c4fb8b6d160a001c00e801f88562e2a00ec47f1cbe2d6419f85b70f0e1cb40e5819101ba116c121858d108a211c159874f104a3bcc20b865906d615341df8127024a0f9c34780c1157e2eb2004c017000600141ea81a9090208640048003003a0e7c2158b88803b000c29240178006120400a821314910056001813707aa0e7c2924005953a000e0018481041a00745a78481000a000c109820d002e3fdc00a801d150a192400f85ef1f3a1e4c3af8a310822014c31b8a6705be15343c987b90f8609440388ff708fe021c19f819f00420374257881c804301c462d8c1902c20fac03c8e6102fe1f7c40f82eb1cd1007e0e5813d008e34ac15c80d2803b12040028003002e3fdc00a820d0426007c00e80cb002a192401085ef1f3a1e4c3dc812d0ebe05f420880530b021f0c126802d060100860c6813d006a01c41a180dd103a2114423872b104a06c41d18126803b12040028003041a005c7fb8015003a0db42f787930f7203ac2188b20803b005c23f833f00063fdc0448481000a084c00a801f031a00742f78f9d0f261ee409680eb0f06299c2a68431142201c463b8c17029e3dd200ec0050902000c109820d002e3fdc00a801f031a026409e8035003a01c421887ef1eea051c639401f88463fdc1bb85ef0f261ee40758032802b08341098bdf03ae00a430685b90312005400f8021169e19642a6847f067e28c40e580711a560fd42f18259099a20b441982891e86209411a8fe305c9008606580210856287a010c42b00b5007e2118a84802b1e6c00a87b8802f007c2408003000a00dc01c80211fee08341098017009100867fb8481000a000c00f80370072083410980070042010c09e40399fee084c1bb805f150900de00f8481000608341098649000a3fdc01b8039002601265a78049039634ac1fa80d301f603d2024ca3502ea28844f18a1b14161e240e8850080733fdc10682130c92004c10682130072010e00383e3085602a201cc20d13c2001c5048175039614043c48a2e806f000c2408213150a000c7fb8481041a084c3248037002717bc3c7822500261ee201bc9d1000e28fc23f807b009200dc52e401f9fee1204001820d0426001400f8043073e005e0038213041a2a142f7864907c600e40298581031e0cec02b8017163a3fe45a9401780e20f8c0e581431f7221143958297035e169c0b0801680af278451b82491415010e021837706da04f4023800700e2112c1478c58808701ec021800718aa0f8c0838b4e80872a245368a410232297a00fcff7003e0e7c003802189020014001805f0bde083432483e30042010c58d843101fa014c0c78c16808719242f7805f07c601c4021820d0426015c03040438086351419d40619ff22d42010c3e313c2008402985810676041c504405f8bde0834109864913a228fc52d800700af11fc06e804908b605046c4833a8093095c06e845b1d421f4c1528edb02660b8c148401f9fee1204001820d0426001400f837706da04f40e58035000e0a3c22d80d31a5900d618e8c52803f120400280030426083400f8ff701de397c5ac847f00f616dc3cc803500be01c400387d107c63fdc2408003041a084c002891700a618dc02b808f1ca639ac73280490502393202fc1751412001c12b83f108b6278202bca670c6e027405584dd157e02b46fc81671f8e0bc201aca3f006e2974535845b04ae1f4401a808500920a4201bc0070232296a01ac7d1147e02740558abf015a37e47e382f10092001c0428a5a803f3fdc00f837706da04f40e58431019e1fbc639401f9fee03bc3e48e5f16b211fc3cc879508320b646fc80ab003e00cc038843105a61f4c73340338862298200fc9d102ea1f4c08f8ee68007007c2408003043200cc1ce80050012015a00fc48100060864019801f1fee018a019c481000a000c10c801f006a00246918219006618d400481bf054e014c06c842b0fa2) (ReplayFast.packedGroup 6 0x8e001804d15a6000c026802319c101ae0018027006e0a72011c42b004501960018cc6809b0cf402640238046012a030c00314f5017e0018ce0807f000c56b4023800600fc011805e8073000c03f402380c2009c02b8e5f00060c441578037061e07642e585bd0f36390406a802300722b4c00187c900aa09f460f807314b23ed40a68833187220941818e77186d00e6001827d187d008e01b805b00061e6c17a8311055e00dc011804f00ea01dc04e834306d2396a011c00305ea172c72085b706220abc01b830f00aa2d640118039067e031c533890b00ca043a011c0030f321e6c3c382af006e0c3c36b80231e8229dc569833502621eb408740398a2e00e407b879b0f320aaa032c00315a600241838cc680c3018400180930f3e042c18784b301e6134a030c003007e017e65d803700fe32f201fc003030e00fc3ff8aca807f000c0c38651073e00fa02bc7fd009b000c02d805f006e015c3ff804c80bf0e7c02dc0030539015e00d805715e6006c01b8aea80af1944013405580e2000c66140458006179431b8907042e01941c18044801f058c00740458bca18dc5338907008a052c03c404f80060bea000c0010cb900ae001802a80732d6401c830e804f000c013404b80060cda016c00315a5008e011802d0525011e00d8ade805b1a9c01640458cb2051432e404380360d6c654402b80d2061c56940278056009a01cc71100c100ae0158033873e00dc001804d0596006c019842b195100ce0018037009a0de4165402f82d2043a014c037000900462a98054801f0304319834504ba125419540018a2e1f240c081c10c9a000c270804f005e09f40b8841d06fa18645ac8485070e0004008804b008a0ce4019814504ca003c01b878f043617dc0a8400f8006397c2db8659004d000672f80030f92013c10e821716b21f240278003005e01ac2e385cb006e05c41be8517090a0e1c3a0827d09c2070417a800f008615dc37a850300ae00e400d83a50052000201cc5770a061bd401c800102ca0a72000c3891d9a3b8477580010fa60782021c5f1083a060455f80431e5205dc0bd8b55051a030c275403988a6337a007c5170f92003c0c083850072016c023805f1dde04e202ac63301820524082815d116e015203fc7fd195100de00a803680e3006c56d401580060052029c05300e101f62ab80bc80270adc009402d845e1d5c0164073986a01cc52c407789be0e940fa829f14f1006600c801280eb01dc03a406b8cb2046c32f405986ea0162033cb2503ae2cba026c04d15d62b442128acc809b006c653842b19b50026001830c800b000c0268067167619f416680050011019e0268ad3033a002a026c32500ce1fe40264067864a1fe4002806880b3019c02c401f803e0162007c00f00b101761af805880b704a402c405780ae0162028c43300b1013e0d580588097035c02c404980920162023c04700b1009601280588087010c02c4045897a016201cc09700b100ce01c805880470b1c02c401186aa0162005c00300d20134002c325021a00140f4803315a60cdc15485ef0096331c02c800b002201c408e806f199e03043df80450fa21f4c39680ed022e330a008ca67120e04c41c7821702f221ba005c03315a6331c0e581e90ebe002c02781e900662b4c0e58cc70ebe002c0378ccf0bde00540388011106e20ec7a183bd11da008c0038cc303361e4c263843880231d7c66380c10bde072c43f842b02d21f4c654802100221dc43bb86590c1e03b4661815300b5012e15485ef066e0014192803315a607a40868639157e08d4485865d1986333c2a68217096e0dec45688c900961d7c02780710afe174c184810902ba001c72c8850809f070c03d404b821a07a42f7865d042e072c1fc80070122174c038839100f50046060854d022a2fe42218cce801704341868217009e241c0384005864a00cc59d82a915a6012c317800514ee20e43c081ff0c72153406a8337198e030402e806b0246208c3e9836f11721454068860110c900162f78ad3009618bc2c4857f064a191408685d700a2330c55f8cc70022333c2a984f3000a1bb408980070f16064403e872b077a16c40d8841f001501f6060807c800b13cc2a98ad30182058c31782fb000a01f645d89690a2900162eb872b077a00140f3859280232afc2f786490ace10e40e281171e2e12e430480ff03ee1d4c1a784030022400437681dd06d208b2028c1630bde18bc2618051199e08d4663818501820d142ae81110c0222ec288405180e6058c2eb857f0aae12dc02880070f261ed43af80af119e22cc2a1890e80a319143c581910e3e0d22025cad3002a1924038863705520cdc02581a7085610c4654802103b20144150404b80e22b4c19b804b0ef201ee21880208097299c098838f009621ba026c00300d2002418883250066013459d83cf00e101360198b3b05521cdc66185d304c2333c25b820b1ce6331c2798ad30c5e19142bf85ef0cba0cdc30787bf016a1f6c0af8183017e03c46548007061a07440c8834a80671fcc19b4009864a191c0f48311002a013403882a90bde0c1419b87bf0fe60bbc5698cc7039601ec18680090862210c0108fb911da06cc230800709d20ff448e8c3d059222a4136803280f717bc1828cc70afe191c24d83970422333c661800709e612dc2e9878b06fd))) (q (q (ReplayFast.packedGroup 5 0x6600380270012002c008803d02b20af40024011834617c410380a5071a218c0fc817700c61b8c00c400b804e00cc30e860f02e609a2004c00709060012001c02700161924296800705ea000c01185ed03461e6c17e816b0c1a185c30f81bc8007012c001806500de00aa001c005007e0134015803f002a00dc02d806500060024047846300e1000e00380110e5a10ec0014011800e066c015806501c200fc025801b157e015403688c70f663dc403a813f00f5001e013800700560014021803700b6004402a802300fa0192008c007000a00dc02d8039008600ac07080450396090c09a8843108e013c45c881b00222afc01f4011812a00ac00280370be218cc060802f0022052417c802102ba0092022c039003607ec04040438072006c02180550116009c2b38781004e001401c804300aa17d400d808b0ace00dc02d8007002a0bd403281cb026a013c04a831308161bac78b823514ce0d32021c0050072009c2f884c3003600dc011805b0056001c04580650f1203740e5819308b607c409a8843108a211c027836f1e4a1d3c41280430042024c1df8045046a00fa022c39310fd010e025803700b617c41c2823500861f240014043802a00ac00d803f00860304142812500ee0cfc31b804500f100e60028009004e00dc02d801b002a001c0288191009606e403b8637120e023c0118abf082610ac01c4051800e00241ef83e700fd002e328800a80930cf4014805a808b17943248637016500ce01180048057026c00ac005002a0194011804b0e6e01a43ff802a802b0144022804b000a01ac004803300c200fc00a802704ee126c1cb84350a9a011c02a8053096e0a1c024809680a3012c00280570042012c218802c808b0114025803380660ee2022c04b005a01ec0288053035207a40228026806700cc0024051810a00b40e5818d00960184002806b086200840d481b910be027405d84e1034a1e6c02e80a100a102160028027006e021402d40458c6e1cd40224061800a009c01b805b00c2021602587fd000600b2032c41b0101018600282dd004d011e023808a8087026c2ae803f95ba006c032400f80b6043c021803f0112003c0304043821e1fbc0428087001e0262001c0030085019e0018066813b000c19a409b80060c4204cc0030315025e00184ce8127000c1ed409180060da2047c003042d022e0018cce8113000c6644087800629f2042c00315b1020e0018c3c8103000c59d407f8006337a03bc00319a501d60018ca8801f157400740738f36068c529407194a20152026cabf004500be0a48011005d00063e4827d083a076c77981711cbe009c2db800104d5) (ReplayFast.packedGroup 3 0xe001801b00ea0024047802b01ba072c003801b06ea007401f80c1001601640ae887f106e3d0c436881d03d61e6c043400b80560bd4027809106863a6c0068e848007000c02340098006011c0038009004e16042f2800500e6008a004c0270052001c01380090c72159400280170046002c2f68f130b2e01cc39e85850076007a004c007004e0024002800b83461e6c00b80230bda12e414d840b00e612fc3548585006a398a004c00b0012001c00c815b004e004413081a305ea004c007879b004602e42f684b9040200c425f80f91e3a010438b400f8056003c02a8f17022e018c1a78403011a1032007c01b001d)) (q (ReplayFast.packedGroup 1 0x1d4215802c800300040024003805a009c025842b002a000c03d804a8007002400383b50036000c03380048007001c001800b05a20012005c01b00e9) (ReplayFast.packedGroup 0 0x9c02480010006020a000c05f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27061 : (runProg 6 (evenMask 217) (s27061,get4 s27061 0) p27061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  intro h16 h22 h30 h56 h64 h78 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3283 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z776 u95 95),(R (R (R Z4809 u22 22) u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,(R (R (R Z5477 u22 22) u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6484,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z175,Z3575,Z175,Z175⟩,⟨Z993,(R (R Z5047 u56 56) u120 120),Z993,Z993⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R Z5659 u56 56) u120 120),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2513 113),Z6905,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z347,Z3818,Z347,Z347⟩,⟨Z1154,Z5202,Z1154,Z1154⟩,⟨Z1939,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1939,Z1939⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z507 u78 78),(R (R Z4498 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1293,Z5362,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6116,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2995 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4857 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1518 u95 95),Z5525,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2328 109),(R Z6616 u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3632,Z194,Z194⟩,⟨Z1019,(R (R Z5086 u78 78) u126 126),Z1019,Z1019⟩,⟨Z1771,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R Z7087 u95 95),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3880,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1172,(R (R Z5243 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1990,(R (R Z5863 u56 56) u120 120),Z1990,Z1990⟩,Z2770⟩,⟨⟨(R u107 Z556 107),(R (R Z4576 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨Z2205,(R Z6236 u16 16),Z2205,Z2205⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R Z4935 u126 126),Z922,Z922⟩,⟨Z1576,Z5550,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6742,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z262,Z3682,Z262,Z262⟩,⟨Z1071,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1071,Z1071⟩,⟨Z1833,(R (R Z5749 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z7389 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,(R Z4116 u126 126),Z392,Z392⟩,⟨Z1206,(R (R Z5294 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,Z2833⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4713 u56 56) u120 120) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1384,Z5409,Z1384,Z1384⟩,⟨(R u107 Z2235 107),(R Z6320 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,(R (R Z4987 u56 56) u120 120),Z962,Z962⟩,⟨Z1592,Z5600,Z1592,Z1592⟩,⟨(R Z2486 u128 128),(R (R Z6840 u92 92) u95 95),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z310,Z3758,Z310,Z310⟩,⟨Z1133,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1133,Z1133⟩,⟨Z1879,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1879,Z1879⟩,⟨Z2662,(R Z7592 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z471,Z4296,Z471,Z471⟩,⟨Z1241,(R (R (R Z5323 u22 22) u56 56) u120 120),Z1241,Z1241⟩,⟨Z2067,Z6044,Z2067,Z2067⟩,Z2958⟩,⟨⟨Z676,(R (R Z4780 u56 56) u120 120),Z676,Z676⟩,⟨Z1420,(R Z5437 u22 22),Z1420,Z1420⟩,⟨(R u43 Z2251 43),(R Z6412 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z4822 u56 56) u120 120),Z811,Z811⟩,⟨(R u30 Z1470 30),(R (R (R Z5495 u22 22) u56 56) u120 120),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u109 Z2314 109),Z6508,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z181,Z3583,Z181,Z181⟩,⟨Z999,(R Z5054 u126 126),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6924 u16 16) u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z351,Z3830,Z351,Z351⟩,⟨Z1158,Z5207,Z1158,Z1158⟩,⟨Z1955,(R (R Z5839 u56 56) u120 120),Z1955,Z1955⟩,(R u113 Z2713 113)⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨Z2155,(R Z6138 u95 95),Z2155,Z2155⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4887 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1526 30),Z5532,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2333 45),Z6648,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3639,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1036 u92 92),(R (R Z5094 u22 22) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1776,(R (R Z5713 u56 56) u120 120),Z1776,Z1776⟩,⟨(R u113 Z2551 113),(R (R Z7249 u92 92) u95 95),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3886,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1178,(R (R Z5254 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1994,(R Z5868 u126 126),Z1994,Z1994⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨Z1343,Z5387,Z1343,Z1343⟩,⟨(R u43 Z2214 43),(R Z6252 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,(R (R Z4948 u56 56) u120 120),Z929,Z929⟩,⟨Z1580,(R Z5570 u126 126),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6771 u16 16) u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z285,Z3707,Z285,Z285⟩,⟨Z1083,(R Z5137 u78 78),Z1083,Z1083⟩,⟨Z1850,(R Z5766 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7434 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z397,(R Z4152 u78 78),Z397,Z397⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z5303 u56 56) u120 120),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2047,(R Z6000 u95 95),Z2047,Z2047⟩,(R Z2837 u120 120)⟩,⟨⟨Z618,(R (R Z4718 u56 56) u120 120),Z618,Z618⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (R Z5413 u56 56) u120 120) u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2239 107),Z6336,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R (R Z4998 u56 56) u120 120),Z970,Z970⟩,⟨Z1625,(R Z5615 u126 126),Z1625,Z1625⟩,⟨(R u49 Z2494 49),(R Z6845 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z323,Z3764,Z323,Z323⟩,⟨(R Z1142 u94 94),(R Z5184 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1886,Z5797,Z1886,Z1886⟩,⟨Z2669,(R Z7749 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z478,(R Z4319 u22 22),Z478,Z478⟩,⟨(R Z1252 u120 120),Z5333,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2082,Z6060,Z2082,Z2082⟩,Z2968⟩,⟨⟨Z724,Z4787,Z724,Z724⟩,⟨Z1425,(R Z5443 u22 22),Z1425,Z1425⟩,⟨(R u107 Z2271 107),Z6432,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,(R (R Z4834 u56 56) u120 120),Z821,Z821⟩,⟨Z1477,(R (R (R (R Z5504 u22 22) u56 56) u120 120) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R Z6552 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z185,Z3601,Z185,Z185⟩,⟨Z1003,(R Z5070 u78 78),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5683 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6929 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z356,Z3845,Z356,Z356⟩,⟨Z1162,(R (R (R Z5218 u22 22) u56 56) u120 120),Z1162,Z1162⟩,⟨Z1965,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1965,Z1965⟩,(R u113 Z2720 113)⟩,⟨⟨(R u43 Z522 43),(R (R Z4538 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1312 30),Z5373,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2177,Z6156,Z2177,Z2177⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R (R Z4899 u56 56) u120 120) u126 126),Z883,Z883⟩,⟨(R u30 Z1538 30),(R Z5540 u126 126),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2337 45),Z6680,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u92 92),(R Z5108 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1781,(R Z5730 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R Z7308 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z4012,Z383,Z383⟩,⟨Z1186,Z5263,Z1186,Z1186⟩,⟨Z2006,(R Z5872 u126 126),Z2006,Z2006⟩,Z2804⟩,⟨⟨(R Z587 u16 16),(R Z4644 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5396,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R Z6276 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨Z933,(R Z4955 u22 22),Z933,Z933⟩,⟨Z1584,Z5580,Z1584,Z1584⟩,⟨Z2435,Z6787,Z2435,Z2435⟩⟩,⟨⟨(R Z297 u78 78),Z3715,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1093,(R Z5152 u78 78),Z1093,Z1093⟩,⟨Z1859,Z5773,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z7463 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4182 u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1228,(R (R Z5309 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2051,Z6008,Z2051,Z2051⟩,(R u49 Z2902 49)⟩,⟨⟨(R u45 Z628 45),(R (R Z4747 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5418 u22 22),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u43 Z2243 43),(R Z6364 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u30 Z3171 30) 64)⟩⟩,⟨⟨⟨Z158,Z3547,Z158,Z158⟩,⟨Z983,(R (R Z5008 u56 56) u120 120),Z983,Z983⟩,⟨Z1630,(R (R Z5643 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u49 Z2505 49),Z6863,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨(R Z1146 u94 94),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1890,(R (R Z5807 u56 56) u120 120),Z1890,Z1890⟩,(R Z2676 u120 120)⟩,⟨⟨Z485,Z4384,Z485,Z485⟩,⟨Z1278,(R (R Z5348 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2093,Z6076,Z2093,Z2093⟩,Z2976⟩,⟨⟨(R Z749 u16 16),Z4792,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1431,(R (R (R Z5450 u22 22) u56 56) u120 120),Z1431,Z1431⟩,⟨(R u107 Z2275 107),Z6452,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),Z4846,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5519 u126 126),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2324 109),(R Z6604 u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z189,Z3609,Z189,Z189⟩,⟨Z1008,(R Z5078 u78 78),Z1008,Z1008⟩,⟨Z1755,(R Z5696 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z7054 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨Z1166,Z5230,Z1166,Z1166⟩,⟨Z1981,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1981,Z1981⟩,(R (R Z2756 u22 22) u56 56)⟩,⟨⟨(R u107 Z547 107),Z4556,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1318 30),(R (R Z5378 u56 56) u120 120),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2201,(R Z6204 u95 95),Z2201,Z2201⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z906 u22 22),(R Z4908 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u30 (R Z1545 u22 22) 30),Z5544,(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u109 Z2357 109),Z6714,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3672,Z244,Z244⟩,⟨(R Z1065 u22 22),(R Z5114 u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1815 107),(R (R Z5739 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R (R Z7355 u16 16) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z388,Z4084,Z388,Z388⟩,⟨(R Z1195 u95 95),Z5272,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2020,Z5964,Z2020,Z2020⟩,Z2827⟩,⟨⟨(R Z591 u16 16),(R (R Z4696 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1362,Z5402,Z1362,Z1362⟩,⟨(R u107 Z2230 107),Z6296,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z957,Z4969,Z957,Z957⟩,⟨Z1588,(R Z5584 u126 126),Z1588,Z1588⟩,⟨(R Z2482 u128 128),Z6812,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z304,Z3735,Z304,Z304⟩,⟨Z1125,(R Z5156 u78 78),Z1125,Z1125⟩,⟨Z1867,Z5780,Z1867,Z1867⟩,⟨Z2648,(R Z7529 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z440 65),Z4192,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1233,(R Z5315 u22 22),Z1233,Z1233⟩,⟨Z2058,Z6024,Z2058,Z2058⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,(R (R (R Z5427 u22 22) u56 56) u120 120),Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z6388,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3213 64)⟩⟩,⟨⟨⟨Z162,Z3555,Z162,Z162⟩,⟨Z988,Z5018,Z988,Z988⟩,⟨(R u64 (R u30 Z1638 30) 64),Z5651,(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,⟨(R u113 Z2509 113),Z6872,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3811,Z341,Z341⟩,⟨Z1150,Z5197,Z1150,Z1150⟩,⟨(R u109 Z1918 109),(R Z5816 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2681⟩,⟨⟨Z500,Z4472,Z500,Z500⟩,⟨Z1284,Z5356,Z1284,Z1284⟩,⟨(R Z2099 u120 120),Z6092,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2988⟩,⟨⟨Z772,Z4796,Z772,Z772⟩,⟨Z1435,(R Z5461 u22 22),Z1435,Z1435⟩,⟨(R u45 Z2299 45),Z6468,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z4813,Z808,Z808⟩,⟨(R u30 Z1467 30),(R (R (R Z5484 u22 22) u56 56) u120 120),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2311 45),Z6488,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z176,Z3578,Z176,Z176⟩,⟨Z994,(R (R Z5051 u56 56) u120 120),Z994,Z994⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),Z5660,(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2515 113),Z6911,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3820,Z348,Z348⟩,⟨Z1155,Z5203,Z1155,Z1155⟩,⟨Z1943,(R (R Z5834 u56 56) u120 120),Z1943,Z1943⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z508 u78 78),(R (R Z4499 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1304,Z5363,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6120,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4858,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1522 30),(R (R Z5528 u56 56) u120 120),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2330 45),(R Z6620 u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1022,(R Z5087 u78 78),Z1022,Z1022⟩,⟨Z1772,(R (R Z5704 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z7149 u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3881,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1173,Z5247,Z1173,Z1173⟩,⟨Z1991,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1991,Z1991⟩,Z2779⟩,⟨⟨(R u107 Z557 107),(R Z4584 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1325 30),Z5383,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2206,(R Z6240 u16 16),Z2206,Z2206⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,Z4940,Z924,Z924⟩,⟨Z1577,(R Z5564 u126 126),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6754 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z272 u22 22),Z3683,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1072,(R (R Z5125 u78 78) u126 126),Z1072,Z1072⟩,⟨Z1837,(R (R Z5757 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z7390 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z393,(R Z4138 u78 78),Z393,Z393⟩,⟨Z1207,Z5297,Z1207,Z1207⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4714 u56 56) u120 120) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1385,(R Z5410 u126 126),Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z6324,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,(R Z4989 u126 126),Z967,Z967⟩,⟨Z1594,(R (R Z5604 u56 56) u120 120),Z1594,Z1594⟩,⟨(R u49 Z2490 49),(R Z6842 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z315,Z3759,Z315,Z315⟩,⟨Z1134,(R Z5180 u78 78),Z1134,Z1134⟩,⟨Z1882,(R (R Z5785 u56 56) u120 120),Z1882,Z1882⟩,⟨Z2663,(R (R Z7644 u92 92) u95 95),Z2663,Z2663⟩⟩,⟨⟨Z472,(R (R Z4300 u56 56) u120 120),Z472,Z472⟩,⟨Z1244,Z5328,Z1244,Z1244⟩,⟨Z2076,Z6048,Z2076,Z2076⟩,Z2959⟩,⟨⟨(R u30 Z677 30),(R Z4782 u126 126),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1421,(R (R (R Z5439 u22 22) u56 56) u120 120),Z1421,Z1421⟩,⟨(R u43 Z2252 43),(R Z6420 u95 95),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,(R Z4824 u126 126),Z812,Z812⟩,⟨(R u30 Z1471 30),(R (R Z5497 u22 22) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2315 109),(R (R Z6540 u92 92) u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3585,Z182,Z182⟩,⟨Z1000,(R Z5056 u126 126),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5669,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6925 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z352,Z3837,Z352,Z352⟩,⟨Z1159,(R Z5208 u22 22),Z1159,Z1159⟩,⟨Z1956,Z5840,Z1956,Z1956⟩,(R u113 Z2714 113)⟩,⟨⟨(R u43 Z516 43),Z4524,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1308 30),(R (R Z5369 u56 56) u120 120),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2174,(R Z6140 u95 95),Z2174,Z2174⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4890 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1529 30),Z5535,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2334 45),Z6656,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1037 u92 92),(R (R (R (R Z5098 u22 22) u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1778,(R Z5715 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R Z7255 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3985,Z380,Z380⟩,⟨Z1180,(R Z5256 u126 126),Z1180,Z1180⟩,⟨Z1995,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1995,Z1995⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z573,(R (R Z4608 u56 56) u120 120),Z573,Z573⟩,⟨Z1353,(R (R Z5393 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u43 Z2216 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,Z4949,Z930,Z930⟩,⟨Z1581,Z5571,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨Z1089,(R Z5138 u78 78),Z1089,Z1089⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7442,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z399,(R (R (R Z4174 u56 56) u78 78) u120 120),Z399,Z399⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5305 u126 126),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2048,Z6005,Z2048,Z2048⟩,(R Z2838 u120 120)⟩,⟨⟨(R u45 Z622 45),(R (R Z4720 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5414 u56 56) u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2240 107),Z6340,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨Z979,Z4999,Z979,Z979⟩,⟨(R u30 Z1626 30),(R (R Z5639 u56 56) u120 120),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2495 49),(R Z6846 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z328,Z3765,Z328,Z328⟩,⟨(R Z1143 u94 94),(R (R Z5185 u78 78) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R (R Z5803 u56 56) u120 120),Z1887,Z1887⟩,⟨Z2670,(R Z7759 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z480,(R Z4328 u22 22),Z480,Z480⟩,⟨Z1254,Z5335,Z1254,Z1254⟩,⟨Z2084,(R Z6064 u92 92),Z2084,Z2084⟩,Z2971⟩,⟨⟨(R Z746 u16 16),Z4788,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1427,(R Z5444 u22 22),Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z6436,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,(R Z4836 u126 126),Z822,Z822⟩,⟨Z1509,(R (R (R Z5505 u22 22) u56 56) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2320 109),(R Z6556 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z186,Z3602,Z186,Z186⟩,⟨Z1004,(R Z5072 u78 78),Z1004,Z1004⟩,⟨Z1731,(R (R Z5689 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6930 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨Z1163,Z5223,Z1163,Z1163⟩,⟨Z1966,(R (R Z5849 u56 56) u120 120),Z1966,Z1966⟩,(R u113 Z2725 113)⟩,⟨⟨(R u43 Z531 43),(R (R Z4540 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1313 30),Z5374,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2178,Z6160,Z2178,Z2178⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z898,(R (R Z4900 u56 56) u120 120),Z898,Z898⟩,⟨(R u30 (R Z1540 u22 22) 30),Z5541,(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u45 Z2338 45),Z6684,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1042,Z1042⟩,⟨Z1782,Z5733,Z1782,Z1782⟩,⟨(R u113 Z2556 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z384,Z4016,Z384,Z384⟩,⟨Z1187,(R (R Z5264 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2012,Z5906,Z2012,Z2012⟩,Z2807⟩,⟨⟨(R Z588 u16 16),(R (R Z4660 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5398,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2227 107),(R Z6280 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R Z4956 u22 22),Z934,Z934⟩,⟨Z1585,(R (R Z5581 u56 56) u120 120),Z1585,Z1585⟩,⟨(R Z2457 u16 16),(R Z6796 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3716,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1094,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1094,Z1094⟩,⟨Z1862,(R (R Z5775 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z7509,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4184 u78 78) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1229,(R Z5312 u126 126),Z1229,Z1229⟩,⟨Z2053,Z6012,Z2053,Z2053⟩,Z2916⟩,⟨⟨(R u45 Z634 45),(R Z4752 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1412 u95 95),(R Z5419 u22 22),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2244 43),(R Z6372 u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u30 Z3173 30) 64)⟩⟩,⟨⟨⟨Z159,Z3548,Z159,Z159⟩,⟨Z984,Z5009,Z984,Z984⟩,⟨(R u64 Z1632 64),(R (R Z5647 u56 56) u120 120),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3797,Z335,Z335⟩,⟨(R Z1147 u94 94),(R (R Z5190 u78 78) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1892 45),(R (R Z5811 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2677 u120 120)⟩,⟨⟨Z488,Z4404,Z488,Z488⟩,⟨Z1279,Z5352,Z1279,Z1279⟩,⟨(R Z2096 u120 120),Z6080,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2982⟩,⟨⟨Z750,Z4793,Z750,Z750⟩,⟨Z1432,(R Z5454 u22 22),Z1432,Z1432⟩,⟨(R u107 Z2276 107),(R Z6456 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z826 u78 78),(R Z4847 u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5520,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2325 109),(R Z6608 u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z190,Z3610,Z190,Z190⟩,⟨Z1009,(R Z5083 u78 78),Z1009,Z1009⟩,⟨Z1756,(R (R Z5698 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z7056 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3866,Z365,Z365⟩,⟨Z1167,(R (R Z5231 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1982,(R (R Z5859 u56 56) u120 120),Z1982,Z1982⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨(R u107 Z548 107),Z4568,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1319 30),Z5379,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2202,Z6208,Z2202,Z2202⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R (R Z4917 u56 56) u78 78) u120 120),Z907,Z907⟩,⟨Z1573,Z5546,Z1573,Z1573⟩,⟨(R u109 Z2360 109),Z6725,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3674,Z247,Z247⟩,⟨(R Z1067 u22 22),(R Z5116 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1818 107),(R (R Z5743 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z389,Z4088,Z389,Z389⟩,⟨(R Z1196 u95 95),(R (R Z5273 u56 56) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2021,(R Z5968 u16 16),Z2021,Z2021⟩,Z2828⟩,⟨⟨Z592,(R Z4704 u126 126),Z592,Z592⟩,⟨Z1365,(R Z5406 u126 126),Z1365,Z1365⟩,⟨(R u107 Z2232 107),Z6300,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z958,(R (R Z4975 u56 56) u120 120),Z958,Z958⟩,⟨Z1589,(R Z5586 u126 126),Z1589,Z1589⟩,⟨Z2483,(R Z6819 u92 92),Z2483,Z2483⟩⟩,⟨⟨Z307,Z3737,Z307,Z307⟩,⟨Z1127,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1127,Z1127⟩,⟨Z1875,(R Z5781 u126 126),Z1875,Z1875⟩,⟨(R Z2650 u56 56),(R Z7542 u95 95),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z455,Z4207,Z455,Z455⟩,⟨Z1235,(R Z5316 u22 22),Z1235,Z1235⟩,⟨Z2060,Z6032,Z2060,Z2060⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z663 109),Z4768,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1417,(R Z5431 u22 22),Z1417,Z1417⟩,⟨(R u43 Z2248 43),Z6392,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨Z164,Z3557,Z164,Z164⟩,⟨Z989,(R Z5019 u126 126),Z989,Z989⟩,⟨(R u64 (R u30 Z1640 30) 64),(R Z5652 u126 126),(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,⟨(R u113 Z2510 113),(R Z6885 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨Z1151,Z5198,Z1151,Z1151⟩,⟨(R u109 Z1924 109),(R (R Z5824 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z501,Z4476,Z501,Z501⟩,⟨Z1286,(R (R Z5359 u56 56) u120 120),Z1286,Z1286⟩,⟨(R Z2100 u120 120),Z6096,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z2992⟩,⟨⟨(R Z773 u95 95),(R Z4797 u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1436,(R (R (R Z5469 u22 22) u56 56) u120 120),Z1436,Z1436⟩,⟨(R u45 Z2306 45),Z6472,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z809,Z4814,Z809,Z809⟩,⟨(R u30 Z1468 30),(R Z5485 u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2312 45),(R Z6496 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z177,Z3581,Z177,Z177⟩,⟨Z997,(R (R (R Z5052 u56 56) u120 120) u126 126),Z997,Z997⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R Z5661 u126 126),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6920 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z349,Z3821,Z349,Z349⟩,⟨Z1156,(R (R Z5204 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1947,Z5836,Z1947,Z1947⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z4500 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1305,Z5365,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6124,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4859,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1523 30),(R Z5530 u126 126),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2331 45),(R Z6624 u95 95),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R (R Z5088 u22 22) u78 78),Z1025,Z1025⟩,⟨Z1774,(R Z5707 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z7185 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3884,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1175,Z5248,Z1175,Z1175⟩,⟨Z1992,(R (R Z5865 u56 56) u120 120),Z1992,Z1992⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u107 Z558 107),Z4586,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1341,Z5385,Z1341,Z1341⟩,⟨(R u43 Z2212 43),(R Z6244 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,Z4941,Z926,Z926⟩,⟨Z1578,Z5565,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6756 u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z276,Z3684,Z276,Z276⟩,⟨Z1076,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨Z1838,Z5760,Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R Z7392 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z394,(R Z4146 u78 78),Z394,Z394⟩,⟨Z1209,(R (R Z5299 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2043,(R Z5990 u92 92),Z2043,Z2043⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4715 u56 56) u120 120) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1400,Z5411,Z1400,Z1400⟩,⟨(R u107 Z2237 107),Z6328,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,Z4991,Z968,Z968⟩,⟨Z1595,(R Z5606 u126 126),Z1595,Z1595⟩,⟨(R u49 Z2491 49),(R Z6843 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z318,Z3760,Z318,Z318⟩,⟨Z1137,(R Z5182 u78 78),Z1137,Z1137⟩,⟨Z1884,Z5787,Z1884,Z1884⟩,⟨Z2664,(R Z7695 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z475,(R Z4308 u126 126),Z475,Z475⟩,⟨(R Z1250 u120 120),Z5329,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2077,Z6052,Z2077,Z2077⟩,Z2962⟩,⟨⟨(R u30 Z688 30),(R Z4784 u22 22),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1422,(R (R Z5441 u22 22) u126 126),Z1422,Z1422⟩,⟨(R u107 Z2269 107),Z6424,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z813,Z4825,Z813,Z813⟩,⟨(R u30 Z1474 30),(R (R (R Z5499 u22 22) u56 56) u120 120),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2316 109),(R Z6544 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z183,Z3598,Z183,Z183⟩,⟨Z1001,(R Z5057 u78 78),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5671,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6926 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨Z1160,(R Z5209 u22 22),Z1160,Z1160⟩,⟨Z1959,(R Z5841 u126 126),Z1959,Z1959⟩,(R u113 Z2718 113)⟩,⟨⟨(R u43 Z519 43),Z4532,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1309,(R Z5371 u126 126),Z1309,Z1309⟩,⟨Z2175,Z6148,Z2175,Z2175⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4894 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1531 30),(R (R Z5538 u56 56) u120 120),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2335 45),Z6664,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1039 u92 92),(R Z5102 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1779,Z5716,Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z7276,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z381,Z3987,Z381,Z381⟩,⟨Z1181,Z5257,Z1181,Z1181⟩,⟨Z1996,(R (R Z5870 u56 56) u120 120),Z1996,Z1996⟩,Z2787⟩,⟨⟨Z579,(R Z4616 u126 126),Z579,Z579⟩,⟨(R (R Z1354 u92 92) u94 94),Z5394,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2217 43),(R (R Z6264 u16 16) u95 95),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3076⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,(R Z4950 u126 126),Z931,Z931⟩,⟨Z1582,(R (R Z5573 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6783 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3710,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1090,(R Z5143 u78 78),Z1090,Z1090⟩,⟨Z1856,Z5769,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z7448 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z400,(R (R (R Z4176 u56 56) u78 78) u120 120),Z400,Z400⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5307 u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2049,Z6006,Z2049,Z2049⟩,Z2839⟩,⟨⟨(R u45 Z625 45),(R Z4732 u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5416,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2241 107),Z6352,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z146,Z3545,Z146,Z146⟩,⟨Z980,(R Z5000 u126 126),Z980,Z980⟩,⟨(R u30 Z1627 30),(R Z5641 u126 126),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2496 49),(R Z6857 u95 95),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z329,Z3793,Z329,Z329⟩,⟨Z1144,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1144,Z1144⟩,⟨Z1888,Z5804,Z1888,Z1888⟩,⟨Z2674,(R Z7800 u95 95),Z2674,Z2674⟩⟩,⟨⟨Z483,(R Z4332 u22 22),Z483,Z483⟩,⟨Z1275,(R (R Z5336 u56 56) u120 120),Z1275,Z1275⟩,⟨Z2086,(R Z6070 u95 95),Z2086,Z2086⟩,Z2972⟩,⟨⟨(R Z747 u16 16),Z4789,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1429,(R Z5446 u22 22),Z1429,Z1429⟩,⟨(R u107 Z2273 107),Z6440,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z823,Z4838,Z823,Z823⟩,⟨Z1510,Z5513,Z1510,Z1510⟩,⟨(R u109 Z2321 109),(R Z6560 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3606,Z187,Z187⟩,⟨Z1006,(R Z5076 u78 78),Z1006,Z1006⟩,⟨Z1742,Z5692,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z6995 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z359,Z3854,Z359,Z359⟩,⟨Z1164,Z5224,Z1164,Z1164⟩,⟨Z1967,(R (R Z5853 u56 56) u120 120),Z1967,Z1967⟩,Z2731⟩,⟨⟨(R u107 Z542 107),(R Z4548 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1314 30),Z5375,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z904 u22 22),(R Z4901 u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u30 (R Z1541 u22 22) 30),Z5542,(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u45 Z2339 45),Z6692,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1063 u22 22),(R Z5112 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1784,(R (R Z5734 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z7317 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z385,(R (R Z4036 u56 56) u120 120),Z385,Z385⟩,⟨Z1190,(R Z5266 u126 126),Z1190,Z1190⟩,⟨Z2017,Z5956,Z2017,Z2017⟩,(R Z2809 u56 56)⟩,⟨⟨Z589,(R (R Z4680 u56 56) u120 120),Z589,Z589⟩,⟨Z1360,(R (R Z5399 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z6284 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R (R Z4962 u22 22) u56 56) u120 120),Z936,Z936⟩,⟨Z1586,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1586,Z1586⟩,⟨Z2476,(R Z6798 u95 95),Z2476,Z2476⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1122,(R Z5154 u78 78),Z1122,Z1122⟩,⟨Z1863,Z5778,Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z7523 u92 92) u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4186 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1230,(R Z5313 u22 22),Z1230,Z1230⟩,⟨Z2054,Z6016,Z2054,Z2054⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z657 109),(R Z4754 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1414,(R Z5420 u22 22),Z1414,Z1414⟩,⟨(R u43 Z2245 43),Z6380,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨Z160,Z3550,Z160,Z160⟩,⟨Z985,Z5012,Z985,Z985⟩,⟨(R u64 Z1634 64),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2507 113),Z6870,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3800,Z336,Z336⟩,⟨Z1148,Z5194,Z1148,Z1148⟩,⟨(R u45 Z1905 45),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z2679 u120 120)⟩,⟨⟨Z495,(R (R Z4408 u56 56) u120 120),Z495,Z495⟩,⟨Z1281,Z5353,Z1281,Z1281⟩,⟨Z2097,Z6084,Z2097,Z2097⟩,Z2986⟩,⟨⟨Z752,Z4794,Z752,Z752⟩,⟨Z1433,(R Z5458 u22 22),Z1433,Z1433⟩,⟨(R u107 Z2277 107),(R Z6464 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),Z4848,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5521,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2326 109),(R Z6612 u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3613,Z192,Z192⟩,⟨Z1016,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1016,Z1016⟩,⟨Z1768,(R Z5700 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z7065 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3868,Z366,Z366⟩,⟨Z1168,(R Z5233 u126 126),Z1168,Z1168⟩,⟨Z1985,(R Z5860 u126 126),Z1985,Z1985⟩,(R Z2759 u22 22)⟩,⟨⟨(R u107 Z551 107),Z4572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1320 30),(R Z5380 u126 126),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2203,Z6216,Z2203,Z2203⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z908 u22 22),(R Z4920 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1574,(R (R Z5547 u56 56) u120 120),Z1574,Z1574⟩,⟨(R (R Z2381 u78 78) u126 126),Z6727,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z249,Z3675,Z249,Z249⟩,⟨Z1068,(R Z5117 u78 78),Z1068,Z1068⟩,⟨(R u107 Z1827 107),(R (R Z5747 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z390,Z4092,Z390,Z390⟩,⟨(R Z1198 u95 95),(R Z5275 u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2032,Z5972,Z2032,Z2032⟩,Z2830⟩,⟨⟨Z602,Z4708,Z602,Z602⟩,⟨Z1371,Z5407,Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z6304,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,Z4976,Z959,Z959⟩,⟨Z1590,(R (R Z5594 u56 56) u120 120),Z1590,Z1590⟩,⟨(R Z2484 u128 128),Z6823,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z308,Z3741,Z308,Z308⟩,⟨Z1128,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1876,Z5782,Z1876,Z1876⟩,⟨(R Z2651 u56 56),(R Z7543 u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4240 u56 56) u120 120),Z459,Z459⟩,⟨Z1238,(R Z5317 u22 22),Z1238,Z1238⟩,⟨Z2062,Z6036,Z2062,Z2062⟩,Z2942⟩,⟨⟨(R u109 Z664 109),Z4771,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1418,(R Z5433 u22 22),Z1418,Z1418⟩,⟨(R u43 Z2249 43),Z6404,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3218 64)⟩⟩,⟨⟨⟨Z172,Z3559,Z172,Z172⟩,⟨Z990,Z5020,Z990,Z990⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),Z5656,(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2511 113),(R Z6891 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z344,Z3814,Z344,Z344⟩,⟨Z1152,Z5200,Z1152,Z1152⟩,⟨(R u109 Z1925 109),(R (R Z5828 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z505,Z4496,Z505,Z505⟩,⟨Z1287,Z5360,Z1287,Z1287⟩,⟨(R Z2101 u120 120),(R Z6108 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z774 u95 95),Z4798,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1438,(R Z5470 u22 22),Z1438,Z1438⟩,⟨(R u45 Z2307 45),Z6476,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,Z4815,Z810,Z810⟩,⟨(R u30 Z1469 30),(R (R (R Z5490 u22 22) u56 56) u120 120),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u109 Z2313 109),(R Z6504 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3582,Z178,Z178⟩,⟨Z998,(R (R Z5053 u56 56) u120 120),Z998,Z998⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5662,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z350,Z3823,Z350,Z350⟩,⟨Z1157,(R Z5206 u126 126),Z1157,Z1157⟩,⟨Z1950,(R Z5837 u126 126),Z1950,Z1950⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z511 u78 78),Z4516,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1306,Z5366,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6132 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4864 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1525 30),Z5531,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2332 45),Z6640,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1028,(R (R Z5089 u22 22) u78 78),Z1028,Z1028⟩,⟨Z1775,Z5712,Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R Z7186 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3885,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1177,Z5251,Z1177,Z1177⟩,⟨Z1993,(R Z5866 u126 126),Z1993,Z1993⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z559,Z4588,Z559,Z559⟩,⟨Z1342,(R (R Z5386 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u43 Z2213 43),(R Z6248 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z4942,Z927,Z927⟩,⟨Z1579,(R (R Z5568 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6758,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z283,Z3688,Z283,Z283⟩,⟨Z1077,(R Z5135 u78 78),Z1077,Z1077⟩,⟨Z1849,(R (R Z5764 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7403 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z396,(R Z4148 u78 78),Z396,Z396⟩,⟨(R Z1222 u22 22),(R Z5301 u126 126),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2044,(R Z5992 u92 92),Z2044,Z2044⟩,(R Z2836 u120 120)⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1401,(R (R Z5412 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u107 Z2238 107),Z6332,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3522,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,Z4992,Z969,Z969⟩,⟨Z1598,(R (R Z5613 u56 56) u120 120),Z1598,Z1598⟩,⟨(R u49 Z2492 49),(R Z6844 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z320,Z3763,Z320,Z320⟩,⟨Z1140,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1140,Z1140⟩,⟨Z1885,(R Z5788 u126 126),Z1885,Z1885⟩,⟨Z2668,(R (R Z7744 u92 92) u95 95),Z2668,Z2668⟩⟩,⟨⟨Z477,Z4312,Z477,Z477⟩,⟨(R Z1251 u120 120),Z5331,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2080,Z6056,Z2080,Z2080⟩,Z2965⟩,⟨⟨(R Z693 u16 16),Z4785,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1423,(R Z5442 u22 22),Z1423,Z1423⟩,⟨(R u107 Z2270 107),Z6428,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z820,Z4826,Z820,Z820⟩,⟨(R u30 Z1475 30),(R (R (R Z5503 u22 22) u56 56) u120 120),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2317 109),(R Z6548 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z184,Z3599,Z184,Z184⟩,⟨Z1002,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z6928 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨Z1161,(R Z5212 u22 22),Z1161,Z1161⟩,⟨Z1962,(R (R Z5843 u56 56) u120 120),Z1962,Z1962⟩,(R u113 Z2719 113)⟩,⟨⟨(R u43 Z521 43),Z4536,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1311,Z5372,Z1311,Z1311⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4898 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1535 30),Z5539,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2336 45),Z6676,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3653,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1040 u92 92),(R Z5104 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1780,(R (R Z5721 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z7285,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z4008,Z382,Z382⟩,⟨Z1184,Z5258,Z1184,Z1184⟩,⟨Z2003,(R (R (R Z5871 u56 56) u120 120) u126 126),Z2003,Z2003⟩,Z2802⟩,⟨⟨(R Z586 u16 16),(R (R Z4636 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5395 u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),(R Z6268 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3080⟩⟩,⟨⟨⟨Z87,Z3489,Z87,Z87⟩,⟨Z932,Z4951,Z932,Z932⟩,⟨Z1583,(R (R Z5577 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6785 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3712,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1091,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1091,Z1091⟩,⟨Z1858,(R (R Z5770 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R Z7451 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,(R Z4178 u78 78),Z406,Z406⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (R Z5308 u56 56) u120 120) u126 126),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2050,Z6007,Z2050,Z2050⟩,Z2893⟩,⟨⟨(R u45 Z627 45),Z4741,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1410 u92 92),(R Z5417 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,(R u64 (R u30 Z3162 30) 64)⟩⟩,⟨⟨⟨Z152,Z3546,Z152,Z152⟩,⟨Z982,Z5007,Z982,Z982⟩,⟨(R u64 (R u30 Z1629 30) 64),Z5642,(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,⟨(R u49 Z2499 49),(R Z6858 u95 95),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z332,Z3794,Z332,Z332⟩,⟨(R Z1145 u94 94),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1889,(R Z5805 u126 126),Z1889,Z1889⟩,(R Z2675 u120 120)⟩,⟨⟨Z484,(R (R (R Z4356 u22 22) u56 56) u120 120),Z484,Z484⟩,⟨Z1276,Z5339,Z1276,Z1276⟩,⟨Z2090,(R Z6072 u95 95),Z2090,Z2090⟩,Z2975⟩,⟨⟨(R Z748 u16 16),Z4791,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1430,(R Z5448 u22 22),Z1430,Z1430⟩,⟨(R u107 Z2274 107),Z6444,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R (R Z4845 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5517 u56 56) u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2323 109),(R Z6564 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z188,Z3608,Z188,Z188⟩,⟨Z1007,(R Z5077 u78 78),Z1007,Z1007⟩,⟨Z1754,(R (R Z5694 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7025,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,Z3859,Z360,Z360⟩,⟨Z1165,Z5225,Z1165,Z1165⟩,⟨Z1969,(R (R Z5857 u56 56) u120 120),Z1969,Z1969⟩,Z2734⟩,⟨⟨(R u107 Z545 107),Z4552,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z905 u22 22),(R Z4903 u126 126),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u30 Z1542 30),Z5543,(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u109 Z2356 109),Z6696,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1064 u22 22),(R (R Z5113 u78 78) u126 126),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u43 Z1789 43),Z5737,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z7340 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨Z2018,Z5960,Z2018,Z2018⟩,(R Z2811 u56 56)⟩,⟨⟨(R Z590 u16 16),(R Z4688 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1361,(R Z5401 u126 126),Z1361,Z1361⟩,⟨(R u107 Z2229 107),(R Z6288 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z941,Z4968,Z941,Z941⟩,⟨Z1587,(R (R Z5583 u56 56) u120 120),Z1587,Z1587⟩,⟨Z2479,Z6800,Z2479,Z2479⟩⟩,⟨⟨Z302,Z3733,Z302,Z302⟩,⟨Z1124,(R (R Z5155 u78 78) u126 126),Z1124,Z1124⟩,⟨Z1866,(R (R Z5779 u56 56) u120 120),Z1866,Z1866⟩,⟨Z2628,(R Z7527 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z4189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1232,(R Z5314 u22 22),Z1232,Z1232⟩,⟨Z2056,Z6020,Z2056,Z2056⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z659 109),(R Z4761 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,(R Z5421 u22 22),Z1415,Z1415⟩,⟨(R u43 Z2246 43),Z6384,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩⟩,⟨⟨⟨Z161,Z3553,Z161,Z161⟩,⟨Z986,(R (R Z5017 u56 56) u120 120),Z986,Z986⟩,⟨(R u30 Z1636 30),(R (R Z5649 u56 56) u120 120),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2508 113),Z6871,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,Z3810,Z340,Z340⟩,⟨Z1149,Z5196,Z1149,Z1149⟩,⟨Z1913,(R (R Z5813 u56 56) u120 120),Z1913,Z1913⟩,(R Z2680 u120 120)⟩,⟨⟨Z499,Z4430,Z499,Z499⟩,⟨Z1283,Z5355,Z1283,Z1283⟩,⟨(R Z2098 u120 120),Z6088,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2987⟩,⟨⟨Z755,(R (R Z4795 u56 56) u120 120),Z755,Z755⟩,⟨Z1434,(R (R (R Z5460 u22 22) u56 56) u120 120),Z1434,Z1434⟩,⟨(R u107 Z2278 107),Z6466,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R (R Z4855 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1517 u94 94),Z5522,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),(R Z6613 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3620,Z193,Z193⟩,⟨Z1018,(R Z5085 u78 78),Z1018,Z1018⟩,⟨Z1769,(R (R Z5702 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R Z7066 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z372,Z3875,Z372,Z372⟩,⟨Z1169,Z5234,Z1169,Z1169⟩,⟨Z1988,(R Z5862 u126 126),Z1988,Z1988⟩,(R (R Z2760 u22 22) u56 56)⟩,⟨⟨(R u107 Z554 107),(R (R Z4574 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1321,Z5381,Z1321,Z1321⟩,⟨Z2204,Z6220,Z2204,Z2204⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,(R (R Z4933 u56 56) u120 120),Z920,Z920⟩,⟨Z1575,Z5548,Z1575,Z1575⟩,⟨Z2382,(R Z6738 u92 92),Z2382,Z2382⟩⟩,⟨⟨Z258,Z3680,Z258,Z258⟩,⟨Z1070,(R Z5119 u78 78),Z1070,Z1070⟩,⟨(R u107 Z1828 107),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),(R Z7386 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,(R (R Z4108 u56 56) u120 120),Z391,Z391⟩,⟨Z1201,Z5276,Z1201,Z1201⟩,⟨Z2035,Z5976,Z2035,Z2035⟩,Z2831⟩,⟨⟨(R Z612 u92 92),(R (R Z4712 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1383,(R (R Z5408 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R Z6312 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z4977 u126 126),Z960,Z960⟩,⟨Z1591,Z5598,Z1591,Z1591⟩,⟨(R Z2485 u128 128),Z6833,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z309,Z3756,Z309,Z309⟩,⟨Z1131,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1131,Z1131⟩,⟨Z1877,(R (R Z5783 u56 56) u120 120),Z1877,Z1877⟩,⟨Z2652,(R Z7544 u95 95),Z2652,Z2652⟩⟩,⟨⟨Z466,Z4272,Z466,Z466⟩,⟨Z1239,(R Z5319 u22 22),Z1239,Z1239⟩,⟨Z2064,(R Z6040 u16 16),Z2064,Z2064⟩,Z2946⟩,⟨⟨(R Z665 u78 78),Z4772,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1419,(R Z5435 u22 22),Z1419,Z1419⟩,⟨(R u43 Z2250 43),Z6408,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨Z173,Z3572,Z173,Z173⟩,⟨Z991,(R (R Z5043 u56 56) u120 120),Z991,Z991⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),Z5658,(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6901 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z346,Z3817,Z346,Z346⟩,⟨Z1153,Z5201,Z1153,Z1153⟩,⟨(R u109 Z1931 109),(R (R Z5832 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z506 u78 78),(R (R Z4497 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1292,(R Z5361 u126 126),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6112,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2994 u126 126)⟩,⟨⟨(R Z775 u95 95),(R Z4800 u22 22),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1439,(R Z5472 u22 22),Z1439,Z1439⟩,⟨(R u45 Z2308 45),Z6480,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u64 Z3280 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27061 ok27061)
