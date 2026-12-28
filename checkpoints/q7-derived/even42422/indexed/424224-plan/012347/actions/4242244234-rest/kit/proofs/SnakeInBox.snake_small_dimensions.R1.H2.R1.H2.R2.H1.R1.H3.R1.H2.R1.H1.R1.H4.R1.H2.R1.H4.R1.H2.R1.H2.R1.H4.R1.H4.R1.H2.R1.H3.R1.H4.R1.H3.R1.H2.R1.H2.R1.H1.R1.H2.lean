import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29726 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203071) (lf 3589) (lf 3589)) (node (lf 15966585310372) (lf 7190826466705432) (lf 15966585310372) (lf 15966585310372)) (node (lf 29178038921) (lf 29973573668) (lf 29178038921) (lf 29178038921)) (node (lf 33481396905) (lf 11702191019028) (lf 33481396905) (lf 33481396905))) (node (node (lf 3938827) (lf 202101) (lf 3938827) (lf 3938827)) (node (lf 62750375) (lf 12803061609502) (lf 62750375) (lf 62750375)) (node (lf 21274185) (lf 6907562634005512) (lf 21274185) (lf 21274185)) (node (lf 33858097) (lf 8315216432485414) (lf 33858097) (lf 33858097))) (node (node (lf 55913093) (lf 13216730873896) (lf 55913093) (lf 55913093)) (node (lf 10985778093510680) (lf 8739490753450024) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 31769177) (lf 19074653196) (lf 31769177) (lf 31769177)) (node (lf 33356411) (lf 15966568214576) (lf 33356411) (lf 33356411))) (node (node (lf 22051) (lf 17070130262094) (lf 22051) (lf 22051)) (node (lf 17071677) (lf 8950049647657018) (lf 17071677) (lf 17071677)) (node (lf 58981) (lf 14319978842124) (lf 58981) (lf 58981)) (node (lf 199555) (lf 16248963387452) (lf 199555) (lf 199555)))) (node (node (node (lf 99987) (lf 211277) (lf 99987) (lf 99987)) (node (lf 88621) (lf 14039206893592) (lf 88621) (lf 88621)) (node (lf 53843595) (lf 31733897276) (lf 53843595) (lf 53843595)) (node (lf 61707947) (lf 11704337454116) (lf 61707947) (lf 61707947))) (node (node (lf 41754251) (lf 217469) (lf 41754251) (lf 41754251)) (node (lf 25816291496) (lf 7895339352758302) (lf 25816291496) (lf 25816291496)) (node (lf 30253882057) (lf 6908249828777992) (lf 30253882057) (lf 30253882057)) (node (lf 16808995413) (lf 14315952306214) (lf 16808995413) (lf 16808995413))) (node (node (lf 78361) (lf 26217609260) (lf 78361) (lf 78361)) (node (lf 17205419660442) (lf 17477328762920) (lf 17205419660442) (lf 17205419660442)) (node (lf 63069) (lf 15964957591564) (lf 63069) (lf 63069)) (node (lf 130687) (lf 8317829114798128) (lf 130687) (lf 130687))) (node (node (lf 45435525) (lf 6414433812757528) (lf 45435525) (lf 45435525)) (node (lf 67207856) (lf 8739906291539008) (lf 67207856) (lf 67207856)) (node (lf 120483) (lf 17624968783884) (lf 120483) (lf 120483)) (node (lf 213265) (lf 8601230118017086) (lf 213265) (lf 213265)))) (node (node (node (lf 51718789) (lf 210267) (lf 51718789) (lf 51718789)) (node (lf 14642600461) (lf 6063278089326622) (lf 14642600461) (lf 14642600461)) (node (lf 31864494795) (lf 16373517916168) (lf 31864494795) (lf 31864494795)) (node (lf 16317982808236) (lf 9019453366887460) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 41487) (lf 13426107645976) (lf 41487) (lf 41487)) (node (lf 64309909) (lf 8953894180286494) (lf 64309909) (lf 64309909)) (node (lf 29181184661) (lf 16785836371976) (lf 29181184661) (lf 29181184661)) (node (lf 65400563) (lf 8385998030921770) (lf 65400563) (lf 65400563))) (node (node (lf 95899) (lf 17068651507770) (lf 95899) (lf 95899)) (node (lf 17062723127) (lf 8738941534502956) (lf 17062723127) (lf 17062723127)) (node (lf 128667) (lf 16240641856524) (lf 128667) (lf 128667)) (node (lf 9024755801373886) (lf 9020692196526130) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 86569) (lf 7470652178059288) (lf 86569) (lf 86569)) (node (lf 30791801541) (lf 8741144315871304) (lf 30791801541) (lf 30791801541)) (node (lf 64344805) (lf 8315625528123406) (lf 64344805) (lf 64344805)) (node (lf 204069) (lf 9023994757965904) (lf 204069) (lf 204069)))) (node (node (node (lf 19141125) (lf 204137) (lf 19141125) (lf 19141125)) (node (lf 50160299) (lf 7259821627168798) (lf 50160299) (lf 50160299)) (node (lf 6020121941324106766) (lf 8313700577454088) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29153841) (lf 7331428127767588) (lf 29153841) (lf 29153841))) (node (node (lf 47000211) (lf 13425303909406) (lf 47000211) (lf 47000211)) (node (lf 16930540709030) (lf 7893828866436136) (lf 16930540709030) (lf 16930540709030)) (node (lf 108231) (lf 8317823746088968) (lf 108231) (lf 108231)) (node (lf 6777925770117435448) (lf 8316591358901290) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 15281266963606) (lf 14595423774792) (lf 15281266963606) (lf 15281266963606)) (node (lf 66945727) (lf 8953896059334700) (lf 66945727) (lf 66945727)) (node (lf 65119) (lf 31165804556) (lf 65119) (lf 65119)) (node (lf 33880673) (lf 16798721298488) (lf 33880673) (lf 33880673))) (node (node (lf 14103628297) (lf 6767926803721240) (lf 14103628297) (lf 14103628297)) (node (lf 14112033289) (lf 15346759126024) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 9020687364687886) (lf 62770855) (lf 62770855)) (lf 197939)))) (node (node (node (node (lf 69253) (lf 215361) (lf 69253) (lf 69253)) (node (lf 87595) (lf 8738938850148376) (lf 87595) (lf 87595)) (node (lf 31327621769) (lf 15348109172774) (lf 31327621769) (lf 31327621769)) (node (lf 8741766846058664) (lf 17612083853332) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 44899979) (lf 211321) (lf 44899979) (lf 44899979)) (node (lf 16380783056038) (lf 7261196016713758) (lf 16380783056038) (lf 16380783056038)) (node (lf 21273161) (lf 8385306272746504) (lf 21273161) (lf 21273161)) (node (lf 12956659544530992) (lf 6697147621204006) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 14430743) (lf 15419379335208) (lf 14430743) (lf 14430743)) (node (lf 8471737883) (lf 14041354377256) (lf 8471737883) (lf 8471737883)) (node (lf 31765017) (lf 16236883745804) (lf 31765017) (lf 31765017)) (node (lf 66975467) (lf 13492657616944) (lf 66975467) (lf 66975467))) (node (node (lf 87715) (lf 17070935568468) (lf 87715) (lf 87715)) (node (lf 17070649) (lf 8741142436823098) (lf 17070649) (lf 17070649)) (node (lf 6381115388755739682) (lf 16245742149644) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 205711) (lf 16386939738172) (lf 205711) (lf 205711)))) (node (node (node (lf 5509637) (lf 210255) (lf 5509637) (lf 5509637)) (node (lf 14642600491) (lf 8739900922829848) (lf 14642600491) (lf 14642600491)) (node (lf 105037) (lf 9776422983688) (lf 105037) (lf 105037)) (node (lf 28625453) (lf 8174478674646052) (lf 28625453) (lf 28625453))) (node (node (lf 27824823943) (lf 213375) (lf 27824823943) (lf 27824823943)) (node (lf 10774259140674578) (lf 7473264323501086) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 30119664840) (lf 12250335175688) (lf 30119664840) (lf 30119664840)) (node (lf 13097123769010260) (lf 17614499772454) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 14955017) (lf 14044993460278) (lf 14955017) (lf 14955017)) (node (lf 16793237037) (lf 7260510700989484) (lf 16793237037) (lf 16793237037)) (node (lf 114397) (lf 22294842380) (lf 114397) (lf 114397)) (node (lf 6886012574026480702) (lf 8389847126954032) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 10351222039006754) (lf 7188490004479000) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 102083) (lf 8951424842508352) (lf 102083) (lf 102083)) (node (lf 8530729332999330) (lf 8314800894396430) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 214297) (lf 8319481066606660) (lf 214297) (lf 214297)))) (node (node (node (lf 10231303) (lf 211297) (lf 10231303) (lf 10231303)) (node (lf 14645746189) (lf 7048440515153950) (lf 14645746189) (lf 14645746189)) (node (lf 31867642573) (lf 5991119685426184) (lf 31867642573) (lf 31867642573)) (node (lf 33349223) (lf 16239836557348) (lf 33349223) (lf 33349223))) (node (node (lf 21240329) (lf 14594741413912) (lf 21240329) (lf 21240329)) (node (lf 32795871380) (lf 6767241756432424) (lf 32795871380) (lf 32795871380)) (node (lf 8600134121530516) (lf 14311925774344) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973427) (lf 9019454172193834) (lf 66973427) (lf 66973427))) (node (node (lf 49100435) (lf 14044563013667) (lf 49100435) (lf 49100435)) (node (lf 17062196767) (lf 7473128763594796) (lf 17062196767) (lf 17062196767)) (node (lf 32817757) (lf 23638073356) (lf 32817757) (lf 32817757)) (node (lf 33881725) (lf 31165806648) (lf 33881725) (lf 33881725))) (node (node (lf 14103629349) (lf 8948395816800280) (lf 14103629349) (lf 14103629349)) (node (lf 8036632260609156) (lf 8953899817431112) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245573) (lf 13075775780878) (lf 62245573) (lf 62245573)) (node (lf 200999) (lf 8601373194116200) (lf 200999) (lf 200999)))) (node (node (node (lf 4758337233296296964) (lf 207213) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 46485135) (lf 11840988928030) (lf 46485135) (lf 46485135)) (node (lf 8389164252632262) (lf 11288262494216) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33873489) (lf 8317827504185380) (lf 33873489) (lf 33873489))) (node (node (lf 9716662359303172) (lf 13426109218846) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8739122729) (lf 7471891276133416) (lf 8739122729) (lf 8739122729)) (node (lf 126687) (lf 8319473013542920) (lf 126687) (lf 126687)) (node (lf 34559356661) (lf 8177090820087850) (lf 34559356661) (lf 34559356661))) (node (node (lf 15897) (lf 17481641819208) (lf 15897) (lf 15897)) (node (lf 34275686071) (lf 8738530559816758) (lf 34275686071) (lf 34275686071)) (node (lf 130783) (lf 25517651980) (lf 130783) (lf 130783)) (node (lf 33878593) (lf 16799526607928) (lf 33878593) (lf 33878593))) (node (node (lf 14107824649) (lf 7471614250740760) (lf 14107824649) (lf 14107824649)) (node (lf 5912387393181747208) (lf 15352396292104) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 119401) (lf 8599299530203150) (lf 119401) (lf 119401)) (lf 210231)))) (node (node (node (node (lf 99973) (lf 202053) (lf 99973) (lf 99973)) (node (lf 5372024290913567754) (lf 7472851201331224) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177095005538440) (lf 29976719408) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29153899) (lf 11429459545124) (lf 29153899) (lf 29153899))) (node (node (lf 11803147) (lf 217465) (lf 11803147) (lf 11803147)) (node (lf 90673) (lf 13215378472990) (lf 90673) (lf 90673)) (node (lf 41549) (lf 6907837511914504) (lf 41549) (lf 41549)) (node (lf 64874163) (lf 8315766188303398) (lf 64874163) (lf 64874163))) (node (node (lf 40185479) (lf 13425307579436) (lf 40185479) (lf 40185479)) (node (lf 5660817893911712794) (lf 14178793331752) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 56994457) (lf 11429454825484) (lf 56994457) (lf 56994457)) (node (lf 17488499299514) (lf 16378886649904) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 10276865685341188) (lf 30107564128) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17068593) (lf 7895069038252096) (lf 17068593) (lf 17068593)) (node (lf 117443) (lf 16248963387404) (lf 117443) (lf 117443)) (node (lf 220075) (lf 17624968783932) (lf 220075) (lf 220075)))) (node (node (node (lf 9705989) (lf 211285) (lf 9705989) (lf 9705989)) (node (lf 8199099917) (lf 14588962711576) (lf 8199099917) (lf 8199099917)) (node (lf 10891856397) (lf 12112894105608) (lf 10891856397) (lf 10891856397)) (node (lf 16805829165) (lf 12116654317604) (lf 16805829165) (lf 16805829165))) (node (node (lf 3938825) (lf 221567) (lf 3938825) (lf 3938825)) (node (lf 63794867) (lf 7895889108576286) (lf 63794867) (lf 63794867)) (node (lf 108227) (lf 9019449608791048) (lf 108227) (lf 108227)) (node (lf 65399509) (lf 9021515219640358) (lf 65399509) (lf 65399509))) (node (node (lf 29031214228) (lf 17068650459190) (lf 29031214228) (lf 29031214228)) (node (lf 21732014455354) (lf 7190416834196524) (lf 21732014455354) (lf 21732014455354)) (node (lf 113307) (lf 16240104983564) (lf 113307) (lf 113307)) (node (lf 34560931519) (lf 9023440707180592) (lf 34560931519) (lf 34560931519))) (node (node (lf 48059047) (lf 8736602387921944) (lf 48059047) (lf 48059047)) (node (lf 5840188786643076100) (lf 17068232601664) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576869) (lf 11701385712654) (lf 27576869) (lf 27576869)) (node (lf 213279) (lf 9023443391535172) (lf 213279) (lf 213279)))) (node (node (node (lf 52236935) (lf 218465) (lf 52236935) (lf 52236935)) (node (lf 31855040165) (lf 8737290388000798) (lf 31855040165) (lf 31855040165)) (node (lf 16245767640260) (lf 6694807132445704) (lf 16245767640260) (lf 16245767640260)) (node (lf 66969323) (lf 13078728570916) (lf 66969323) (lf 66969323))) (node (node (lf 25097) (lf 21917399064) (lf 25097) (lf 25097)) (node (lf 7664854567) (lf 7470929203451944) (lf 7664854567) (lf 7664854567)) (node (lf 42567) (lf 16785836374024) (lf 42567) (lf 42567)) (node (lf 8953906156129462) (lf 17615036641322) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 57750676) (lf 15418975371328) (lf 57750676) (lf 57750676)) (node (lf 25954186935) (lf 7895478670761004) (lf 25954186935) (lf 25954186935)) (node (lf 59095765) (lf 16241447165964) (lf 59095765) (lf 59095765)) (node (lf 17347441249) (lf 34393323576) (lf 17347441249) (lf 17347441249))) (node (node (lf 7661178377) (lf 7048714587756568) (lf 7661178377) (lf 7661178377)) (node (lf 54366919) (lf 15420575760460) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 16236883769358) (lf 60132005) (lf 60132005)) (lf 208167))) (node (node (node (lf 27017941637) (lf 211313) (lf 27017941637) (lf 27017941637)) (node (lf 62743183) (lf 7471615056047134) (lf 62743183) (lf 62743183)) (node (lf 8389164117101710) (lf 7329637663262728) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 28627537) (lf 8389845516341284) (lf 28627537) (lf 28627537))) (node (node (lf 28628560531) (lf 14594742986782) (lf 28628560531) (lf 28628560531)) (node (lf 16255315497) (lf 7472303592996904) (lf 16255315497) (lf 16255315497)) (node (lf 126615) (lf 9023435338471432) (lf 126615) (lf 126615)) (node (lf 34559349465) (lf 8319477576945706) (lf 34559349465) (lf 34559349465))) (node (node (lf 49695) (lf 15420585984076) (lf 49695) (lf 49695)) (node (lf 50163359) (lf 8950049110786102) (lf 50163359) (lf 50163359)) (node (lf 34553049809) (lf 31703726092) (lf 34553049809) (lf 34553049809)) (node (lf 34560930497) (lf 17617720998972) (lf 34560930497) (lf 34560930497))) (node (node (lf 23800925833) (lf 8949357889481752) (lf 23800925833) (lf 23800925833)) (node (lf 31325523653) (lf 29976715276) (lf 31325523653) (lf 31325523653)) (node (lf 31773225) (lf 9023161265868814) (lf 31773225) (lf 31773225)) (lf 205113)))) (node (node (node (node (lf 99975) (lf 213321) (lf 99975) (lf 99975)) (node (lf 61692587) (lf 8950594840072216) (lf 61692587) (lf 61692587)) (node (lf 104011) (lf 29976721456) (lf 104011) (lf 104011)) (node (lf 65919723) (lf 8314941286140964) (lf 65919723) (lf 65919723))) (node (node (lf 9434640309031940) (lf 211325) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 46488233) (lf 8739489411272734) (lf 46488233) (lf 46488233)) (node (lf 49745) (lf 9018899852973064) (lf 49745) (lf 49745)) (node (lf 16808995443) (lf 15965226037286) (lf 16808995443) (lf 16808995443))) (node (node (lf 41758343) (lf 15416291016748) (lf 41758343) (lf 41758343)) (node (lf 33737762475) (lf 15415743922216) (lf 33737762475) (lf 33737762475)) (node (lf 65385161) (lf 22027454476) (lf 65385161) (lf 65385161)) (node (lf 6849983639570143292) (lf 7331842055243824) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 10280714512909316) (lf 17488084270200) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34410429616) (lf 8739768852584512) (lf 34410429616) (lf 34410429616)) (node (lf 118467) (lf 16386939738124) (lf 118467) (lf 118467)) (node (lf 203021) (lf 8388199738548286) (lf 203021) (lf 203021)))) (node (node (node (lf 39129733) (lf 218453) (lf 39129733) (lf 39129733)) (node (lf 6588484109) (lf 8952244107526168) (lf 6588484109) (lf 6588484109)) (node (lf 5984022775292528652) (lf 13487288883208) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 31871060172) (lf 8174890991509540) (lf 31871060172) (lf 31871060172))) (node (node (lf 7689) (lf 13422886408216) (lf 7689) (lf 7689)) (node (lf 8527424342803602) (lf 8741138678726686) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15725791765) (lf 14311925772296) (lf 15725791765) (lf 15725791765)) (node (lf 33354359) (lf 12117460672554) (lf 33354359) (lf 33354359))) (node (node (lf 15482395) (lf 14044994508858) (lf 15482395) (lf 15482395)) (node (lf 8740697655) (lf 7050091661656108) (lf 8740697655) (lf 8740697655)) (node (lf 128723) (lf 22832763916) (lf 128723) (lf 128723)) (node (lf 34290392767) (lf 16241715607602) (lf 34290392767) (lf 34290392767))) (node (node (lf 48057991) (lf 6415121007530008) (lf 48057991) (lf 48057991)) (node (lf 30789702341) (lf 7895344989902920) (lf 30789702341) (lf 30789702341)) (node (lf 30722629) (lf 9018900658279438) (lf 30722629) (lf 30722629)) (node (lf 220447) (lf 9023170124238928) (lf 220447) (lf 220447)))) (node (node (node (lf 43855495) (lf 202083) (lf 43855495) (lf 43855495)) (node (lf 31721609898) (lf 6556134180149278) (lf 31721609898) (lf 31721609898)) (node (lf 106063) (lf 5991532002289672) (lf 106063) (lf 106063)) (node (lf 17486886587598) (lf 16239836559396) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 9575653212428296) (lf 11841668929566) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 25683650215) (lf 8948672842192936) (lf 25683650215) (lf 25683650215)) (node (lf 111315) (lf 9020274242518024) (lf 111315) (lf 111315)) (node (lf 17345866297) (lf 15965762910250) (lf 17345866297) (lf 17345866297))) (node (node (lf 81439) (lf 26222852160) (lf 81439) (lf 81439)) (node (lf 50691767) (lf 8741140557774892) (lf 50691767) (lf 50691767)) (node (lf 113365) (lf 15966836646924) (lf 113365) (lf 113365)) (node (lf 17347428929) (lf 16245742149688) (lf 17347428929) (lf 17347428929))) (node (node (lf 6587435529) (lf 7893139524179992) (lf 6587435529) (lf 6587435529)) (node (lf 54365831) (lf 8953903038656608) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 8175850111400974) (lf 64869095) (lf 64869095)) (lf 204075))) (node (node (node (lf 13766479907972) (lf 218023) (lf 13766479907972) (lf 13766479907972)) (node (lf 50157199) (lf 8949358694788126) (lf 50157199) (lf 50157199)) (node (lf 21274189) (lf 9018487536109576) (lf 21274189) (lf 21274189)) (node (lf 28615217) (lf 8601226628356132) (lf 28615217) (lf 28615217))) (node (node (lf 78485) (lf 26213939230) (lf 78485) (lf 78485)) (node (lf 16257413657) (lf 8950047231737896) (lf 16257413657) (lf 16257413657)) (node (lf 23374409) (lf 11426502024204) (lf 23374409) (lf 23374409)) (node (lf 17144231350488) (lf 9019454977500208) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 25461273) (lf 17482178690124) (lf 25461273) (lf 25461273)) (node (lf 8950050334534814) (lf 7895892329801782) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 17622443342032) (lf 15968447265804) (lf 17622443342032) (lf 17622443342032)) (node (lf 34560667840) (lf 15970863194172) (lf 34560667840) (lf 34560667840))) (node (node (lf 31319216805) (lf 8738526533284888) (lf 31319216805) (lf 31319216805)) (node (lf 31325523593) (lf 16385203297294) (lf 31325523593) (lf 31325523593)) (node (lf 33481412297) (lf 9023985899595790) (lf 33481412297) (lf 33481412297)) (lf 203069))))) (node (node (node (node (node (lf 5639) (lf 209815) (lf 5639) (lf 5639)) (node (lf 8174891678910600) (lf 7261195211407384) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31325522569) (lf 28362962980) (lf 31325522569) (lf 31325522569)) (node (lf 17073763371208) (lf 19879981076) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 11278859) (lf 205173) (lf 11278859) (lf 11278859)) (node (lf 62738063) (lf 8949633572697118) (lf 62738063) (lf 62738063)) (node (lf 25469519) (lf 7329775102217224) (lf 25469519) (lf 25469519)) (node (lf 12956659814027344) (lf 9018903879504934) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 109205) (lf 13426111840296) (lf 109205) (lf 109205)) (node (lf 95803) (lf 13766476468264) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 13075775757324) (lf 25473561) (lf 25473561)) (node (lf 32831035) (lf 16241447170096) (lf 32831035) (lf 32831035))) (node (node (lf 26147) (lf 27700033614) (lf 26147) (lf 26147)) (node (lf 8740696625) (lf 7895068232945722) (lf 8740696625) (lf 8740696625)) (node (lf 54887) (lf 16244131530764) (lf 54887) (lf 54887)) (node (lf 199939) (lf 16386402865212) (lf 199939) (lf 199939)))) (node (node (node (lf 6836920372497540) (lf 212301) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6588487205) (lf 8950869717981208) (lf 6588487205) (lf 6588487205)) (node (lf 61710027) (lf 34415116348) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 11704338502692) (lf 121453) (lf 121453))) (node (node (lf 27824823947) (lf 219517) (lf 27824823947) (lf 27824823947)) (node (lf 91699) (lf 8739764289181726) (lf 91699) (lf 91699)) (node (lf 15421268400328) (lf 7330462296989704) (lf 15421268400328) (lf 15421268400328)) (node (lf 16807938645) (lf 15965226039334) (lf 16807938645) (lf 16807938645))) (node (node (lf 6564361) (lf 13425310200886) (lf 6564361) (lf 6564361)) (node (lf 17205014647962) (lf 6556823253969964) (lf 17205014647962) (lf 17205014647962)) (node (lf 42571) (lf 16239836547084) (lf 42571) (lf 42571)) (node (lf 17347436095) (lf 8388197859500080) (lf 17347436095) (lf 17347436095))) (node (node (lf 60119717) (lf 6555171302161432) (lf 60119717) (lf 60119717)) (node (lf 99907) (lf 14182014557248) (lf 99907) (lf 99907)) (node (lf 124611) (lf 8384070127462414) (lf 124611) (lf 124611)) (node (lf 198933) (lf 8317831799152708) (lf 198933) (lf 198933)))) (node (node (node (lf 51726981) (lf 212315) (lf 51726981) (lf 51726981)) (node (lf 8199096845) (lf 6415121812836382) (lf 8199096845) (lf 8199096845)) (node (lf 31863445189) (lf 17610473216008) (lf 31863445189) (lf 31863445189)) (node (lf 31869474988) (lf 22027464740) (lf 31869474988) (lf 31869474988))) (node (node (lf 21258767) (lf 13770107686936) (lf 21258767) (lf 21258767)) (node (lf 46745748) (lf 17475986585630) (lf 46745748) (lf 46745748)) (node (lf 32939281045) (lf 17610473238536) (lf 32939281045) (lf 32939281045)) (node (lf 66974455) (lf 9019316733239338) (lf 66974455) (lf 66974455))) (node (node (lf 41760403) (lf 26221279290) (lf 41760403) (lf 41760403)) (node (lf 17062723103) (lf 13217257521196) (lf 17062723103) (lf 17062723103)) (node (lf 8811378329097370) (lf 16378081334284) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 8989227831901374) (lf 8177091893829682) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 6587436581) (lf 7892864646271000) (lf 6587436581) (lf 6587436581)) (node (lf 8036632798268098) (lf 15420038889544) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61196997) (lf 9019312975142926) (lf 61196997) (lf 61196997)) (node (lf 207141) (lf 8390129521055848) (lf 207141) (lf 207141)))) (node (node (node (lf 10760713) (lf 209257) (lf 10760713) (lf 10760713)) (node (lf 46487183) (lf 7470927861274654) (lf 46487183) (lf 46487183)) (node (lf 6020685853485732878) (lf 5851894024521736) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33873513) (lf 8316590553594916) (lf 33873513) (lf 33873513))) (node (node (lf 7400970914441363) (lf 13215362729502) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16930540709014) (lf 8738253802859560) (lf 16930540709014) (lf 16930540709014)) (node (lf 126675) (lf 8388192490790920) (lf 126675) (lf 126675)) (node (lf 6777925770117427256) (lf 9020278805920810) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 15281266963598) (lf 15420057501768) (lf 15281266963598) (lf 15281266963598)) (node (lf 34276212383) (lf 17477865633836) (lf 34276212383) (lf 34276212383)) (node (lf 48671) (lf 31703724044) (lf 48671) (lf 48671)) (node (lf 33880641) (lf 17623358165048) (lf 33880641) (lf 33880641))) (node (node (lf 7663276553) (lf 7049401782529048) (lf 7663276553) (lf 7663276553)) (node (lf 14114132489) (lf 15348101308424) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 8177087061991438) (lf 64868007) (lf 64868007)) (lf 199987)))) (node (node (node (node (lf 71301) (lf 222127) (lf 71301) (lf 71301)) (node (lf 10488934528992266) (lf 13214573166616) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31329718921) (lf 29974097958) (lf 31329718921) (lf 31329718921)) (node (lf 17073763356840) (lf 9023162071175188) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 44906123) (lf 213369) (lf 44906123) (lf 44906123)) (node (lf 16378902432910) (lf 7472302250819614) (lf 16378902432910) (lf 16378902432910)) (node (lf 21273161) (lf 9018624975064072) (lf 21273161) (lf 21273161)) (node (lf 124531) (lf 7330466323521574) (lf 124531) (lf 124531))) (node (node (lf 14433815) (lf 17068646789160) (lf 14433815) (lf 14433815)) (node (lf 8202774059) (lf 8950871865464872) (lf 8202774059) (lf 8202774059)) (node (lf 59093717) (lf 17611278523404) (lf 59093717) (lf 59093717)) (node (lf 66975419) (lf 14317294483504) (lf 66975419) (lf 66975419))) (node (node (lf 91811) (lf 28505339988) (lf 91811) (lf 91811)) (node (lf 17331157561) (lf 15418159841338) (lf 17331157561) (lf 17331157561)) (node (lf 118501) (lf 16383181627404) (lf 118501) (lf 118501)) (node (lf 207763) (lf 16799258171452) (lf 207763) (lf 207763)))) (node (node (node (lf 9703941) (lf 213327) (lf 9703941) (lf 9703941)) (node (lf 8199099941) (lf 14176645848088) (lf 8199099941) (lf 8199099941)) (node (lf 14649955909) (lf 11288257239048) (lf 14649955909) (lf 14649955909)) (node (lf 32823885) (lf 8315216164049956) (lf 32823885) (lf 32823885))) (node (node (lf 54337159) (lf 215423) (lf 54337159) (lf 54337159)) (node (lf 10774259677545490) (lf 7895476791712798) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30119663816) (lf 12250336224264) (lf 30119663816) (lf 30119663816)) (node (lf 33484564181) (lf 8177090283216934) (lf 33484564181) (lf 33484564181))) (node (node (lf 5047131659050690568) (lf 14182432414774) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16794286637) (lf 7893829403307052) (lf 16794286637) (lf 16794286637)) (node (lf 113363) (lf 22295890956) (lf 113363) (lf 113363)) (node (lf 6886012573489609790) (lf 9023165829271600) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 10351220159693830) (lf 7258858749180952) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 104131) (lf 8741143242129472) (lf 104131) (lf 104131)) (node (lf 117349) (lf 9018488341415950) (lf 117349) (lf 117349)) (node (lf 218393) (lf 8600956045414468) (lf 218393) (lf 218393)))) (node (node (node (lf 37556871) (lf 213345) (lf 37556871) (lf 37556871)) (node (lf 5408123594653059084) (lf 7259546749259806) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 31867640517) (lf 6202225919532040) (lf 31867640517) (lf 31867640517)) (node (lf 33349199) (lf 16377276035108) (lf 33349199) (lf 33349199))) (node (node (lf 25101) (lf 15415080173592) (lf 25101) (lf 25101)) (node (lf 64047252) (lf 7048716735240232) (lf 64047252) (lf 64047252)) (node (lf 8600133718083732) (lf 15961199507464) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64874167) (lf 22832771114) (lf 64874167) (lf 64874167))) (node (node (lf 49100427) (lf 14044996081728) (lf 49100427) (lf 49100427)) (node (lf 17062194719) (lf 7895341231806508) (lf 17062194719) (lf 17062194719)) (node (lf 24422989) (lf 13080339177484) (lf 24422989) (lf 24422989)) (node (lf 17347443297) (lf 31703726136) (lf 17347443297) (lf 17347443297))) (node (node (lf 7663276583) (lf 6415395885439000) (lf 7663276583) (lf 7663276583)) (node (lf 8036632797480068) (lf 17481623730248) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245541) (lf 13488094214158) (lf 62245541) (lf 62245541)) (node (lf 202023) (lf 9023585662327912) (lf 202023) (lf 202023)))) (node (node (node (lf 22722974343) (lf 209261) (lf 22722974343) (lf 22722974343)) (node (lf 62743207) (lf 8948671500015646) (lf 62743207) (lf 62743207)) (node (lf 7825252091006094) (lf 11288263542792) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33873457) (lf 8388196248887332) (lf 33873457) (lf 33873457))) (node (node (lf 18977855382532) (lf 13770109259806) (lf 18977855382532) (lf 18977855382532)) (node (lf 8739122713) (lf 7894103744345128) (lf 8739122713) (lf 8739122713)) (node (lf 114327) (lf 8389841758244872) (lf 114327) (lf 114327)) (node (lf 33485089513) (lf 8317828309491754) (lf 33485089513) (lf 33485089513))) (node (node (lf 17055257) (lf 14183643782220) (lf 17055257) (lf 17055257)) (node (lf 50165407) (lf 8949636793922614) (lf 50165407) (lf 50165407)) (node (lf 114335) (lf 26324531212) (lf 114335) (lf 114335)) (node (lf 17345856065) (lf 17624968783928) (lf 17345856065) (lf 17345856065))) (node (node (lf 23800925861) (lf 7893826718952472) (lf 23800925861) (lf 23800925861)) (node (lf 5912387943877872648) (lf 28362950668) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577929) (lf 9021511998414862) (lf 27577929) (lf 27577929)) (lf 214327)))) (node (node (node (node (lf 71303) (lf 204101) (lf 71303) (lf 71303)) (node (lf 10492234942923786) (lf 7895063669542936) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8177644761352328) (lf 23644108848) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28628523) (lf 11429460593700) (lf 28628523) (lf 28628523))) (node (node (lf 20191755) (lf 219513) (lf 20191755) (lf 20191755)) (node (lf 25133) (lf 8950045889560606) (lf 25133) (lf 25133)) (node (lf 25469513) (lf 7330049980126216) (lf 25469513) (lf 25469513)) (node (lf 65922739) (lf 9019453635322918) (lf 65922739) (lf 65922739))) (node (node (lf 48050839) (lf 13217267744812) (lf 48050839) (lf 48050839)) (node (lf 25684694683) (lf 7895890450753576) (lf 25684694683) (lf 25684694683)) (node (lf 59093705) (lf 11704333781004) (lf 59093705) (lf 59093705)) (node (lf 17346914877) (lf 17615841949744) (lf 17346914877) (lf 17346914877))) (node (node (lf 10280714513697314) (lf 30115952736) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 5769115597764849712) (lf 13769697693760) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 117411) (lf 16386402865164) (lf 117411) (lf 117411)) (node (lf 222127) (lf 9020693807138878) (lf 222127) (lf 222127)))) (node (node (node (lf 18094597) (lf 212309) (lf 18094597) (lf 18094597)) (node (lf 14645746219) (lf 8951419473799192) (lf 14645746219) (lf 14645746219)) (node (lf 14651005453) (lf 18268297224) (lf 14651005453) (lf 14651005453)) (node (lf 6561611424266754092) (lf 12116655366180) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 7693) (lf 33337176099) (lf 7693) (lf 7693)) (node (lf 49112723) (lf 8740314044999710) (lf 49112723) (lf 49112723)) (node (lf 124627) (lf 18269368328) (lf 124627) (lf 124627)) (node (lf 17075377129684) (lf 8319477040074790) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 29031214216) (lf 26220230710) (lf 29031214216) (lf 29031214216)) (node (lf 21732013667372) (lf 7260785578898476) (lf 21732013667372) (lf 21732013667372)) (node (lf 128735) (lf 17614499761164) (lf 128735) (lf 128735)) (node (lf 34560929519) (lf 9023578146135088) (lf 34560929519) (lf 34560929519))) (node (node (lf 44387975) (lf 10878110940184) (lf 44387975) (lf 44387975)) (node (lf 5840189336398889988) (lf 8953898743689280) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30726757) (lf 6907838317220878) (lf 30726757) (lf 30726757)) (node (lf 215327) (lf 9023993147353156) (lf 215327) (lf 215327)))) (node (node (node (lf 39657095) (lf 220075) (lf 39657095) (lf 39657095)) (node (lf 31856089765) (lf 11566111019038) (lf 31856089765) (lf 31856089765)) (node (lf 16247379040970) (lf 6905913366551560) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288291535) (lf 13491047004196) (lf 34288291535) (lf 34288291535))) (node (node (lf 41481) (lf 26212366360) (lf 41481) (lf 41481)) (node (lf 8470687271) (lf 7893141671663656) (lf 8470687271) (lf 8470687271)) (node (lf 60999) (lf 17610473240584) (lf 60999) (lf 60999)) (node (lf 127609) (lf 13079533877290) (lf 127609) (lf 127609))) (node (node (lf 112794) (lf 15419385626688) (lf 112794) (lf 112794)) (node (lf 50691771) (lf 7895890987624492) (lf 50691771) (lf 50691771)) (node (lf 59095757) (lf 16378886643724) (lf 59095757) (lf 59095757)) (node (lf 17347441217) (lf 16243326221368) (lf 17347441217) (lf 17347441217))) (node (node (lf 14107824679) (lf 7189452077160472) (lf 14107824679) (lf 14107824679)) (node (lf 60658375) (lf 15420844195918) (lf 60658375) (lf 60658375)) (node (lf 27577895) (lf 16374323247118) (lf 27577895) (lf 27577895)) (lf 197931))) (node (node (node (lf 27022144137) (lf 213361) (lf 27022144137) (lf 27022144137)) (node (lf 50157223) (lf 7893827524258846) (lf 50157223) (lf 50157223)) (node (lf 107089) (lf 8174062599686152) (lf 107089) (lf 107089)) (node (lf 28627505) (lf 8600951750447140) (lf 28627505) (lf 28627505))) (node (node (lf 76435) (lf 15419376713758) (lf 76435) (lf 76435)) (node (lf 16255315481) (lf 7894516061208616) (lf 16255315481) (lf 16255315481)) (node (lf 8670640303869078) (lf 9023572777425928) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9024343486091480) (lf 9023165023965226) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 25461279) (lf 15420594372684) (lf 25461279) (lf 25461279)) (node (lf 66944695) (lf 7895067696074806) (lf 66944695) (lf 66944695)) (node (lf 9022690991124688) (lf 31972685836) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34560918209) (lf 14319978842172) (lf 34560918209) (lf 34560918209))) (node (node (lf 31319216807) (lf 6768201681630232) (lf 31319216807) (lf 31319216807)) (node (lf 27030030985) (lf 55343116) (lf 27030030985) (lf 27030030985)) (node (lf 27562537) (lf 8390117441460238) (lf 27562537) (lf 27562537)) (lf 212283)))) (node (node (node (node (lf 75403) (lf 214345) (lf 75403) (lf 75403)) (node (lf 49108619) (lf 7473126079240216) (lf 49108619) (lf 49108619)) (node (lf 20748875) (lf 28374507576) (lf 20748875) (lf 20748875)) (node (lf 62248651) (lf 8385310030842916) (lf 62248651) (lf 62248651))) (node (node (lf 73231) (lf 212349) (lf 73231) (lf 73231)) (node (lf 50684589) (lf 13765134290974) (lf 50684589) (lf 50684589)) (node (lf 28105874121) (lf 12112896221192) (lf 28105874121) (lf 28105874121)) (node (lf 16271074901) (lf 16240104992806) (lf 16271074901) (lf 16271074901))) (node (node (lf 48053911) (lf 15419380383788) (lf 48053911) (lf 48053911)) (node (lf 13081846043802) (lf 8952246255009832) (lf 13081846043802) (lf 13081846043802)) (node (lf 56988313) (lf 13078728558604) (lf 56988313) (lf 56988313)) (node (lf 6849983639570135100) (lf 8176266991667248) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 45437605) (lf 34142485628) (lf 45437605) (lf 45437605)) (node (lf 67207870) (lf 14044575602752) (lf 67207870) (lf 67207870)) (node (lf 118435) (lf 16799258171404) (lf 118435) (lf 118435)) (node (lf 206093) (lf 9021518440865854) (lf 206093) (lf 206093)))) (node (node (node (lf 43324037) (lf 210263) (lf 43324037) (lf 43324037)) (node (lf 14642600485) (lf 17062863892504) (lf 14642600485) (lf 14642600485)) (node (lf 5984585725245949964) (lf 14311925749768) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 31871060140) (lf 8315628480913444) (lf 31871060140) (lf 31871060140))) (node (node (lf 12852745) (lf 13424765463576) (lf 12852745) (lf 12852745)) (node (lf 47008405) (lf 15414401744926) (lf 47008405) (lf 47008405)) (node (lf 6128983214411523140) (lf 15961199505416) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31780455) (lf 7330466860392490) (lf 31780455) (lf 31780455))) (node (node (lf 81563) (lf 14182433463354) (lf 81563) (lf 81563)) (node (lf 8740697631) (lf 7190829151060012) (lf 8740697631) (lf 8740697631)) (node (lf 108187) (lf 13079533868044) (lf 108187) (lf 108187)) (node (lf 9024756340350174) (lf 17616110385202) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 60649127) (lf 6766964731039768) (lf 60649127) (lf 60649127)) (node (lf 27567426181) (lf 8739769926326344) (lf 27567426181) (lf 27567426181)) (node (lf 30722597) (lf 12113702576142) (lf 30722597) (lf 30722597)) (node (lf 198949) (lf 8390126299830352) (lf 198949) (lf 198949)))) (node (node (node (lf 52252295) (lf 207203) (lf 52252295) (lf 52252295)) (node (lf 31720821924) (lf 6767240414255134) (lf 31720821924) (lf 31720821924)) (node (lf 14919441935) (lf 10188750858248) (lf 14919441935) (lf 14919441935)) (node (lf 29153897) (lf 16377276037156) (lf 29153897) (lf 29153897))) (node (node (lf 13380115) (lf 13423424854046) (lf 13380115) (lf 13380115)) (node (lf 24608853655) (lf 6767928951204904) (lf 24608853655) (lf 24608853655)) (node (lf 111303) (lf 7331836686534664) (lf 111303) (lf 111303)) (node (lf 16271069753) (lf 16240641865770) (lf 16271069753) (lf 16271069753))) (node (node (lf 16530959) (lf 17480559688768) (lf 16530959) (lf 16530959)) (node (lf 25954184863) (lf 15416280793132) (lf 25954184863) (lf 25954184863)) (node (lf 113357) (lf 17616110380044) (lf 113357) (lf 113357)) (node (lf 33880697) (lf 16383181627448) (lf 33880697) (lf 33880697))) (node (node (lf 14105727525) (lf 8737564460603416) (lf 14105727525) (lf 14105727525)) (node (lf 102985) (lf 17484844955744) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 8386956345506830) (lf 61198023) (lf 61198023)) (lf 207147))) (node (node (node (lf 7048439726935172) (lf 219505) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 62750379) (lf 6768202486936606) (lf 62750379) (lf 62750379)) (node (lf 21274189) (lf 6203875186985992) (lf 21274189) (lf 21274189)) (node (lf 33870417) (lf 9023439096567844) (lf 33870417) (lf 33870417))) (node (node (lf 55915157) (lf 17480961031198) (lf 55915157) (lf 55915157)) (node (lf 16255308313) (lf 7191378370007080) (lf 16255308313) (lf 16255308313)) (node (lf 31765077) (lf 11701380979724) (lf 31765077) (lf 31765077)) (node (lf 17625670865112) (lf 23638077488) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 49729) (lf 14596229081166) (lf 49729) (lf 49729)) (node (lf 98881) (lf 8952248134058038) (lf 98881) (lf 98881)) (node (lf 17622443339984) (lf 16243326221324) (lf 17622443339984) (lf 17622443339984)) (node (lf 34560655552) (lf 16245742149692) (lf 34560655552) (lf 34560655552))) (node (node (lf 31317117577) (lf 12802256303128) (lf 31317117577) (lf 31317117577)) (node (lf 31327621829) (lf 15346766466084) (lf 31327621829) (lf 31327621829)) (node (lf 33481412265) (lf 5992633124538388) (lf 33481412265) (lf 33481412265)) (lf 205117))))) (node (node (node (node (node (lf 9735) (lf 211265) (lf 9735) (lf 9735)) (node (lf 15965644998792) (lf 7472301445513240) (lf 15965644998792) (lf 15965644998792)) (node (lf 31329723081) (lf 17620549042212) (lf 31329723081) (lf 31329723081)) (node (lf 17073763371176) (lf 16237689073684) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 11279883) (lf 207221) (lf 11279883) (lf 11279883)) (node (lf 62750351) (lf 7050089782607902) (lf 62750351) (lf 62750351)) (node (lf 25469519) (lf 8174200038640648) (lf 25469519) (lf 25469519)) (node (lf 12956659814015024) (lf 12116922753062) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 55913093) (lf 13770111881256) (lf 55913093) (lf 55913093)) (node (lf 8471737907) (lf 8950596987555880) (lf 8471737907) (lf 8471737907)) (node (lf 31765065) (lf 14312731057164) (lf 31765065) (lf 31765065)) (node (lf 33355323) (lf 16791205081136) (lf 33355323) (lf 33355323))) (node (node (lf 84643) (lf 17482447125582) (lf 84643) (lf 84643)) (node (lf 17071673) (lf 14043770296378) (lf 17071673) (lf 17071673)) (node (lf 58983) (lf 17618526308364) (lf 58983) (lf 58983)) (node (lf 201607) (lf 16798721298492) (lf 201607) (lf 201607)))) (node (node (node (lf 68101) (lf 216397) (lf 68101) (lf 68101)) (node (lf 8200149547) (lf 7473263518194712) (lf 8200149547) (lf 8200149547)) (node (lf 54367883) (lf 34418262076) (lf 54367883) (lf 54367883)) (node (lf 32823915) (lf 6696735035905060) (lf 32823915) (lf 32823915))) (node (node (lf 54337163) (lf 210303) (lf 54337163) (lf 54337163)) (node (lf 10770410849977362) (lf 14040012199966) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 28105611464) (lf 8174887233413128) (lf 28105611464) (lf 28105611464)) (node (lf 13097123769017444) (lf 16240104994854) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 14955029) (lf 13426115510326) (lf 14955029) (lf 14955029)) (node (lf 8740173357) (lf 6767929488075820) (lf 8740173357) (lf 8740173357)) (node (lf 63051) (lf 16377276024844) (lf 63051) (lf 63051)) (node (lf 6886012574028586078) (lf 9021516561817648) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 8033879178167428) (lf 6766277536267288) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 35395) (lf 7895893671979072) (lf 35395) (lf 35395)) (node (lf 124579) (lf 11289068849166) (lf 124579) (lf 124579)) (node (lf 199957) (lf 8388200543854660) (lf 199957) (lf 199957)))) (node (node (node (lf 3936775) (lf 215387) (lf 3936775) (lf 3936775)) (node (lf 14645746213) (lf 6555859302240286) (lf 14645746213) (lf 14645746213)) (node (lf 29717011141) (lf 5780013451320328) (lf 29717011141) (lf 29717011141)) (node (lf 122479) (lf 14315683868708) (lf 122479) (lf 122479))) (node (node (lf 6665) (lf 14044985595928) (lf 6665) (lf 6665)) (node (lf 64054436) (lf 6415398032922664) (lf 64054436) (lf 64054436)) (node (lf 8600134121530564) (lf 13074970474504) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400551) (lf 12254899627050) (lf 65400551) (lf 65400551))) (node (node (lf 41760395) (lf 17480968371258) (lf 41760395) (lf 41760395)) (node (lf 8471211551) (lf 8950047768608812) (lf 8471211551) (lf 8471211551)) (node (lf 25475669) (lf 17615036634124) (lf 25475669) (lf 25475669)) (node (lf 131713) (lf 9023578414570546) (lf 131713) (lf 131713))) (node (node (lf 7661178405) (lf 8737289582694424) (lf 7661178405) (lf 7661178405)) (node (lf 7473132551373956) (lf 8952250549977160) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196965) (lf 19074674702) (lf 61196965) (lf 61196965)) (node (lf 208165) (lf 8601235755161704) (lf 208165) (lf 208165)))) (node (node (node (lf 19149321) (lf 199021) (lf 19149321) (lf 19149321)) (node (lf 62743211) (lf 7893140329486366) (lf 62743211) (lf 62743211)) (node (lf 6020685853485730830) (lf 5992631513925640) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29151825) (lf 7331840444631076) (lf 29151825) (lf 29151825))) (node (node (lf 76309) (lf 13216058474526) (lf 76309) (lf 76309)) (node (lf 16929599868054) (lf 12529525877800) (lf 16929599868054) (lf 16929599868054)) (node (lf 108183) (lf 8599298724896776) (lf 108183) (lf 108183)) (node (lf 6777925770114281528) (lf 7331841249937450) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 15281266961550) (lf 17069324955720) (lf 15281266961550) (lf 15281266961550)) (node (lf 50165431) (lf 6768205708162102) (lf 50165431) (lf 50165431)) (node (lf 115423) (lf 32779563020) (lf 115423) (lf 115423)) (node (lf 17346904641) (lf 16799258171448) (lf 17346904641) (lf 17346904641))) (node (node (lf 14107828777) (lf 7190139271932952) (lf 14107828777) (lf 14107828777)) (node (lf 5912387943877872708) (lf 29966233608) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 8317824551395342) (lf 60657319) (lf 60657319)) (lf 202035)))) (node (node (node (node (lf 75397) (lf 198981) (lf 75397) (lf 75397)) (node (lf 10492234943190562) (lf 8950045084254232) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 8177645701663940) (lf 15348110221354) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17073762832552) (lf 5992772710976548) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 53302923) (lf 214393) (lf 53302923) (lf 53302923)) (node (lf 16380783053966) (lf 7894514719031326) (lf 16380783053966) (lf 16380783053966)) (node (lf 25469517) (lf 11700579357704) (lf 25469517) (lf 25469517)) (node (lf 30729779) (lf 8174891259944998) (lf 30729779) (lf 30729779))) (node (node (lf 40185491) (lf 22591371304) (lf 40185491) (lf 40185491)) (node (lf 8202774043) (lf 7895478133890088) (lf 8202774043) (lf 8202774043)) (node (lf 56994505) (lf 19879962636) (lf 56994505) (lf 56994505)) (node (lf 65922747) (lf 15966568216624) (lf 65922747) (lf 65922747))) (node (node (lf 84517) (lf 17483252431956) (lf 84517) (lf 84517)) (node (lf 17070641) (lf 8952248670928954) (lf 17070641) (lf 17070641)) (node (lf 120549) (lf 16795500060684) (lf 120549) (lf 120549)) (node (lf 209815) (lf 17623895038012) (lf 209815) (lf 209815)))) (node (node (node (lf 18092549) (lf 215375) (lf 18092549) (lf 18092549)) (node (lf 6051088909) (lf 7895888303269912) (lf 6051088909) (lf 6051088909)) (node (lf 10354461197) (lf 11425696716808) (lf 10354461197) (lf 10354461197)) (node (lf 32823853) (lf 8385584908751908) (lf 32823853) (lf 32823853))) (node (node (lf 54345359) (lf 217471) (lf 54345359) (lf 54345359)) (node (lf 49114803) (lf 8739901728136222) (lf 49114803) (lf 49114803)) (node (lf 43603) (lf 7330599735944200) (lf 43603) (lf 43603)) (node (lf 65399539) (lf 8317827772620838) (lf 65399539) (lf 65399539))) (node (node (lf 20574972553) (lf 14594749278262) (lf 20574972553) (lf 20574972553)) (node (lf 21723960603692) (lf 8949360573836332) (lf 21723960603692) (lf 21723960603692)) (node (lf 113355) (lf 14315952294924) (lf 113355) (lf 113355)) (node (lf 6885977045520137278) (lf 8390122004863024) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5299825683971458054) (lf 7469964983286808) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 100933) (lf 15418965147712) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 11426507803662) (lf 30724709) (lf 30724709)) (node (lf 220441) (lf 9023168513626180) (lf 220441) (lf 220441)))) (node (node (node (lf 39654023) (lf 215393) (lf 39654023) (lf 39654023)) (node (lf 23801976485) (lf 7470652983365662) (lf 23801976485) (lf 23801976485)) (node (lf 8318658068976836) (lf 9776433994760) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12886153764588622) (lf 16789594468388) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 41485) (lf 15419375140888) (lf 41485) (lf 41485)) (node (lf 93751) (lf 7189454224644136) (lf 93751) (lf 93751)) (node (lf 45639) (lf 16236078462984) (lf 45639) (lf 45639)) (node (lf 66973415) (lf 15965762908202) (lf 66973415) (lf 66973415))) (node (node (lf 78996) (lf 14182435036224) (lf 78996) (lf 78996)) (node (lf 11193036841708574) (lf 8739766168229932) (lf 11193036841708574) (lf 11193036841708574)) (node (lf 32815701) (lf 14317294477324) (lf 32815701) (lf 32815701)) (node (lf 17347443265) (lf 31972685880) (lf 17347443265) (lf 17347443265))) (node (node (lf 6587436553) (lf 6556133374842904) (lf 6587436553) (lf 6587436553)) (node (lf 101959) (lf 7895482965728332) (lf 101959) (lf 101959)) (node (lf 64342725) (lf 14312731080718) (lf 64342725) (lf 64342725)) (node (lf 204071) (lf 9023997979191400) (lf 204071) (lf 204071)))) (node (node (node (lf 27017941639) (lf 205711) (lf 27017941639) (lf 27017941639)) (node (lf 50160271) (lf 6556821374921758) (lf 50160271) (lf 50160271)) (node (lf 8389164252632206) (lf 6696318960945160) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29139505) (lf 9021514951204900) (lf 29139505) (lf 29139505))) (node (node (lf 18977856170500) (lf 14044987168798) (lf 18977856170500) (lf 18977856170500)) (node (lf 16257413687) (lf 8949634914874408) (lf 16257413687) (lf 16257413687)) (node (lf 126663) (lf 8600947992350728) (lf 126663) (lf 126663)) (node (lf 34559356649) (lf 8388197054193706) (lf 34559356649) (lf 34559356649))) (node (node (lf 25443865) (lf 14595952257100) (lf 25443865) (lf 25443865)) (node (lf 66944699) (lf 7894517940256822) (lf 66944699) (lf 66944699)) (node (lf 115297) (lf 27938289676) (lf 115297) (lf 115297)) (node (lf 33866305) (lf 14319173532732) (lf 33866305) (lf 33866305))) (node (node (lf 22726658697) (lf 8738251655375896) (lf 22726658697) (lf 22726658697)) (node (lf 5912387943877871624) (lf 29975139340) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27576905) (lf 8389842563551246) (lf 27576905) (lf 27576905)) (lf 198969)))) (node (node (node (node (lf 75399) (lf 206149) (lf 75399) (lf 75399)) (node (lf 49109675) (lf 8739488605966360) (lf 49109675) (lf 49109675)) (node (lf 8177645701663880) (lf 28366108720) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29152811) (lf 7329778860313636) (lf 29152811) (lf 29152811))) (node (node (lf 11803141) (lf 199555) (lf 11803141) (lf 11803141)) (node (lf 25129) (lf 7472852006637598) (lf 25129) (lf 25129)) (node (lf 25469513) (lf 8174474916549640) (lf 25469513) (lf 25469513)) (node (lf 8813030826419378) (lf 22295900198) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41758355) (lf 13426112888876) (lf 41758355) (lf 41758355)) (node (lf 33738815147) (lf 8951421621282856) (lf 33738815147) (lf 33738815147)) (node (lf 65389273) (lf 12116652214284) (lf 65389273) (lf 65389273)) (node (lf 16807942717) (lf 7331429738380336) (lf 16807942717) (lf 16807942717))) (node (node (lf 5263725831013024772) (lf 17484863044704) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34544647857) (lf 7473131447949376) (lf 34544647857) (lf 34544647857)) (node (lf 120551) (lf 16798721298444) (lf 120551) (lf 120551)) (node (lf 206089) (lf 8177093504442430) (lf 206089) (lf 206089)))) (node (node (node (lf 18098693) (lf 214357) (lf 18098693) (lf 18098693)) (node (lf 14641550861) (lf 8741137873420312) (lf 14641550861) (lf 14641550861)) (node (lf 14649952781) (lf 18269345800) (lf 14649952781) (lf 14649952781)) (node (lf 31871310509) (lf 6697147352768548) (lf 31871310509) (lf 31871310509))) (node (node (lf 12852749) (lf 13421544225816) (lf 12852749) (lf 12852749)) (node (lf 63796915) (lf 14589768017950) (lf 63796915) (lf 63796915)) (node (lf 108179) (lf 13074970472456) (lf 108179) (lf 108179)) (node (lf 126583) (lf 8389845784776742) (lf 126583) (lf 126583))) (node (node (lf 29031213192) (lf 13426116558906) (lf 29031213192) (lf 29031213192)) (node (lf 21732014455340) (lf 7894104281216044) (lf 21732014455340) (lf 21732014455340)) (node (lf 114331) (lf 12117457523724) (lf 114331) (lf 114331)) (node (lf 34560929471) (lf 9023990462998576) (lf 34560929471) (lf 34560929471))) (node (node (lf 60641959) (lf 8947708622027800) (lf 60641959) (lf 60641959)) (node (lf 5840189336935760900) (lf 17480549988416) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 7330050785432590) (lf 28625477) (lf 28625477)) (node (lf 217375) (lf 8319482677219408) (lf 217375) (lf 217375)))) (node (node (node (lf 43851399) (lf 197987) (lf 43851399) (lf 43851399)) (node (lf 23667758244) (lf 8948396622106654) (lf 23667758244) (lf 23667758244)) (node (lf 16247378252996) (lf 7328125834763272) (lf 16247378252996) (lf 16247378252996)) (node (lf 66969319) (lf 14315683870756) (lf 66969319) (lf 66969319))) (node (node (lf 21258761) (lf 17480959458328) (lf 21258761) (lf 21258761)) (node (lf 8470160935) (lf 8737566608087080) (lf 8470160935) (lf 8470160935)) (node (lf 36375) (lf 7331424369671176) (lf 36375) (lf 36375)) (node (lf 17345867369) (lf 13491852310570) (lf 17345867369) (lf 17345867369))) (node (node (lf 57750676) (lf 17068653080640) (lf 57750676) (lf 57750676)) (node (lf 25954186911) (lf 8740315924047916) (lf 25954186911) (lf 25954186911)) (node (lf 115421) (lf 17615841943564) (lf 115421) (lf 115421)) (node (lf 33881697) (lf 16244131530808) (lf 33881697) (lf 33881697))) (node (node (lf 14103629321) (lf 7259820821862424) (lf 14103629321) (lf 14103629321)) (node (lf 52792967) (lf 17070916956244) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 17611278546958) (lf 29150759) (lf 29150759)) (lf 199979))) (node (node (node (lf 11565309168772) (lf 215409) (lf 11565309168772) (lf 11565309168772)) (node (lf 44912271) (lf 8738252460682270) (lf 44912271) (lf 44912271)) (node (lf 10892384841) (lf 8314800089090056) (lf 10892384841) (lf 10892384841)) (node (lf 33872465) (lf 9023164218658852) (lf 33872465) (lf 33872465))) (node (node (lf 55913107) (lf 17068644167710) (lf 55913107) (lf 55913107)) (node (lf 8739115545) (lf 8738940997632040) (lf 8739115545) (lf 8739115545)) (node (lf 111193) (lf 9023985094289416) (lf 111193) (lf 111193)) (node (lf 17625670871272) (lf 9023439901874218) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 33305) (lf 17069861826636) (lf 33305) (lf 33305)) (node (lf 34275683999) (lf 8950873744513078) (lf 34275683999) (lf 34275683999)) (node (lf 15491736383696) (lf 34393323532) (lf 15491736383696) (lf 15491736383696)) (node (lf 34559345345) (lf 16244131530812) (lf 34559345345) (lf 34559345345))) (node (node (lf 31317118601) (lf 7471889128649752) (lf 31317118601) (lf 31317118601)) (node (lf 31327621831) (lf 58488844) (lf 31327621831) (lf 31327621831)) (node (lf 16267907625) (lf 8601223675566094) (lf 16267907625) (lf 16267907625)) (lf 198973)))) (node (node (node (node (lf 99979) (lf 216393) (lf 99979) (lf 99979)) (node (lf 61699755) (lf 7895338547451928) (lf 61699755) (lf 61699755)) (node (lf 54368971) (lf 31703737912) (lf 54368971) (lf 54368971)) (node (lf 62248619) (lf 9018628733160484) (lf 62248619) (lf 62248619))) (node (node (lf 20725263) (lf 213919) (lf 20725263) (lf 20725263)) (node (lf 50684585) (lf 8950595645378590) (lf 50684585) (lf 50684585)) (node (lf 30253883085) (lf 12112897269768) (lf 30253883085) (lf 30253883085)) (node (lf 16807945813) (lf 16377544470566) (lf 16807945813) (lf 16807945813))) (node (node (lf 48049799) (lf 17068647837740) (lf 48049799) (lf 48049799)) (node (lf 17205419664554) (lf 17065011376168) (lf 17205419664554) (lf 17205419664554)) (node (lf 65385113) (lf 13491046991884) (lf 65385113) (lf 65385113)) (node (lf 6849983639568037948) (lf 9020691928090672) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 44386949) (lf 5921852599843864) (lf 44386949) (lf 44386949)) (node (lf 34410429616) (lf 8950875086690368) (lf 34410429616) (lf 34410429616)) (node (lf 124651) (lf 17623895037964) (lf 124651) (lf 124651)) (node (lf 208141) (lf 8319480261300286) (lf 208141) (lf 208141)))) (node (node (node (lf 51712645) (lf 214359) (lf 51712645) (lf 51712645)) (node (lf 8200149517) (lf 8953893374980120) (lf 8200149517) (lf 8200149517)) (node (lf 5984586550283113484) (lf 15961199482888) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 16317982808236) (lf 9019315927932964) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 21241353) (lf 13425302336536) (lf 21241353) (lf 21241353)) (node (lf 64317093) (lf 8952244912832542) (lf 64317093) (lf 64317093)) (node (lf 6128138514200037396) (lf 16236078460936) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31780407) (lf 8174891796815914) (lf 31780407) (lf 31780407))) (node (node (lf 79507) (lf 14594750326842) (lf 79507) (lf 79507)) (node (lf 17062723131) (lf 7472304129867820) (lf 17062723131) (lf 17062723131)) (node (lf 128715) (lf 14316489167884) (lf 128715) (lf 128715)) (node (lf 9024756340341950) (lf 8316592432643122) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 60640903) (lf 7048439709847576) (lf 60640903) (lf 60640903)) (node (lf 28641168005) (lf 14045649344584) (lf 28641168005) (lf 28641168005)) (node (lf 26511909) (lf 6697144399978510) (lf 26511909) (lf 26511909)) (node (lf 199973) (lf 9023445002147920) (lf 199973) (lf 199973)))) (node (node (node (lf 6977933276680327) (lf 199017) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31721609892) (lf 7048715393062942) (lf 31721609892) (lf 31721609892)) (node (lf 14918915599) (lf 10188751906824) (lf 14918915599) (lf 14918915599)) (node (lf 33873517) (lf 16789594470436) (lf 33873517) (lf 33873517))) (node (node (lf 39660179) (lf 12528863702046) (lf 39660179) (lf 39660179)) (node (lf 33199842983) (lf 7049403930012712) (lf 33199842983) (lf 33199842983)) (node (lf 126681) (lf 8176261622958088) (lf 126681) (lf 126681)) (node (lf 17345860153) (lf 16378081343530) (lf 17345860153) (lf 17345860153))) (node (node (lf 5155429569463331854) (lf 17480969944128) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34276212407) (lf 8952246791880748) (lf 34276212407) (lf 34276212407)) (node (lf 49759) (lf 15757324) (lf 49759) (lf 49759)) (node (lf 17346916961) (lf 17620136927288) (lf 17346916961) (lf 17346916961))) (node (node (lf 7661177353) (lf 11840183621656) (lf 7661177353) (lf 7661177353)) (node (lf 14114132549) (lf 17488066181240) (lf 14114132549) (lf 14114132549)) (node (lf 61197991) (lf 9020275047824398) (lf 61197991) (lf 61197991)) (lf 208171))) (node (node (node (lf 13766483841670) (lf 199029) (lf 13766483841670) (lf 13766483841670)) (node (lf 62740111) (lf 7894102402167838) (lf 62740111) (lf 62740111)) (node (lf 13040393801) (lf 11425701448712) (lf 13040393801) (lf 13040393801)) (node (lf 33870385) (lf 9023988852385828) (lf 33870385) (lf 33870385))) (node (node (lf 40184453) (lf 12804414010408) (lf 40184453) (lf 40184453)) (node (lf 10981929802813464) (lf 7261747114709032) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 23374361) (lf 12113699413004) (lf 23374361) (lf 23374361)) (node (lf 17625670340824) (lf 13492657614896) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 18979) (lf 15420854419534) (lf 18979) (lf 18979)) (node (lf 8740698681) (lf 7894518477127738) (lf 8740698681) (lf 8740698681)) (node (lf 52837) (lf 16380765699084) (lf 52837) (lf 52837)) (node (lf 17695061950656) (lf 16383181627452) (lf 17695061950656) (lf 17695061950656))) (node (node (lf 31319216777) (lf 8949632767390744) (lf 31319216777) (lf 31319216777)) (node (lf 28104297097) (lf 14523474927652) (lf 28104297097) (lf 28104297097)) (node (lf 33481411273) (lf 11289874155540) (lf 33481411273) (lf 33481411273)) (lf 197951))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213313) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15966585310344) (lf 7894513913724952) (lf 15966585310344) (lf 15966585310344)) (node (lf 29180138121) (lf 17622159654948) (lf 29180138121) (lf 29180138121)) (node (lf 16042568028328) (lf 16237689075732) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 40705675) (lf 203659) (lf 40705675) (lf 40705675)) (node (lf 13080367549582) (lf 7190827272011806) (lf 13080367549582) (lf 13080367549582)) (node (lf 41551) (lf 8314937528044552) (lf 41551) (lf 41551)) (node (lf 12956659812966448) (lf 12116923801638) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 8139287) (lf 15415754145832) (lf 8139287) (lf 8139287)) (node (lf 8471737899) (lf 8739765631359016) (lf 8471737899) (lf 8471737899)) (node (lf 23368217) (lf 15962004790284) (lf 23368217) (lf 23368217)) (node (lf 66975475) (lf 17615841947696) (lf 66975475) (lf 66975475))) (node (node (lf 85667) (lf 15421668114516) (lf 85667) (lf 85667)) (node (lf 17331158585) (lf 7895892866672698) (lf 17331158585) (lf 17331158585)) (node (lf 58987) (lf 15970863194124) (lf 58987) (lf 58987)) (node (lf 203659) (lf 17623358165052) (lf 203659) (lf 203659)))) (node (node (node (lf 3412485) (lf 218445) (lf 3412485) (lf 3412485)) (node (lf 6588487181) (lf 7895475986406424) (lf 6588487181) (lf 6588487181)) (node (lf 8247326714725514) (lf 16246171031632) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32823909) (lf 7330053738222628) (lf 32823909) (lf 32823909))) (node (node (lf 41754247) (lf 211867) (lf 41754247) (lf 41754247)) (node (lf 10774259678340642) (lf 8950870523287582) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 30119664844) (lf 9019312169836552) (lf 30119664844) (lf 30119664844)) (node (lf 13096848487663700) (lf 16377544472614) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 7656974857) (lf 13770115551286) (lf 7656974857) (lf 7656974857)) (node (lf 16794286651) (lf 7190141956287532) (lf 16794286651) (lf 16794286651)) (node (lf 6237280849675981850) (lf 17614231324684) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6886012574028577854) (lf 8319478382252080) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 10347921624810502) (lf 7047752515075096) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 101059) (lf 14594331420736) (lf 101059) (lf 101059)) (node (lf 100003) (lf 7329638468569102) (lf 100003) (lf 100003)) (node (lf 206101) (lf 9021519246172228) (lf 206101) (lf 206101)))) (node (node (node (lf 10228231) (lf 207763) (lf 10228231) (lf 10228231)) (node (lf 14641547789) (lf 6766965536346142) (lf 14641547789) (lf 14641547789)) (node (lf 31864494789) (lf 5850382196022280) (lf 31864494789) (lf 31864494789)) (node (lf 33349227) (lf 15964957601828) (lf 33349227) (lf 33349227))) (node (node (lf 12851721) (lf 14182424550424) (lf 12851721) (lf 12851721)) (node (lf 64054420) (lf 6556135522326568) (lf 64054420) (lf 64054420)) (node (lf 7755433910044820) (lf 13487288907784) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400503) (lf 8315766725174314) (lf 65400503) (lf 65400503))) (node (node (lf 49102491) (lf 13770118172736) (lf 49102491) (lf 49102491)) (node (lf 17062196791) (lf 7895066353897516) (lf 17062196791) (lf 17062196791)) (node (lf 25475661) (lf 23637024780) (lf 25475661) (lf 25475661)) (node (lf 17347443321) (lf 27938289720) (lf 17347443321) (lf 17347443321))) (node (node (lf 5513169417) (lf 11565305712664) (lf 5513169417) (lf 5513169417)) (node (lf 8036082504795268) (lf 17069306343496) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64346853) (lf 16236883767310) (lf 64346853) (lf 64346853)) (node (lf 197927) (lf 9023448223373416) (lf 197927) (lf 197927)))) (node (node (node (lf 19157513) (lf 200045) (lf 19157513) (lf 19157513)) (node (lf 50160295) (lf 8737565265909790) (lf 50160295) (lf 50160295)) (node (lf 32132931215) (lf 6203737748031496) (lf 32132931215) (lf 32132931215)) (node (lf 29151793) (lf 8177090014781476) (lf 29151793) (lf 29151793))) (node (node (lf 18969802318852) (lf 13215363530782) (lf 18969802318852) (lf 18969802318852)) (node (lf 16930540702870) (lf 6768203829113896) (lf 16930540702870) (lf 16930540702870)) (node (lf 114375) (lf 9021511193108488) (lf 114375) (lf 114375)) (node (lf 6777925769845846072) (lf 9020691122784298) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 7824008685366414) (lf 26894727240) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25684700831) (lf 7894105623393334) (lf 25684700831) (lf 25684700831)) (node (lf 114383) (lf 34393321484) (lf 114383) (lf 114383)) (node (lf 33878625) (lf 17623895038008) (lf 33878625) (lf 33878625))) (node (node (lf 14105727497) (lf 7260508016634904) (lf 14105727497) (lf 14105727497)) (node (lf 5911824443228325896) (lf 14527762571272) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 8388193296097294) (lf 8671741968485542) (lf 8671741968485542)) (lf 205107)))) (node (node (node (node (lf 83589) (lf 200005) (lf 83589) (lf 83589)) (node (lf 10492233063875594) (lf 7191376222523416) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 7614145052117128) (lf 29975148586) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120427) (lf 6203878945082404) (lf 120427) (lf 120427))) (node (node (lf 13904191757451) (lf 215971) (lf 13904191757451) (lf 13904191757451)) (node (lf 16380781481102) (lf 8738939655454750) (lf 16380781481102) (lf 16380781481102)) (node (lf 25469517) (lf 11700580406280) (lf 25469517) (lf 25469517)) (node (lf 64349875) (lf 9019316196368422) (lf 64349875) (lf 64349875))) (node (node (lf 41759383) (lf 12804950881324) (lf 41759383) (lf 41759383)) (node (lf 8471209515) (lf 8739903070313512) (lf 8471209515) (lf 8471209515)) (node (lf 65385173) (lf 15962810099724) (lf 65385173) (lf 65385173)) (node (lf 65918651) (lf 16241447172144) (lf 65918651) (lf 65918651))) (node (node (lf 13566757381) (lf 17072546181216) (lf 13566757381) (lf 13566757381)) (node (lf 33849917) (lf 8953897938382906) (lf 33849917) (lf 33849917)) (node (lf 124645) (lf 17620136927244) (lf 124645) (lf 124645)) (node (lf 218023) (lf 17624163474492) (lf 218023) (lf 218023)))) (node (node (node (lf 5511685) (lf 216399) (lf 5511685) (lf 5511685)) (node (lf 14641550885) (lf 8740313239693336) (lf 14641550885) (lf 14641550885)) (node (lf 14651005509) (lf 11700575672328) (lf 14651005509) (lf 14651005509)) (node (lf 28613165) (lf 9018903611069476) (lf 28613165) (lf 28613165))) (node (node (lf 14177456166022) (lf 219519) (lf 14177456166022) (lf 14177456166022)) (node (lf 48064147) (lf 14177451154462) (lf 48064147) (lf 48064147)) (node (lf 109267) (lf 8175024672367624) (lf 109267) (lf 109267)) (node (lf 65399525) (lf 8388196517322790) (lf 65399525) (lf 65399525))) (node (node (lf 20574709896) (lf 15419383005238) (lf 20574709896) (lf 20574709896)) (node (lf 11126791401141292) (lf 6768204365984812) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 128733) (lf 15965226028044) (lf 128733) (lf 128733)) (node (lf 34560931575) (lf 8601228238968880) (lf 34560931575) (lf 34560931575))) (node (node (lf 10351222038742022) (lf 7892177451498520) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 11428729413) (lf 8952249476235328) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 7329775907523598) (lf 27576901) (lf 27576901)) (node (lf 210207) (lf 8601230923323460) (lf 210207) (lf 210207)))) (node (node (node (lf 43848327) (lf 217441) (lf 43848327) (lf 43848327)) (node (lf 31856089771) (lf 7892865451577374) (lf 31856089771) (lf 31856089771)) (node (lf 15146256012484) (lf 9776435043336) (lf 15146256012484) (lf 15146256012484)) (node (lf 34288293583) (lf 17614231334948) (lf 34288293583) (lf 34288293583))) (node (node (lf 21258765) (lf 17068642594840) (lf 21258765) (lf 21258765)) (node (lf 8470687283) (lf 7259822969346088) (lf 8470687283) (lf 8470687283)) (node (lf 61017) (lf 16373517940744) (lf 61017) (lf 61017)) (node (lf 66973367) (lf 16240641863722) (lf 66973367) (lf 66973367))) (node (node (lf 57750676) (lf 14594751899712) (lf 57750676) (lf 57750676)) (node (lf 11197297584796726) (lf 7473266202549292) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 32815693) (lf 15966568210444) (lf 32815693) (lf 32815693)) (node (lf 33881721) (lf 32779565112) (lf 33881721) (lf 33881721))) (node (node (lf 14105727527) (lf 6767239608948760) (lf 14105727527) (lf 14105727527)) (node (lf 20746823) (lf 7895895282591820) (lf 20746823) (lf 20746823)) (node (lf 64342693) (lf 15962004813838) (lf 64342693) (lf 64342693)) (node (lf 207143) (lf 9023998516062316) (lf 207143) (lf 207143)))) (node (node (node (lf 27022135943) (lf 209263) (lf 27022135943) (lf 27022135943)) (node (lf 62750385) (lf 6767927609027614) (lf 62750385) (lf 62750385)) (node (lf 8389164252630158) (lf 6907425195051016) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33872489) (lf 8319476771639332) (lf 33872489) (lf 33872489))) (node (node (lf 40184467) (lf 14182426123294) (lf 40184467) (lf 40184467)) (node (lf 7664849433) (lf 7190828614189096) (lf 7664849433) (lf 7664849433)) (node (lf 102039) (lf 9023160460562440) (lf 102039) (lf 102039)) (node (lf 34559355625) (lf 9021515756511274) (lf 34559355625) (lf 34559355625))) (node (node (lf 33311) (lf 14595960645708) (lf 33311) (lf 33311)) (node (lf 34275686047) (lf 8738942876680246) (lf 34275686047) (lf 34275686047)) (node (lf 6345578553394901072) (lf 31165806604) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34560930529) (lf 16243326221372) (lf 34560930529) (lf 34560930529))) (node (node (lf 31317118629) (lf 12527378394136) (lf 31317118629) (lf 31317118629)) (node (lf 28104298181) (lf 28366102540) (lf 28104298181) (lf 28104298181)) (node (lf 31773257) (lf 8600948797657102) (lf 31773257) (lf 31773257)) (lf 201017)))) (node (node (node (node (lf 83591) (lf 209221) (lf 83591) (lf 83591)) (node (lf 45438603) (lf 13764328984600) (lf 45438603) (lf 45438603)) (node (lf 8177645701662856) (lf 23647254576) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773995) (lf 8174203796737060) (lf 62773995) (lf 62773995))) (node (node (lf 20208141) (lf 201607) (lf 20208141) (lf 20208141)) (node (lf 33329) (lf 7895064474849310) (lf 33329) (lf 33329)) (node (lf 41545) (lf 8315212405953544) (lf 41545) (lf 41545)) (node (lf 125557) (lf 14315952304166) (lf 125557) (lf 125557))) (node (node (lf 48049811) (lf 14044990838828) (lf 48049811) (lf 48049811)) (node (lf 25145726619) (lf 8741140020903976) (lf 25145726619) (lf 25145726619)) (node (lf 59093657) (lf 22026405900) (lf 59093657) (lf 59093657)) (node (lf 6849983639570143324) (lf 9020279611227184) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 10280713976038404) (lf 33337178232) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50691248) (lf 7895343916161088) (lf 50691248) (lf 50691248)) (node (lf 124647) (lf 17623358165004) (lf 124647) (lf 124647)) (node (lf 198925) (lf 8317830993846334) (lf 198925) (lf 198925)))) (node (node (node (lf 18106885) (lf 217429) (lf 18106885) (lf 18106885)) (node (lf 8200149541) (lf 15413596438552) (lf 8200149541) (lf 8200149541)) (node (lf 5984586550283113540) (lf 13074970449928) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 31869737645) (lf 7330466055086116) (lf 31869737645) (lf 31869737645))) (node (node (lf 21241357) (lf 11566789447704) (lf 21241357) (lf 21241357)) (node (lf 32664022707) (lf 8951420279105566) (lf 32664022707) (lf 32664022707)) (node (lf 109141) (lf 13487288905736) (lf 109141) (lf 109141)) (node (lf 31780467) (lf 9023164487094310) (lf 31780467) (lf 31780467))) (node (node (lf 79387) (lf 13770116599866) (lf 79387) (lf 79387)) (node (lf 97855) (lf 8738529217639468) (lf 97855) (lf 97855)) (node (lf 108235) (lf 22831715340) (lf 108235) (lf 108235)) (node (lf 34560925375) (lf 16241715605554) (lf 34560925375) (lf 34560925375))) (node (node (lf 31052354215) (lf 6063277284020248) (lf 31052354215) (lf 31052354215)) (node (lf 28642218693) (lf 7262026287585352) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 8315213211259918) (lf 28625445) (lf 28625445)) (node (lf 218399) (lf 8389851421921360) (lf 218399) (lf 218399)))) (node (node (node (lf 52240007) (lf 200035) (lf 52240007) (lf 52240007)) (node (lf 16241464267940) (lf 6415396690745374) (lf 16241464267940) (lf 16241464267940)) (node (lf 16247379040964) (lf 9016975707610120) (lf 16247379040964) (lf 16247379040964)) (node (lf 66969295) (lf 15964957603876) (lf 66969295) (lf 66969295))) (node (node (lf 41521) (lf 13422887981086) (lf 41521) (lf 41521)) (node (lf 5588619561984091158) (lf 11842331105320) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6165082517612825622) (lf 8386955540200456) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17345866345) (lf 14316489177130) (lf 17345866345) (lf 17345866345))) (node (node (lf 112788) (lf 25812596800) (lf 112788) (lf 112788)) (node (lf 34276212411) (lf 8951422158153772) (lf 34276212411) (lf 34276212411)) (node (lf 58043085) (lf 23906509836) (lf 58043085) (lf 58043085)) (node (lf 33881665) (lf 15970863194168) (lf 33881665) (lf 33881665))) (node (node (lf 7663276581) (lf 7470927055968280) (lf 7663276581) (lf 7663276581)) (node (lf 60661447) (lf 17072527568992) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 7331425174977550) (lf 62771943) (lf 62771943)) (lf 203051))) (node (node (node (lf 13764332424324) (lf 216433) (lf 13764332424324) (lf 13764332424324)) (node (lf 62740135) (lf 12528183700510) (lf 62740135) (lf 62740135)) (node (lf 13040393805) (lf 8385168833792008) (lf 13040393805) (lf 13040393805)) (node (lf 33872433) (lf 8390120394250276) (lf 33872433) (lf 33872433))) (node (node (lf 40184453) (lf 21918971934) (lf 40184453) (lf 40184453)) (node (lf 16257413673) (lf 13216720650280) (lf 16257413673) (lf 16257413673)) (node (lf 25473621) (lf 11289062546444) (lf 25473621) (lf 25473621)) (node (lf 17625670871256) (lf 9023989657692202) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 49689) (lf 27431598156) (lf 49689) (lf 49689)) (node (lf 66944671) (lf 7895480012938294) (lf 66944671) (lf 66944671)) (node (lf 17622443342040) (lf 14319173532684) (lf 17622443342040) (lf 17622443342040)) (node (lf 34560667872) (lf 17618526308412) (lf 34560667872) (lf 34560667872))) (node (node (lf 23800924809) (lf 7894101596861464) (lf 23800924809) (lf 23800924809)) (node (lf 28104298121) (lf 34415116300) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 8601361114520590) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 199997)))) (node (node (node (node (lf 83603) (lf 218441) (lf 83603) (lf 83603)) (node (lf 8245948021818506) (lf 8739763483875352) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 61709003) (lf 31730751548) (lf 61709003) (lf 61709003)) (node (lf 62772907) (lf 6204153822991396) (lf 62772907) (lf 62772907))) (node (node (lf 9505144613639174) (lf 215421) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 25950509737) (lf 7473126884546590) (lf 25950509737) (lf 25950509737)) (node (lf 30253883081) (lf 6697143594672136) (lf 30253883081) (lf 30253883081)) (node (lf 16808995429) (lf 17614499770406) (lf 16808995429) (lf 16808995429))) (node (node (lf 6414433838244998) (lf 23128242220) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17205419664538) (lf 8953895522463784) (lf 17205419664538) (lf 17205419664538)) (node (lf 47691) (lf 14315683858444) (lf 47691) (lf 47691)) (node (lf 6849983638762731580) (lf 8177091625394224) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 60117669) (lf 6062590089247768) (lf 60117669) (lf 60117669)) (node (lf 34410429616) (lf 7895481355115584) (lf 34410429616) (lf 34410429616)) (node (lf 120515) (lf 17624163474444) (lf 120515) (lf 120515)) (node (lf 206095) (lf 8600955240108094) (lf 206095) (lf 206095)))) (node (node (node (lf 43330181) (lf 218455) (lf 43330181) (lf 43330181)) (node (lf 14645748269) (lf 17475181279256) (lf 14645748269) (lf 14645748269)) (node (lf 5984586550283110412) (lf 16236078438408) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 31871047852) (lf 12254094320676) (lf 31871047852) (lf 31871047852))) (node (node (lf 25103) (lf 13216056901656) (lf 25103) (lf 25103)) (node (lf 64317077) (lf 17063669198878) (lf 64317077) (lf 64317077)) (node (lf 6128983214411523092) (lf 16373517938696) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353271) (lf 8315629286219818) (lf 33353271) (lf 33353271))) (node (node (lf 79499) (lf 15419384053818) (lf 79499) (lf 79499)) (node (lf 8740695583) (lf 7894516598079532) (lf 8740695583) (lf 8740695583)) (node (lf 104091) (lf 15965762901004) (lf 104091) (lf 104091)) (node (lf 9024756338244798) (lf 9020279879662642) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 8104935117636742) (lf 7259545943953432) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 30788651653) (lf 7895894745720904) (lf 30788651653) (lf 30788651653)) (node (lf 62247653) (lf 7330463102296078) (lf 62247653) (lf 62247653)) (node (lf 202021) (lf 9023582441102416) (lf 202021) (lf 202021)))) (node (node (node (lf 70153) (lf 201065) (lf 70153) (lf 70153)) (node (lf 46487207) (lf 7189452882466846) (lf 46487207) (lf 46487207)) (node (lf 6020685853485732934) (lf 7328538151626760) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29153873) (lf 17614231336996) (lf 29153873) (lf 29153873))) (node (node (lf 40708755) (lf 13424767036446) (lf 40708755) (lf 40708755)) (node (lf 13081309170838) (lf 7471616398224424) (lf 13081309170838) (lf 13081309170838)) (node (lf 111255) (lf 8177086256685064) (lf 111255) (lf 111255)) (node (lf 6777925770117435480) (lf 17615036643370) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 15277104901262) (lf 14045667956808) (lf 15277104901262) (lf 15277104901262)) (node (lf 50691743) (lf 17065548247084) (lf 50691743) (lf 50691743)) (node (lf 48719) (lf 27938287628) (lf 48719) (lf 48719)) (node (lf 17346916929) (lf 16248963387448) (lf 17346916929) (lf 17346916929))) (node (node (lf 14107824677) (lf 8948670694709272) (lf 14107824677) (lf 14107824677)) (node (lf 10890807817) (lf 15346490689544) (lf 10890807817) (lf 10890807817)) (node (lf 64872167) (lf 8387368662370318) (lf 64872167) (lf 64872167)) (lf 219437))) (node (node (node (lf 13766483841668) (lf 200053) (lf 13766483841668) (lf 13766483841668)) (node (lf 50155151) (lf 8738527338591262) (lf 50155151) (lf 50155151)) (node (lf 21274185) (lf 11425702497288) (lf 21274185) (lf 21274185)) (node (lf 27566641) (lf 11704606938150) (lf 27566641) (lf 27566641))) (node (node (lf 76421) (lf 13425306530856) (lf 76421) (lf 76421)) (node (lf 10985779033828392) (lf 7472853348814888) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 25473609) (lf 19073604620) (lf 25473609) (lf 25473609)) (node (lf 128635) (lf 14317294481456) (lf 128635) (lf 128635))) (node (node (lf 20003) (lf 15420862808142) (lf 20003) (lf 20003)) (node (lf 8740698673) (lf 8738943413551162) (lf 8740698673) (lf 8740698673)) (node (lf 54885) (lf 17617720998924) (lf 54885) (lf 54885)) (node (lf 34559082688) (lf 17620136927292) (lf 34559082688) (lf 34559082688))) (node (node (lf 12117354301576) (lf 7050088977301528) (lf 12117354301576) (lf 12117354301576)) (node (lf 31329718981) (lf 15348108648484) (lf 31329718981) (lf 31329718981)) (node (lf 33481411241) (lf 11702189970452) (lf 33481411241) (lf 33481411241)) (lf 201023))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24835e3e38f023fa865a1249102670496f0a0863d20bd97207699aa1be99060bf860e61d8717041846219684160cfd1063fa41db00299ca076999267084c2649846630999060bf833e62f997215e995a06d85a2185854a3f28f0e3eba03610841db664800a6728b9e0d081da44099261189875076c34200299ca2e781da4409925076c00a67299060cf834265c81da7e9825e15e995a16886164e586a24e641db0cf834207641d315e9959002d9060cf98be0d099720c281d216999aa00299be0fc8b8a80e834a66d804a25c9876409872a15046634418f2d002c34265c85a666a99920cf800a38a8e2667099ce2e5872a31d8c3a64981db65c98767e9825e11887124e7400b65c8db62d6833e62f83a62e9800a2fb87b61988d524428f163d381d919ac74e0218ba21e341db0cf98be61d805e7e981d9198c96e25c99b6075c74e0218ba21e4400b0d0997236d8b5a353995a0cf98be0c290ba42f8f023c28f8e3d28fee43390fe3548d4a25b89722c38d1666d874e0218ba21e58852664800a6708c661249875002d9921669876002866219a86061188572649803630e843d002c05e65c83a62e982fe17581ce0028355074d9060cf98be65c8c860e083f266f8b5a36d8ba6074896e25c99b61d380862e887921ed8bee4308f123f890f9074d90632183f266f8ba665c8db62d6838234b82fe0cf98be5f3901a66d874e0218ba20758bee1ed87921e38aae2648a1e285871617f8fda3f78f023c28f8e3d2882e000800a07447171bd8efe1c541d70bf90ba42f8f023c28f8e3d2882e000800a075501b0cf98be01a8c860fc99be2e9834265c8db60e082fe5a4901943ed64e65c501b1d28b5a40690fa1daa06a3544c870cf98be0d0997280e99b61d28b7201a897232199be36da04a354a0663e38f02406876a81ac8523158c7e670606765c83a62e9a0630bf8351074dfa6074604b0e98ba60bf90fa5a4cf023e38351321c33e62f834280e99b625c8b72353995a34b8b8a61d99925a4910264981061188c86214a0495a4d87666d97ce67088a221a84925a48ab2265510744a8fa5440cc3a31d50276648b721d2997267387163898db235491024418f0e3c48ff2409866a1da8492118885267099265a6cc3a31e4d4f0bf833e62f834265c81b634685a21548fc23c0901a43e969a80e99b61d28b7201a897235387663698db61ed8c1666f569b65c85a20bf8d1a0cf98be06d85523f08f023f683820fc99be36d964f7e986010cfc34265c830a01f833e6708b960d283820f583f215d858264199be664995a67282fe2e985a23468c7630e99261858352153865f3e4912e3f1433f61d865e649807e0d0997215d8582664995a672849238a83063468b660cfa03a0e083d60fc990666f85a236d8d4a43e8f023e38fc220b800a154433f672995a311834265c830a66d88a221a833e0d283d60fc990666f85a236d964e5a68d8e17289be37c433f0d099722e2833e66f959a0e9a05f12f9905197c10611a865e66448af26f85cd228c8ae29688a1813dfde0aa434381399b62e884a6670999261d849a64983420418c26110865e62fa052656857a6728b666728e2a62f805e0418c2611097ce81790d331981324348f374238f35817c74e214878e1e5a05b286a0572ac8991814c05e1d381060c0861606d84223e98f023cb8f4604c81d6214896e1e5465f309830215d858265c995a67286162d98e2a34684223e98fae3c08f0e3fa90fa3f2865e35285da153604f61d849a649810612999c2309830266484422da886a019a04a6568616108a0438108fa5812c0661d2857615e98be672897204c876a811cf32408d10e40860433c0a02580fc10611a813180ec30a0218ba20d26037041987580ccf8e3c08fda17f602f4438f7d80acc42046843d809cf2e04c50b33c390b22c4602361d816a62a601f2a88a162ba4c7f31f8b1a321601b0c080920d54f5f4538f5d805ca7e227576f24b8922243976d804c5ee17685f24dc600f17885f64f0471766499ce1c59971802c08e2e98355801c3167f78046070829d800cc060fc8b7e12d5fff0d081fe165512309f903b0468a853d5cd1e2e08d653c8d11a4479011306cc1a5248be254c4f1f44891263c78f2240e8f561f589aa0955ffb43c9039306cbe62f794a1305cc1a2c58c157fdcaca2578a162795ff30e783866395fef2b2893a20e88d57fac2760af5fbf2b39fbd7f9c7fe1f889e5386ce1e3868b510a2c28a011482f2e98359208c82e26d88217f8c74e2618b9a1e55fdf09e827e0115fdb28d82657f5d0967f4d13a4195fcf0a2811d7f2d13a425487320d88717f1c84a2384e5f2b489e63978a857f0cace1e8883a24d88d57efc7a22375fbb1e88aca24f88d518ece1639f426b2b289422a98ae5097c26a26f825d18dc63a2a086357edc28e0b05fb328485e63715faf3328cbe7c05fab09d82c17e9d8be09299717e8c302183841968ec2fa0ca58df63780620159871637da3a01398dd) (ReplayFast.packedGroup 6 0x649800a82198e10d4c1da656800a63884c213d99466718baa4098f8e44a8f76819a0d9076c00a63882fa65c81da65183ae5f48ff23dd912a3e397ce641835266a8fee64984f23c198a93fbc35266a97ce64197d23fc8f7644a997200298e207699460eb90fe83890cd0d4d7ce64197d23fc8f7644a8fa63e3997200298e207699460eb82fa1698fee0d4834e6498b0643e57d3076a06a65157cf5f3992613a98aa61d81da05a99455f3c1da651800a63884463fc8f7644a8fa65f3850680857cf651800a63884460be99c630aa0355a4c5a62eaa0bd3fcd97200298e207699460eba0d9076c1da3fc9925076c4c20764ff30768ff2664a0928368f7644a8fa6592568b0458a85592c4de42f800a63882fa136841e04298a93fcc1da65c800a638838a1339905076e0f607645b712fa0b664941db16d86f607686063fc99925a4a0d93fcc60665c800a638838a64184be649a05e3e9912a3fa8ff1406ca322794ff31bd901916dd9aa16d99720c5800a63897ce5f48ff281299921be964a56485de16985e20ef939e641968266f8a3a2ee837e13580b602c99c62798dda36199ce3919689817d97200298e20be838a64184d262a810a105604b15681d93fcc1da181800a63882fa0e0a0e66498ff2641a0f28124ff30e0a0e664981da181800a63882fa0f999be2d884d681d99c5076d9aa07699920e0a0928368f7e4438ff28179926183a0cd817c00a81784be10260871169875817c3820f999066649972169800a63882fa824a0da3dd912a3e3a0863fb9925076c1da66a85b665c800a63882fa83e838a817990664984d262a810a66486fa824860e4e684161778faa44b8ffe82b60fb66a85b683e9926664a092183958d83ee0e683de09266460f344a8f7683641db66a999282481da83c9926839a05f65c800a638838a81760f382499721be85b600298e20be97ce5f4860e563838a0ef990666f8bba13498aa04284163ea912e3ffa0f2166a0ad83cd58e0c596460df85e200a80b602c966e15c8a3a34889e5076c53a664a09265c99aa1be85b6597860e64981da0e0a0e78368f7644a8f8e83941db65c85b682486fa00298e2564965e0e2860e076990583bcb7e2ee83e630260eb28e8fdb3618df13e0c2fa3f68fe244a90da3e38f820d4834e2be80020cb606f81b8331839e0ba65c50ff30a90fd80de03610760df67198aa830cc2a83445b7837990613498aa8309926042a0de641999213385b5836c00a63882fa83645b7110800a63882fa66a860e1058fa644a85b661d60df8309926110997200298e20e2a0de13698aa838c0920bea0e20d58afa2c1832682aa0d1838c2fa3e38f9244a912e3dd8faa0c98afe83460df00298e20e284420be99aa1699992821912a3dda0db81c8321835c0a62794ff74368ff5834c10a10760cf65c871219650ff2ea90fd832caa226460c728c8c0237c60c3110997200298e20be849e67098762db80620cc8f7644a8f8e82e60bf0be838a0d460bb00298e212f84c264199aa0e28fed821cf8e3e9a08582dc00a63884560be9fa210599c604284e262a60b32c1835d82bc2b61a660ab4418f7540ad08e40a60a72df8c71828cd523dd609f0be8331826c11e29682a5825c392641609300298e2823c48661d608b024835d821c60e10684162c180060d760832ec8b5181fc7aa011607b041813181dcc2a1068fae4438f7e0c95fa330a9fa181cc00a638a06f018987581ac00a638a06711c9875812cfa63e3841a1058b0600183555a4cf7e4438f0f3fc865916dc10600298e201882fa3dd85b61078afe0cc45b73dd800a63880620be8fae3c38fca16d99060c88dd70e2997116dcf7600298e201899aa5a499be812995a2ee830e00298e20be97ce5f483320c88b562dd8b7a0e099ca66d8c0a3038dd67f985b602c837d812cf7600298e201882fa18783322c0a0431539fa716799715a4cf7600298e2018964f0be8b620cc510b02d837d37ec0827f84deb37a89ba37e429730b8c750a4c2960a4804543fc3023e38fa60d590fb001841d17ec2d217e50d72ce8c75433d9c614298a9430cfae353a01942fcc2a671501b181865a6644f073fb809266a901a0d5400f3c1800d42ecb9631d50270bf83520d585aa02499aa13c98a9406cbaa13d99c53fbc2fe16983520d38baa02499c613e98a91dac74a2dc89721da4fc322588862a14f5b44a8fc13c9cf263d64f4f29e88a5002d87600281966514f4b02b89e51e5c74e1e54f1b2eb8c0d3c5cbae3024f130a082993c2e0421074f033c690d5354d12a3e34d4f3c38f95352cc261064d1731c8c8730c8c362a14b5b041844e105482f3e4834344b8fa9002c00a0d084ce66a471718599910d0c00a20b87160d0482f0c081d91c5c1da18399910d0c00a65c987666486fa12f871664941db12f9925002c00a66441d306d8549002c1da66a800a672834218281d10d0c34264181da66a882e64999721be85a600299ca2e782fe61d84ca13199c662a8baa)) (q (ReplayFast.packedGroup 6 0x2578aae26460672578991817cb7e31d498b2578989428d0a64285fe307d899103fcad20bd9fe103ec0fa00480fd812cbae810cb7e30360373228d0d808c4d6173601f3288caa2d459c33568d5e2d4469f1a795b22b499c27f8d5a628a8ede42f5fcb1568635670c2e252099c27e9c2f656459cb381864e38d59c31a795b2566cee2217c6c61cd469f56b8d2e217958e35895a21a795923fe95a63a58e0a2a689ee2b082e252082765668ade66d958a35f8d1a1a399063934d1b27b895a25f81ca34659b72b586b608d82c1566c85e5638d625688a9a34b869e5648ffa56989ee3a58e0a66d82e2520827638b895a425913a419897e07282a22ad8c5656659b734b885e5638d62568869e5648ffa5698e9627b8a9a2568e0a2b09136451913a429909645490722b7897e0728d1a52091020b6958a4db90fb28e8f6d346c2760a88ab624795991a7ca9a256867a1938d1a3ea914626790a641c897e0728a9a43e958a1a795a60b994820bc82364db8a3a09850ff09d82a5217c85e52099b656499c24db828207c90fe671caaa0a859c366d959221782d652059b73fe95a60a0885e52082da4db995b07c8299641cfa64194ffb2b28a2a3fe58bf42498ab45391495f4c55a17157cf2b08d7e1a08e4d217d5ae217828e0a950cf07c82a1217cd6256890ce2aa95a63a5828e2568d2e27b885e425913a419897e592c1ca0a6485f27b8a5e380895a2b08d2e2b797ce592914a453906244c8ab625d8e2e21795995f3c28e18f857e0a6564b2b0866e1b38e4e35f9589442c1f60a851032b08d7e1a58e4d43fc2e656950fb35f86823ea41df07b81de011469f4338aca2aa8a2a2ba8aee3b795ae56c869e19b86821a1958a52082367ea469f3b795b23469146429907244d913a4548ac22568faa1a7899e567897624f893a565875e56650cf2a695ad42fcaaa2bb506b1e88829409d13a44d4fff41a8e36447913d3fecaaa3ba8aed3fcd0663fbd13a40c4fdf44790693f3c6ce08d9fb53f1d59625095993eacac23808e9a3468e4e44d8fa744e91513e5ce163618ad23b886ae39e4f8f2eb8e753dfdfca44d4f6f08982613c2d0a63db4e4742890a64494dd70898d9e1714d1b3a68e0238d4afb0879fb51c3caca80746ff3588a1e37b432b01b83291a7ce8a3b795ae56c8c963808e5117ecbca2f189e50d4ce160cccd9e39e431f0c38bca44241db00298e20cc994681999720c799aa0cc994666486fe0d481da656800a638859e0eba0da3dd8f7a44a912e3fe8fde17e8699197cf5a3dd45b72df8c09153cb8230243530c7834f66a81da1c399590ccc31e66a81da656870e076995a0cc99ca346800a638831e66a82fa16d99260d49906134834e62a810a1098fae4438fca810435316d9926076995a0cc99ca346800a638831e66a82fa16a854e3f390da3e68fb219798aa13899c630a8baa0d4465f042809282c842516dc1da65683326728d1a00298e20c799aa0be84c612f84ca62a990667185aa0248baa153865e0d7433300298e21a783322d58b6e67085b61c5c49e44045b71a783320c799aa076995a00298e2649861e16d98aa13499062be85aa3eb910e1c54afb0c799aa076995a187800a638869e0bea08610647172c082fa1c545b70c799aa076995a649861e2be99c600298e21a783322d899be2db99c20be8136042851e109a0ee3eb8faa377910e44b99726738f963ff8e4616d4afb1a783322be831e66a81da656800a63882fa13284d6138992664198aa18785aa024810a0d7882e109469f0c799aa076995a00298e20be8c1e2c1834e64185aa37599c613284e21a7992662a99c218780920428b8e0d78f9244b8faa1058f071108c75375c1da656831e66a870e00298e20be834e6418b06076995a0c799aa16a8c2a64984c662a80920d78f9244b8fc62c3854d0d3c4be13590be64943330c799aa076995a0cc9fa60c799aa076995a00298e20be8f0667184ca13584e2649990662a861e024810a1098fae4438f96375834d3c1cb0a0c799aa076995a00298e20be8baa64184be134992662a861e04284263eb910e1c5cfca153469f0c799aa076995a00298e20be84ca13584e2649990662a869e16a80923eb8d4e0d7470f18299911a7c2fa187845e35245b70c799aa076995a167a0ba1c39926187869d0cbc2fa0cb433381c800a638999282381da656800a638831e66a860a0be83323dd912a3e38fa610685b6649990613185aa82298a90d4c35e00184250c7c00a6388352649a0860c743530d4800a63884c213999460e199050c7c35200298e20be831e4438fae59299460e1990614084fe837431f0c78f7e00298e20bea06d0c7cfca076995a00298e20be8b020c798be06d8716155431f00298e22dd99ca2de99b60d4831e2bf82fa0209fe221498760418f090d4c00a63882fa0d4990613384e614084fe651992667198aa111a0c23eb910e3dfa0d90d4cf060d4992600298e2836a0e23dd98aa44a850a43f99c53c1c352) (ReplayFast.packedGroup 6 0x43c904926bd11e26b50ab447911941ed13a41e504744e9045420d14e420500740190dd423d006431502f401902d3cfd08e3cf4f2b4238f293f8d0da3f84b1344a90aa2c4508b42d8b11421d0ae2c44a4f4228a4d420d082293507b4218a4d26bd07a26b507f41f89ad0d6c2fe0d660fb2aea0f9856c27684fc21e0b04e572b08e557eccd7a7ec4f8f2b48f8d84cca3a84c476b01a8769830c3028305feb2b59fe918ecad218e5fc72b39fc51e1c74e1e147931d38791071c96a071434b0c283490dfc30e0df4af32b28af12bacaca2ba4ae72b28ae5265c95e265498f257898d213c756213478b1d387891e3c74e1e348d72b388d52bdcaca2bd443f0c4843d236cace23648d32b388d1237cace23748e32b388e13a1cad23a14e772b48e7539fcad239f58e300298e115cc31615c42cb2b582c90afcad60af42c32b582c139ecad239e4e832b48e81364ca2684f4d2b3648d2980ac31280a426b28982694e7d39e856619b2aa8aef2b28a262bb61973a290bd864caca28a8aed4e7caaa4e782d243f94b5863c09603aa18b005815d861d9c237a618309d82361b882cf2b582cd7eacad67ea49932878ab22578206264617f29782a11f3c75e1f3617b2ad829d85dc91a3159f79264cd62264617309d829d85bc28e1b582c72b582c585ae112371615f2b4a15d859cb82359a1632cb8c09857c2361ba9fa93e3cd9a3e3615b59f82ee4e761572788261854c26209789e202f8df22f487d984fcaca84f614f14a8d0d852d146413d0a6413614741c91453fbcfee41161432e28c0d84fcaa62508ae984ec9de20a61372a9914b24e88993c8d11636f47273c8872540dd11e40d510f4538ac24528e4d3f2d10e3f24fe73828ac21a38d7e3934fa73e98fe584ccd8e37d612f1788d7a37243332b586ea0cc612b20e88a525ec95a25e61272b28aed848c75e7d6611f1e787d5845cd12446911e43a61070c28589838cd8637b60df1d787c9824c58a824858d832cb7e2d443532b4835182ec3d263c609301f834941cd0a641c608f2b28a2e2bb607767598ee0e49911414d14e4145fb72eb8cb1744d8aa43850ef43c90ed2bec6de2b48af971ad93e744838e71a5fa72b59fb544dcc9634345c31709135656e05a37155b307f8045082c20a82455af20e8a8556aca7e22a50132578ab20819011569ca9a41945c344e911516fc5be27885c1419ce0235c895a27d8d4241955a382e8dbd564ca5e298863d520c95a350897d3f3cad63f343531b483514dbca2e433c2268324d1b156858d03fd0ce520936e65690ce5208ac634680fe56a82267e995a62b28a2e2bb8e8a81d95923b9826256b95b207281f68388d7238095a225689f62a6906725f906641c913a4299116454914636f8e4a32d8e2d81dd0ce823605b7f491157e9d0ce0b89481656d0ce5208aaa0b895a5433cd1a1a7959281d995a5698aaa433595b346869e7e9558b35c8fa93f1c95e8164d1b34694823f1936f0b4936d442caaa0a9506338091013f1cfc65698aaa8454fd34538fd13f1cd1a52082da4db81f20ab8d1a52082da4db8a626564d1b3f18ad634695b282189be41895a62aa8ee62bb50633f18d1a56ca086087a0dd346cd1a81595a5346e0de56b8a9203f95aa2808e022b08ad6841958a35e821e7ea866e393914a45390624248ade09d8d1a5688ab24424d1b56b8a9203f95aa3508d19846cca2842611707c82ad433c276433611362a911141dd14e41d89ad842cd923668b51841c0fe56a8eb656b60572aa90fd563c95e81550132888991403c1ca0a84fc7564a08e841958a03f95aa56485da35e8ad67e995a62aaa10a0ba936e28b821e7ea8aea19b95ae3bc852e83d958e1938726403901244e911e44d911a83899ca3718a9e2828fc5838c0fe56a8d2e350a0e1843d15a417d0f2417610b7e995a62aa8ad65648aee28ba075841c0fe56a8ed256461032f78c567c060f72b586de7ed59b7282959f2f78dc903fd59e52080fe5698ffa0b79591567c0fe5698ffa564a0da81d55971a8872d03fdfa603f958a1a794820b6936e07c90f91a7c27666d40ff1a795ae2a480fe56c8e023a28ac20b89482567a0f64528a324539596424a0f983fc1f209760fb27f89262b760f7833a0dd83cc9662a160e72ee8c0d838d5a27f8c95e7f860bf7f782a51a7e0e2520a0be3fe95a61a782da4db8a3a37b89e283260e382f8ffa569a0da837c2ee4db60db28ea0cf087a0cb07c826182fdfa656990bf2b28a2a42f60bb26987d582dcd8e37b559f2b58ac235f8e4e392866e1a38c96563959e0a3815a0b160b32b5a0b1274c9d2278a0b31aa9fb5405c95e8324f734058f713f5d11e3f54f534478f5182bcc567e74d8b3628d822d4609307a8045823c2de52060770ba936d402d14a14b914e402872503fc69e36180fe5648ee237b89be28e8a2a4db95a681da08b2b486c639e8a820b060872b486c67ea60770b6948181cce123838b5134ac9663838d2981bcad238586de3a1606b))) (q (q (ReplayFast.packedGroup 6 0x10a8635870c232870514f24488361e7914d8dfc9f62829421888cee6888637b14f8c7d888e222849a37726e89be822507f41f8dc9888ca6229786c6888a3731b18e798dbc6be0b2636b3818c5638e636705682c5880e2020ae63630a082a1872ca961d7a1c98d7cd7a8be635b10f84fa8d5ce123a1635380b8f318d3cc6238e63478d1a3528d39d721219a698d4c44611c846e69c634f115845a6a463478d19c6668a846270f63478d19a2611e9c458d2c4561179e1d8d1c44e1129a318d0d4720b49579202ca02202633f020879562fd8be2ae633b08582124d8480b27d8a1251647eb20287ea27963372ed8bb22794f273c982558ccca8a25f632f8c6956d8cac936227510f4438ab98c9d3d60b494e58c8d4fa0b493ed8c7c75e25e631b0b494658c5ce0285a8e4d8c4cdc6391ce462ae557355c93620b8946955cc2ee0b495718c3d4768c2c2d255f63071a9a30310a86418bfcab60a962fb27da2f73508a9a656617f2a0a17d8acc2828ac62df8b78819443d10e42462f33508dc58bbc01603b62eb1ac8731873c9f2873485b21690818b9c11201162e303780450f7c6a20f757d330e90b90f7cd8e5f4855a37c85be163858a01f8b8a0f78349880e20223262df01e87958b6c7562a162d72e78d658b4c6c232b8e818b3cdf639e8e82357a2cb2eba0718b1e07239d62933b3a2915f4c9be26e86a25f462c30d983fd8afc6c239e62bb3b8a0e18adc5be12f8635422c2828ad502b422902a1d862b7156a2b3385863d8abce0235c8e2e36f8cb639262ab17d8be237362a73008df58a8c43a190629f2ad8a8577ec97277e629b004837d8a5ceb65ad62933b096bd8a3e09e8a2d02e3e262873a2a2498a0ca2e892627f3298c9e2d4624b2aaa1253c4e24a3c46257380a25689ed13238b61cb25da1ca21f48732a58872872897589dd04e457605b8168dbd449ce064204f133c48aaa0ab507f41f912589cc26e0a8539f08880f13c4cf124e7a26f07d8ab20ab626b3858e85898c7a2234604f08982655a1ca4a21e568320d908159fca7e229567b1e7a00159dc0821e456731e48b9222955a30b3814f050814e01154b72ada04d2fac0ce2fa95a1436cd8639d4f1359f8f1259c892659e8a8a27b939e5a18ec283e909a43696827f5a1de07280be09750db59f967a2a28f1259c96863b0a0fa42690364259fd224989ee436875e59da26252da24a899cab685c62630b8967d436d39e25e89760728d2e436625f2328176343625b35fa1b9893cbfe2d4603704d817680d88e1877d03642aa1dd886c83a238565f2e88795592c21e7fa4f571618f56165522b2788265489d05e4274f1359f967a27b89322a28f125a08ece2ae90964e7922648a9686350a24e03880da7f796493c4d67e24c939e28d8a8a27b96863b08aba425909e40990ee892a25e59d8c56896a21a38b8e063c4965d897d39e489922a2ad825e03880da813621b34ba219896cbd23008d1214a80fd895d8aa4148e023258e4a26988c9894cc8a3a1624f27b939e7f581ca097624b07c939d891c75a34b89891bac6ea0b0620f1e6a20d890d05e4568e5588fc0ee01c829d656d95a25f623b081829d88dc20626361a3081a1a188cc976851e14638b622f2b0821235f907e4578e49592dfd2592622b87b9159889c8be8438e49888c9e20b0621f2aa8a262ba564b2a6964a25f621b37a8df2885cd863bd621329e88a9883c0be20961fb3ad8e0235ca1f9882c6de881ce1639e62034178f6987fce0239261fb3258e4987dca4a39261f310d864143cca1643c61ef41788c587ace0235c8e49879c6322a14ff30a382cd3c9cf26458422f1f68ff225d41c708b81c5878c84222761df350a1db2f795a1875cb8e31d61d320f8a85437c23a43761cf1d7897a21ba1cb412906d871c2063594fef1f28fee21b61c308a804586fcd7286ece0239361b73158d0986cc9be7fa455f2f48df1071c55e07161af20e88d186acaaa2ba61a7081a1a57f5ca8a3ae8d422ae9fd625f61a709da1a32ac829d867c99619a8595567cece56761533828e4d834cb861e3600f0d885cd802cdbe26987c9800c83622f5ff315685bd569c8822a1514f32588bd44ecb861e1512f3638df144ac07201e898d447c0a2279511b2e38b9237989da20650f32a88ae5437c22e01150db28ea151431e00230550b730b8c79419ce9e4194f1f2838f1d42bce9e569432b2de8329429c2fe83445ef17ba00d0c1c39a7fc41d30c181d1352c3aa8024b5b0c08b592b7c30235245530c18551155c306155454b0c185490d5c2fe0d5435f0bf835d107c30210744170c08415108c302108441b0c08419109c30210947631d287611d9c74a1d943270be8325230cabe230497f256897d25dc95a25d4abb2ae8add393cac239342bb2b182b9394cac23944e4b2b08e49396cac239648cb2af88c922fcabe22f48c72af88c50c8c2fa0c8507f429907d40fd0a640f508744b9085003d12e003501f44b901d3ded12e3de504b) (ReplayFast.packedGroup 6 0x2a88b460108d420b4919207c936e2aaa36215c858d4b4cffa2c88b323018eb63158a9e214874e2a89d6a2b19f9e7e29f5e3b98bde4c692d238082d20728e2e461a45644c822662a90624934aa32858aa226265639568d65957c74e956ca162a8a235955cd427e660771d78c626c158f763da0760ea83c270d64773618ee291d65531d3a435953c02200c825e165833603c654b2cc8b3e32c803a0ac80320578b22301a549951ce222a15d6b2c88b3e31c9ce31d387562cc8ab60a682a62278a829518ffa364893a75a8ee684989ba7385d6b0b481f275a654b4cb93364c192ce2f79bd94b4d2c24b490ae4b26147350a145951c29a07ca2bd950c74e1d588a97dbdf6a78f8cc27db652f0fb83498afc2e20b4919975acb322cf8cb200e82b200c815e2c88c0646a990a4639bdb325813a6f65ce38af8e75642d19e2f7918563dd9d675a838e738430763da52e0c19c2e0ec9909908e3a27f6641f908a41d94fc31a8fa848a90446271898a8590dca2290d4eb394f8ed63ac933194fd2aa3a892b994bd8f66529c720e39d1908fce8a2d4a52a94b8ec23b68eaa08f608b0fca091217ca820a9423f4cb92b24cd8d8608f89be28e91a60b6a08a47c423f2b48d8625880421d48032279885e1cd86ba91f823d94ec2da469653728e89621d48d8e08989e594bcb5294b92a63b1932594bcb5294b8e8a1cd65331a9873994bc6c24ca8e924c9652b3b38eb64c965270b491e54c6d2f24b4875e4c665239148c7230c8e75947c9ee2ae61472a6a14625f61b7248a1b5946caa226365170d886ca173498726187915f3ce9a5f365131b6a205893cbf68934e3f149a51138cce322908e3d944cc5a3425fd72809fd5943e416162650b194a321941c2ee4da54973259495940c57618f64ff0c583121914d4b0bf8d49828e0a20cb465f197855593ec09e03a64f72e283f693cc0760d264db0faa4d993bcb2a31e64eb0fe854192dcad22b28ef5608ca6a299a301600c43210ba4de92d837d5ffcbba16d57c72f0837d5efd8025ef97fe0ee97c55efc3c60eb97bd600d82260083b25f264e717d85e290ea325938c6b21cb64df2cc837a01158172ee837d604c09e02585155c0d70254956cb1a496c95fdd7f660897fe0e298115fde4de5fd83ae60564df0e5838660064db2eea4d7027837d934cc2610764cf2dba09d932d75a0b89521931c33e19957c35f098125f1838e5ff57c35f083860e697bd5f0d7c20ec97f5930c07203c64bf3778d6592ee0a292754db1a1868219e94d992dc0322d464b31a495f192bc67a52a64ab1a5868e53d6493023a4915c0c68a5c064a7042841d928ceda3ab8ec65ed435b0238359927c092924649b1a195d9925cc2e32c64932ea8355923cc6a2d4648b0248ba60d56487920949e0bb9339920c2e20b4938591fc1f20a64323018832191eca6a29482a591dca3a37d64730ed83c264d646f28c8a3a03d646b0159a39919c06268e64631e788fa230645f0b682e650252db4b792da011645b35c8e9e392645728b82618afcb3e8af8cb1914cc2e31c61773b0a175909c09a096a425913c1467f361bf3a3a1bd912c8062e1807a1e461cb27ca1c9911cb7e2e38de506fc9fe23e8ab9043c1be0438045910c9fe2a48ab91adc2361ad82c9890c906325a242392899e2698aba48988bd890d15a457905e42888be2668ab9453cc964538d7e8905c676a49c661239e1d90fc07a2e188061e3643b0b8934190dc1f6263643390c9c8e70b83a2639643390c838a0ee990990cd9760e39d3145cc2ee45c642f43b909d8f8c7b630158f763d83b60e783ce63158f78f883c20e498f58f8e3e2633642b71e84866aa642701c80f5908e42272a845a6b66423118845668f641f76b9a7a1219c4d906c596905c1c215c63eb905a3ea69c845e68c63eb11aa3e9905dae272c845a76d641390484621219c55904da821159a45903c46a7bd640b0e4839e7195da7769a40a77084626bd640b119849269d5da77b79da611a9ad1901d31e2f792c5900cbd200c80221d3921603a88262f792098ffc02e00ca1098fedda61169ad18fdd1ea3b3a3118fcc93a2b9639b6ba845a76f63238c882ee8e663ef72a9ada11c9e158fac48e71163e70c283127174e473918dc98f8c3aa70763df2a88a1684963db2ec8da139fce7e3a08d9a81c615335ca1518f5ca8e2ae63d32a3891a2ae4153054814601163cf2ac89898f2c2820a962472a7a2458f1ca4a22f63c30b28a7e27788e1891ce023158a162a8a1263a2870e239883687e9152411902621ba24638b627720d8c9621ea27639263bf2978a6219063bb21280450abcab208082ad0a2e3960b282c608c82898ede10a3a0429b0a68a620ab63b33818e358ebe072846ce7a8468e7d5a1ce2e04b96858eade4a0639b1d8e9c28e0b163a326f89de209639f2d89a3a82883558e6c2e24d163970a1822a0b0628b8a287618e4c6aa0b1638f37185c238f49d338589d239e638b233894d8e1c8362316383)) (q (ReplayFast.packedGroup 6 0x5bce6720a68c560728a9e2148da6990a37a3bb970e31f9eca99d86ba1ab96f15c3cda63bb880a14f872e1ae86ae39b96f27829ed23338dc24459fd2409948238b8e065c3637b1d0a37a7e7664399c829a31581ca2a78852369a63e998a6761ae86ae5bc9ece1caa64199dc53a1cb6483763a3215bce48299d8e0685196f199de4821798e068519459998c2b23698eee998a34199cc2060a6666f0b4939199acb9230d8c71999c53e1d066634c6866e1cd665f30e8c71996cb7e301a4e32ca8c718adc53693846a31a89596156a2b5995d38217893d17aac13a230583b7aa983a2169ac5994c09603a531b3809319993ce0638095d9992c6521a49edd630c24a09498c1991c4a631f6633149a631990c6c21cb663f98da6194fec2d24fe663b3678e81920d3ee17996cd89ece06449a2794c6d31a86f62530aca3229208e062f8a25238b662f98b93d6178938598dcb1e2ce8c7198cc652787662f17985f65705c0b702824665e662b19493ed449cac6449662727d8a0a5df66231ea8829987c8ee8f565db202948251663070a0a3ca297a3053f1cab23f1a5d9986cb8e3594fd71798d7a42a8fd67ec85ae34b854616366171ec88e1984cab22a1660f10a8511982c15601166071ab8639980d3ea8d393ad97fca7e0a865fb26888c197dcc4612e634f381a34d22bc9ba22b41c709e81c5854c692854634f194a34d97ccd425a165ef0a0855a56482a997acc6204b8879881c9ba88150cf28d90cd979cb928cf65e302780f1215d0267f48a9e27d8d4225d885637365df23688e21e889558d5e4528d58c7140ecad2385903a190619f14d873138ccc6238c6067867a065215c85638b619f286a19d5a1d0264118a9e3189685976c66a26564df0c28585894c5c237056d796e8789541c67e19d96d5536d4da9379505845cc562a790ea44fa1b68948e2d41aca2624f9069372e11637265d707282068be95d1974c6ca7fc65cf248812e317887e344904f41390f5972cdbe971c5c238b658720d879e9614ea771d8ea675f65c31b68e1696fc2828c065bb07f82996dbdba26d484566db65b709f82a596cc2d24745d8f7639dc279e86167b75d8f96c9db61829d8d96cc61e1839e7196bc75225889e596acc5e34265a713584ce3a165a313084be173615726ea155967c22202e5e0f09f884a04747230c5830e172471b1c687121c89e251c6de0e1c69ea1937c6769374dcf2568a9641e4dc3370899e373659b35c8e573258e56843a385449c272449614727da145803c6e63678226803659716585863478571964c14a7f151bb46e91be01151ef47b91f2011616b039825d7e9c6d67e94fab35089f635c86863eaa1be1c4a169963dfd6962c1ca0a6623b2ac828288e658735c8e0a325a2253eacd722a58d423ea6583289893e2ba657f34ba571894cdfe89465732aaa57195ec2de4d9657726d8ae995cca16081a06595bc2361b89fa995ac2de4cf631f2a5a31d947cbe22f79379937c67219e94f18dac2de0bd935d8d6c75a2a862433aaa2418aaca9e8da4113044a359567ca128aa49ff27f959d446cb7e44664ab0c3a4dd91cc68292a634b0efa47108ac22a0af49d31b789d13a9c4468d24d2b3a98d297d0cad27d0644f2a2a51d261cb9a26157cf38097cd8fccaa68fc637f212a44d878ca128df508b2ada1e11bac6d2422432b08d86e90bec2fa0ca65632b090ad953c21e82c651b285a51934ace0a19ea3b915ac56a34a654b089a45590dcc968f18e518eecd72393627723788da1eca3b988de0fa249909e84dd0ee34448bf23e879e22f5f8b16585863478d657d5c28e0af5f531d38ab288d4ecb7d48eca3ae92a97d4d2b23b5932d7d0c9621d48a3a36189e575ace0a8905bef193a3696fad22e4908c5e4bb5be72cf8b2231d9bbd6f4ca1e8f3522f3158c5a48b5bbf2ada5416d1cc069019f894dbcd427e7531b45492f34098e2d4b6c8f289d52d32aca435419c74e2d18b223fea5624198ffa75a8b3e2cc8aaa4b692f24b48c562bb8ee632c8ee600e82b200c815e6d1936e4c0933204e93196d1dbea0ad817e7d0872a79752f300e82b200c9066057874e2a88b3e2cc93164c182d204e91a68a08ee64cd8cb23259bee6ef897207c9b454b6d0663fe92da4bb82d236491a69528ee68a052db2aa803a0ac8032419815e2cf8b326f4936e4b68d922bb92d63b9813a4bc8cb23259bed6f4caaa3fe9d6a1d3875622a92e94c6cc966f952db2aa906675a874e1d5936e22a803a0ac8032057894a5db92d604e9bd1419cffa75a8b322c89f5e301914a4b692ee95a936e41952db3fe8b222cc9f5e301874e2a89d6a4b4932e4b393160b48bde1d791a67d48c5e49081f2953514b1d3875684d50673ad874e2a88022010803a00c8ac62aa914a4b692be2a689f62f79f9a7d58ee64c68d724198dbe07291128d898aa49c869286f514b1d38756452656b1d3875684d92e94b4cffa4b482d2959e47e46752d34db92d17d7ca2624fa1a94dbc74e) (ReplayFast.packedGroup 6 0x1f246d336786d289a47cb28287c91bacbe284b454735ea38d06cc54606c86e9215c912837484f289893e2b947cb25d906e7f49ffa445a00906cc2de06c466b385903a1908c42213422f40d87c906cc2d22aa94162a78922315822e21d940a2568d4206c8f12412940620d813a89e93e6970a25650641b335089f6289892204b85262158c624158f424398bd238f8c8a19aa582501813a21c88c206c875a883487708b82d25058c562488a9e21d8f12412940620d813a44993e6970941a87e8c9688a51278d39132414a5fa449504b7d7822d21dc9222a782d221590e638f8c8a19a8faa4129142881a37919ac83220d940624fa26108bc2d25058c562488a9e4ff8a0a2f7866a502875e350822e062a1c919ac2d221d82d250593fe2f78c623c48c562488a9e09ca34e44c91423d790ee3418d12322852219a941a8b793c2085868a05f82b98b7e31a2a0a2dd318cc56248852621590e634448774f982828b74857411812e318968697c887634ba35a502466b2a782d2214869286f91524098856502a34e9568c4619a84b98dee23a4f9634f381a57e38b5017285901581fc75281f4e331958e318b7c206671506b24f87a2289a2de41a631b36786e63a14fff0d883fd3eac92204b8c5e21e46eb0b4946e0b485463ffa23a516940e3ea829a51c81ca1ba93d635e85da8be4dc735e85da3714fff0b48ffe51b62e32df8c053ffc2d24fb85465038a9e1938e060a681ca081945a9768d423ff625320d8dcd881ca9e8d361671a1867e5bd61373bf8e81848c27e2a160d3417906d80dc5fa0df59bb7379ebe0e29d65656cb16938583b2cc8b46368a5ad565cb462cf875695154632c88b32301484b1d5884a077514f2c98b3630249ab27d9959151e47e15148572b1827238188551e6c49e31f4547151a67283482d22aa885236994622a5879a3b98aee50b8bde1d789aa4ee96d69998c1684849ab149a5cd1e6c54683482d22aa947e1e6a582515892204ea59a1a4a3ca4fd479b151a6720b494622148da650b8bde1d796d61e6938e30580fa03399b91e6c54699c82d250b8bde518875e2a5879a148853e97393b91e6d42e51f872e19b914e1e686a64fd479b1d789122f789f62b18272382a3ba4549156456915e373903643b8f0a20c87ca1f6879a26aa0360ae514f50b891251f983a515959645393dd597c08659761232f7a121293c9ae29360d315195b97e3cb1a2ca8c097cfcc5e3445ed32048c157b2c27a15c5ec30cd85957a9e41a1625e0b2c68b1e3885c0b949919944ac7fa44a878d60ed47e4fd942e96194555c6df3e0ad9bdd5b3cc3a10f487f0c2831212a487721d8a3e21f562b58a86921a296f558ad71a1a596cd57fd8c270255db0cd84a956fcbde7dc55bb0b4946d202c9ba26f85c9151c29a202a67215196294fecee61aba2068494fa799585f617995bd151caaa8f281ca15195fe3158aaa3698fa63b995ba2bb8c153e9cc563e993fa14d8d4257682d299593ea4eb86b299253fb35093f957fc85298d854634b81ca57f8ee61d0873699186ba94355ff2148c7e14d8fa71cb866e3508c5660ea1be45690ee0b49382248852a188cbe234445b32f895fd151cd4234b81ca16c9e0a14f83361d0872e16284ae3b9866e15184120b493ea51986223e9a1bd188c2723818621782cd423158a9e78285224fe8db60b4a6022489e6f84d91414fedece3b9872a4fe9ea60b486924fa5e0b3508c560b493ea98c93ad16ccaaa34b88523698c7e98d853e96d85b21cb562b2028d4299c96270b49459574e66a2e48a863878c7142bc7f6834480b0a6a67220295d25898aaa31581ca58a9f9e7b28ee68f28c562a78ac642b562b57496262aa81ca7828ee68f29629782caaa3698aee7b58c1603e9f9a67a8252947562b2148c7e3158a9e575866e4c69839576d62a17d9465575c5361cb55d35898aaa3158852369a63e859857e56ea3ca57455bb3b98aee1cd9ece7e3a51e1ae8bde2f885e656e55d331581ca2a795d219b95d5574cc560728a9e2b195da42bd83a42b931a1a493ea17d95d1576de967a99e6e7af860a2f895da35ca5d560ecc564fe45b307981fe0cd858a0c5a41616c83fe1008b7e31c8b2a2cfa2e2301548327d9481589c1ca589970f2aaa3c9589d6263b996f314e8741589e67619b8a9e31595d74c693fb4fe8e06851a319202d70e5bca672202829a31581ca2a78da660e9f9e7b28eee98b96261ba94828519fd238191164fb959e575583b5c396f23158a9e2148da6998983a1aea62e7b58e6e1ca9ed27828cce7b08b7e93885b560eca9e0a68c562148c7e99896f299c81ca1cb8522127983a845c282385864160ec80a3158a9e894a62e36796265208fde845562751685f6589570f5bca6723158a9e2148da698fa1665c386c22a7829a31596f2369885299ca63e859970e15f8dfa0728ac68aca37a09c8e068518e2e516962644c85f660e637b4fb95d62f885f67af570f3698eee1cd9f8e19b8be24c69635)))) (q (q (q (ReplayFast.packedGroup 6 0x568e8629e8a8223889de0b3558b2a68d4256256d33b3a6815a2e02a30e968a10f467f2f8a14d19dc67e19d96d19dee35204c6777309810604c8663198841d9dce58a8be64c3027a4c1145ce6e145676f1bba159811e04604c577705c816661851cb09d91d24729fdd449d1269b88be65dd5c3f11a9c3d9daccb66a967670599aa1895cb168956763625818a67e4bb32eca3367f987922878c15406cc0e3028d8e4065faf9d89fae7bc8cb67bd67637be9f063389f11095c5de03182559d7dea272f838a75461bf1188456690615335ca1be854675b00685719d5c5760a667539d48dba36c9f099d4df2236d9f0d9d3c3ba0e89c259d2dd420e29ca98a3c06e8a387619d1d8d6647845a61a67430fc8c0d880c79e240813a880673f28ea2a59cecb6e123a4657d5c21e7d56737325890e380a1b6438a73341498aa80089a639245c736385c540ecaa640e672f2ad90fd9b6c6be1cb63d73dfa3d59abe6da0b262bb3b88e828ae8e7a37d8caa2e0a0710ccc3322a08329874c33689384010b0e1d22d4410f28ba6ae04382c186aca2e86a672b9ac90911b3c6ce856672708880da7f667237c69cbe1179dbd9c7cd5e2df8de99c6ce023a48e499c5c2360b0568323ba3d65a0909140ac74a40a67131a9843d430d0c24294b0f3618e81197cafe2c3865e827667f99f975e3a497599c3cb861e464a7309a4a59c2c7f61e14c7b1108c791fac7ea30545573eba02e3f285559c1cb2a3036703041a6ff30984219becbba9bdc31e0df80b22794ecb3b2a4bb4a993263af931d0cbe4ba0cb66f351c946e3a39469904c02600580e98fae3ea90484921199a250d6e652025a15a05743571688359001c356001841d3a6ce9a9a366ef2898ae59bace9286d66e71afa3659b8e47e4e2a6e258b82d281594a19b8e47e0bb9389860c15a860539f077829d098c2624e7825d44ad0124b48b9a07d8ab2288825e44a870d395c8f2395636b0baa569073c1b60735d1f0e383b27475d6b8da934a0b8940d3d6ca3228a8955211c8462384b0b3b38b09391c83675a4b0b3b09639154ca02391435b3548f5a0d68b0a15466df087a0859b6ca3a043c266098809601c810d9b5e6d67958cca79266d73368cce7dc66d309c82161a282b971dcb5e35287624078f91719dc6671d466b3858ad219a5fe32889fe19b3caaa85c66cb2b582768b666c707b82999acd05262aa6b19b0cee68f766bf28a8af59aedc62723839e708669709d82c5719e696719846e11c9ae1719e6966a884867196697122848e11d9a9171ddc769a59a2a1249c659a5c47e9a55c7771d9a4611e9cb15a0cabe2a396819adcd9e3a166b323288c6269a1f59abc21e0b2441b30a84199aac10a10566a70ba8f119a8ca2a3b7a1258b5e2d6163669f3b98735844e1125f3666b28a8ede8926627055a649541cbfa2fca071536d5065365bef3b19bed446ca32446633327ba331900ca02989631f221a6690a1c9f28c7422b0a18229600c30e60062af3a3a2ad897c90e89762df1d4a4012faca0a2fa61df27ca1dd809c0668096053118a05175aceaa75a5bef2a79bed7cce2de2274e5b2698e597cbdf327cb8cb67ca626b1b6a2699a6cbe688d66971209a319a4c0ce2f999dd9a3ce0238e668b682818e6df560303296019a1ce0239466833b0976199fceaa3b0976999eceaa3b0947d999ceaa51e66637f084e295f66573b08eaa5ee664b20ea6155eaca922a297a9990ca1e81a42ab07f82a9943cbde943663305899b198bc84204762db258a2d9761c46276162d78b58585982c8aa228883a25464df0c5a4dd980c83a236620f25a896615c55b33818c5a883443710d95b156bcace56b65fb0da840197cc14a9825f3f1499f3d976d0de17365ab149a5a9071c1e607161db032a1d9975cc5a973c52634465cb2ad8c6e12e8ba222a659b03281d9961cd4236f657f20e893689860f32d48e1a83c657797f889d66fd9be733838e755605b816897d48ac9ba48a61f30a4a1f201165472e4879593fc28293f65270728255943c0be1f564e317685f24f549870208985926c676926642f138a319541c686541641b90b8d0d905c1b2507567b15696798e3c39a924637b0c5831218d635b0b594258d3ca5e39e463b1b686398c4c8f25cf62f32e48b8e26262df2e48c7589ece0235ca5c9895cb2a31d61bf45590aa36f590786f990641f622b29f82a5883c65238e60d702ba0d5872d67e8bf612f246a44d837c9f68bc47cb35087c9834cd423715fef1ec9fed59cd6722274b0335099c9155c5562c0a09d802cb7a8275f5f2aaa36159ec6ca8e048771d78876520c8ea59e507f2a69481370ca0a2f7879e256907d1c9c72637056cb2a699c9449cbe22f795f5412caa624ea57686b503b24e8ae93d0ca2e2ba47831e08aa1346c2828bf4c63280a3111f2c9121f24c4310aa3bd16ccbde16c48c31a596c921de0d221d47cb2a5875e1f2487727d8a9625d466b19a8a8521cc1f234641b391f81b11f2cbde) (ReplayFast.packedGroup 6 0x23d8a9e2684e5b3818aca94d924a04ea6d22a9890e396a6a24ae4f7349d8f723fe8606458d29a4744f7349d8ffa0b49181396cf724588f6a4178c961a48e5a23252774b582de49d52d70bd82ea181a0da466929b28a8ad62588aaa09da24a3b7959549dc2ea91f9169495c67a394507b0879f41268cabe41e89a27aa4e533828c9639451df25481d9463c74e1d58ab62264e9b3a6930a4bf918e99a9301463ce9a4c292fe8cca47e463a13a4a6874e17c92d6477a2d649d9306857925635ea55a8b362d73a6930a4bfa29338592f72b28aaa0a0a2d93a6ce9a4c152d791f918e84e82d64a64e9b4bfa33291f918e84e929a8b592f63a6913244f98aa42a97ce8dd92564c08d8e28aa2913a6e13a4a692fe3a6864e5c392753a6e2d64bd8a9a84e929a3a692fe2aa8c46315a5424b562d71d3a55a4bf62938a4a2d54bfe47e463a13a4bf92998ddc5f235ca0dd8cce47e463a13a4a6a3324bfc2f24bf633384e929a8cc8eae4c2633384e929a99a93023af93058b5c2d647762d30a086f18b3d2f68378d4244590265b262cb2b5828e8b6613b4c1a2ca88ea58a84e93024bd8d428b392fe8b282823ae8a028cc9fd2425a3d28bf92d58b3e2ca84e93021d38b462c88aaa4fea3624c281ca8718aa295892f58b2d30684e93028b2925635e80422d185728b3918e179a2d28b591de869a7724bd62d784e80422d1a2ca15ca2ce46390660b692fd8b4d30684e93023ae8e8e4bf930a419a22247762cf1d38b464b481f28b562cb91f918e8b292fe1a782da47762cb1a7906647762731afa15984ed3063fe92fe89ca13a477627389c92763fe92fe95382ee463627326492f63fe92fe2a289ee2588606381a2724778ad61a78276495959a4c2959635f868e3a58ab6443891a4b562733fea2718aec6ba1cd6297363a2932b5823696b62734bfa13b0b6a47e4635fdb29c8a662795acb2a98ae5415daca36e9b29411cc8681748c77f68a3684e487b3158a9e20d88f289c88c6415905241190e221e819634262733158a9e059817e86d904e21e625f21a9ae9891c49a94b4c9b30a8c9987ccc8a97761ef14a85de78147cb3ad87c9865c9f22f7a58585be25e847609364ea08f05f989d808e1068245fa73a3a1e5720c30a0c59c820c29cbe185a3e5701dfa6701825262e5fa709282466594a432418c962905d331e788fe325a3c6916508389c90815adc38a78054d393fa1f14eee47e4ee96b60b494d15addd3281596b574ce47e0bb93b9742ca1e56356c73808a9e315892220d8c969cda732065904221e56bb0879fa54bce47e4bc96b95afc15a85b52f34bc96be5b1454717689f635085455b1cd924e98f121cf8aaa2bba5824ea852e4eea7364ef8ede4eda56a85793961768d7a9dca1a64eb56bf9a992f34bc96b9535e1fa20d8c964b6a736456816a87b52f38158a26364873e5af94d252f8aaa3fea24a2a7a5825338c563b994c2535a24687e8e02531915235092f15afcd920b48ada1cf93a63fe81b24ed56bb4e88aaa0b490fe52e473f5ae873e5af8eb65b156bf3a796bb5ae96bd5b0ce8a84956bf1cf96c23a496bd1cfd6ba9ec873e88896ba74294ce3a282d28085d0b1cfa2227429d320b4a7b5822c2d253360238a093b577fcaa68235d339e3873d742ceb653456bb865873d5acd6b277f9d2e0e19c895acd6b271b839670a56b30e283ae745473f1cf96b23b08eaa5b156b31cf96b63a496b95a8e08a16252430b8923f0bb933d1cfd6a21cfa7c248f92423a2a29236196b253486c68dda2ce83856b30b6a47e4ee56a31cf96b508bd05a36b822d541cd8628c950637d568f74c83b6742566b9d398fd595cd862c3a2ca39e473f3b0873e48d92328a58f125ac8d869e7473f3a296561b98d9e98ea77e8a58f123b092365aca2ba26fa0221cf56573b08e8a48c923659593b2084a2963c496b23e586c2361966a2c3a2ba8b48c8a28c96a25a3a37653282721a2a2019f0e2963c467bf0b282c62788a828dc67bb4e582164cf67b73ad93b98a5cec63b696b55ace2928a596b19eccf123b48f123b196bd9ebcaaa2bc61d730ba1d59cac24e01480d10d5c1b60d5435b1368359074c59e07460e70f9a0e594bc07694b65eb1ed80ed945c22694564632898ef289263bb87089e58c5c79e24088c987dc83697a4a439caa44d28fcea228088fa28fa462414905e424915a2ae8a428ee4a3f2808d722928a3e44361732ac81f685c61e73508d728c548bf87d88bd18bc62e87967ab361a209990cd6299067a72a9893a227678b300a7899e8ceea864636f087a36d9e7c6c228ea2b99e6cede944679795f850a7f0679328c8df59e3ce8a8a0678b28c88299e1cab688a88a9043c21e04367838efa3c98d3cd868d3a6a19dfc3160c385bd9a0ceaa3a49631806c28e38586de19040072ea8c2a0014b0735491068068b06429633727389b627789c28cd83fa1fc8c0d772ddca70a83aa66f5dcb0c683c266f592777287c264958df01698dd853c6ee)) (q (ReplayFast.packedGroup 6 0x7d4a61e4c490964098dce8aa86121869e7940fc53e2408326738a72e47a4e230c9853e240910e240853e0c98aaa1818b3e2d18e229b2903d443e22240fd06647a4e5b350930d351ce0a1a3910d14fcd4691fa2be14f49477dc9ce22514d4714f90660c94d3b2f78be24824d2b4648d424694c4b35092cd2f5c2ee479474776b9d7611b9c4d151e222565453f0c98606258853e2b28aaa151a2224924547240832614fa55e3a68b3e2d18b322c891e247c8d663ad8d4215191d65188bde7e68ee632c91f63259f91151d1f23ad8aaa2bb8d923b991da5b191f514fce9a15191e62808ece241853e46ba47e45a87463968ab91d1cece42690aa56791f2350a672478453f3a6854647989063b38a020c991f23818a922ae909640995b246d853e0cda5f638b8d2e350874616549ff3b38a022a48aba42690aa1d3a3f627fa0de34b91d62c491e11d1c20647845470c9a47e1d186c699d89022c88b3230283261d18bd61b1a08615186060108b461a785721d3802200c80ea8e88952463976e3129f2a7a1860a7bc4c4b2f8a2dd2f5cb3e2c889a39cb8c711d1c3261a7890218180422d1857209d8ad62cf89622c88eee5658ab631c87469a5873a14d84c66fa9d8d1d1c6be0c945470c989be1af9fa90c9c90226883262f582de0ba8546479919a95b8a362c045470c98aaa2bb8e8a36489a20ba87460b7a47e45a91a6462a55e95b864e2a78c56464854645d4bd70bd89a12c0cad6087a15a1bb983925cc9722c04b13286a3cd25cc5c28374747240a5660ba89a11c9cb3e2d18b4e2cc8b2208f43271c9890251889a23a687462cf8b462d38b322c88efe34a823e25c931e45992ca5ea932e4c489069108e06193909640999ca38e95b23518d3a312923a4938be62f58ce64858b120cd8f760c9853271e49732d18b4e2c887262cf8b3224089a23bf8d2a08f8d6651889729019326955930d25ccb462d38b221c98b3e2cc89022688efe34a823e35994621d392564b393162f79f5a7e6897270581f240f52573a6890226887263bf8d2a241a4022d18b4e2c88b3e2cc823e518864e2a48aba42590266728d424b08bde7c34d2b2408e9a2cf8b462d38b322c8823e34a931e4b2932e241a442381864e2a490964099bee38e92ea3118aae9504d2b2ac8d2a2d18b4e2c88b3e2cc823e2409462954990a469924f1939f0d34acb462d38b222cf8b3208f890251885f27b182f290147272b286062588aaa1c98d2a492c27656551cb0ba91a934ac72626889023a68d2a4b2933247a879e23f8eae4958c96456905e04e88c934ac7262688e9a3b4924a47591f634a8c96455915a40d905e43b91c9492c2de268472726889021c992ca3b4a47e46192ca284a55e4b392c20b58d425b291d644fa15e42a8dc649347271c989a1481ced24cb472791f8902481a56e95786ee7ea89be8928e8a0ba91a6467919245d864e14b990a35085da19c8725481e47e008803203b89025188e9a2d1803a2c8815e9578d6648182d647a91f247880ca2f78d4267652072d18b223599462469919e45a919204e990a3509bdd477c2de45a51470b491e940fc2f246949a391f89a2481918203189024aa85f600c802203a8b322c88c0a2f899753d7ca1a7d44f23350929d391c74e91392d24a74d6b94685822a849a32408e9a4778ad2391a47e46092aa1d380221d480324ac8e063ad8aaa957929e35a8bd22f7928e289881a250929631589a2403a14535ad2aa4ac8eb6957929e3508a9a2aa8e06284890e3c88e3635a914644f8a2640f90aa876928d3c8d2aa4ac929e3508a9a3ad8e062c886523c483363c88e2e3118c5695092953c8d14641c907e0729f8935aca123c88d6a35ea5ae0b4924a08d91d13c8ce364098f21391c9024a991de3a6874e39192aa94a92a6243a44e4248f5e4b5a00e9db924a474813a9b452130bb92a5477ce9a24389024aa874e4ae8e0a3a78c96916915e42891de4a9a44e39151df3a689024aa92ba3a78c96382a45a4559036456905e43b91ca918928d472c90e2828bde1e7a16d391d29e4b492d5268c2d2472490349da47e24092d63918ee21b08735240ce46361a47e268927618180222cf8b460108b4e2cc8b2200c92a64668ee270286c68dc8b0e2a0930215c890228c823e477a2a603a51df28c925e1d387522cc80322098c02484837e031991666c85aa65849032688e9a91f919a008803203b92c624080ca477530308d85ce14182cd391e47e4c08e464c182ee4625307268a47e4c0a2be2d186062cf8e222ada6ca0bb91694b5c2ee4604e474c08e9a268a47e4b58a8e39153032688b461818b3e38892764a9a47e3a692d64c0a6ca09d869e2ad925e4b98d7e1a386be0b1873604d8e8a395530391f89a270252ff0bb91a54b5d1aa0bb9329396ca9239651631b0a19d3dcc6c21cc4f6b94fa3e93d8cee22c34e5b008804200e803247b49a349d8e9a3dc8ffa18191624ac8aca94d924a04ea6d23da905e3d882723818e5a4a58836) (ReplayFast.packedGroup 6 0x45e926e1a7924635e85e623e92862a48bde154498f262858226346ab1aaa3a6232803200880ee2b6853e3698e9a2cc8b221cb853a1348536304917234e8952241834a66f48cb0bb899e14f88ca34a499f3d789aa14f8e9a26791a64648d1a46288ee963499f26a869e1b4853e3a689fe496931635e85e62a48c6223b899d27fc9aa14f869e1b48e9a2a28a02962897e7f491164259fb29878d1a49449ab1b4853e0c98e9a45e89fe4a18a923d7927a09d869e4918d7a1798c6226a88ee072a17a49c49ff0c9853e232927a3509285232cd2e1d38b1106fc3520c988ca49a8a8e0c98352232926a1b4853e2808e9a1d3821e09d92d28569fea49e866e04d8a8a27f926e06f8a3e426928a42a832a4a1a0d249149ff0d48a3614f8da695b8b01232c2f6232499f34692dd232c6d685692d521ecc4a4b0487321ca06d1b4c53e36983263a28ed61b4926a3aca20a21cc9e283d46d314f8eba0c9928614f8ea23ae93363a289d10d4c87a45a86d23a68872479890614fa52a28083264708da6008804200e803247c8a922ae909262aa1fa47d835223291b921ec6d23a68872479890614fa52a2808326470887a47d91f22a498be87e487b369874e2cf8b462c892d218491e231c910e47c8d664db46d33a68872479890614f874e1b492d2478a58e47c46d30c991c23a68872479890614f8da645a887a3bb8da6008804200e80321b491ba47c88cb35e85e627f487b3a6887247989062cf853e94a83264708da6008804200e8b3200c8c8a32c8e6e18491da47c899e27f85e68ac855a46e487347ca55e14f887a474832647091e23508a9a27d8b463698b223598ebe008804200e80324bd8dfe38591f635c8872837a1e6445868240991ba38d865659e91b521cc022010803a00c85da17c91ba21c916921ec326470853e9578aaa478a3624fe91f2072a56247d453f14f88ca3fe887a3b783264708e9a3e591f647c91d23ab852e9cd8d1a476487b23282de459887a46aa2924ae51ab2328ffa14f487b2328aaa45982de3a691aa46b8e8a21e92b146bc53e86488c946ac53e9e888c9459c2de14f88ca0c98ffa49a507b0b591793e5c8ca14f8d869e648cb3b788ca14f832649f907a4ca91e63e582de4a9507b2328ede479853e3a68b3e00e8b3200c8e424598cb241e813a05797f26ed8696497a5368af507b232907a4a983261a9927d459cc963a6507b2328ede0b791e53b7c8ca0c98ede49f907a5ae919941ec2ea41e513704b9b113b7d07a14f832644d8ede4a296ba4724edf3b786ee8d351374a68e9a5ae91360ba91a544dceae14ba73634682ea462507b14f907a3fe9135451ce925b1513728a83263a6926a4ac92f68928e163a292ba21ecc96346887a4a5507b23292a6232832649f853e3e5932a3a68c961aa828e0b181363e5932a8c192362cf8b462d38b322c8890e08fa6b24388e3e4c94a8f0bc9179267c8ee2a3899e2698aba489a001388c2da464490b0f283be63348cb388853e232890940fdb1e05a9e49242d03e2b6894e00c803a0578e9a2428b3e2c88c7241e9bca0b8910f4768c5647c507b04e82f6474503f2b6894e00c803a0578e9a24283262cf8b3240f8f9632c907a04e91da47d8e4647c507b2c88b3e31c890a6f29bce6fa8cc214d9b7d40fcb222cf8c7249c9286470813a3159bc9232c53e388903e232907a95392fd41ec53e388903e0bd92b1240ca3220648cb3a6890a2b683261d380222cf8b462d387522cc8b2200c894e232823e240926e4278a32207881a43b8bd230080ea47f907a14a91364a2503f2b683263a6874e008875200c894e40f92722328e4649b928a28c881e206907a30080e940fce9a5ae82ee0bd918a4608e463e591a93d8ca322094e472a38836380a241388cd1a3d848bf35f88bd281cc9635f8e49240cb462d38b222b68b3e2cc823e1d382ee913917a4b49279232cb462d38b222b68b3e2cc832608f8e9a24282ee45e88ca42482f63888e45232c79e2d18b4e2c88ada2cf8b3208f890a41489022328a060bd9269240d8aa4148a3a04d813a470907a8a5a36e4a2924624092693d8c3260bd926a38882ee45e4e230c9a2720b891c1281cc8a325928a1b08f6122fcc9622f49031a0a435186cbe684746133858ad21d589620a0a29d14fc3264a08e9a0a0861a14f813604ea39247a453f0c9928218686a618492f63859332957853e0a08aaa1a8926235f919e4c489fa256932e37f8e9a00e8032240815e7ea89be8928aea3a288e6325a71a88b915a1e7905e4b2a38636492e9240e392451461b14f919e0ba92a9184c53e46782ee4c7453f14f91ea18482e24c7461314f91ea0b790664aa453f0c996ba4a0432714f8902388931e4cb8e063a6874e2cf8b462d38b322c8823e40f92ea0c982720b6919e4b4931225689ee5a0432714f89024cb8e06388931e3a68a9240f92ea20da2424cc8c562c88b3e31c8b462d38b3208f83261818abe01091ea1a7a47e1b1a08615c919e26f8a06))) (q (q (ReplayFast.packedGroup 6 0x317961158bd62e59c9cae1249a4159cc48a1239add58bdb2273784867c0562b0e498f9571c4ba12aa2f29974a478898a4688b4e531a48e51567c01e00b8a3a28c80ed565cb422c98c7555ec39274a54e76869c0e11a9c0152ad9a672f83c27c3549b6ba9f1a11a9dbd1d1ca6219144471d1949a1158445526d49a72a54a75299dbe11e9a89529c44e1129ae9526c7461129c6d111ddae1119e15521c7521d588d206f536f4db94866a3847e6b15487124847a781536f77d9aba1209e951a3d62a53994fa1a39579400cd4e40053374cda42a11b847a69353376ba9cbe11c9e253aecabe8944eb33ac98325f884626064eb33ac981e11e97d93acc44e11297e9114ceb211493361138eb94cdc45276d847a6a0445311f84821149a713a9c14e0a242473a9824609299193a9d8b20949bfd11dc4763a953332808ab93a9cea64cc848e70f533368a845e69a532b36385cd4c6e3aa673530f14881aa05da6894c2ccaa366a2694c1c0ca5244f432a98f414c0c93234452ff2f796054bdd4aa529a56252652df4e3a5624e052d706ca6e14b4e47e92141470519fc54b1ce923a796394b0cd8639e520f99b94a945bd20e45b52bb3b096412c2d2ba2c2962d4aecb0a3ad96314a6d3720b49485483c2ee483528b2c58b2a8ed43c7156837216f43b30ec83ba0f19c710ecde020ec9c8d4a1caea2bc8a2a3bc527f087a6ae84f527724e8aa62bc4ea711d8ea519dc67653a867253f526b75a926a0bb82d2546526b0ba9d69497d25280485ea17493d9496e24e37a52572da80661d8525349493768049389494d25256d85e657a5253175a012571524f2338949492cb96129a52e22384a6075a03a0fc8829491cb620f09a3948ecc2a10752272c5a4ed482c1060e3845a18a51ff2e19fe62798c0647dca1e1e451f328789e547acb8a9d051db2e283f230251d76c7818a67351d306fa3ae32c51ab3b091a9472d98a647861e65551c33838e12807a3b546bdee246b9e7546ec30e0c4851146bc61e76f51ab246a3d68aa510f44398fd3dfcf7e38b518b00680f145ec4aa45ce3461cf510f4439d45459df3231f514b64e83aa786510f0f09c2541ecc5679b9bed416c966257a4bd403cb869c249630c489662588c3a832465f2dda09d155c65e155842126cc9ca26c82653f5c07a9514f971ed80f937fc7c237f4f5f29d8a560a74f5729d8a560a94edf29b895e29596721e24ed72ad88a53aec44a6b84eb33ac8eba69a84666a44ebb124846a75c4eb36a89d7e1189e1d11dc47611c84821139c5511dc47669184466a0447711484766894ea3257a6113a6c2de5504e733ab8ec65ee4e5b2ad9671392c92224c977138dc9da39c88d138cd7261d7974d20bcafe108462b30aa49220b841d189c62a1894d97365a0811d9c7c21d94e233a4a73537fc05a71d48f701b88f514fca9e14f4dc71b1a7bd318c4a25f44c4b30ba05d304c0be6374b6f3a3a1e92c4d14a06f4b03282a1d92a3c2123f54a3f27da05927fceb687749d3248a5a926ac9227cf499f2589595265ce8e4c649472a5a1cd230c6862304907392a10e8c548fb2ad8ab21e548f72dea28a0be48ef28b8a3a3bf48cb7279c8e36b9c991b4dc8e0ea9c211aac6aa1b49c6e0e79ccd1b4c3920e19e3d1aadd5674583b670a46131aa86129ae83960e99c711aac6aa5a383ae0ef9d191aadc2270783ca70b46130e183925ad45472dba46914fc8f687d43535489516350951d0cacb1e858432732ba14d0b6ce5a4c9423f0cd8f5506fc35206f9ce20c9a23a14f81be08fa47e0c98e9a0b6a53a3508e210b6e53a2808eba0b692de464a61e42690aa7ec86a249642db9629fd623b82da462423f0ca81be14f8b3e2d18b4e2cc8b2208f81b24b943530c981be0ac853e3698e9a2d1803a2c880320d486124ac92a64bda55e3858d664a792ba3508e8e057813a3bc9bf10d4c2e206f432706f853e0d486aa0c98da64198eed0c9c6aa0d481be0c98ee649fa47e15146ab0c9926a184c2de06f43530c986120d481be49f926a8a09079184c3260d4926a0b981bd151c2da45e435306f906614f83260d4926e2f78e9a23f8da651881be94a89450d4c29a072832614f8da63a6874e2d18b22866927e24192868719fd62c492790cad06606fc53e91f8326184917a28481be49f835209d8aaa151926a17c86aa0ca928695792463af927a35e900e8bd46ab0d482760c981be184927e2aa89622b59595151c3520c981be184927e2aa82762b58962151461391f81be0d4853e1aa919a4c986121a7a0b249789be35e85e67d4930e0a681ca8be8e8a3a389d24ca46131aa81be0d4932614fa47e4668a1236992a692e85f21b4925e35e88ca23e930e350a0de444911662a90265f3932a18492e638ca5c248d48fb4c9874e2ac89968b28d2e3858dc68449329232d19a4978d7a4a985f2369a4ba4c981ca8be82064c346d33f383511aac3520a39109154d05a4559d3106fc35206fa47e1b4853e0c98e9a23286aa) (ReplayFast.packedGroup 6 0x3cf900a7c6868672f8b7a1ed80022b691262189efe2049f0e1e69dbe2c19f1e4b5932b0ef9ea14b5cc2a0be8f76441841d2c1e38a1359baa75483922c18f760be5127019a0461d8500b72f80661ed82b2495848e40b8f3a04c81060409dbe6ea900a0669efd402c81213e9f0e32d9f1d401c3f23fcc34a3eec07e0a64f3f6698cc30629ae9326cbae0fda14131fca5a88a48b30008ada25589327bf48671108c7d1a1c106040868676f484b3389f0d1c1c1927bf46970599ba90acc86621a9efe06bc7fa7bb413f76f846a6ba400306b970e00040e770f934d000c0e606b8fce06b80e64b5912622c84420ac8282181828e1b598be056842a2978ff26ea9dbe08ca6aa04282aa3eb8fb680b8f3e04f800202280926699d5293680ea7c383365939cbd1a1c4c66ea45d75cb974a1d79721039c1ae4b5a5c21759e261a1926a2128c9a0399ee21a5990a1c19c2d039de2621281ae4b5842a76f84421818cc26ea850a13f9f1e754841a3eb8d4e8e38cda0394cc3789884a06181760394c9b14b9519212c52e14a95e51a1e532175d2d610a9dbe970912622c84420a0860614d926a1759ee28dea3be212814a05584e21349f1e7548baa1068fba4018c9a33086961a182264ca9c2d330d1e64e7484b4b585d696f8a7a10a9ee214d9dbe970912622c84421819baa977810a9aa84d63ed9d523cf809204f967a1a5e1665d786965b645d7449828213684de6eaa5de29ea4fe29691260a8817221299a603685d5039defe66980e625545d725585d67bf42bf110854106bc1ae09d910a0af41c707180450afd1260af81ad175c5d633042bf0af9efe05689e30609ba9175c91239242bf0c99c7209d8956056964a8609d164f58f5a0b182be19b89e2402a2a617553d771c8326745815a592a18209d82c6738866e938900b0ba93ee4f594724028fe5745e1825cb96fa5b6975e3f99152409a2aa5d65ce30ba9469726dbaa71dc1666ba5c734499c5709da6e5449c94e7bf89224495c3f90594294c1c0c64c15c2f5cb81b25d5485f297885d612de260659ae95f6d40206c94115eed7e2137887d5dcc45a6ba55031ac873552ac4d675441af91f81ad4b5cc7e5409f19493cd863d697b9449c94e5e6890e7bf4cc3255977224b9efd2bcca9e9a347eb5438c5654841af06b87ea7898aaa8668af28498a2a330a65a7c38cce7c7924e05f9ba9330caaa8498a2a8669f1a5f69f1a7898ce63309f0e7c78bae3018b8a12e47eb06b8aaa8668af284989ba26f8a2a4499f1a31fa64699687ea14c9f0e03e8c1a52a92d5449caaa8498a2a26f89ba8f7a19a5b59eee2bc97da89787eb14c984661287ea4499f0d5f6d7da4ee8d0e31782d255257db3158c5a4e982d252f41af49a81ae1d0853631f41af49a9f1a54081ae14d9e2506bc1ae05f8cc27bf96976eaa38a7c7550354097da5e855033168c565a550d75408fe653b4ebb2c790d5394ce0a3ae9152394571f6ae9c861169d955a6daba721848e7a554830e69c39241c4422414d0f3168c5e5104a4772d9ae61169db9241dc668d1a2f25a648f332588f123fce02381971d1f5c8fe2838d7e325879e29145532f78a0a24b8d7224185521e78d0e40d81761f548771afa6e6056a3c108bc87608b9481708c8fe343cbde343497335e85da25c4d0f3258d0e438905262a9d3125cca9a25c5c1f521a27510dcd8e10d525f1bd925d1d9cb5e1d95c1727d9fa5375e4a299f411313c81111aec6ba37552470159245495c86a495505b2e090593afceb69dc4bb32c58bb12c0c92e2c048bf3aa88bd25ccebe25c5c0f3ada1950d5c3a20d55c0b02f9dc962bc16a62b5bff78b816a6ee59e732599e56fce0723a15bdf1d487565b151c3470a1196a8c7e603c57eb24aa599175c5d65fa456b15a9a835f8a26969cccae06f5a6b24ba59954fc6d6056953e23542c338682c1691ceda3b197a1570cf6a1cf45d717585ea5705a433b1971568ac30e0c4850d321cc8631d5a272978ae9676ca760b359cb7bc9caa0e49d41655e0c60a1952d642cd8e94558df24ea1ad576c53257658cf0559fed157c55e344428f0a386d68c058bf0569f5562cc6e29c5436f0db840160ecb7e83958332f987d9607cc6e92347077b887067a8581b1bb83268e581be3a943271bb832605689e20b257f35299e255fad3d617493855f8ccae06fa01d554e072436504f7518cde7524de728c8de53eacd863578d5a8078e86146836a81c49d3274904e3ea48f323ca385535d4d655457db31793b9535cd722488c563808e922a794d55f4daaa68581866c757cf36197bb911a5215e7e5de253527f1af927d5caccca78657270b493ad241cc9624145c71ac85c55b2ca5e29e889d5b1c8e206f56bb3448e2a36f56b731a968f10c84b15a0cd863a1553f2778ff150dd68e5a0953e5ada27250d56b75ad82ee5e7568f5a397295add682815953d5a0c2d25a04437089a5a10f1c6ca07183c697b84367f2568f0ba968391f94354bfd2fe58e5673)) (q (ReplayFast.packedGroup 6 0x704816e70bdb9e0e49b49704da320e49add5b1d6c67c05ad3635999a117991d642d90a5835a4705c8182076590b0e9839272158df059818a62756972e28ff1443d696443584b6e89a021239b495b4c48e6b4528b2ab84ce4a2837d5b1dcae1179db15a5d6960e483aa635569772b99960e39d4547cc95e47c560f7519c260ef9d29570c4b65704cef7bd9caa1239ad9247da5605b9b59212c4f6470450377d87320e9850274341cf69197363b0972d003ccee000800e7878cde33a9e1a78581ce247993a21284fa52ada920589b750edc3b60e1839e72b43b770983b675151eb4708b8a340cb9e37a4c9b0c2a1860c28c9a20599c28384cef00380020738cee34091ea6b89ef6247818a66653d73b696d14e7d6d25d5932b3ad9759495cb8a3c551eb33b8cfa7c050c32b5a3b942ee1c27fa42cf87082cd1cec50a1ce4d2706a818e6b6463318c8d2615c502f1fd8791408c07693e400f0039e1e0008cba78845cb43785c9402d8de26da3f13d2c08622a437305783723d24f3f4368a828bf4f3b2718a7239d4cc31b08b0d2abc6e698e49e326d89ba2f3a2c522cc85e436484b12c84521cf400f00380011e3e28286680f91d4c3ce0e69d450dcc0a605740074418005071c3720714707068a08d1a5c4e61ce46871ed8949198c7525b142fb1ed878d073dc6612e873d013c24e073400f33b8cd67c44003612800e0138c2e00081af12990b9000c00e612804e000885272f81ae0e082fa66984d675483927c3a04a1ed88122019efe7bb866201b8b7a1d89dbe40b8f3a6ba83031168aad0bedcbe0e394a906bdcbe013800e612800221481ae66983027bf866276f9aea018845a2ab8f3280b9a3a0be8b627bb9f0e0fe8806812466361284c62784303013800e6128002214888e7bb9aea1329dbe1168aae8d482f906bc1ae7bf81926ba41af02f9cbe0138002214888e7bb9aea2de8f3e76f845a2aba35291a404f7c6804e7c38662003984a33099a60c080761a183820009f1a6ba885213884ca6ea9dbe040846a9348fb63cda03e01981ae2124687612800e7c6804e7c39aea1359d522e984d675484e26ea84ca76f8c2611a90c1198cce27bf404f003984a0008bae1a59d52013830247a960e19843030009aea7c6885272f848e0c09dbe041939e2ab430361284ca003404f000984a0039aea2eb9f1a0c09cbe47a84ca76f804e198d9a62478806228404f000885201386623cca03d198c7b640892560649eee1fd9efd0c0c002612800e6ba9f1a214848e9ce8f863cd8aae1329dbd017c06e642400f6128002214805e19892d6669800e7c383027549aea37f9eee22387050c0d84a01786624b599a66ba81621349ba9003d84a01786624b599a62e584a67c7800221483f26ba834a80e8686013807e7bb9c124029dbe1a59d52023800e3e4960e924400f0c0874a407800e1da81b622c9f211a5d84a6ba84d21a5500b1988c6201746636129cbe1989c766ea84c68e64f7b045a2fd198dcbe00088521989f0e2d88f7a76f900a75483926ba92472aba352919500b40299a64f5984a0f8932a03f500b0008852491900a3e14f7b72f86627c38b627c7984a1319baa5a59d520e4a49e3e48f7a9199ae95a5c4be612466372f9f1e61280022149696198500b3cd9009642e02e80256970179cbe4f58c3a81753d70179f1e6128002214844212786636ba9dbe1a1813f30a86622ab405f7c7805e04f84427c6969693d93d562fc06e0cb413f0179f1a04f8f3f669984a6ba84c63cf56977c69cbe593c48e6ba405f7c79f1a01793d732d9f0d402daea2abc06281e405f7c69f1e6128002214900a2e283f26ba93d6669a24676f810648e8fb63cd813201780667049eee160a44a2018aae7f880f94f5d84a6ba8002214804e4f583f212f849a75480fe583c3a27a8500b7c680022149cbe6ba806240293d79dd9dbd4e7cf2e42dd106934500b72f80026129f1a6ba806221484be1319baa04081323cca02e9d7a7393cfc1626ea4b0702580f1247c81232648b315e9e75218c502474484b03c80961a542b32048955000c8b20ac9eee2128b923cf87fa90f9efe7c38002402891d000c2b27bb8f3e90f9f0e22c87fa7bf884a2e49cbe000844242d8cca7c740030ac9eee3cfa43e7c388b21fe9efe2128fd62ac807a1d38002218891f33f9e25218cb626ba80621a188623cca02e68e8392754830e027a0bd218c91e04c484b0ac9eee22c9f1a3cf87fa90f884a7bf42b322c8f3e0ac9aea78988622049f0e0008ada2c148637899aea0679efd0acc8623cf82b27c692d72e5900b129a52d0acc8623cf83ee22c87b66ba82b24029efe2049f0e4b5844211aa52e76f8b9e12f9d527a88dea0e9a75258352d72da80022b6912632d81025a5500b402846a76f84c605b9ba9402cb6a4498cbe04181027c79dbe13e9ba9218cf3e6ba88b20008ada2189e260679efe2049f0e2c1c16a3339695218daea22c8f3e4029f1a72f8862116879a76f48636ba88b2) (ReplayFast.packedGroup 6 0x637950293643b700383e606b8bba2df83b630343e706b83ea0f987050e7cc2e0e746971a591790e7c39e375473b5a58a451c5c05a1d945439c795510e7cbc20c38cae21841af06b871600387522ff92ae4c88e821ce839e15084a632b8caa57084e224781be38399ca607924d1cec7524ab81ae003871630b8b7e2eb873a32b84de474473b1c5800e2ffa04a06b873a0edc50220487050e7c1ae1d493223618bfe3a0800e1c58c2e0ed839e3ce803232a8c992ffc1ae1d493223719d7237187524c8800e1c58bfe70483fa37a85328754bff37187524c892ae06b800e1c58cae14c8bfe254a1d633a4dc7003871606b8dc61ceccae32a850a13e873a45e4dc714087524c8800e1c58c2e401800e06b87524c8924e31b81ae1d49322361871632b884a14389521bba73e49a43970e5819a58d484b32b81be0c488492c2d40e17996d91e6cb9631c475306b800e1c58c2e1b08cae32a873a1e6853a13885363128c761d48dc63b78b09371c53a003a4764468dc603e910e921475306b800e1e685361c5a1d631284e214e86c232b8caa1ce895233a87522c24ceb3618de51e6cf7206b473b30b830a2e591d106bcdd61d0959e06b43976b6818a66441af1c581ae0e5873a375439733a879a37581ae0e587151e6c00e1c58c2e2df8bae8128cb27f08c7106bc00e1c5879a30b81ae5838ce959fda566b7986a37f9ad533eddb21169cad1e6c00e1c58c2e2df8bae8128cb29988c711d4d67e70b45031d48cfa1e643970e5850278654ab1139ad9452cab695d48b309da2d11d4d4aa68047171d487421c588b24c84cd30c484f239f479b6dd816e78547531c5800e1d48c3a1278cd2981843e045a2fe1e64cd31d4871613091711c5c7164528cd152ada920619ad9452c752003849e30e97b2401e71e31d4ff3009a2ed3b7c91e6724d27201807a3038ede9098bb11c5cdd61c5874133ec19e05a9b99335d80660a84725f947170038b7e1c58751278c9e23359e163499991335c1920679939278da9234998691d4c9e200387524b5874233e47531d48ff200389e233e8cd61d04ff34018ff20e7840e33a4ff333e853a3fc500733e874200389e22e584a64014f3b01d94a933ec00e2788b961d48dd64368a82361a2fe948439f452839e7434cd71298b962b48f3a4368a5e2a08c85334ccd27888cc67864cd33358cfa7c1439f452839d1d4d32233487410e7c75263f43970e59d460f29d290e5c3960e79e9138dc8d238d87ae8b14cd33348ff300389e21298cc32e58ff1278d17a330853a27884da71d91732c39321278d1726f78cc214e800e71d92ae2ff89e171dccc2567c53a37551733308cd314e9321278cd86102a71e37d959e2784cc345c8cd22c28cc233a569733193d772b9ade1169db14e7e3fa7284cd345e8cd2583532b0bb97b5334d32a59a917200387364e78cd2745539f13696954cadd4e72d838a7a64ecf3b3a6650edc3b6743a40a78651734ca84aa45c932b71d84da4e78dd63b48b0e4f593294e7dc761368dd62c3939d70bdc2e6d65c773a09c766d69b4a0e29b8971dd67e00398de5a59c7605b8cd26b956972dfa3365a5567f059967d5a5c2b220488825a55c770599ad96d8db626d2845a6805c137049c75406cb8a40654ab91b8df51c1e0921c194a9772ddae9039ad9738c7b62555c137049c736b681626e65c13064817a680511f026911d69cc18a6a4514b452839e0e69995637d8de680817261a4d0394ba4f63405697238895159fdc126955637069986958cca1e28c81d53d3ca5e3d355c336190da1378e794aeca5e8845257298967d47ac8aa5e74cdf254a64a255400f337800e47a84de1cd51eb00391ea337853a14d80025a59d3133ae68233a51eb00095c2337800e476c4c21cd504f20480f933ad2ba58d4cdf33a8cde000800e37588b269c91e93a0ce823b18eda58c4e835798ec257b4ceb00095c2337800e13084ca2c38dd5337c0020038cde33a9db61359d3133accde000800e12f95c1337c0024c8800e14e8cea00097b24c8800e14d86c21cf8b0a3a084ca4959c7241383a63374e8374c8e8236691d933ac00200395c21329d3233a9ce22c25dbb37584d61338b0d76dcbba4765d8f2e28de93c6cb8a3c65d7f647999a11a986947ac30a13791e975ad5928f257b799e946e3a494715ecd7b699597b23a497ad5edce9e3b38eb65ed5d3374c9f0232e9f05738ded27384bff2ff9d6a198cb461d597e21985d7313884da2c35d6b2fd8bfe59584de5544cdf7a58cde7a45d333318cde7c45d1b72c9d4a0e29e95745e74a7a3445f7659e961179c854c8d3d64c897564cacec65eb53233b493294abd2ae3b18eda4c852af4a88ec24ab4e4b24b8e4959add1659a9d29745dd160e3a74e7215d17635838a6595ce37388cba72c9d4a0e39999738dd4e72d838e6674ceb33a9efa32e9ef533accd233a9f11642cab6872560f583990a7a4838a72b5c77664986a05b989d71cdf0270fddb211a9add247c91e))))) (q (ReplayFast.packedGroup 2 0x33087390e7c39e4c8839e3dc97b10e7c1ae0ed839e1c183ea0f98dd50fac3ea0278b0e36184e63ce91790fac09e13b97c684c902245e43e706b8706027839e0eda2ea0df8bc63ce86950e7c1ae003836a0c387420e79bde1508dd50e7e71e0e743b70f9800e06b8bba16d83b676e81ae) (ReplayFast.packedGroup 1 0x3c39e06b84d60c398de0f89bde027928a375839e14d873e14e81ae13584be0ed800e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,67174460),(1,7017952859361398823),(2,14315832778760),(3,17622288106044),(19,9714810557305348),(23,53302548517),(57,1173032064096485639229464),(62,26887663753),(63,23129511976),(67,7929840842391193),(68,8988944883603087),(79,2002275276269296138),(81,16383070518923),(83,6836922119429764),(84,3735817413582200452),(107,17622294397500),(108,8812358572575),(111,105667),(113,6838366306374788),(115,15420593603148),(116,10770754985813525),(117,28506688165),(118,27952979976),(119,6836921314907270),(130,7507624615810182),(138,41756302),(139,159987345389664694688725371972),(143,8741764415705748),(145,11702210941977),(149,5047131592479484948),(151,40183944),(152,7613590855297156),(154,34418825929),(161,23376050819604),(162,6838846670838916),(163,33603541663),(164,6838640511356036),(165,32140282028),(166,148),(170,57750661),(171,109189),(172,16041757743241),(174,10066995192540174),(175,25816289325),(176,300138674135202012910626620570),(177,25543128206),(178,25543126158),(179,1792762621682010100868),(182,7895894081202784),(190,15695472822345),(192,18427031603725),(193,8174891275718697),(199,26757124263),(200,20072003291661),(201,66952863),(202,33349817000),(203,2003119425784651268),(204,34426678943),(207,162603),(208,201515),(210,15691170269828),(211,7331424369669640),(212,4475043132611002398),(213,13690644608068105),(214,3717205290914484868),(215,20217230544390),(219,8178673131803300),(220,2272956331818531495562),(223,15829951401606),(229,54595644),(236,8174890991505929),(241,26087354018),(247,8777702155579052),(261,20486200251914),(262,20493317462059),(263,20492642702858),(264,10492234943190538),(265,20492646372874),(269,17135758038681),(271,16105367230090),(273,7330466882428973),(276,31721608237),(279,8315216151474221),(285,16241463478317),(320,27963497532),(325,4638685580906548366),(335,22831664241197),(337,10281332988987913),(338,21035958691346),(339,17075374771368),(340,4512343407238729),(341,535875863533840765956),(343,1740131925475087015256112),(346,8988952682919586),(348,16655125669522),(364,7472853358531156),(365,17074301029544),(367,25549431974),(368,195449),(369,17137101792406),(370,2272450765371596149892),(373,2069861580121076435520),(379,6767926818665001),(382,8142874722520726),(388,15966584522793),(390,5911824444034404872),(392,6633810580689936425),(393,4006951489216804523),(394,2001149307240846345),(395,4006951489215751851),(396,17273063298706),(397,25550480554),(398,34426707131),(407,20081802234372),(408,17554119410830),(410,2355930439971835049626),(413,4474127651742712383),(415,12956661290934313),(417,28105611337),(419,4583551327048089663),(423,50687647),(424,50689719),(426,4186670920545378345),(429,25952075406),(430,17549418652825),(435,25146769049),(436,4185192337487710217),(442,13238136261865001),(447,34425138389),(451,59091664),(453,22279225379337),(454,34405941313),(456,33065617046),(457,58820225),(463,45154860),(465,17209580414122),(472,11406618723912196),(474,22280833894933),(480,16798347274957),(481,15696548434117),(482,14595962014340),(483,34418806921),(484,15696547383940),(485,15696548432516),(486,31871047845),(498,8606197258825),(499,3026854291336740506632),(501,2310319818867502617),(506,7190827280662558),(514,29173310630),(520,15970888681608),(523,10491891345806858),(529,16386830994574),(530,17626474334379),(531,17622442811081),(533,5912387944550011462),(534,1951464305409727229342733),(535,251),(537,62232621),(540,34288006815),(541,31998182047),(542,7472856982415944),(543,46226083),(552,31730014916),(555,29175148198),(556,17480567057563),(559,6893260551313199671),(560,6768205724679711),(561,15970888659592),(562,4620286970179121188),(564,16383207118022),(565,14321487285390),(566,16383207117966),(567,16383207115918),(568,16383071587470),(571,34550939801),(572,22969371630094),(573,2678969353654309),(574,30659676804),(575,8953897938122360),(576,8776879538801860),(577,3970782161132406829),(578,3176313734648058376),(593,1948551218563944980),(600,16317849118379),(603,33604335282),(604,4406372993365559),(605,11970670340647492),(606,11969020535539732),(607,11970670340647444),(609,32935873173),(610,16797136956100),(611,15147331848357),(612,127701),(613,2292234987869616190),(615,8952115813512346),(616,31871060127),(618,25305974610477),(619,7588219999861902358),(620,55390856),(628,4511171138065453),(632,27963494460),(639,7588468145489220104),(641,13449243308629559),(655,1182775522678407211540),(656,4512340042358286),(657,8385584908761133),(659,295536007888346133676176406),(675,7589277871910710809),(680,32808217284),(683,34426707127),(686,12393708111573072),(695,20493049026603),(697,17622442815696),(698,30256771280),(699,34418833609),(700,6849983777409636924),(701,34418831568),(702,34274623129),(704,6784963125974176281),(705,13766481482372),(706,2069500514786636496953),(708,31734471363),(726,20486201562637),(731,26267918594670),(748,2153214836031031946372),(757,15419376679961),(762,3473901120498780115497),(772,26349670917),(773,33347178664),(774,8739490763428382),(784,29712021165),(786,32140284588),(792,62215845),(798,16317982808109),(799,203),(801,4277449768890357914),(820,4620674419198088847),(821,14523474933805),(823,8389301823937671),(827,8317827496835117),(830,4185333081423501837),(832,9024334206159497),(835,14039202945560),(837,4277449768890374298),(838,105147),(841,2153160792698064546441),(842,7472507613669912),(846,13770111906409),(849,605636407174237379393079),(850,39487557129),(851,203559),(852,199463),(858,30254925989),(866,8777913827689634),(868,59087561),(869,4457805617201508002),(880,605581066835980888338454),(882,605581067329868977434672),(883,7516303142908367898),(885,34150121601),(890,34425137384),(894,32936921749),(895,7225763712521),(902,8847113526539938),(904,8744171510320),(908,3826102569230699072),(909,620176422372982130066685602),(911,12956661827805229),(913,8744176229965),(914,30118350929),(915,13449243308649534),(916,1182882445438931975706),(917,2310319543990647822),(918,7473408101683332),(919,1216004116748851499054230),(924,17488066965569),(925,17626477227246),(926,17626477227198),(927,4620674419198098594),(929,17557085609150),(934,7895339352758337),(936,17209721459866),(937,6838846670840964),(940,29976777773),(942,63822508),(943,8606205913656),(946,17072546218113),(947,8953893375754776),(949,31730014922),(960,208749),(961,31871060013),(962,219935),(963,27221518742572),(964,25814925356),(965,17074569463976),(966,16455280185509),(967,3479087575113048270856),(968,3825926647516031552),(969,6902614705527334920),(970,207625),(973,207629),(975,17626476960973),(976,30253619865),(978,8318657665518213),(979,33750622413),(980,215833),(981,211),(982,33477206732),(983,108180),(984,8776878598490248),(986,31720032301),(987,29039080084),(990,53827211),(991,6363594879814129756),(992,21516454481445),(995,17626477220583),(997,22588494409),(1001,3825467605035296825),(1002,1206504493135419744273550),(1006,84613),(1008,4511953607518947994),(1009,16796194261652),(1010,203571),(1011,49114783),(1012,211767),(1013,16315023723145),(1014,17556950864088),(1015,215893),(1016,204601),(1017,26268053304887),(1019,261619953289292855430646852),(1020,26883462793),(1021,204605),(1022,65389249),(1023,12599330949256),(1024,163623),(1026,17624188952269),(1027,16040147130565),(1028,64072345),(1029,32808217236),(1030,1102436772675922239244950),(1031,201541),(1032,11567329783945),(1033,213885),(1034,539329297475363698656260),(1035,8213655246441092),(1037,215881),(1038,30255718093),(1039,9021516561817615),(1041,4277625690750802074),(1042,32002907853),(1043,16039733702793),(1044,211791),(1045,8600947054143500),(1046,34558300883),(1047,217935),(1048,13449243309403679),(1049,30250205727),(1050,4187377981426866377),(1052,219989),(1053,7444104811786046486),(1054,1182847085213703763504),(1055,23381431069204),(1056,3813221034576594379850),(1057,7083676930625537058),(1058,27971127435),(1059,208745),(1064,220001),(1065,10492233063878159),(1066,215929),(1067,16039743163012),(1068,7155734524663464994),(1069,26746517739018),(1070,6836922118378628),(1071,67236577),(1072,1163698193149439382459524),(1073,4475784621417913002),(1075,52784793),(1076,586580704477760980259844),(1077,3526685210631898724382),(1078,17626477228782),(1079,6838365632402564),(1083,217969),(1084,34418830032),(1086,33468265108),(1087,112799),(1088,13449243308617247),(1089,199467),(1090,115354),(1095,8670640303837831),(1096,8811378329081483),(1097,1804118820301838858),(1098,30254930073),(1099,17143959761079),(1101,8317819980651053),(1102,16040145817797),(1105,17078459981),(1106,27971127444),(1107,33347162275),(1112,34426684077),(1113,8354806125139116),(1115,15415754174504),(1116,4620674418660703361),(1122,13766482530950),(1123,31730014915),(1130,4404724131723323),(1131,4618383304041723963),(1134,31993716899),(1136,9024753373904034),(1138,3429010235613804040),(1141,17620139049040),(1142,34410422955),(1143,13421544243736),(1146,2199421839265411729550),(1147,2851421384130754590),(1148,8777843493670038),(1149,8776605868591748),(1151,1163855351607565386853508),(1153,17068636567617),(1154,3908425483557385),(1155,8948396628966440),(1156,15419385610265),(1161,31870261420),(1162,64828040),(1163,14044990863981),(1166,20493313791498),(1167,6062590103148574),(1168,11840996295212),(1169,1804116892665793037),(1170,2189837756013632381605),(1172,4474338759325807144),(1173,31730014875),(1174,2365677428312044556962),(1175,8738253811253817),(1178,30115183768),(1181,34418826957),(1183,8774266175176345),(1185,17485003858112),(1190,6415121838533672),(1195,30115186305),(1198,33750620868),(1200,17626477228734),(1201,17065012690472),(1204,30108892200),(1205,31856085641),(1206,605636479971803279432204),(1207,1958386647530987335700),(1212,30244114476),(1213,2346561471693562330132),(1215,8739490754515496),(1216,12956659544539696),(1217,7048440504136201),(1218,66965179),(1219,27954536969),(1222,9021516563939408),(1224,33344815233),(1226,17484851774049),(1228,12393711334111312),(1229,17615851421741),(1243,31721549869),(1255,6696735035914285),(1262,45152300),(1269,8174478674655277),(1278,17553723327163),(1293,28507678796),(1304,33347178691),(1312,2364179410627099641865),(1313,62496963),(1317,3716887942216306718),(1318,9023439901849645),(1321,17615036637741),(1322,7323855018547755),(1325,7226149638835332),(1332,4510438477393366148),(1333,1003044559759942819551774),(1334,8949636802314815),(1337,8315214003984916),(1345,4620675315371705506),(1359,14321487279775),(1364,2365785690349556040866),(1372,17072536498296),(1374,5847829379568165),(1378,2292234983697579068),(1379,32805857940),(1380,29712021170),(1381,62216355),(1382,34290893471),(1384,1792762621682012202116),(1385,2310120247737570400922),(1386,16247378249883),(1387,8811239547181722),(1388,13378874288141869),(1390,15413596438559),(1391,4619863103614787657),(1392,17626477228721),(1393,3970782161132411556),(1396,2189946124224068679322),(1397,50691245),(1398,45438121),(1407,16237696440345),(1408,4474619265758016009),(1411,15965241767977),(1417,7895888303269919),(1418,2995182450250107400),(1419,16248978067501),(1420,33477200549),(1426,41759374),(1427,9016009993247269),(1429,2365785690005681306786),(1431,28507736741),(1434,11429480527913),(1436,7189173449808424),(1437,15696547383957),(1438,49114797),(1439,4186248016835934220),(1440,17557086395582),(1441,7516516383606217261),(1442,2310120247737564354731),(1443,31737077933),(1444,10351841726713381),(1446,16239823974445),(1448,4403726886988241058),(1452,7330466345558057),(1453,31594995885),(1454,466355829792554563490300328496),(1455,54359711),(1456,30256771201),(1457,4259572526912403501),(1458,33743280836),(1459,16311525660298),(1460,6692529457093157),(1461,28507738309),(1468,67207849),(1472,2346201817042747686455),(1475,115387),(1478,4403689086428172319),(1479,11704338509869),(1481,7470927055968287),(1482,8174883871946800),(1499,27702431825),(1500,9016003412645413),(1501,23657996303),(1511,8389301825016974),(1514,17070915895901),(1516,34156429441),(1517,17484851773976),(1518,8988677133926061),(1519,15348108693545),(1520,7858231926919209),(1523,9024756203761868),(1524,9021516565512204),(1526,1173031919768537760022040),(1528,17556010027170),(1530,14311930237465),(1532,9019316733245485),(1533,15348109232169),(1535,17074300997799),(1536,1144918902398055750640772),(1540,16378902418055),(1541,16036109831814),(1542,34268069508),(1543,4367838968524921506),(1544,29980456621),(1548,5911824443227787784),(1550,16317841236647),(1554,8314800881818126),(1578,211839),(1579,4616691562305559048),(1580,48053914),(1583,2003121418784229903),(1584,8313700577473049),(1587,30253357703),(1591,37294140),(1592,14311925762056),(1597,4295601049061874729),(1601,4477021452532756),(1602,61972685),(1609,1921998196476869644842),(1621,215809445054410815495979675171860),(1622,62246604),(1645,13238136269738552),(1646,4259572252035567657),(1647,2143575159334322085929),(1648,8777776389260450),(1649,59061396),(1654,14525352717454),(1657,4620069262046567944),(1673,33747742928),(1674,25547589262),(1678,10280714513697284),(1680,7894098509857338),(1681,54595599),(1690,27952976409),(1692,23638073353),(1696,8988952414484130),(1704,7015250367155332),(1714,17622441763021),(1716,4257390679756397064),(1745,307600202146726950854716348512),(1752,5992632323955214),(1755,4257390680574286350),(1775,61971139),(1780,33484286660),(1782,4295599394819972639),(1783,62490254),(1785,53839532),(1786,27431622765),(1787,26130198594107),(1788,2356399801147989785762),(1791,4618383162844675085),(1793,19899906073),(1794,4186670233060135433),(1795,13237930111314505),(1796,27954581564),(1797,4477021452532792),(1799,4294759441364491396),(1800,4512343262007856),(1807,8174471292680237),(1813,54362783),(1817,31721605165),(1818,1755617073034107052073),(1820,14312731080713),(1824,17614097118756),(1830,34397028412),(1848,30119663689),(1858,33484286612),(1860,196465),(1862,8314941286152233),(1863,4617889892538796553),(1868,16386971730492),(1882,49903282),(1887,8315212393372168),(1889,2364359765720039447053),(1891,17625670339237),(1897,16243342474285),(1901,17073749446309),(1906,8317828302141485),(1918,3537022608948092949),(1919,34418825881),(1922,34157218490),(1923,27827707019),(1961,16800081865892),(1968,32794563220),(1970,16655125669531),(1972,17073757835401),(1995,4295746327955415102),(2007,59078292),(2011,4295746327951757392),(2019,33347719848),(2024,10492579216119851),(2026,49888918),(2027,16386971770940),(2028,13238136269205017),(2029,17486886589134),(2030,15489718391438),(2031,16383207117454),(2034,25550483114),(2035,13904193068171),(2036,213845),(2037,4406374609231892),(2038,17281662946454),(2039,13353362459780),(2042,41757838),(2044,25550483110),(2045,16935246204054),(2046,217929),(2047,64051845),(2049,7753917499247748),(2050,20075359783428),(2053,15146256009371),(2054,34274628767),(2056,16798200715432),(2057,13656768323262986),(2058,27295045803),(2059,203557),(2060,10387644708318248),(2061,2051487103507484191878),(2062,26486067365),(2063,9436912354597380),(2064,16317849112744),(2066,16455825723560),(2067,29039080072),(2068,1078518944019884937062925),(2069,115359),(2071,31871062700),(2072,20217230544935),(2073,16797136165012),(2074,16796599294612),(2076,8989294401258658),(2077,2180251026703606110732),(2079,7085755747341444),(2082,8737565265909785),(2085,1921456566119264700936),(2086,22857456779),(2087,20079520532996),(2088,20285677914628),(2089,31871062732),(2090,153381),(2091,4620287240226269261),(2093,17625670332599),(2094,2364142396675182580260),(2096,20493313791503),(2097,17144231334569),(2099,56704665),(2101,8670640303840903),(2102,65355417),(2103,6777926045398510136),(2106,17556950864025),(2107,17074301002407),(2108,566865534806481813436712090),(2110,24206461155401),(2111,78472),(2112,4259569428757516860),(2113,64054435),(2114,8989020060222626),(2117,34275423914),(2120,8811378329097355),(2121,34418833624),(2122,16247379041997),(2123,24206461151821),(2125,4602414281189851326),(2129,2310249455769659924),(2130,195405),(2132,1182883714622579308063),(2133,64828052),(2134,49888921),(2135,66940575),(2138,27022144148),(2140,55918233),(2141,9023445001355853),(2143,128660),(2146,14177456163973),(2147,7259546768711305),(2150,67224265),(2152,109210),(2153,109215),(2154,59089049),(2155,16383207119558),(2156,56966798),(2157,12956661827803696),(2158,13449243309435966),(2159,8174058293451307),(2160,6836922120737924),(2161,17075377129621),(2162,31733162189),(2164,1178105532474597809933474),(2168,14595412521561),(2171,8315620950823449),(2172,7895551713025135),(2174,26267918594639),(2175,13449243309436014),(2176,1984368426289476630),(2177,13378874284209709),(2179,28368792755),(2181,17694390599872),(2182,16383072373902),(2183,59089097),(2184,34284602015),(2188,605618033157360828066372),(2189,2309650081268142640),(2190,109243),(2191,7754326464336518),(2194,67224280),(2197,62246572),(2198,13449243309407287),(2200,16383207118025),(2201,53821076),(2202,34290130107),(2203,109209),(2206,605636534121103834003544),(2207,4602202692574348450),(2208,67224217),(2209,59093121),(2211,3523669570902053),(2212,34284603067),(2214,15829951401605),(2216,17211460253338),(2219,1807455655721070312339544),(2221,50687661),(2222,34426684087),(2223,30115967007),(2224,12117353762951),(2232,17074301029576),(2233,3500820990655270020),(2239,105114),(2241,50689709),(2242,17063669198873),(2243,17063676541048),(2244,4042486453819972160),(2246,34291178679),(2247,62232261),(2248,15418168782906),(2249,7893827538960438),(2250,7754814358917828),(2251,8951420285942868),(2254,8736602387934743),(2255,15696548432533),(2256,8952244919663712),(2257,23666968621),(2258,12112909062693),(2260,150285),(2261,8988951743404222),(2262,4042272598806004255),(2263,2310249382204698132),(2264,57767572),(2265,27832958618),(2266,11840996278828),(2270,49903267),(2271,27827715723),(2272,25550480557),(2274,16454074603663),(2277,49888915),(2279,970293083384113794052),(2281,25550470798),(2284,6849983638758520891),(2287,29712021162),(2290,112827),(2291,32805857988),(2292,24206461153357),(2294,8953906156130998),(2295,67224277),(2296,17073763371081),(2299,7330466055092269),(2303,17556679805063),(2305,8741144335536736),(2308,22588495497),(2310,12428894231633968),(2311,14316511207469),(2312,15969947824776),(2315,17557069062799),(2316,8174203805159465),(2318,6414433824042008),(2319,31326309001),(2320,12393711870976073),(2322,31328406153),(2323,24206461151824),(2324,32140282060),(2325,30239173780),(2327,7472301448931359),(2332,6768202503454263),(2334,223),(2335,153),(2336,1116547954585756675682412),(2337,15415752863784),(2338,20217629527567),(2340,20218434833929),(2341,17486887374030),(2342,4582213068229726239),(2345,20493045356047),(2346,15896651830404),(2347,2345768479916733255710),(2348,2346201177255962234911),(2349,67485376),(2352,13766487779977),(2353,20563782562860),(2354,15418974074944),(2355,20080728492548),(2357,15829951401609),(2359,83604),(2360,4041639283470139961),(2361,4041639699954299433),(2362,16037454370953),(2364,15691170269833),(2365,31317904009),(2366,11567326368388),(2367,65631907),(2368,8809174864835733),(2369,8947708622062110),(2370,4041780437443705389),(2371,5913551296975114822),(2372,34426711227),(2375,7048439722725912),(2376,9024755801114828),(2377,5049280108932901896),(2379,15691842407049),(2385,16315023723140),(2386,30247039636),(2387,25953123993),(2390,59091652),(2392,8744182524436),(2395,93855),(2396,64078549),(2398,10878110958104),(2399,31998188233),(2400,30256766665),(2402,21),(2404,31998184587),(2405,12806293366930),(2407,6977933679333511),(2408,16929599608470),(2409,17557085577895),(2412,13426109218841),(2413,112779),(2414,133),(2415,33604335277),(2416,66942637),(2417,6795940444041697372),(2418,15764327850157),(2419,12956659544530989),(2420,49114790),(2421,12956661826232365),(2422,2272451012005798155396),(2424,13766487773828),(2425,16315023723157),(2426,10463783487561),(2428,7296518382493316),(2430,15973969121956),(2431,57775764),(2432,16383207119502),(2434,8318934557495492),(2435,8386962402663078),(2437,16383071558791),(2438,17075377134292),(2440,8177645701632135),(2441,31998188167),(2442,2069391371005626440216),(2443,14110350187659),(2444,4618380412169231885),(2445,63822540),(2447,17075375810764),(2448,33476156052),(2450,16383072345223),(2451,8949634914645544),(2452,11565310743172),(2455,31869474987),(2456,27836912305),(2458,66974433),(2460,213),(2461,50691241),(2465,13449243309431870),(2466,7330463102278665),(2468,9023160460546601),(2469,49888910),(2470,2309649599555723305),(2471,34284602046),(2472,34290909916),(2473,25814915097),(2474,20486200251919),(2477,17557083487415),(2479,34425127632),(2480,34284612289),(2481,78469),(2483,59063956),(2484,19661703626254),(2485,9023170136834159),(2486,50684063),(2487,34276195993),(2488,33330098216),(2489,27833745050),(2490,12956593108326960),(2491,17622442811593),(2492,4584398359284203544),(2493,2273100658525699920039),(2494,2273154701721228365991),(2495,10492441101620746),(2496,10492441101620749),(2497,16180409634984),(2499,16040144767620),(2500,8246431608559242),(2503,34425133797),(2504,4620001234596689965),(2505,52769415),(2506,4758338403678032390),(2507,105119),(2513,5992631518648840),(2516,9023997977327673),(2517,91813),(2518,16655125669509),(2520,12113722499086),(2521,16241447165967),(2522,8385989842329612),(2523,66928281),(2525,3840325154773508),(2526,10314249611252740),(2527,49901219),(2528,49903274),(2529,61971140),(2530,8775229331034760),(2532,17625670865097),(2533,27836912319),(2537,15489719178436),(2538,17626476934815),(2539,67224272),(2542,3284683118814965783)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29726,get4 s29726 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29726 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b829a3468d923fea47e1a388324d88de68ce90624578f0a96e82060ae8e5a04e893a51448333fe8d92346829a1a381ca14d872e19ba25a6419156456915e42a90ee3c2820635fa1e24d693ea508a6d22f7892e05f81664929a911a3c1ca50c947a2f78d7a08194662a68d4228f443b67f843a1a3a47e8c9468f68a843b67f8e9610e957691f95b910ed9fe5a3899220c8e963b885362b08e0210e8b0e0b495625508e92315a3061a3a25a45491567f490263d48e2e34b9ffe25e949e0cd85967a981ca360995525ec9fa177a1ee14a82569519df910ecac25a3899220c8e9610e82d255894fa3a48a9a3f991524559fd23d4899255889fa479853621f96b62ada2fe0a695d696e8a7e0729fde972897a25f8d8a1d68d2e227825652795da83184f613c8cdd095c212095443b2ad853610e4ac320c82423a58ee28d0483367f8e963b8934620c8a4b91f935d20cd68e3b88e9651c8e022b08536264a3061d08e8a4189152456915e43b8f0a91f943a51693ee09c8a4a9b48dce513813605f88323aa547391f94714d1e47e51c935e5ed90624578f0a91f85364669196346a2fe1cba5ba4fb9fde9b4817e04e9776513a79698980fa13d95d93aae1f29ba4e970bb99fe3a582e23b895864d98eaa24ca306435915e428a44e89b95693a5c2e25a39a8267f82ee3a589922a4a30691f8d7e4d6934627b8d4724c8d4510ec6a610a843a8e05a8367f82e23b8a47e941443b10ea3613b8cee25a3567759d81760639a15645dd3e64583ba70e5a2b0bba47e90e59ff14da6d95a3d68e3bb99fb14d87413dfcc563dfa3d1265cd4226559f7037a621672c596070858924ac92a91051633b991613b8cee245859b70e298f1653dcea7b183ba67758af2a98ae95a3c6c25754217085a201560cede54d550354082ee5a35503540946d53ac2d253a4e232aa8d92866a5825518ee65568e2256054ef0b494ed60ccede54a580779f8616771548329f8a622274ecf3b3a6f10e1c3866019d1e5205447511947960ade2e66c818e6bf438760198f20e19915601d94e7479c795f9c88e12e57db27e897d51ad46a4d781b250e568f0b49575540c2e24d94e8f35c8e023a38d42971a0dd40ad5023ad8e9e56145c708985c535dd68e12e4d6f35d8d6e40a518b00a91895f1cd7a7034d3314a8d315e4dfda3a1568f0d1968e2d44eab3b08eaa561567b178a0dd198cb22198443b15d84a907ec1fa097807601c85950f7c6a67fc967a7f2837613b83de13a843a6f799c1186c0ce18650b303398313a0df361839ddd34fc3168414d3383e89262f9a419324c6be3a04c8f32d9e452dbcb6e8ab8c923238d3e34c90b15d9c6de21c56036b38db66d04ea79d49ea10dac36a13b9bf121cc8723a9a01933ac916580422f23a822d2c2ce9233a4a439388b09215c9f221545ef3aa8a4117ac5ea17b56bb3a79c21408c3da408524b3ad96b93eada2a3ea507b3b190793d9d24a597414f05681be0534e1f387a2a1293e3465b39c65003c00e78949af3a2800d22ec2ee4e64217085895a09c89f21e789ae2938f6622ea6d156aca6256a573b0bb82f650557030b894b15b8cc5a88d456b3619a8235685695a5c2ea51b50770ba93ed410ceb606c4af30ba934d08bc75e27c879e08b486f3a48af1014c8361e788ea41d904221b404f014804d59dd8ae62156370e4991555fce925e449173b4957d1f3ca0e03289161f356035d98e925d8557f3ad8e9e5da513f44f94763a49479540d50255f55cf3ad9415170cd422a6a0de170a3b1536c16a0679bd53ced4da3ce559f6bf9f360679e2d540ce92560513f3ad8e9e51f45533a785512c3ca9a2c34ff354094753f7c42e7834e5302680a27fd4e3b09d8e3a00ca23d38ec27688f8ff2004802e02590b9292c27239449472a782862518fde292913e38e54474da81b251155034d981b251053f30b4958117bc24217b85de5b7528b4f98fe64f0524f49397769d8524f068817e06598511d9c7665d951d380a843e22a8b1a59d517b06381aa6bb511b4468196068986d45cd48e92c95cd44dd13661b816662851370628172681511b6a5818a64f50073c784da44690053c7cf1e06581a2619511b062817267f510f52382d24dd50076198f7305998993cec8c25c096e138fc19661948c32308e3d1a4d3e61a493493c7d9360629a8d3b7c92e2f780ca3c799b53a9c4fa8e94dc32af8dc13a0e3963a94e3f91c94dd379d47a1a493f1371cd4250d4ceb325890e38f4af33158af1330d0266fb4c9b2488c5e44d4bff0b7934514fe206852853d2f0c2ea4d64b0f2a79435247c1860679851236c19267e486317b92511d9d52606c97391d4d7da4d2473b0baa5791c1caaa7ea89be2ba46972aaa1b22ba45430ba82de4ce44ff23788da26d8a5a2ba43eb03180ce50a43e758093890eddb4e0589a3d0e7c39e0699bcd0e7c17a0589b1506bc1ae69e817a67d41af05881926da4003000800f06b800e13481ae003874213f850645c8dd5) (ReplayFast.packedGroup 6 0x4ee8e021ba821227b8a8a1cf89320b88aba52c909209d98aa9b98a0659946eb35f821227b8a8a1cf8d45186c61a03f88be2b182122a2873e83e909262a86ea3f9a6761af97011bac2120b894ae1afa675186c8be2b182122a2873e83e909a40d892627b86ea34c861a0b88c8a594887652b46eb0848a8a1cfa0fa42690aa42498aa27b86ea3f9966e488921e22e927e0b88a0d22fc2122a2873e83e909262a90521ed8ada0a093ba1a9a67603f8b0241888be283a54e9b980fa25497ea4ea4b030848ac62c08dc30b894ad2c0c2122b186a60a085ef9a5a6e604d85ee5944ac71a78a0a1ac8a0e99d80fd283c2122a2873e83e909e43b909a40d89261ed89ee2b6852a2f990b24c0875a1d78c4652f8ab69824a0b0b8821116bc2ee084421749082134ee8216379829a072a562395821637993ba0a681ca41f9fd2445906e7fe8d4228292f2084873e24b97c62c09c0e59693be2698a2e943a04d085c29a39582163c48ffa16b81f24ed45af39582163c48ffa16ba089282ce560858f124bc8ffa27c8a0a283855289b93b5170c1ca89942170858e5516be05639542738e5814e9a5421339582123c48217815a47e8da421339593ba3708e069b085522a68ee69eb92f28888ffa91f873e8ae82124cfa7ba4ed93962b181b209c868a35e93a624e82164ea42133958ee68aea2223fe821282285e616b4213395a2223fea08a3958ee68aea22208485af0b494ad084ce564eea6c21548d423708ee689289ba2aa873e0848d7a7eca35e17091120728fd20a88a8239d8e7a13d866e16b86167684dc3395a47e9b08ee62aa93fa9eb85524bca2223fe873e4e6966e52c820e06ca2ba598964624e85e635e8dc25994e573a5a6a63954e9791f93b248c92360b494ca0a681fe3244e5791f93b1388c38a751455f34b8e2a1574de799c85533888de65a98f12154a056531455339596ae37996a63fe96aa4bc93ba380873e06c9436154969e24ea1aa5c94e5737996a63888f12888a47e5c994c5388cde65a98aaa0b790fe5314de791f82ee4eb497b148897a25f4dcf9c88dce73d84667174dcf115848a77a4cf332e8cc67ce4cdf677838e75b4c8f3328cbe7379d660e399d12a3ccb632f9f7128fe6d67999f9633f9f7d263c98e78f9e4e32f9e51263c98e3388cca796498f3239e4125fdf6e3368cf27e1497b3338cfe7dd48ff70299be82598e123cc8f267b84926d448f31228486684483f20f88a520cc492798424709195fe1199c051f5df7a1249efd1a3e03a26345cb13284c66f74537006804207085c910ecbe65e342630b4913d080e77e08042230a08641080c1c697640e78ad843a2aa90fe080843a0398ffa53a820203994ee10e80e608091620a681ca088a56208182d253842230b494f1080c0e610e820249982224f7420310e80e63fe82023a28eb68a093d9080c43a0398ffa08092624f682239b181f2088420310e80e64588ada080826214da6c644a868e95881ca088906646f468f50d81b25384223915822220c45374d081b24f2426353c81b25ba420310e80e60a681ca098a56214d81ee08093d114dc53621f8e028bf827a3648aaa96da47e45d93c6011855263393cd098c43a039916291f93e1039c43a2aa90fe1a380e610e8ffa098a30a09880e610e99fa3b987d61798d7a0a681ca0b495811f5ca121798d7a0848aaa364a5820b49586552955e14da3061cb90d619b91563958f522a381729494263039843a3fe826291f9475098c0e6098a47e4d94263039843a3fe8ada06c87d68c188f223f8ff25de970a9b18a2e2828bde85481f234b9ec209848ff10e88f203987d68c1a2fe91f91a246993f650b8e0a154945696e98ce7f748f3039843a458a47e51f47d73fe8ada364897a3fc40e71a380e50aec2d230640e710e80e60ae8ffa67e8ee61f588f223f8e025c382d255194fe54c8a9e3f98c564549fd24098e2e34ba5722b0956523fcffa4fc48f31f5843a03982422aa8ffa17988f28d882a209e82d2965833630580fa306930665d48f31798d7a072a35e0b4820660c47d710e80e667e8ee60ae8aaa3fea5821f593f235f8e0214d872e19ba25a456905e0b495465568a9e31588f2388816a4b647d710e8aaa96080e60ae85e61f5829a072a35e0b4820653594351f5c0e6179843a67e8ee60ae8ada0a681ca8d7820650d81b255b42bb0ae868f3a299f90aec29a8bf8a7e3468d923fe99fa3b982ba23f93f20b495321f5955a96e820624e8e590aec29a07282121798a120ae85361cb8f1e19b80be3c9a2590aec29a07285e635e8d9267e8ee60b48ede54e40e710e8ffa458868e10e82ba4588aaa3fe8ada91f9446380897e4d8943e4188a9e31591524569fd2409905e38b8d2e95c945e28f945296080e62b0e58a0a14a3f04e88f125fc2ba10e8ada3fea47e45894460a681ca958820650d81b24d6497b9b18aaa960a72606f81f220cd9c69379fdd0aec43a3fe91620ae868f3a2a28244f42bb10e91628bf8a7e)) (q (ReplayFast.packedGroup 6 0x51b46eb71684866a1469f1a784565dc469f72f846269346631989cbe693849273d4663198964e7c6466312284866ce461b73484866c445cb31685c917bca5229a829d172cc5e55245c3243892224c979916bdd7a69f847a76c44b7385a4fd12bc3120c2887e8d180fd11dc4ae11d80fd12ce5be03f42db97080fd06fc0220c4a2e503bd91274e83ba70d40431219c5100ec022442829a07b9fdd00cdea6808a75a0d2402399c84b20088ec600884b216b9205008c1be0b6803a8a0802200c8aaa21380ee2c88b3216b8c0601085c217280ca12d99de198932d172c03a06f82da2aa884e16b887a4b244b701085c224b80ca12d45c300e82da8a085ae34a919d12dc04206f82da00ea28200880322aa884e03b8b3e2c899ce669893a38a8c72678404306f82da00ea28200880322aa884e03b8b222cc85ae30184b22d18d661d39f9a67a9f661f086e900ec03a0b68b222cf84b631c403b0b685ae2c4803a172946100ec4b21bd85ae3bc82da2c48b462c88d6606f906a010803a4b292ce315887a8a49f16193926d00ec2da2c484b21bd85ae3bc80423a2a29200e84b216b874e170864e315a1027ba875e4c445c316b92821f29279010cb220b681be41a84b22d185ae35992ee1c992ea4af8bde7c2864e8a4927100ec2da2b685ae008804200e80324cb92ee06ca05647b44b30b681be1d38b3e2c884b24ac931603980fe6f98c824bb9bea04b8c9a6c1893e1d792cd12cc4b217085ee03980fe3168b3e2c88c760b68b121c980e603f873e04b8e266b845ef0b680e62cf8b2231d8b121c980fe16b81be3a2861a17b8c9a24f92c9186c2da2b68d4206ca05647845c312c85ae3c892a912cc5c22d185ae2c88d660088b3e186869e4a58c7212c469f0b681be2cf8b222a98b1224e8c760399285186c2da12d861a17082da2d185ae2c88d662cf929631c80e63b9922e7e7461b17085ae3a2861a3ad92e9186c61a0b645c32148b4616b8b2235980222cf8c7217285c212cc0e603f922e7c59b3612c847a0d2853a79745cb2c88b3e31c82da06f875624f9fba52184e213e8451170c5ae4aa929e1f2928d0b6c5c20b692b216b92aa4a78d421a785ca4a5472716b8dc64ba42db0bd82d91a7cb3e2c89bbe31d8c46214869e21c87262d185ae2c88d662cc8c061708efe3b29f9a6d08d3a0e0874e7d98b5e1108bde4a3912623d852e0419cfa79a849a77b48732c88b3216b8c061708efe0b688723b28726198887a6cb819688d48732a28a924c547270b685ae1708eca2d18b2235992aa5ea92ca14b82f29a6919e48581f27b042db1c99bbe16b85c23b292a614b931e0b68b462c88d663bf9e6a1c98b3e2cc8c76127869e431a4067e647274b985ae4c782da4c985c2172ceca2d18b223598b3e31c8efe82b45c317085ca16b931e0b680e62d18b2235981be2cf8b321c98c7646389366d1472717085ca16b931e0b680e603f8b462c88d662cf92e6320812e6cd45cb4c980e631680fd170c0e62cf8b2231d85ca1c985ae1708eee6f9922e1cf46632f78879170c1be2d3866205685c11cfc0e603f8b220089b3a7c684b211e834a14e9e6117bc5ae1d393121cf92e9172c72617b931616b932e03980fe06f80222cf8b322c88eee31d88761498932913909e43b8872463893630192ce2f79e5614e85ca0d28dcd21dcb3e2c88c7621d45ef03980fe2cf8b2231d85ee21dc12e6ef92ed17bd3160398b3e2c88c7616b932e03f81be008804200e80321498932913909e43b887246389364b38bde17b82e29b791ed21cc0e603f8b3e2c88c762d185ae3599bea6cda5ce36d9ac51cfc12e81d46eb0ba9185154c5525fc461b49d81bd16bc6ea186a47e16b918281582f646646eb186a47e16b91de460461b1868aaa9a8861a2aa81be2b386ea09da3ca26746eb16b82ea96c469f06f874e1d58ab68ca461b16b82ea48445af3fea47e16b9c5606f45ef0bb919246191a62a696e1170e47e16be2be2f59169154d4a67619aa912cc0fe08485ca719445311484b203f44b706f874e1d5a7a50b9c71e26b421729f8a62250889d084c4b63da80ff0b982120bba47e16b821609da1a215480fe084873e4ef93b61b193ba21c8d424e68e0624c855e7f585c24e942e791f821203f82e60bb93bd0b9c212264855227b93ba17b8f120bc82e64cf82765d9a2fe4e693a619391a917bd59a08540ff37980fe16bcf120bd8211157c9ee2a28f7d03fca0a03f869e18694ba08490ce48f40ff22f909262a86ea1cf892616b8a0e22f909e43b909a42a9096409909262a86ea35f82122a2873e46c91b64ee8e02896a1fe19b8c8a99d80fe0bb933e22e8a3659e94ce9c9872e1488a0653087a295fa59252f81de315886e855855e38b45af4ee85ee95388be42498aa1ba8d7e1cfa1fe32285ae21d8c964ea4a0f17b861a08482e252ea54e0bb93a1249d0624ee48bf1cf821291388bb24c82111bac5ee08485ae4e5a54e37045ef08486ea0b894ae09d86be17b46eb) (ReplayFast.packedGroup 6 0x14e872a14880e646091863ba906e21997fe364904a3a382ba45a86b6466868e17883ea64a846261e468f2a98a161a38041466d19a9b846b71ad82ca08c837d466d20e466937e5ae9379466c2520b4949667542bb2b3a72e0ae51870399186464c8665408ab6463c6528f2a32100ccb162cb837600c5187134872a9a5518312f853a1ca80e63b9906e460830e606a15e8a65183540a116942517745d9a7e1249de145dc4661189b2145add9a7a484626b045e336980e617d85e245a86b63bb8d924128eba98691764da934e5ae935545dd71a45d9bda51f8d4251951775158d42512516b0c793e288693ce6f6a6964d04b3b2ce80e63fb905721c9699010d3d686f8041317dc4269b84867654b3b2ce80e621984b92cec53a03988663698aaa2cea3ca08482a6132827e459843e3178c5a7e396122f8962d2cecaaa14e80e62198da68f282120a9829a09f843e2c68b3a7e3a1c658b8db632d9055459db327c4848673b505773c9b361219f15172c5ca0b48d0d2fdcbf67b74fef21980e5281ca065b14daf61f83a26984dab36a9b2a6b08db26cb4dab5808dae41540533fb8daa01451631129a9d21cc8726b1848672450c769b845668b4ea73a9a7527a48dae7a7506b31696713c9d06e8b84e8f03e809e930a54a0df4e1f3648865298ca6259a40430109a7d23cc8f26124bf72fd84661159cc52fddc4a1229dc12aec00e20c9aa9298ca622a28ab92bfc45a2bf4ac71169245173e77e173455f3b0855d14dca9a2b1403700d85350dbcbf60db4a8f32e8a8d1b2ca9a3a3406f01ba00903fc14a03f463f3c980e512ae34612a456f1b2a37a2c8863e387856e2c44f6b2cc82a5388c3163478b11014cabe0144e1b3f49069247ce22386486334f8f69071c30e07144bb71984b91d1ca5e1d145eb218925e49485ea504445f117891e710848a767491f115846672448db6e3848a6e2418723681da061891e62548db43188d9456c1fe079804506fc1e607f81bd164c572164512b3f484a1247d30e2474d272e18d2503dc7b603d4b472d18e850ebc3ae6524187061816e61850c705e90c5236e68a06a88d9449cbb6370511724497210f3c3b20f383c271851133b096f92bfc0622bf40070018f752bfc1060c08f323cba02e4419a3a2bf841d43fc89256950df441a0250f3c3ce0ec50d70538dc5433c4c6130a6950bcd35a0bc9561431d30e9a281626a64c3f30f843d263cb963c1497f2e5829525ec98e25e8ce625f50c336291f142ecbce2c4444305685c1097c442097403311080310a5c4420a5473f110873d3f7c44256540ff3f780fd293c442293468f110868d42ce38203f507f5f980fd039c0e603f506f110a25541ac4424744d031108d01419d7ba03f4ebb1108eb9418d5da03f4dc337080fd321c442321428f0a380fd417d6b603f50531109225411c4425a24ffb110a05d3fcc4424594fd311096cd08fc23e03f4fab1109045312c4423124f7f110a52d3dac4425a84c9b32680fd3c9c4429c44f2398380fd310cc4203f4f13110a4f53c2c44293a4ee360080fd3b7d82203f411311081113b2c44280e4eab110a0293a5dffe03f4c6b31a80fd129c4a603f44a312880fd126c49a03f449f12780fd10cc43203f442f10b80fd0cdc33603f434b110834910fc44210f44bb12e80fd31bcc6e03f43470d180fd12ac4aa03f453314c80fd10ac42a03f490724195c603f45870c5830a07c858535dcd7603f4e7f082958d39ec1160a94e575eb86525c443e70fa83e5354de9636d9f01097c5822e7a4f20974007354800538dc9ae7c645cf363820331d85cd008c0220804d770088d75389c02297c41530088151324c022324436b0088369334c0223344e230088e35071c0220714e1b0088e7d379c0224304dc700890b90b3c0220b342c300882c1370c0226074d970088fa90f1c0220f14d8b0088d8935fc0224964d6700895a1351c0224704d3b0088d9534cc0225414d2b0089655043c0220434cef008a1c1326c0228744c9700894d1320c02283c420b008820931dc022437429300882910a2c0220a24c0700894b52f5c02289f4b5300899c1077c0220774b4f008a1092d1c02281c4b3f008a0052ccc0227f74b230088e192c4c0222d4404700880451a7c69e76f9a8a1219c5d2b0dfd22b04b033a7979510ec43a4bf4acf947942a2f993892b1c5f63a3443b2f88439265ca9a2654abb1249c9270c83a263a4a8b1228a8a65e838a6434a8b0ee838e74d4a63294848a61f83ba6b14a536159a220e89a2d283d8560e29859282c4866194a072819cde1159de1281c48a1199c51267c3a668849270ef839269448bf22f83be55e48bf70983a672148bb7a48e2272b461b1868ced21fdf6a75683a67ac461b186848a1249a3d21ed94e21e83be0f0998521ee0ba72748777939e1a1249a9d1aec6ba3bb4873122849268b484f08484ca71947571ed8c0d1d3d9161d383a266d474f661838e727473f008a25631d8b4230b95511c9e62a))) (q (q (ReplayFast.packedGroup 6 0x54e934e14d953109cc70e50d8b0e0ad954e09c95450adc2d22aaa1aa2ba8a2650742732f889f6350a27907ec03202c892e24888e607ea21e5de425f0398c5a07ea1aa17241fb3648aa654d8aea0b48a2e50b40b714e80323baa6e202c88e61c38ee6039890e248892e02d825e3648b3a41a961250d961607e86c902dd5fa57d949240e82d228b937900cc53a4b480b600c853a0398eca02c88e607785be2e288a21708e4a1e88901038c8ae44b40b700c853a039a47e540957207785be3168be22e29f027af8652171a4e500cc0b602c88e600c872a039a47a09c83ea34f8596672858a10e95020ae80e288e81fe31683de66e8de2376821213284c618c9c1e0ad8c96170a44a4478ab629b889910ec1ee0fac27202d80320398dde91f8439038cce20fa84ca038845d10ed50231699ba21383e909cc0b600c853a0398eee09c843a974930a153a47e55ca4e62f886a110ec0b600c80e691f82b909cc0b600c80e6165827207c82bb540a322316865274642733bb80b602c80321ca80e6385a5d207b950255ca4e60888c5a72484c606088d902de47e02d41ef07c859502dc0e621980b6163803214e872a039a6623128ffa30e8c321478222863869902dc032039919258340b302c80e614e81de07ba47e00c88669cb8ab602d9502921918e58340b702d80b203988669cb8b8e14e81de07ba47e31180321488e8a3b98eea097878203e82720aea43109cd20e9b88d7287882723448dca43a90aa10e937a4e09c0e4e3443b09282d24bd427330682d22b340b7039853a02c81de07ba47e31180321ca8e8a96e88723f78eba2198f060a582722ad8c321478222994829a010a41e1a681ca02d843a2238ee63ba8ae2097a64e871a6e2262a14616c487303980b21bdcc3a3c141ef02c853a0398b7e07b85bf3ee834907bc5be02c858e14e81ee91f80321ca80e69e0a41e204869b219a72e92195028c8865259a45bf02c80e616dcc3a3fe458f14e80e641ba041097ce1e03941ef0398eea41b85b502dc8be02d84861188c5e0e99c1902dd0c6249899d02ce47e00c80b609781ee039853a3ee834a2e2887e2c78b1a2c5830a1ca827291e8eca1488e8a0a6a78615d869a16f8ee63ba8aaa2b8910a368a3ca29d827e2cc843e44780b2163846245d9d020e99d9d1a6c0e6540869a34490e6409829a99c85762c395b275aa3211a6c59e194a3220a082a60a68576564459f7a583a675240b7039853a07b80b60398d0e172830a0398c92433807e01d824510ed5023ba8d9210e458f36b9ac5097c1ee039872a14e825e1678ee63b28d6a3baa6e20a6830a072807e09c920e4bd82d24b741fb097a75607e853a00c80e61678ee63ba858e9b8459f0c2a4863ee8c91163c59a3b28da61798eee4e3939235a8c5a3e98996169859e748425f9d5853a039825e07c858d07ec53a00c872a039a7560c285be5728c5a07e858e01f827207c929907ec5822e7825e3df98c24dc41ef08484ca00c853a03981ee1869056298a47e07e904e58b43eb07e9c920e49d350adc0e61bd966a2a2865272482b670c41ef0fa8212131853a1ca80e621c83122ada6968bf829a8f2a48604581ee07d8e1a9c985e10adc3a263698ee62282b61698baa024835e400869921cc4c613280e61868c7e5e743eb08484ca14e8eea0fa88ba231887117fc5a63e085fd231cae23ba853a364903a305a6e2148853a3b98eea23180e626c8bde58295fa87e9d122c249b358b80e5231d606588963a5ae964122ec0e68878c167eb88722a98aea28b88ba1228c5a10e9ccd22ecc160ae9f6921ccb3a9b843eb039861a039803214e82123ba887213283ea58b48737b48a611a8d9ba22e848a72343eb22f887207ec3a60ef9c3232d9c35038c3a60ef9c3100cc4be03882121a8a0fe039853a1a8825e07e834a2c5803203884be0fa46a326c803203884d21ca88c69a584be03985ca0a6a78215da481171c6a28c843eb171a4d628d8f6e15d83e926cc0e223180e614e80b5231c0e21a3c4be084410f632846663a403303884d212f830e14e872a0398eea00c8d92305868e281843a3168bf66db82b6306810e0ae468f14e803203880e602dceca9e140b37c0999a0f49e9500cceea03884be1ca8ee60849db6039868e2b284d2135830e14ea6960a68c7e9e0910a160807e00c8a7609f834a2cca0fe0718b1e02d80b21728da223889e62898ae25db9fae1aedb121189dd51a3c4be084a47e40845c7978807608440e30c380e202780e609988650fac5c61ae42670a6a2fe01c8b31038c0e213498dd077c6b60a640e314e80e21a3a4c20a640e30778bd20fa853a0398a3603888c690882662239051038c3ea038a7260c380e621985e32ad8f69077c3ea0c3853a03985e228da72626ca0ee2ee9816219826643e8812201908a07749b312f853a03980423b292d690845e312f80e660e85e21a346b72e5807e0d2468f83f83e9178d2d6010426726c826648aa04e275a6f50fac4d213584be) (ReplayFast.packedGroup 6 0x1c9824616085761b28de91b0d7ae3958c5a00e46b31ac84521ac8b0600c830a36980e607e884e36e89ae5ec91761b08b8a35146b311f91da11f80e691f88763a780e621d8da61cc936e1ac86c25bd85e63b34b0711f84ba4768211213c84e5264a47210a12116ad7e216a48eb45ca49a291487f3ce86f2151481308680451e7e74605e9b611e3c27e98b472f63d8c8e23f45ab2d3a13508ac22a136a395167c806912a43e9908c1510dc2760a2405323a88361e7895a2a5875e01443cb695846a73f425b11f8ef100ec03a0969e1d00ec3ca6e8803a1389f110e6c24e15c403b00e9ef60669ae100edae200e8196787425b0659ae100ec5aa10d83ee6b8878e01d839a0c2983e610829a1609f160599ba22c180969948a3620487ee00e825a35489e638da2169b8439b0e69ba20f2c1666b8439b0f2999a1679e1e0e68451167c3ca66684d234a43cb6b883ca0669ef50f2c38210d807602580f22049f021679e1e0f29e95167c4d210d8382025807603c88121679f0110dc43612e45ab666818a6b8443721f843515ce4923e78f2a023892e03444376e89ae23598d7212e8cea0849cb220483fa12f80fa4629ed21cb878e75282423698f0a0248baa10a84c210d9ede15c9e7216a835e3e68fe27a5838a1804ceb08484ba72c9f0233a839212f9d4933ac21212e84be33a478f00c878e38d4ceb72c9f022d89ae20188ce935cc1626664d6b1ed8985359dba27bd816e6b84d2b75283a27a54ceb0cb9d492e0cb823884ce711f8efd1d0e672597439b0e684ea7524443110a3ed11bc47e1d04443110846e11e9a3d2c2c9c62c243577369efe1159ddd013c3563d1804d338d7560bba47e5044cd74c885e24ab8dd63358e123838d7e85f81fe32484ba1308211335d3223758d861788e7613d84524c895c2375462726b864a1894c9376383491c6c2e61c64c5f5ce96965d64a63020a70d213c84e77a84926a2484f11884666ce46d321386d10f3c3ce29846d390c86d258a98d11b4c3c21b4486b65e996e21a9865312c7c2779490b2d38909178c5e24c845632d485621624c1b785972a7884c0f7cd87027bf4abb2e386f518cc6321a748772678ab91aeddca1ae84921199a791cbcb1e2cb8c0d18fda4e06298f1178c5e237546273b69a41178ce8a21792c1046cb1a18f811604686262a186c2782447f00c872e31284f613c8c5e32480e63c485e211f88763068cb678884929da4c1b9d99b8111fcc1a120847e3399add306ccd611e8c19335db323339b21324c03217884b9317c0321cb8c4a13c924d312c0321788451306de1e7c08cce7c445e30398fee8bf8a7629a8ab60a08a82411803209f8a4e3ee84ae17881de3068eea364897e3c98b39306c0323fba2fe0a080e609f8a4e29d8a6a2ad8a824118fba12b85e20778c7e99c8c1a25f8b3a3008e5a9898951306c0321cb86c23bb45b375d84626a645af16b85b12cec3662ce4bf72ad82a68f2827e44a4b6b5978d920754b3b604840d02cc8e622880b12c3c2ee0bd93752c2c9c225990b9213e4320ef884d2b3db126c38cb66c54a8b2968ab65e74a6365da34a6344a5724691150bcc2f25454a4792b9489281ca063388cca73b4a077348cb673549f709da09a37149eb0e3997d0a7cb320a749d72d38e8526cc0662da886a434499f267848211e9f19267db3a11f9ae9262c4ca5a08efd249d75a0b895228369739245ccee359490b2128e75240d5ce504454f33a891639c4547153939d001c00615144770c2831211d48db6be9af232d9af5110c4426a648cb389a61601148c79b185e122fca2a82d48bb2c6843d122c6da845410f6b4810e122845664b48af0c3a4aa320489b6438392674487f131821109cc27221f84921229a3521fd6d272842b70ad971d0eadcea70e83aa63c487369381666d5486385684da592484f0e983d2631468b70c9cde0ea98e907ec68a07e846a1249d9507eda6e11981f91a2dd9e6b184627a546772138676547868a5b7484f19d96fd1e0c6c29a7453714d8cd611e84865fe472b13d8d291c1e15e49a45db1769c151baca764478b311b2cb8a21846a314a852e578469b0478045172ca6e295889d0adc2b61188c5d153c5ca7128486153453714d8cd516bc5ae118844e78646330108cc60fa45cb4e7846215345c7171845a1189bf9171dc021219bf5163c58e6a145b369f91626b7458f6a9844a6b9454f4e79a761159a3514dd7de11b97d5117cea636a8486232845e73e8dba739445f36d8db273a4443785848671b443b76b94aa78543eb29186ea118845669243df1cb80321cd42bb0f489090a2e50a54041538e581520a242b74319ab909cdcc66bd84867b7425f3388cca45941fb7a5846a6ae40b7659991a118986502cc8e61709fbe392403302d872a02c80329a5a72e11040b700c80b2239872a1c1403302c88e614e8e8a00c8ee63ba870e02d892224b825e07e82723648aa62ba89ea28b82b60b4942a50c94222b38d422a6a2790add52a)) (q (ReplayFast.packedGroup 6 0xc95e5368c0324804d9700c92a10afc0320af4d7f00c917d35cc0325774d6700c950d354c0325cc4d3300c929134ac0325cb4d0300c974133dc0325014ceb00c9511335c0325cf4cc700c9751329c0325024c9f00c9749324c0325d14c8f00c9759317c0325d34c4300c9761301c0325cd4bd700c948d2cec0325784b0700c95e92c0c03257b4afb00c95f12bcc0325004a8b00c9411298c0325054a5700c940d28ec0324f04a2f00c941926bc0324dd498f00c93e5261c0325be497300c8ef5255c0323be492700c92b5247c0325da491700c951d229c032546487700c94dd213c03254547d700c94f51e6c032548478300c95251d1c0324d246f300c86f11cfc0325d5473700c975d1ccc0325b6472b0a090451c9cf5691e8fc11c7db8605b9e491c1ca3247d46ff19380011b3c65600e46cb2d4912d1abc0320af84991a0c822153467b00c8efe1548876318933518ccd92153462720ea262153447f00c847d17cc9ae7bb45d724b95bd159c4521e684a9153c566175a05615345e300c8ef600045db3158039159c5660b785e1175c2f6159456b37092b9159c032159854e0bba47e4ff456700ca056542a47e0b493fd0f7c65200e42ab1b5a37a1b582820a390b23108a7a15982aa0f78915153c0325c8863215397065d9854e5c1856a3f396e515ac0325e297221a0978600c978a15a85d65e085da5c8456b00c85d65e0854e5c197225e1867a54b86ce85ca15a5b98afa5df866e15a45d700c972217c952e175a0da50945d700c86ad153c0325c8863200c85d65e2854e91f8705153c0325e186065c8862685ca0da15397811abc2ea5c8467b00c85f25c845d700c862617597825c8a0da18c45d700c86265c885d618cc2de54b45d700c972219e8e42181a1721759785189c0325c882ea50945f391fa359178e47e2bc45db50985f209d9c16868977d175d77e5e29706193958915ac5da5e2454f5c196e625c977d14ec0323bf800111fcaa64a1446f0a09ec9117c032443440f10b84a90b3c2760b343e710084ee12a43df050842e7f3433b00c854d0b0c03291f93720ba95b5044c2c22e7811216f42c312a8aba12e411300c84ae160833a0b08112114897e3bf8dde2ce8c05044cab600c82c20f7833a2e784ae3bf8ef63188dd2377856a0448eaa36588aa22984e61e487fa10342c32e781ce0b085510f7c0320738d623bf855231888750b0c6f621d41cf00c932200c8e8a0f783e60738d5e2df8cd5073c0320f983de37592ae07389ae3a2873e3358d5a0b08626117865211b42c32ad8ad20a08e163e38f560b0446f00c9111117c1ce9cb81190f9c0320f78dd636181ce3a283e6357873e9e1829a9e489850f9ce8a37a43df00c845e0f78dd63a283e685f8a3237a90da16583363c6445f00c83de3a28dd637a83e628c8a1e29892ae073a2fe9e18a8231b90da1ca906281243df00c8dd60738e8a3cf803237581ce0f78c6a4ab8caa2d443df00c83de37592ae3a2829a160898612e8d3257043df9e181cd0b9cc7e23841cf00c83de239845e073932237592ae3a283e60b9846e246a3110f9c03237593223618e8a37b43df0b980324c8892600c8ec23a28dd64c8845e5f38d864ab8df614e86fe0f790da34c913a17583e611f453b00ca47e37585e21b7826111fdf4632e9f4911bcd5e3568bd64368a7a247445f00c932228c81ce26b871e28e8a56287846e3a296d6117847e7d18c56317447f00c85d685d8e3111bc03237593223618e8a9c7a521117c0323d693210f9c0323a28dd64c892ae25389560f98d3243643e700c8dd64c88d864ab8e8a3278ca62d48ded0f7c0324c88dd617889ae3b096fa1948e8a3618dee3578d5a419426300c9269046c032932410f8bfa7864958b8640b40e71d1a36100cc47e00c40b38f286b100cc03204680b211b80e637387828928a2a2898a2e1c9913e09880ca2aa8e3a04342472c6a705046c0b200c8aca3fb8aa604680e641b878209a9dfe14ea042091869e010863233d8c2e32c893a907424709a906e81080fa30e8aba13284be091845e40286d258f83e658792c6679411b039873214d84aa04686f5091e71e3c14033091803102cc6ca039847e11b8fba07785be0a6884e2e781f215d8c920f780b21ab8032815826111bc3de130846d098c26240a47271c98eb62c0472755f978d1abc7821ab80311b2c47e5bc46c72679aa91b0c46276046a72ef8cb110ddbba6ed8cc66ec42471a983dd02cc7468f2403302c824611b80324b5800283f8f5691e8b963fb8ab610d80e51afc98e3188c3230d8eb23d58a85091c24612a80b23fb80e61accf7a3f4424702c8fee2ad80e60918e7a3f4424700c82461a780e510dc436321424791f89ae00c873603986be0a240b30f780b291f82464ca80b226ba47e03986c60a240b303986b2039803214e884e13284c63aa86623b280b21b087d66c746c32a291e91acc47e21d424711b824613083dd091c21203986b21b0846e00c8d02000a0fe) (ReplayFast.packedGroup 6 0x68813668080426b5805a68c8b7a0138c12695838e1389ae6828a491016c1a2148831a0128c4607e84963ef907201381de695808e0bf80426b5805a1d28b960af83820fc9ade6ae967e35287c22e98b5e2148f923e78fa231e901e3ca908e3078716034a72a2fb90862a58d365f641fb062804d012c04a07e425305884c66e5424f0ca89567e385a907ec03a013804207e829a9e1825207c8d0d077c1de06884be0f584ce769803a013824e2e281fa094870a70f83d291f89ad093c1a20f585bd077c1a20f581dd013d86a012991e041a746010998e06882be04b83820fc83d666598fe6598ba604d989e13884da667998a30a85a68188f920d0901e109804e472413704d98dd013c57615e98ba1da99a1012c04e06840430128042093821299c8b69013c4c6637404b06882be010803a093821275f83d60f281fa012858215e94e60139d8a11a9aad093c1a20af8382010803a12f84ca131824e09881626b99a563148cb66b783f268c80560cb426306882be010803a23c9ba60fc8cb66e7424f06882be010803a61a999e12398d60fc8cb6665424771c9991012c00233981a23b283f258c8049075c0820a6404399c8041012c0023398fda17840432e4826207587921e1804a020888e22588861bd854e068a41e9d187c63fc829601082460fa983a0ad83820d2839a15c824e1719a190e6dcfe1169a550d2dbfa0e69c25098c26222388b1098c8b22e482620a5a57d098cb920a588b21c9827a09f87762e482622b6879e0c2834a81fa78a14e479f1c9827e0a08fd229a8a762e4889620987769078fde33989722cc8706361a0d61e747272e4889622d8725098cb9222c889609888b729c8a662a08c85098c8b622c889620981a21c987762e48a7629a827e09e82763f78b3281f8d925558ce625c87063619682098a0d6133a59d22dc8b2225882606888ba1dd88862258b923fc8fde1bd8dce339897230c8706361872629d827e09e8b3281fa0d63d99b6290788b60fa48bb22587762218b920688a260af8ff23f786f630c88ba2cc872522ec1a267d83f2243a41d22ce5e60a648279bb8001202c82615344832e486f511cce160a090fd113c99e78941a311381a269c444f64e986a1208472113803a6358c6264745cf1738e19120d93a12098691add93e6a581626de40af0a686b601c81f299480ad098ccd60b5944d02bc29a07c80ae098829a07c86b601c84ae9048dc51b2db860599aa91adc0ae0a681f2098924e0a681fe07984ae053434749384ae0538261085c4f212a40fb5a0897102bd10a02a84ba02b8aaa91f84ae0a680722cc80960d1821602784aa30e8e4a98d995a8298b8e1ad80fa2bb893e289825a32c86ca22c85191add10a0a0827e1a9dea61b98d9e38d40fb02ba47e03e421791f888e08580f90d1ce5a2ba40af442827e12b829a02b9159055c4ea49340af44282822a080aa12a84ba815924e13a84fa13c911a02b8b1e2e38b7e0c188ea9ad9ea502bd10a02a84aa29d82822aa8a8249384f244684fa815827e02ba12633489ba38d8e1902bc4aa2b2924e13c815613e84ba30e84ae2c383723a18a2a09640ab44286b629da47e2b284ae0a68fba15d8b320d186a602a8f1e49384ea02b80a622e880a27984ae25246a791f86a6396ca2603e46a72aa8aea4428a762b284ae3ee8b32447a1261ad834691f80fa24f894a604845230b8e661a9494b10c8b0d02ac4520a68fba44286b60d182062da84ae2cc857629da47e2aa8aca31f8f1e49380ae02980aa22e880a2ba89e62528b0f8ff8d8a096494b29d89e609e827e2ca8c6a30b88ca144894a39a882640688b1202ca2a20248bb91f8aaa42fa126202c80a17a46b70a0827e0a68a4e3ee86b60d288ba1144adf2e983928e746af3618971168c9be31da6f9152cb4e25545432c38daa0ba9385141c542117441b298865226341d31529a5e0af86ae12984ce07485a26ac41d36c89a7e6bc9ade185841a3eb8fb23f28ff61998e2a6ca85826b081d2687441b106a4a66c9850668345a30af9ade1ab9a7e1299b2215e9b2a38a84ce6bc860e1998fea441841a1359b25152c2be6b786ae69f84a66c885a22b78549168c2be1ab9a7e12985a26c8454b3ec8ff63eb8fca6b7866638a9b2a15e85826ac9ac268781b61524adf185a7566ac45a33099ade2b790a61839a0e1369af1152c5a215247d70b487d5395c7c21534e4b12ea65e12a40df037854d38ec4a62284e3796e80211e8c7a215346cf31686cd38cca261534e279bb854d388c4fa13884a9387deae0e29d55338c2d2245403300c8ce121fc03221f45ab00c85a9262c0322624b0f00c8b0d0bcc0320bc46a300c86a119dc03219d490300c890117ac03217a48c300c88c1386c0323ce469300c869123ac03223a4e1300c92891d9c0321d9475300c8751290c03229048b300c88b11fac0321fa435300c835137dc0324a148ef00c88ed375c0323c24dcf00ca4b536ec0329174db300c91cd36bc0324714dab)))) (q (q (q (ReplayFast.packedGroup 6 0x634845661981061048b8e05a8c7265f885204f4a37634996611598660188b8e2d8a09e65998d211598660418f763e191063cd83022148c72307841d28cc582654a05262d4a2715e9951288ca620b48799287ce3e64d4a1b8158505268e47e141465f01b996d142c206979416b65998d264684562eb816a2688b82660850a62684de65a860e9aa8fae80b865e0189865268d91a05a9966654861617184de18d450b138816911ec616654416b64d986611e845213e816a626447b64d9966619847a2878a1a289989a13e8a2264684aa223850a041996e43789a1289d93605a9865286cb7e2864a232dfa451287d936619819e65c4a1b214a451268d96a64d996611e84a2646860e2d648b708888b508cc0721ba41bf2689faa08c81bd0b1c2c609da365268dfaa07f82c68df8cee0c282122d08b26268460b18291ad0b1e72e815894e1708a1e7ea8232856827628682c681581ce138885e03e91d5287ca1e9cb84aa11488660484a1f7ea823206fa695286c07203a83ee14c886618647d76ff9afd182c60a1f54a072e48f0527ac60e06b49bf3069ef23339ef9267c90e24c96ed15aca7215a8d15187cd3e37786d1102c3a210240fb03e8ce515aca7a29c89723838ce626787f215a861d267ca725b28f4e0208b9237087921c18bb224f498f170894e076461f33989721808e5d15ac77e1878569182c60a601498b7739c5e64c9d060e388f5261c3160c4a37a17191ae261860b183860a76449870c583128de85c660191ad25bc92224c92e10add82a18282b519dcbde19d495338c8a161e4494b6f39bc632d9bc91b8c34a2888791109c8ce1fc423736786e208d89e67f6a42e109494325a8a6e29d881a0114573617816e624454715c854524fc61e153493726f89de1f948f31538682101865659748d71d58bb62eba1ad22ec66e183a11617148b718385c5167cd2616748b32aa8e322ba481744780f51f5c636171c5c60ba88161f585c5226ca5a97f47d781587d5205c5c60bb881520cc5aa389482b38c85aa2ba47ff20e87fd209ca9a88c48230968af504dcb4e04d45c791f85c5207d11e6a889e50d8c36214c8336165858a1039ea6456a20e348911e8b045c7171881e8158815207c2f6263481b10b811d205c98691f9075203c7a22374807257804d200d11e03a47ff1e888d5014c9f201447fb13089891baca6a1ba436b0da8a55158cb4a158446b11aa775055c4be05547f729788b500fcab6291403700f80351edc46a9c040f31ed80f11fcc7b625447871ed87851e4c7b61e4478b1ed87891fbc7b6305454f20a854d1f9c81a15347e3207854d1dec77a15347df24d854d1f1c7f615347bf1fe854d1dbc76e15347771dd854d1eec7fe15347ab1fb854d1e9c7e6153479f1f8854d1dfc7de15347731dc854d1dac77e15347632fc854d1d2c7f21534727205854d1c5cbfa15346c7201854d1adc80e153468b200854d036c0da1534657286854d191c7aa153461f1e9854d180ca32153447711d8d7517fc1ce51a45c72ff898d04dc30e04d45bf12a8c3a12e405f0178fad0f0c42a19143ab0ea8cde0f0963516ce16a15343a3300854d03bc0ee16c98ee0e89c9516cc38a27a45ab250854d15fdafe98c9bb915cc57261b816e628457305e819268145476eb9aee05899a905dc6b615181760639a05151d86e05a98a1123cdfa0a8444f28183927568cb6757444b1b1899e20c844d10ec43a16c847a1129a79016c822153848e151805a65145471ee87c6650448f208848e153451714586f114ec7ba1f081d9125c072139809e25b81c2325448f78f994a1ef9e350bcc2f236e962511cc88e95143d720883d615344636af9aee68f9a5a6c68db61be85fd035c0d6231445b7dc87c27d3442727299d90fac3ea70a83a272243eb0ee838e74b43d701083d20db846264943d30f49ef10f3c3ce7bc43d36c3846277443cf73384866c343cb1928041060c1820669a150ecc3ee0af436f6c098766c38822395426b09a854d0d8c36214c83360e68c9a0db85610ebc93e153439b10c84a90dad46e19393ed0add96277c818e6ad42530ad82510d2ca3615343431948c410bfc89a1a242bb36891fa19392190adc64a1959715098c38202b42533238652261420b40f9bd507ecd8e09641df0f382ba0ec83ae63941a33d8854d04dc4e60da412f2b48471048c33602b40d3456829d023cc7e227405b78c87c278f404f287a0d6082404b12980ad010c04e01680d201280420589b49010c122023804a034804e010805a30481a2094816212f84c21328b7a6d69b8a6e49ba6828969102cc89202c412306883820af408f034804a016804e0589b61012c0d2012804e010805a30481a213184d238884da0fa85460af8382023845a0e69daa9248b7a828408f0e0812e0488c127299c467098c2a0238dfe9248cfa3e48f9a3e783424078fe23ca82b610985a61879c7e04d87b603286023698f2504dc7629ca8b726fe857e72e40d3068813668084d2) (ReplayFast.packedGroup 6 0xc3801a015804a23e84aa13a83660a7809e0614367012840e0c380ae0d99159077cb2212c410f2d38b45015cb922e18979006c04a04384ba14c8056006a47e286401b00687be1f1804a1b4801a1f187be01281de043804a1a342e73a48af90b3ceae3b19641098c49e055849108ecb9211e42230a0866907ec23a2798d9e07e410f006805616a810d05dc64e17641376d598f20589a4d043c50a0a640e730b8845022c31204d4057012805641f810e006808a11c84b9022c76a39240570438056006877e13184ca039876a1dd808a09840e7039853201584c6130842e0c484d5043c05610a842e039801a1f1877e1ef804a1de876e05d894e04384c60b9410f00687c601287be039805610b842a1de876e05d831225382220ab8ab2101810d088c01a1db894e01287be1f180e6015842e10a877a05d877e13a82e505dc31213284ee13d84fa10182ce2538cae23a8175015c04a088805612a84de12344d70b392d1123c04a152a38a00687be44d422301280e61608532088855a4b44223006877e155410f123810d022ca7e296a33e0a8405701284aa0398056012854a14c894e17883264b4405701284aa1648222012854a073801a1f187be13884d62538cae25c9c5e64c9de66dc9d06015808a2b7459319b80e61608532164a37a0ae4593012854a084850a2e4894e14c866e039801a1df804a85f84b231c8b9219b884603e855a35188e9160c04a12a422318385c619b822229c82828ef8ede012854a574821115fc5c68efa36115ee17e03e40e70398299156c4c6056854a2534263238894d039c0e6006877e09884d213584be155c5560b9894d155c04a152c88e08440e700687c61ef804a0c181ce0ea854a21780e6084454b020a67211c449b05584a9124c40602b447b257a33e3d7446f12e8b92392443799c87910abca7e09e88c9043d012150401b006804a1fc9ce2223888a41f82120c484c6132a64a0a981d62cc401b0068b9222382fa0ab8785038db2e6f88162677401b0068d6a0a6401b012a572084801a10b82da012a5ba1e48b1e1a9401b91f846a14c8f9695c804a11ea05608484be130842a13184ca006913696e8e1a04380e2096401b815a47e3e5846e22f8e1a15f801a236843633c816266b401b2e187561e48b2e0068082164446f0ce87ee11b447b95ca5ba1e2446f15f83aa23a446b01284b9119c9be3068cfe3369f050cfc73a28841eb2cc8699074c646037836623c402b00a81ea0a741b737aa0ea25c40ab1b785c5012c74201280aa18c40c31d88b1102acba202183361e480aa26487ed02acba2021879206d8d6215e804a91f8d1a171833602a8f9621484a6126841281580c22f7938a0b494a1030cf96074833e665803a76c80c211a433f3e5833e03284574e3864e26b433f0cf995d104cbe6033995e665833f185992906dcba2021879295c804b0cd80ae0218ba201287061298992043829a160816b37c86ae37a40bb37c879e279404b0cda47e34685c60128122129849a0a68ba202188fa8728ba202182061e4857623e81ce0c2877e339860a13684ce1e380d202e823a17a9005012c33691f8f961ef80862e888fa012a1c904fc7d226687d904ccd8a15240673628b4e096405f6598a1e017998201980b6129849a65e991a619813e04c995104fce2a18586660cf87b504cc06628780b661984a665e849a6468c2601799826598e2a04189b265b8b6604c8c66214965e15d8fc504cca1e01980b6129997a126991a619810642d90c902dd96601799826348b7601980b665e8e2a04c997e3088cb632f997665c9866018a09e3e28f02319885221a900e42b87c6020901673841332878132137996904cc0b665e805e660996638a806628784ca138991a626860e931a4a502dd8663dc8066287849e64698d201799822dd9866018a09e3dd9106041806628784e21078c2a65f4067659806628298d1019c0b66598c6204c9979017d966017997a01981331249865019c0660a640e71fe8971019c0666468a1e619849a63480620398f863cd813e37e885204c413f0398f863cd80666468a1e12698d26198062017886a04cc13204084c662640e7019991a287849a6349866018805e9339979019c05e104821201780e665b886a01940e7039805e65e99666198b9e309808637e98b68148a25039c57a214806665b8086017997a65998662e78c2628c4067017997a65984666198106019a03e3cb910615e847a9bf405f659805e1608c62646857a654861603985c5017ca1e65998d2017991a282849d017d8d22e399661159866018810604f9952185855606d98b605a83022148c7237e8c1e65b805e108416b3cc8f2e80b910620ba09d04fca1e65998d211598660418a3665d813e31a8c2e30c8c3665f846e13398fa48ea0aa05a446f104996622d996905acd1e041996611597ca2ea923a3eb8fb63538f360c0892265c816a11b8ea2403865d05aca1e659859a156835e1718092183989a136996904fd966)) (q (ReplayFast.packedGroup 6 0x3081d60048532006804a07180f202480120778532006804a0869b4e0899cce2f8891604e8d01024c01213081de030801a01280f6078821a7359b4e70a9c4e2ea80928308fae353835e1749c89089c7ee1b19a45086c1de030801214c801a08687ee1b181da0e39a466d7421b00680c20778226030801a0778e1d078c04a006801214c81d603081de07180f328a83ea07681e203c821a38782270ef839274b421b7339c2a0e99c8907ddbc60599b0d03cc6c69128dda39480f1078d0f27369d627df9aca91283922a38fd67da41c73a2a6be3a2833a1b98aaa91f85ea2b99eb67229d2e38c895232e838e3e587ee2e482fd03dc01214c89a1030e47e03d8012134801a030892e20384be13381d614c81e207785c21e381c5078e4fa070c01a17181c2077c92e074c01a22c41c324c890e335899e19c8545047ccd60b7955503dc012134801a030892e203893224384be133830e0758532012a3be0478b162ca8bba2f2837a074829293e868a1908a7a03d411f00484ce12f84d200680c224b880e24c890e0c381d614c804a04781c20748b8607741d315389ba1808e3289a89560ce887a58641c324b830e01286460c7829215b81bf2e48211047c6360c3809e93e868a1e9a4d60a4822616e9fda190410f7eb9f2e1839dd67748cb677640ef6918949030c04a00484be0848b9213384d20c381d614c801a030810e1e5811e03b85c606e81f693e41bb0158545047c4be13384d20c3809e0de854601581de171410f01282122e4830e00688962218c6a043854601585c63b78636070811e009828222b411f0a48699043c30e02788c693e40f70c389423b78292320811e22b821a17e40c300484d200684be13380c2075804a00484be0848b920c3809e02940ef2e487962578ede8ef829257440c3151805615f40bb7d785c5015c1da27a8245004c01a0128012013805601e847a0c1405791e804a0138012184801a030805602e801201280f62cb837612a83821c180ee027a0360c3810d03dc01a01580120e080ba1c180c2012839a0c38d8a03d809e2c4837e25989e61038c7503dc9de270881d030c01a013801201284720c140bb013801201280c2126801201380ba030a47a0de8382006805606e868a1b880f506ec01a0138056004838202e8b2e01280c20dd80ee2f1837a2f28b3627984aa043cee206e80a503bc04a25a8ee212a40c3012861102ec04e004804a184804a006804e015839a0c380ba043829d02ec4e612a404f01380120e087ee01380120e0801a0158c0a1b184ae012804e03b81ce004838200680562ee8386123824d013c1be0068056012839a12b804e25789661e480c1013c0ee073804a004801a01581be02e81e20ad838637797c20e684ae36284aa10b81d21e49d0a0138185074c01a01581be02e84ae012839a0ad801203b81e207383861d8876e25c81d204342b7006805600481be02e81e2012839a12b8d8a12a842e1c183821b1a44a25782b62c497f6205911e2048bb10adcb2e1d541e3012839a12b84aa10b87060e0801a2ee84ea2c4818602786c6912804603d81e2355a06902ec1be00680561c18012012839a90f87960be895e1d882b60c38d8a2c48d560c3838201297be02e840e16842b706f801a015879690f80ee073801201297c20e18dda377861e742840e201818506fc0ee07380120e0801a015804a007807a020847a123838606f824d03bc01a012834e03b808211b8a2a6b281bf377859503bc01a01581be03b847e0be40ef1e7834e28a804a0e6801a01580120e082b63628aca1d88b1225989e61b181be12a842e10a8de61688c7603b96b21bc8e1a3369c690d3c01a00481be0e087ee1ee88210adc31212a41bf12ba66a00483821fb801a01580120e081be1b1848e0068056254804a0e69a2627541bf012839a2d3a66a01e84ba123a3561fb877500acb4e2f3810d004c36600a8512006801201591ba146842e06f80ad0a7c33a0968a3d06fc04a101807a02588fa03440a723e829d004c1be0d9802a144842e3c8851a46e804a0e6801299c801a1b189e21e78056135804a12e85c60d38082979a1ae05780a60ad9fda3a184ee1d8896291e91fd13bc04a006825a0ce959e0ff88e90d3c01a278805613585ee3d7889a234815e83582b73628b4e34ea3da096833a0ad401301281be0d9802a3c885c6144842e146801a015a672912879200480822768bb61d5a17e3a1892e3ff834e386917a78a44d726d87ba00489820a640131e1879286b801205741bf0d9802a14681be0a642b734882b500ac36600a81d3012839a123804a12a8312006805601ea44a1e487962c2868a22c897a01e80560738a3e01989721ba8ad23988fc100ac48e01e8ab2012840e00680560e684ae12a802a13c8046135a43e0be81d202b44d712b801a01584d643c806639444d7028809a0068056073876e12ba1a224b8a6a08290c2339448f01284aa00684f20614367012801a0d9847b01e847312a84ea0614367) (ReplayFast.packedGroup 6 0x13d884a55c85ce1f540a701d829a01ca5ea02587f220e87b22388c8a2ada3ca005a72e00688aa31181ce239852234290f6428817a72685c6073864e24a80d501dcab6005801a1fc883a22a8c46073a72e8f2829a17180a600080b64939676129849e05e813619380762f482060bc8a9a88d80d722982d20da40b70298ab6005a5b60a687f207388ce02d89869899159029c01621780a610980fa02dc4da02b833608540a71fc897221780a632b80f9029cab6005801a1fc883a22a924e12798de25ca3ca171a2fe09ea5b631b8e6e992a21a96e81ea2cf87ae14c875610482b901dc85203881622f68be62b1816d005e2fe005807602981ce11284ba1148ab612b8a7e2a0827e0a095aa3d28c3e0ab80fa19e811225c87f239a96321f18df1029c01601d84ba2ad85aa8bf8a7e56a8f4a2e8843501dcab600580a60738aca01d84aa14da2fe2a0872901de47e81584ae31886be25f827e0a080d601d981203440a72ad801612b80a6815a47e442a3ca035827e1ac8266293897e60440a700580a691f89722ad801602d84aa14d812e1ac40b712b86be318897e09f827a3ee829a02d8345029d3362e580a504ac65205e40d701085c60f286521e682d2106401700583b202cc04234685c6194a2fe09d8179005c0b2224a3ca03580b2815812a28aa66a2b280163d58fde171887e363817a194814201040d700580b222481ce1a7897203582761bb82c60a840d700580b23f781ce1a789723d5812e03582be0a6828a010826601c80de02587f232b8149035c5c60af886203580420f2865209482e21e6412b00580b2064813a3d5812e04a41930738ce61a7413b096833a1a7412b91fa056005812a1a7813a2888ed28c3413b3b18eb6338890104ac5c602ca0562b280163d58eba3f7854a2b8817a194804209980a207e9ea6956a61902cc212005c4ca02c8e8a07385aa815801618e802742f8339005e47e171812a3f48026005a5ea01083ca1948a2104ae47e045812a1928a2104add323758041045cc5a0f740b334680b204a8dce13084ca045813a2ad85aa815a66a217a31a3a189c6366912210f8b1a8f8827219d962d045cab63468eaa02c812a12f84c20c48972096a05606488aa09ca2fe0a68e1a045808208041933638d823749ea504ac12a1ac866104ac12a198417b91f833d04ac17a2ad84be13284c60af838222388821bd8b56064812a0699f1e6ea9cbe0cb9d51069caba121980e18b8589064c3826cf9a666859b0a62f9a4d05ed80a61184865fb416f62187c26c241637738c4a64c414b1f7a64a231a5e9050d11e099413b21780f9047c8a244987e1043c04a38e410b3fe8a061a041071b0858d03dc442318843903cc4e21ff40c311a88a1023cab602340b76049159029c6f6154409b259905a1d88d3e2c4402b2ad8c6a20f401388e85c5001c0120758006131802a026863201280a606f8791029c01a1c3409b00a81d6006809a1c38789026c1d200ac006026892e248893200a87721708d2a0568e9900ac09a00181d600a85c225b879605282ae868402b03c801a004809a24b890e24c81ce00184c613680c20758532012876e084a31e31a862658692fa2c280a600a897202d83aa55581420d640a723e81ce01289de27386461e98b3202983aa15a8a8503cc0f2004809a24b86c600184c613684b217180fa0738002069993218399b103cc09a24b879e0068a7a2a088d28bf85c1026c09a004800613184da00682da17180f22e48b8604340f3026801200184da0a681ce0248ce65a082062a0a2fe8cf409b0738972024c01200184c6136801a7bf9f7e7cd8e827779fa23ec8ff63038659001c09203c8006073801a25c9bd60599b1d001c012024809a14c92d20068012024809a03c800603081d614c804a91f8f9603a868a1b1802e07d844e2f88b9255c88fa36186ea0a940f30268092006892e2438932203811d02dc93224382de335409b004853207580067fa809a08780e9001c0c2006804a02d80f607680f205c9b5e6d39bce6f29b6a0e3800503cc01a03d80f22e18092004831210c84c2073885e47589d625c40f702d8092006892e248890e24c880e642979902dc092030801214c801a01280f624b890e24c880e58680b603f819267b838e67c40ff622988e0e2989902dc16e05e8a0e02d40f70308012127801a01281da0e781ae04e83ea03f40f302480c20048532006804a03c849e03d81da23f839e06b813a03fc62a042810668240f724b890e24c880e1b4961903cc092030801214c801a012872e03c80f6243893258640f700680ed03cc1d600688de203a60203f89b61ec878a0be8b262e68e7d024c01a13f801a1a581de2b280c20048532006804a024851e12780f203d859e076813a0e383b504edb5e0589a5903dc44e6f181662b340f30308092147842a004849e10b81de0758532006a47e03c80f67cb85463e586c503dc5c60c4867223a82c23678c7696840f300485321174093004853226881de))) (q (q (ReplayFast.packedGroup 6 0x18800209e80d6005892e1fb81da37781ee037408b00587fe84a8b7e235406300f8532003403f0038ab603582be0fe83ca010803e91f81f620a804f0059a6900fc00e0af83fa01080d60f2800209e8016339820237783a25fa859607c81f5000c0d6013803e24c80620808001018c00e09e8062013803e24c890e24b81ce134808a1d38532005961a1388625022c0160fe80961b180a603a8072452406300f892e243893201380d600587fe33586fe5e9403f01381ce003827a03580167bf9eba736803e6f5808a018838a75884be1338e81022c0160af83fa691406300588526c78062040832100fc01609e9cda21484d2758838a00f9b1e0c88f863cd83021319ddd00fc4c60d5400f00f800e013c0169eb400f003803e00581ce12b804e022931a0258265022c52e14a81ce24c81aa0678cda36a98866cf83f6388404f0738016792819a6aa400f00f80d6005800e01381ce5f4871e00594d9013c0160308b7e2ad88329af892e8f88bae00196ca0228209003c0169eb852600581ce0039e4a24c820100fc03e0a0804e2ad80be04a892e20a412b16d8526005812902fc28201385b600f852600580be04ac4466df8f1205c800902fc03e01380d60058932080850100fcdce3d582822df804e1fd82962ad80d60058faa00f827602f862624b80f502fc15e025812a010404f005804e12a804a023404f02f80162ad8c7e227804e13e818502fc0162ad8c7e227875a0a08c463a28bd202f86c624b813e40d90ea3418c8a001428300580c209fc0d6005845204e8ed509ec0160fc82be0434273005a015094c01601284a2228424f38c87e5091c64620241c318181c1088c22217142331818361089c496171421f0f085c5086c3c617142171818515080c60609441f7181841907ac2aa17141e35d985c5075c48a17141d30a385c5071d6be17141bf18188c1069c6061a441971818e11064e7aa171418b54f85c505fe3ca171416f1819ea5059e50217141638de85c5055c4b2171414b0b685c5050e512171413b1818ea904dcb22171413338585c502dc28217140771b685c5017c6d6171402f18186f1007c02e019911d005c01e16aa47e0178f96005801a14c84ae41780762b8a2fe9e1829a31b806608c4077005801e16aa47e0178f9614c905e12b8ab602d807612e84aa31ba12628a885e242833904bc3363e540b7005801e16aa47e0178f9614c893a81580b603fc6ca065817e68540e3210827e20640b7025a18a97a405f007a47e81585aa005807602d80fe038812e01780ca044d33a0b789ad017ce2291fa056214805e04498f26218afe64c84f2131842a23a982904bce2291f80ce01790be1fb833a9a4405f99a8aae17a805d048c1223b18ed258e41232c08eb62c141130b382e62c04103040a77903fc01e815893a2b28ab6005801a2b8a2fe9e1a5b629d8c6e31a80da038c0b600780ae005801a9e1849e2ada3ca171807691f85aa21498de03780e2044812203f816661540ff03f806d048c16661c4113059985d03fcf863cd8f7644198de214860e0c0a0c244d84de62040e362498a662298520c0a35201b40df03280ce11540b7005807602d853241884ea0ff40db057837200b806502dc532493408b8f88f8e0ce4077005801a01d401f005801a00780779e184a6048401f00580b60848c6a31b84aa022829a00780761f781ce2ada72e8bf885e96d80da03786b601c86ea0198871037c0761f7808a02d84aa005a72e2178ab696d80da0848c6a31ba47e00781ce18f897204c85329698542294818a05980fd036c1ce0578e22136809603e863d02dc01e01d8016006a7862fd849e02b809e05583fd027c0de099408b0228016006a78631a8c6e8bf831a0a6801e01d87de12a80da02d86b6099809602782321478bbe8ffa49502dc31a12a80da005801a01d8ab68f285c6214811202d80e1044c31a12a80da005801a2178076214897203e84e2637913622e80b664881726d940db005801a9e18c6a31b80d9022c01610c831a0a6801e01d81ce00688528bfa78631b849e02b838223d811225c8ce604c808a18083a208c8491044de3a0659b09038c1ce7c985f21839dcd036c01691fa2fe0a685320078076073801a13680da0389bc20599b09038c4ce3398132180823240185420ee838a64040db005807621480b72dea28d007e47e005802e007831202d906203a40b70c283120c3831691f80760738016006885202d80da000898a0ea8d1a1719c8218588f67a040db0c2830e339840a187916d02dc0b63398dde34f40b701d830a0c48b4a0c38b261f781ce005801a2148002261898a03684b6171906602d40db07380022d09fb602d80d734685c502dc30e0c59c821859d266589ab64829e89029c0da16188c501de47e01d87f220e829a01ca5ea1ec809623880a632b8971029c0760a6807297a80961fc883a1ec88e202781ca2ada3ca171801696da72e3e5801a22a8c6e31181ce029817a38182060cd82f212aa146) (ReplayFast.packedGroup 6 0x339ece7dea1a604a8c9e0078a56290824a857a5621cd40cf003873e3658ce6036a1a632780ce3509f82047a5ba054866e26587360cca47e29040db041800e09d8ad63399eba00681022ac80da06341031cf8ce632780ce3509ed5030c0323158ce6010871a00e849e0a6a5ba91f81e60ba8102465814e27d403b7b3871200e40330b880c20688a9e24680324cc909e43b9096339819e07a41a30308a9e24680324cc90964098c563819bee8818e2e3508d2e09d8d3e4cc909e43b8e9686881a214c8336672840e43541a32ce86a218840c32a7891a00c9332425902631581a23819bee38b8d2e0d48ab208180c1068ca9e24680324cc909e43b909a42a9096409909262a8a02339819e0bd8a9e36b8db2052878221b8b6e3c3419f315810626a968636d9ecd00cc2f600c40870b88085066c9f2315875e2098e0605f400b0b48085000c8020028002613418f8f38aa204a8655061c10612e40db2e380ce25780d904ec12a04e418342f81cd05ccb8e02c41632aa817d04ec11e00687a206841371e8811d000c00208e412f000822104ac00273841230008685047c0022534113000898d043c002392410b0008565041c002219410300085fd03fc0021d940f7000875103cc0021fa40ef00097cd038c0020ac40df0008905036c00234540d70009959034c0028d540cf000a63d030c00281940bf000a43d02ec00291440b30008c71029c00235c40a30009439027c0025e8409b0009435021c00235940830008d5101fc00234c40670008d29016c00230140570008af1013c002510404b0009351011c002552404300088661b3403f456829900dc0720a6402b3229791007c34a833401707280b9004c1b21e6400f22980020738d2a06c873d002cf9603a86461f9400300580463d080120008016003804a043801e24b802a002805a063836d00ac01e003801204b401f003a72e0118016004804a452807e2288c6e5b28aa6172948256b908a094810e0c2802a2b2800209a8e321a08936019801e03680560f6803615d850e085821d003c00e0048046010807a005803e00184ca0308c6e25498ad010c03e0048002005804200188a21a0849e24b804e01684721aa852e10189ad010c01638884ca061403f0118012000801608484aa31b809a24b803e38c809e1a0893e0018086010a4961519c1222e8081027c04624b8e32004853207780570158016004804600a8aca028409b00484aa14c80560848c6e005804600a8aca0268f9638c809e028c5ca02f9149027c0463e58e320158016004802a2b2807a03a8f56007409b004821231b84aa0118002005809e1a08e32021804224f81ba0268155027c016076801212a85329cb804e0338111015c0462a9800200588329af892e3e5804e07680ce04885d64e24047004801607380462ad805631f80d6227804a0218e2203f81821328e827bf4087004800601284de13d84a9011c04602180570048006003404725c8ce63618dce004800200580a20278ab60a6814a31fa2fe3b5889e29d804a3888046704854609888ba015808306b8571011c082004804a000804614c83e5028c01200580065b28e85027cce625c858632a8ca20008b5206d40473e5868a200403700d8722011409b0588135021ce6e25c4043138800500fc01603c8625004c03e00480423f782be02780b1010c03e0af80b20fb8002005861a58b8212132825d004c03e0af8002005892e02683ee00484c61328c6203b401300f80a22f782be02683ee010892e00080161ae83d62e580861e48012264864a0d040a324b800200583d200f82be02683ee24b800200584c66919bc5026c92e00080160f3892e005a41e00f82be005809a14e83e22f6892e0e084c613280a272a9d426e698be7be40a300f82be005809a14e83e21d68bde24b803e13084c60af838200588a22ae84621219b4e7229c2a730a48a16986fa80c409b24b809a028803e13280020059ee61209fad028c92e0268016028848218640a30059cca1219b01026c016907408f0b488a5022c2e20bb8745018c2ee298403f1498002005827e03d803e12a85ae25f8cca041846500fc01609f80f624c892e2438ab60008c621bd8c3a2e4810a3fc908a5b2914a20e813a089807200f861210080a2093961900fcab612b80d1003c0160234003005800e0008dce00f802a01883fa022809a1b180a617288a24528b7e02fc07200780e9026c3fa2ad8f961fb8dde404a44a09ca2fd022c72623b8f95018c0160e5801600f802a0008dce003806202f81023788716026808a138a72e189800642280d9022c00200f806200380be0408dde34f801600a87621c58b12378827a2ad80d6038808a0378596456856219187e200181c239b9fb5037c00200f806200380be0408dde09e80de16541030058ce60ca914e38c811e2e18f1600140df0008dde34f801600f802a02f87161d88b120268dda378800e01881da0388dce09e8e9607c915a15886469bd8de60fa850502fc00e)) (q (ReplayFast.packedGroup 6 0x8e05600280023b1852e322a1b643990266fb81e2003897200280023b18c5600ea71e02e401300280022488ec60108c567bf9f7a19380d606480127dfa4960628a7a0744013000800a3b18922010852e7928c567de9b1e04984a6736849e7779efe1938c8a30a84223eba02e01b80927d3400391f800a008802a00c85320738922148804a00480260138c562a7804628b8a5626ba69a180800200d805a02286ee0b1a17e15e87fa13881b900dc02a0118a56009803628b400300a8046295802628b800200dc11e0c98089000c00a00a804e01180123158a5607380221488a9e00c853226ba69a18080520098a2e3618ad2248803600040530028a560098a2e31581ce248802214880122f480e202f8d1201690f637790a26f4a44e3294047002804e315802200a803214c89220048026011811e0bb873636a8ad236180c601782d2044860222986ee014874a08d807e1778731014c00a00a82ee01380460b488a600987361bb82c6004811e008803214c8daa031805e18081123618ad23158922000807a85f893657080fa13882c9011c02a00982ee01183261cd404f00a804d00cc04a00c804d00ac022009801299a89262aaa5b600a878208aa6ce07f90d500ac026004a66a0b48a2d008c0ae0128012014a66a00a8c8e00c833601580123578b1e0148d860128186103816e3a586e600840570cd810d00ac02a01486ee02340530028026014804a004891e3158e0600c80561cd897224680627de801a7d88992331855e1d78d2e1808dea37b87623608475018c0ae015897201280262478032004a71e02c83360e640570128026247803200490be009801228a8aca24980ae012801208c83363578d5a377a5fa16f8b11014c0123a28181012c04a052829a004804a99a8d86041813202d805601d816612e404b01280260588735012c0260a6805207c8049014c29a00a80aa0b1402b0a681f20224013002a47e028801201a8ada06c82d22404013002802a00481ce0038799004c00a073800e00480260c9891d013c062323404b0bb8a2d00ae056002891691f8746004879a99c804e1f28049004c02601a8ada021808200480a20268052029879a03c809e00aa672213402b0028a9e20d8abe2aa895a350802a381a14638b81ca420913100ac00a04c815604b89d227289c62708029029c00a028805201a8ada2aa96c206c40a3021a47e0284013021a47e0048052028c9160b48a89014c00a01a8e322858086014879a1f2884d014c00a01a8ada021809a38c8a1691f81b24108902317820e08b8cba014409b0028c924108ce9004c09a004409f02189163ad8799004c06a2b68026021808201d800a0048c56021806a2b6a47e03d8026020809e2458cea1b9887635e853e02885e62f585320cd8012021806a2b6a47e03d8aaa0378ebe01340a30028a122488be217d852a372409f021806a2b6a47e0b480f5004c00a021806a2b68012310409b8a18069021e05601a40830ce80fd01ac00a073800e323800a073800e01a82ee020a76e298408300281ce0038026247407f2b49eb260d80d22798b922df8935019c12a04d405b00280ee85d402700280660168e42009892291fa672329807e29582e29138746424827662a98b2065407f815800a2aa8ada91f805a99c8ca639080260198e0a06980f628a8a6201f819a2b08d2e40c91520658e4e44b89a62f48855019e47e002805a3908026298806638080821d1808628e9102454915e26490a23298ac201fa12e295407f0168a62012807e33d4067071a056019408735f8219020c00a0038ada815a47e03d406b00281ce0204067002805a2988a563918cf5017c00a24883823e581d9016c066815806695b800a01a8e022a78c563908026021805a0198ad601782ee36587323f9915245589924098f523278e2e88189fa2b08d2e180823236aa58a095405f017808f0b18299021c00a3908026369800e01ac2ee32340670028e420098066369825a01a8083003811901ac00a2aa82d28f7a1261e6884e1f28e31009ce8a00981cd019c06601a807e0b48ce901fd146002406b090833d019c2d2245800a1e6804601280ca2448a2a2aa8992213875e0668ac234b903245487ce04f89a62f4a1ba44b81be05f405b002800e310404f0b4884d012c3ae22c40470bb808d002c0460028059011c00a01182f60274047815800a01182d6002a47e013400b00282ea019a47e028a05601240670bd8009012c00a0b78049015c13207587fa05040330418115002c03291f8056815800900cc06601a808600c406b019803289b80662a481ce24c80824cc90967f48a020268d4225d875a07c909e43b909a339806a01f89fe2f7812a975823e116407f07c85b101ac1ce0198932913909e43b909a40d90aa4259fd227b8a9201f80a614a80c201580860209fd63508be219f89762fa930236f8c2201a8c4e35b40878368085030c2ee01940330bb8055007c0e69c780b1003c0323398c56030800e1cf8922) (ReplayFast.packedGroup 4 0x12781260058019007c52e785401b003801a76b400700080420018b9202e401b000800a3b18042105841e6fb8c1e30a914204290ee148a1b5005c0020108fae80b852e78584a601b9ca9003c01e0048aaa05f800a000801214b8e320eb8016010801a193907a2f480261ea910a000800a6fb9132381864e0048aaa849804296da47e14b8aca0038a9e09b8a760a6807200a849e14ca4fa20080ea0d6851e39a81fa00b402b0029e12609982e2169a91009c0122aaa5b638c800e091815e637401f000800a010801a3b18c56009802a008864e007402b91f800e00082de2f040279568011005c002010801a03580120038c8a02e8c2e2e38aa2009801600aa47e8cb800a0008ec614ba1b6439902643898aa9a1870221b402b32b8121009c00a0008c8a0048ec601083ae14ba1b632c814a33090e5005c00a0008c8a0048ec614ba1b64399fd240982866fb8015008c162004401f9628945004c00200382f60b782ea292400f000804207a800a0008ec6815800e0088972004811e0198176056801d008c0020028ec6815800e008892214b8042078864e05d907a2f48026019812a047813a051860205a81722d080e6025803d009c00a00089227a3870a1bb9ed9))))) (q (ReplayFast.packedGroup 1 0x182f65a5400700289220028002001817600840070008042001864e00380122aa814a37d4007000800e0078002002800e6b680067b98042) (ReplayFast.packedGroup 0 0x6815a47e00040070018179000c002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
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
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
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
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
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
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  intro h8 h16 h56 h70 h78 h87 h90 h92 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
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
  have good : Claims4 f s29726 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 30 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1037 u92 92),(zp true [11,31,37] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1878,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1878,Z1878⟩,⟨Z2674,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 57 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1192 87),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2056 8),(zp false [3,18,33] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2860 56),(zp false [18,20,53] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [19,31] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1437 u26 26),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [38,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u16 Z1628 16),(zp true [28,31,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3318,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1095,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1095,Z1095⟩,⟨bk109.1.1.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 61 3 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [14,37,47] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2086,(zp false [3,23,33] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2958,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z565,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z565,Z565⟩,⟨(R Z1516 u94 94),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3211,(zp false [23,39,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z926 90),(zp true [11,14,26] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp true [31,38,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3393,(zp false [30,53,57] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1111,(zp true [14,19,21] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1972,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,⟨(R Z2785 u126 126),(zp false [17,24,63] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [11,31] [32] 0 1 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1353 90),(zp true [14,59,62] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2196,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2196,Z2196⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,23,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [28,59] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,(zp true [21,31,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3262,(zp false [24,33,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z989,(zp true [11,19,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1774,(zp true [35,47,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3493,(zp false [39,57,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(zb 51 3 (by decide)),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1176 87),(zp true [14,21,38] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,(zp false [3,9,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2844 56),(zp false [17,30,39] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1408 u92 92),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3074,(zp false [20,30,53] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R Z773 u80 80),(zp true [35,41] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1607 87),(zp true [21,59,62] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [5,27,51] [] 0 0 (by decide)) u70 70) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u56 Z3278 56),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z1005,(zp true [11,26,31] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1853,(zp false [3,18] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,33,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1042,(zp true [11,31,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1882,(zp false [18,23] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2678,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 59 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1196 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2061 56),(zp false [3,18,54] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2866 56),(zp false [18,23,30] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1469,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1469,Z1469⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [41,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u16 Z1637 16),(zp true [28,47,59] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2505 49),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1099,(zp true [11,38,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1943,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨(R u56 Z2747 56),(zp false [17,20,51] [] 0 0 (by decide)),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z344,(zb 62 1 (by decide)),Z344,Z344⟩,⟨(R Z1278 u26 26),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2972 u26 26),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1528,(zp true [21,26,38] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u70 70) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3235,(zp false [23,51,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R Z958 u23 23),(zp true [11,14,37] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u113 Z2521 113),(zp false [6,17,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(zp false [33,51,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1115,(zp true [14,19,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1983,(zp false [3,6,20] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u56 Z2792 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u8 Z366 8),(zp true [11,41] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [19,21,31] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2204,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨bk107.2.2.2.1.1,(zp false [20,24,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,37] [16] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1588,(zp true [21,37,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u56 Z3266 56),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z993,(zp true [11,19,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1781,(zp true [35,59,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3500,(zp false [51,54,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,(zb 53 4 (by decide)),Z165,Z165⟩,⟨(R u87 Z1180 87),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2043,Z2043⟩,⟨(R u56 Z2848 56),(zp false [17,39,53] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,31] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,(zp true [19,28,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,51,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3079,(zp false [20,39,51] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1611,(zp true [26,28,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u56 Z3282 56),(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z1009,(zp true [11,26,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1860,(zp false [3,39] [46] 0 1 (by decide)),Z1860,Z1860⟩,⟨Z2628,(zp false [6,39,57] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1067,(zp true [11,35,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1886,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1886,Z1886⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z250 8),(zb 59 3 (by decide)),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1201,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨(R u56 (R u8 Z2065 8) 56),(zp false [3,20,33] [] 0 0 (by decide)),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,24,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,28] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1492,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1492,Z1492⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3153 u126 126),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u16 Z1642 16),(zp true [31,35,47] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3337,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1103,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1103,Z1103⟩,⟨Z1956,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨Z2754,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),(zb 62 5 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1284 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,24,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2988 90),(zp false [18,39,63] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [26,59] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [21,28,37] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3241,(zp false [23,53,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R u87 Z967 87),(zp true [11,14,59] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1754,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3462,(zp false [33,53,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 47 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1128,(zp true [14,19,59] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R Z1992 u70 70),(zp false [3,6,30] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u87 Z2828 87),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1362,(zp true [19,21,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3047,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [31,47] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1599,(zp true [21,38,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3270,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),Z3270,Z3270⟩⟩,⟨⟨Z997,(zp true [11,21,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 55 0 (by decide)),Z182,Z182⟩,⟨(R u87 Z1184 87),(zp true [14,26,41] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,(zp false [3,17,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2852 56),(zp false [17,51,54] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z489,(zp true [14,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1422,(zp true [19,31,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,53,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3095,(zp false [20,51,53] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [37,47] [16] 1 0 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u87 Z1615 87),(zp true [26,31,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2478,Z2478⟩,⟨Z3297,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨Z1021,(zp true [11,26,62] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1866,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1866,Z1866⟩,⟨(R u56 Z2646 56),(zp false [6,51,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z1072 87),(zp true [11,35,62] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 61 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1228 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u56 (R u8 Z2069 8) 56),(zp false [3,20,63] [] 0 0 (by decide)),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨Z2947,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2947,Z2947⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,47] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1510,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1510,Z1510⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3180,(zp false [23,33,39] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R Z908 u26 26),(zp true [59,62] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1673 u92 92) u94 94),(zp true [31,37,59] [] 0 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3375,(zp false [30,39,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1107,(zp true [11,47,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1965,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1965,Z1965⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [17,23,51] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [11,19] [32] 0 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1306,(zp true [14,47,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2175,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1573,(zp true [21,31,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3255,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z979 87),(zp true [11,19,26] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1769,(zp true [35,37,47] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,20,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3467,(zp false [39,51,63] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [14,21,28] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1996,(zp false [3,9,20] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2834 u120 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),(zp true [14,21] [16] 1 0 (by decide)),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1397,(zp true [19,21,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,30,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3065,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩,⟨⟨Z724,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z724,Z724⟩,⟨(R u87 Z1603 87),(zp true [21,47,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3274,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3274,Z3274⟩⟩,⟨⟨Z1001,(zp true [11,21,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨bk107.1.1.2.2.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(m.conC 9 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1188 87),(zp true [14,26,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2052 56),(zp false [3,17,63] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2856 56),(zp false [17,53,57] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,(zp true [19,31,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3102 u92 92),(zp false [23,24,63] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [37,62] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1621,(zp true [26,41,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R Z2485 u80 80),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R (R Z3312 u120 120) u126 126),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨Z1028,(zp true [11,28,59] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1873,(zp false [6,54] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨Z2662,(zp false [6,57,63] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1038,(zp true [11,31,38] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1879,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R Z2675 u120 120),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 57 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u87 Z1193 87),(zp true [14,28,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2057 56),(zp false [3,18,39] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2861 56),(zp false [18,20,63] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [19,31] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1466,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1630,(zp true [28,35,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3319,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(zp true [11,37,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z341,(zb 61 4 (by decide)),Z341,Z341⟩,⟨Z1254,(zp true [14,37,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2096 u120 120),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2963,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z576 16),(zp true [26,28] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1517 u94 94),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3220,(zp false [23,39,54] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z927 90),(zp true [11,14,28] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1678,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1678,Z1678⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,9,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3412,(zp false [33,39,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1112,(zp true [14,19,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1975,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [11,35] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2201,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,⟨bk107.2.2.2.2.1.2,(zp false [20,23,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1582,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(zp false [24,39,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z990,(zp true [11,19,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1778,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,23,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3495,(zp false [51,53,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 51 5 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1177 87),(zp true [14,21,41] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,(zp false [3,17,18] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2845 56),(zp false [17,30,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z455,(zp true [14,31] [16] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1409 u92 92),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3075,(zp false [20,30,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R Z774 u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u56 Z3279 56),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z1006,(zp true [11,26,35] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1856,(zp false [3,23] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 11 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1063 u23 23),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1883,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1883,Z1883⟩,⟨(R Z2679 u120 120),(zp false [9,51,63] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1197 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2062 8),(zp false [3,18,63] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2893,(zp false [18,23,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [19,59] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1471,(zp true [19,37,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1638,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1638,Z1638⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3326,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1100,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨Z1949,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1949,Z1949⟩,⟨(R u56 Z2748 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u87 Z345 87),(zb 62 2 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1279 u26 26),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R Z2101 u72 72) u120 120),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2975,(zp false [18,39,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z589,(zp true [26,38] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1534,(zp true [21,26,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3236,(zp false [23,51,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R Z959 u23 23),(zp true [11,14,38] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2522,(zp false [6,17,63] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3437,(zp false [33,51,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1121,(zp true [14,19,38] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1986,(zp false [3,6,23] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2795 56),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(zp true [11,47] [16] 1 0 (by decide)),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [19,21,35] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2206,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1591,(zp true [21,37,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3267,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z3267,Z3267⟩⟩,⟨⟨Z994,(zp true [11,21,26] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1782,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3501,(zp false [51,54,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,(zb 53 5 (by decide)),Z175,Z175⟩,⟨(R u87 Z1181 87),(zp true [14,21,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R u56 Z2849 56),(zp false [17,39,54] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,(zp true [19,28,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3080,(zp false [20,39,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z783 16),(zp true [37,38] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u87 Z1612 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3283,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3283,Z3283⟩⟩,⟨⟨Z1016,(zp true [11,26,47] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1862,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1862,Z1862⟩,⟨(R u56 Z2634 56),(zp false [6,39,63] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1068 u23 23),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z251 8),(zb 59 4 (by decide)),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(zp true [14,31,62] [] 0 0 (by decide)),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 Z2066 56),(zp false [3,20,39] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,24,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [21,31] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1506,(zp true [19,41,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3171,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1647,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1647,Z1647⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3339,(zp false [30,33,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1104,(zp true [11,41,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1959,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u70 70) u92 92),Z1959,Z1959⟩,⟨Z2759,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zp true [59] [16,32] 0 1 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u90 Z1286 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2993 u126 126),(zp false [18,51,53] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [21,28,38] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3242,(zp false [23,54,63] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨(R u87 Z968 87),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1755,(zp true [31,59,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.2.1,(zp false [6,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3463,(zp false [33,57,63] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 10 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1134,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨(R Z1993 u70 70),(zp false [3,6,33] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2830,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1365,(zp true [19,21,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3052,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [31,47] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),(zp true [21,41,47] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3271,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩,⟨⟨Z998,(zp true [11,21,37] [] 0 0 (by decide)),Z998,Z998⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 55 1 (by decide)),Z187,Z187⟩,⟨(R u87 Z1185 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(zp false [3,17,51] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u56 Z2853 56),(zp false [17,51,57] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,47] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,(zp true [19,31,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(zp false [3,54,63] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3099,(zp false [20,51,63] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z787 16),(zp true [37,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u87 Z1616 87),(zp true [26,35,47] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2482,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2482,Z2482⟩,⟨Z3300,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩,⟨⟨Z1022,(zp true [11,28,31] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1867,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z1867,Z1867⟩,⟨(R u56 Z2647 56),(zp false [6,53,54] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z1082 87),(zp true [11,37,41] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk45.1.1.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z300,(zb 61 1 (by decide)),Z300,Z300⟩,⟨(R u87 Z1229 87),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2076,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2076,Z2076⟩,⟨Z2949,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1513 u94 94),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3181,(zp false [23,33,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u90 Z920 90),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3378,(zp false [30,39,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1108,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1108,Z1108⟩,⟨Z1966,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1966,Z1966⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [17,23,53] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),(zp true [11,26] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1341 90),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2176,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2176,Z2176⟩,⟨bk43.2.2.2.1.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,38] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1575,(zp true [21,31,37] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3258,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u87 Z980 87),(zp true [11,19,31] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1770,(zp true [35,37,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3488,(zp false [39,53,54] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [14,21,31] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2006,Z2006⟩,⟨(R u56 Z2841 56),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,21] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1400,(zp true [19,26,31] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3067,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,62] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1604,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u56 Z3275 56),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z1002,(zp true [11,21,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1837,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z191,(zb 55 4 (by decide)),Z191,Z191⟩,⟨(R u87 Z1189 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2053 8),(zp false [3,18,23] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2857 56),(zp false [17,53,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,62] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,(zp true [19,35,37] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3103 u92 92),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1625,(zp true [26,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2486 u80 80),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z1031,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1031,Z1031⟩,⟨Z1875,(zp false [17,18] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2663,(zp false [9,17,20] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 31 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z1039 u92 92),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1880,(zp false [17,63] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2676 u120 120),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 57 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1194 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2058 8),(zp false [3,18,51] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2864 56),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [19,35] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1467,(zp true [19,35,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1631 16),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3320,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,(zb 37 3 (by decide)),Z35,Z35⟩,⟨Z1097,(zp true [11,38,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2736 56),(zp false [17,20,30] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u87 Z342 87),(zb 62 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1275 u26 26),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R Z2098 u72 72) u120 120),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R Z2968 u26 26),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [26,31] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1521,(zp true [21,26,31] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3232,(zp false [23,39,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z932,(zp true [11,14,31] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [31,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3413,(zp false [33,39,54] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1113,(zp true [14,19,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1980,(zp false [3,6,17] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2787,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zp true [11,37] [32] 0 1 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [19,21,26] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2202,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1584,(zp true [21,31,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3264,(zp false [24,54,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z991,(zp true [11,19,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1779,(zp true [35,47,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3496,(zp false [51,53,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 53 0 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1178 87),(zp true [14,21,47] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,(zp false [3,17,20] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2846 56),(zp false [17,33,39] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,(zp true [14,31] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R Z1410 u92 92),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3077,(zp false [20,33,39] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R Z775 u80 80),(zp true [35,59] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1609 87),(zp true [26,28,31] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [5,27,57] [] 0 0 (by decide)) u70 70) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3280,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3280,Z3280⟩⟩,⟨⟨Z1007,(zp true [11,26,37] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1858,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1064 u23 23),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,(zp false [20,23] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R Z2680 u120 120),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1199 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2063 56),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk49.2.2.2.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1472,(zp true [19,38,47] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z883,(zp true [41,62] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u16 Z1639 16),(zp true [28,47,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3328,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1101,(zp true [11,41,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1950,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1950,Z1950⟩,⟨(R u56 Z2749 56),(zp false [17,20,54] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u87 Z346 87),(zb 62 3 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1281 90),(zp true [14,38,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2976 90),(zp false [18,39,53] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z593,(zp true [26,41] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [21,26,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3237,(zp false [23,53,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z960,(zp true [11,14,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1731,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3439,(zp false [33,51,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1122,(zp true [14,19,41] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1990,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z1990,Z1990⟩,⟨(R Z2813 u23 23),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zp true [11,47] [32] 0 1 (by decide)),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1360,(zp true [19,21,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(zp true [31,38] [32] 0 1 (by decide)),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1593 u23 23),(zp true [21,37,59] [] 0 0 (by decide)),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3268,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z995,(zp true [11,21,28] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1784,(zp true [37,38,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3503,(zp false [51,57,63] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,(m.conC 3 (by decide)),Z176,Z176⟩,⟨(R u87 Z1182 87),(zp true [14,26,28] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,(zp false [3,17,30] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2850 56),(zp false [17,39,63] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,37] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(zp true [19,28,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3083,(zp false [20,39,54] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u16 Z784 16),(zp true [37,41] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1613 87),(zp true [26,31,47] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2435,Z2435⟩,⟨(R u56 Z3284 56),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z1018,(zp true [11,26,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1863,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1863,Z1863⟩,⟨(R u56 Z2640 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u87 Z1070 87),(zp true [11,35,59] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨bk49.2.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z259 8),(m.conC 0 (by decide)),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),(zp true [14,35,41] [] 0 0 (by decide)),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u8 Z2067 8),(zp false [3,20,51] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2942,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,31] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1507,(zp true [19,41,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3176,(zp false [23,30,39] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z906,(zp true [47,62] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1660,(zp true [31,37,41] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3357,(zp false [30,39,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1105,(zp true [11,47,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1962,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z1962,Z1962⟩,⟨Z2770,(zp false [17,23,30] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z356 8),(zp true [11,14] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1287 90),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2999,(zp false [18,51,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [28,31] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [21,28,47] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3244,(zp false [23,57,63] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z969 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1756,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3464,(zp false [39,51,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),(zp false [3,6,39] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u87 Z2831 87),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [11,62] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1371,(zp true [19,21,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3057,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [31,59] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1601,(zp true [21,41,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u56 Z3272 56),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z999,(zp true [11,21,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 55 2 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1186 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(zp false [3,17,53] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u56 Z2854 56),(zp false [17,51,63] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,59] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,(zp true [19,31,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2242,(zp false [3,57,63] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3100 u92 92),(zp false [20,53,63] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [37,59] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1617,(zp true [26,37,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2483 u80 80),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3309,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩,⟨⟨Z1025,(zp true [11,28,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1869,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z1869,Z1869⟩,⟨Z2648,(zp false [6,53,57] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z1083 87),(zp true [11,37,47] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk109.1.1.2.1.1,(R (zp false [27,53] [40] 0 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u8 Z309 8),(m.conC 7 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1232 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2077,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,⟨Z2952,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z2952,Z2952⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [21,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1514 u94 94),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3182,(zp false [23,33,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z923 90),(zp true [11,14,19] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [31,37,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3380,(zp false [30,51,53] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1109,(zp true [11,59,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1967,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z1967,Z1967⟩,⟨(R Z2783 u120 120),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z360 8),(zp true [11,28] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1342 90),(zp true [14,47,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2177,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,41] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1576,(zp true [21,31,41] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3260,(zp false [24,30,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R u87 Z981 87),(zp true [11,19,35] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1772,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3489,(zp false [39,53,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,(zb 51 0 (by decide)),Z139,Z139⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [14,21,35] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2012,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2012,Z2012⟩,⟨(R u56 Z2842 56),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1401,(zp true [19,26,35] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.1,(zp false [3,33,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3070,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨Z750,(zp true [31,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1605,(zp true [21,47,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3276,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3276,Z3276⟩⟩,⟨⟨Z1003,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1849,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨bk113.2.1.2.1.1,(zp false [6,30,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨(R Z192 u72 72),(zb 57 0 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1190 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2054,Z2054⟩,⟨(R u56 Z2858 56),(zp false [17,57,63] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [19,28] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1434 u26 26),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3104 u92 92),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [38,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1626,(zp true [28,31,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3315 u120 120),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1034,(zp true [11,28,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1876,(zp false [17,23] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2668,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩,(zb 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 31 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1881,(zp false [17,63] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨(R Z2677 u120 120),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1195 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 (R u8 Z2059 8) 56),(zp false [3,18,53] [] 0 0 (by decide)),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2865 56),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [19,47] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1468,(zp true [19,37,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [41,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1632,(zp true [28,41,47] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3322,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 37 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1098,(zp true [11,38,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1939,(zp false [39,53] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2745 56),(zp false [17,20,39] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u87 Z343 87),(m.conC 6 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1276 u26 26),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [3,23,63] [] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R Z2970 u26 26),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z579,(zp true [26,35] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1523,(zp true [21,26,37] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,(zp false [23,51,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R Z957 u23 23),(zp true [11,14,35] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3418,(zp false [33,39,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1114,(zp true [14,19,31] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1981,(zp false [3,6,18] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2789 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u8 Z365 8),(zp true [11,38] [32] 0 1 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [19,21,28] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2203,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,⟨bk107.2.2.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1585,(zp true [21,35,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3265,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3265,Z3265⟩⟩,⟨⟨Z992,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z992,Z992⟩,⟨Z1780,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3498,(zp false [51,53,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 53 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1179 87),(zp true [14,21,59] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,(zp false [3,17,23] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2847 56),(zp false [17,39,51] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,31] [32] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1411 u92 92),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3078,(zp false [20,33,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z776,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z776,Z776⟩,⟨Z1610,(zp true [26,28,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u56 Z3281 56),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z1008,(zp true [11,26,38] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1859,(zp false [3,39] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2626,(zp false [6,39,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z1065 u23 23),(zp true [11,35,37] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1885,Z1885⟩,⟨Z2681,(zp false [17,18,23] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z244 u70 70),(m.conC 8 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1200 87),(zp true [14,31,59] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2064 8),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,28] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1477,(zp true [19,38,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z899,(zp true [47,59] [32] 0 1 (by decide)),Z899,Z899⟩,⟨(R u16 Z1641 16),(zp true [28,59,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3335,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1102,(zp true [11,41,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1955,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R u56 Z2750 56),(zp false [17,20,63] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z348 u72 72),(zb 62 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1283 90),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,24,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u90 Z2987 90),(zp false [18,39,54] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1541 u26 26),(zp true [21,28,31] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3238,(zp false [23,53,57] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R Z962 u23 23),(zp true [11,14,47] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1742,(zp true [31,47,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3460,(zp false [33,53,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1125,(zp true [14,19,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R Z1991 u70 70),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2827,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z369 8),(zp true [11,59] [32] 0 1 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1361,(zp true [19,21,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1594 u23 23),(zp true [21,38,41] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u56 Z3269 56),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z996,(zp true [11,21,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨bk43.1.1.2.1.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3505,(zp false [53,57,63] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z177,(zb 54 5 (by decide)),Z177,Z177⟩,⟨(R u87 Z1183 87),(zp true [14,26,31] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,(zp false [3,17,33] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u56 Z2851 56),(zp false [17,51,53] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,38] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,(zp true [19,31,37] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3089,(zp false [20,39,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [37,41] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1614,(zp true [26,31,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2456,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2456,Z2456⟩,⟨Z3296,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3296,Z3296⟩⟩,⟨⟨Z1019,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨Z1864,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1864,Z1864⟩,⟨(R u56 Z2645 56),(zp false [6,51,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u87 Z1071 87),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z263 8),(m.conC 1 (by decide)),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(zp true [14,35,47] [] 0 0 (by decide)),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp false [3,20,53] [] 0 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨Z2946,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,37] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1509,(zp true [19,47,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3179,(zp false [23,30,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [31,37,47] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3372,(zp false [30,39,53] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1106,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1106,Z1106⟩,⟨Z1964,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,⟨Z2779,(zp false [17,23,39] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z357 8),(zp true [11,19] [16] 1 0 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1293,(zp true [14,41,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2155,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,⟨bk43.2.2.2.2.1.1,(zp false [18,51,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z618,(zp true [28,35] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1572,(zp true [21,28,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3246,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩,⟨⟨Z971,(zp true [11,19,21] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1768,(zp true [35,37,38] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3465,(zp false [39,51,54] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1143 u94 94),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1995 u70 70),(zp false [3,6,63] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u87 Z2833 87),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [14,19] [32] 0 1 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1383,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(zp false [3,30,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3063,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1602,(zp true [21,41,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z1000,(zp true [11,21,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 55 3 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1187 87),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(zp false [3,17,54] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2855 56),(zp false [17,53,54] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1431,Z1431⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3101 u92 92),(zp false [20,57,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u87 Z1618 87),(zp true [26,38,47] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2484 u80 80),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R (R Z3311 u120 120) u126 126),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨Z1027,(zp true [11,28,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1870,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z1870,Z1870⟩,⟨Z2652,(zp false [6,54,57] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1093,(zp true [11,37,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk109.1.1.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z326 u23 23),(zb 61 2 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1238,(zp true [14,37,41] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2080,(zp false [3,23,30] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2957,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z2957,Z2957⟩⟩,⟨⟨Z559,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z559,Z559⟩,⟨(R Z1515 u94 94),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3184,(zp false [23,39,51] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u90 Z924 90),(zp true [11,14,21] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [31,38,47] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3388,(zp false [30,51,57] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1110,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1110,Z1110⟩,⟨Z1969,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1969,Z1969⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [11,31] [16] 1 0 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1343 90),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2178,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [28,47] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,(zp true [21,31,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3261,(zp false [24,30,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z986,(zp true [11,19,38] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1773,(zp true [35,41,47] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk113.1.2.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3491,(zp false [39,54,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,(zb 51 1 (by decide)),Z141,Z141⟩,⟨(R u87 Z1175 87),(zp true [14,21,37] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,(zp false [3,9,39] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2843 56),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1407 u92 92),(zp true [19,26,41] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3073,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z772 u80 80),(zp true [35,37] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1606 87),(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3277,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3277,Z3277⟩⟩,⟨⟨Z1004,(zp true [11,21,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1850,(zp false [3,17] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,33,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨(R Z193 u72 72),(zb 57 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1191 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2055 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2859 56),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [19,28] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1435 u26 26),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u70 70) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3105,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [38,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1627,(zp true [28,31,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R (R Z3316 u120 120) u126 126),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R Z1036 u92 92),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1877,(zp false [17,23] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨Z2669,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩,(zb 30 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
