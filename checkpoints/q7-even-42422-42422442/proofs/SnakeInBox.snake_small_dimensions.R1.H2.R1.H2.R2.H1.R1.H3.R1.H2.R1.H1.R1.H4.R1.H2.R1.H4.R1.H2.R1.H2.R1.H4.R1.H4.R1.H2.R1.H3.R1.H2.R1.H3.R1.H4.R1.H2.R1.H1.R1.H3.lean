import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s17175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822176171160722800656) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 112155286831156) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 6272631656766815633428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293449)) (node (node (lf 7379454313395251101828) (lf 1008889885857513496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218744414351) (lf 1008922871206674490) (lf 96218744414351) (lf 96218744414351)) (node (lf 974919) (lf 801730897383931940) (lf 974919) (lf 974919)) (lf 3506497)) (node (node (lf 97316511015053) (lf 918821190502875166) (lf 97316511015053) (lf 97316511015053)) (node (lf 65425170178103) (lf 122605479067668) (lf 65425170178103) (lf 65425170178103)) (lf 942183) (lf 3473791)) (node (node (lf 1269907) (lf 954855488435683368) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 74774575775752) (lf 46734412161093) (lf 46734412161093)) (lf 69826572574799) (lf 1080971125167358006))) (node (node (node (lf 873778601320824964) (lf 1008885487811067920) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 792726454291169416) (lf 1008919572671742004) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388905489) (lf 792714906062684180) (lf 44535388905489) (lf 44535388905489)) (lf 3408159)) (node (node (lf 42334217707533) (lf 8264961083723387158552) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622097) (lf 954876376337989696) (lf 35737416622097) (lf 35737416622097)) (node (lf 2023575) (lf 855777395473891370) (lf 2023575) (lf 2023575)) (lf 3490127)) (node (node (lf 7674638256168252850312) (lf 918821190502973470) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35737953558553) (lf 1071979317867429924) (lf 35737953558553) (lf 35737953558553)) (lf 7852564517) (lf 107212048416784)) (node (node (lf 10551960982613777367054) (lf 112155286831148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 666609714423037964) (lf 5302198343) (lf 5302198343)) (lf 16175194289) (lf 8456241187))) (node (node (node (lf 11074183301) (lf 927820693310537744) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1080963973643763766) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 90170691846180) (lf 132506252353743) (lf 132506252353743)) (lf 3195179)) (node (node (lf 87420906365067) (lf 7600959361861928157208) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030849681) (lf 7822347340931912024140) (lf 132503030849681) (lf 132503030849681)) (lf 14564270233) (lf 3440987)) (node (node (lf 14295408773) (lf 8265096195010743402526) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956091) (lf 1004407182454145074) (lf 69823350956091) (lf 69823350956091)) (lf 1908841) (lf 107212987432990)) (node (node (lf 303139) (lf 116556688949292) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 747674507715854348) (lf 128106595131529) (lf 128106595131529)) (lf 1675403389523623988) (lf 1080977173353726030))) (node (node (node (lf 40134926082057) (lf 711652308303462424) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 113254932676666) (lf 34637770711055) (lf 34637770711055)) (node (lf 1990867) (lf 96767761612848) (lf 1990867) (lf 1990867)) (lf 3408183)) (node (node (lf 1187857) (lf 954846692342661144) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 1004384090159480844) (lf 31339638579237) (lf 31339638579237)) (lf 794719) (lf 3285391)) (node (node (lf 10330573011789929414664) (lf 92367432876072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216607263) (lf 7674512142180183867400) (lf 69823216607263) (lf 69823216607263)) (lf 7449960491) (lf 123158389325868)) (node (node (lf 88858040197222780681601030) (lf 954858786970566702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344237589254090412032012) (lf 7231979437793722482700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735103) (lf 7822104113566684741648)))) (node (node (node (node (lf 155659) (lf 1008885487811002384) (lf 155659) (lf 155659)) (node (lf 57728186064937) (lf 131948912050228) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 7010501419716539875348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3408145)) (node (node (lf 1006739467) (lf 8855220865286147522584) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 123153758814266) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777875) (lf 936838887815708708) (lf 1777875) (lf 1777875)) (lf 3293509)) (node (node (lf 97317584773263) (lf 1080950779504132126) (lf 97317584773263) (lf 97317584773263)) (node (lf 93696104730989123407855638) (lf 122606553661476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1876163) (lf 107212047745040)) (node (node (lf 1319067) (lf 95661806960684) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 8560226073697495678984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080995317913796782) (lf 112163272884282))) (node (node (node (lf 2483101701) (lf 8264961079325340647440) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915941000) (lf 1080980466318344244) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192777) (lf 855765297222058004) (lf 62128917192777) (lf 62128917192777)) (lf 3522847)) (node (node (lf 9731940485) (lf 900803493190123544) (lf 9731940485) (lf 9731940485)) (node (lf 62125695672361) (lf 1008922871206674496) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385241) (lf 855780690384846896) (lf 5973385241) (lf 5973385241)) (lf 3391829)) (node (node (lf 12013707411) (lf 86869874835486) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 950356289807319082) (lf 31339638497305) (lf 31339638497305)) (lf 15638241445) (lf 107212584779800)) (node (node (lf 8191075032088930599054) (lf 131948912050220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 666609718449569804) (lf 13893165191) (lf 13893165191)) (lf 132506789224625) (lf 927851487487967304))) (node (node (node (lf 1006706695) (lf 79173293441040) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 8855355989767643299894) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 792727003643379754) (lf 114912724066449) (lf 114912724066449)) (lf 3359023)) (node (node (lf 113809185431687) (lf 900803496814116888) (lf 113809185431687) (lf 113809185431687)) (node (lf 131953275027600) (lf 8855392031758801862734) (lf 131953275027600) (lf 131953275027600)) (lf 680011) (lf 3408225)) (node (node (lf 3691192343) (lf 1080950780444147742) (lf 3691192343) (lf 3691192343)) (node (lf 35738356146207) (lf 14160920632) (lf 35738356146207) (lf 35738356146207)) (lf 13282160193960348811304) (lf 954870333990141982)) (node (node (lf 29140078370853) (lf 95661807009838) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 765688910251900940) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2023667) (lf 116561319805012))) (node (node (node (lf 79791760605869320014209030) (lf 8855148807692109463576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 91277957943850287122169870) (lf 8456241210) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 114359947362360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178809)) (node (node (lf 26939175854089) (lf 7379454321087469649950) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 792710505801580556) (lf 64324987412517) (lf 64324987412517)) (lf 1843423) (lf 3277173)) (node (node (lf 10330573028832560971784) (lf 1008898681950650408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819284126) (lf 87970057486344) (lf 12819284126) (lf 12819284126)) (lf 16040943819) (lf 1080971124630487086)) (node (node (lf 88859811120685952352403462) (lf 100059853537332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 765699907113009166) (lf 114912724033677) (lf 114912724033677)) (lf 8523620417) (lf 6198817656675055681552)))) (node (node (node (node (lf 1204357) (lf 8264925050528321617936) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1008916274136809524) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523155985) (lf 6567806583544469602324) (lf 44535523155985) (lf 44535523155985)) (lf 3293461)) (node (node (lf 11476770955) (lf 918817891967991832) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 954873077803057216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777815) (lf 792726996664057898) (lf 1777815) (lf 1777815)) (lf 3457353)) (node (node (lf 97317584773257) (lf 8855256897381701435422) (lf 97317584773257) (lf 97317584773257)) (node (lf 855784546461073558) (lf 122607358967856) (lf 855784546461073558) (lf 855784546461073558)) (lf 1990891) (lf 107212047908880)) (node (node (lf 1319061) (lf 131948911951916) (lf 1319061) (lf 1319061)) (node (lf 125908377247941) (lf 6493893502061884063756) (lf 125908377247941) (lf 125908377247941)) (lf 1974385) (lf 131954482479162))) (node (node (node (lf 4630683653) (lf 900799095143612432) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 131949851967540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487368) (lf 936830094138802196) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3260709)) (node (node (lf 17043571204107) (lf 83571339903000) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416572945) (lf 123153758814272) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 97864319959090) (lf 15101272277) (lf 15101272277)) (lf 3359063)) (node (node (lf 46732801122323) (lf 8855337962174994251806) (lf 46732801122323) (lf 46732801122323)) (node (lf 11584834533905444192282) (lf 950367284923760682) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7449944167) (lf 1008913529116033048)) (node (node (lf 8191210140077751713934) (lf 1080973869248479276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 87970325921804) (lf 57729796874309) (lf 57729796874309)) (lf 7852679219) (lf 109964250038344))) (node (node (node (lf 9597689991) (lf 7822347307946563190800) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 8265096208204882935862) (lf 61026184060971) (lf 61026184060971)) (node (lf 132506252353737) (lf 1044928582776586282) (lf 132506252353737) (lf 132506252353737)) (lf 3211569)) (node (node (lf 96217938911371) (lf 8855355973274968883224) (lf 96217938911371) (lf 96217938911371)) (node (lf 92484965266054652776169490) (lf 8855446078252865290324) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1007643) (lf 3539297)) (node (node (lf 12282175639) (lf 92367432810536) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148511) (lf 720652915320127496) (lf 34638576148511) (lf 34638576148511)) (lf 15638257833) (lf 927848736896958504)) (node (node (lf 88255274414891845003001860) (lf 819750793988456494) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 7674638245168773726220) (lf 5302231115) (lf 5302231115)) (lf 16577781943) (lf 5829855753602429288464))) (node (node (node (lf 84122371432581) (lf 7822176175558769311768) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403519221931) (lf 109959619084346) (lf 131403519221931) (lf 131403519221931)) (node (lf 972894631594852500) (lf 114359947657296) (lf 972894631594852500) (lf 972894631594852500)) (lf 3391803)) (node (node (lf 44531361882121) (lf 6715398556030482104350) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 122604942688268) (lf 64325255864341) (lf 64325255864341)) (lf 12986944728738600517712) (lf 3277175)) (node (node (lf 972865490711134344) (lf 927833887450071080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362592313) (lf 7674593206973476683784) (lf 4362592313) (lf 4362592313)) (lf 1925325) (lf 13086752820)) (node (node (lf 1035923583082487942) (lf 100064014286900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61028197523471) (lf 7674638246268285353998) (lf 61028197523471) (lf 61028197523471)) (lf 3219847) (lf 7379409277394614468624)))) (node (node (node (node (lf 1597575) (lf 900799095143563280) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 1008918473160097844) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192783) (lf 765693308298412052) (lf 62128917192783) (lf 62128917192783)) (lf 3473689)) (node (node (lf 11476885643) (lf 1080947480969248792) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 954875276826345536) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 801734199945347114) (lf 2023647) (lf 2023647)) (lf 3359055)) (node (node (lf 6493974569610265067656) (lf 1008893184392511518) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 122606552809508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 1008885487811190800)) (node (node (lf 1302559) (lf 4295442476) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 6124985642184786214924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584161873) (lf 113262784528448))) (node (node (node (lf 11074084997) (lf 1080943082922786832) (lf 11074084997) (lf 11074084997)) (node (lf 15704875146) (lf 100064014319670) (lf 15704875146) (lf 15704875146)) (node (lf 114912858316945) (lf 90170691354660) (lf 114912858316945) (lf 114912858316945)) (lf 3211559)) (node (node (lf 43433863553039) (lf 954846689523925016) (lf 43433863553039) (lf 43433863553039)) (node (lf 91880723694654925561987088) (lf 8855392028460266979400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101272265) (lf 3490135)) (node (node (lf 10268876947) (lf 918821193858514974) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 116009886187562) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 107212585287704)) (node (node (lf 10805780625) (lf 112158642372652) (lf 10805780625) (lf 10805780625)) (node (lf 99135754527527676485877768) (lf 1071944681640542220) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 64328208916533) (lf 1080976073842098252))) (node (node (node (lf 1122313) (lf 8855446040869469945872) (lf 1122313) (lf 1122313)) (node (lf 34637770743847) (lf 1008906380545622070) (lf 34637770743847) (lf 34637770743847)) (node (lf 8855378520966094717072) (lf 96767761121328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3277107)) (node (node (lf 113811198828687) (lf 8855364980474223640600) (lf 113811198828687) (lf 113811198828687)) (node (lf 16241836211) (lf 950352988990685192) (lf 16241836211) (lf 16241836211)) (lf 122059885199514) (lf 3178857)) (node (node (lf 1253401) (lf 927833887449972776) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 6493893499862860808200) (lf 69823216705567) (lf 69823216705567)) (lf 16175145129) (lf 13086752812)) (node (node (lf 125355601207428) (lf 1008901980485582894) (lf 125355601207428) (lf 125355601207428)) (node (lf 13893197963) (lf 801717707270930444) (lf 13893197963) (lf 13893197963)) (lf 16510681304) (lf 684626312090026000))) (node (node (node (lf 110511187435657) (lf 819738698689380376) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015240155279) (lf 112158642372666) (lf 105015240155279) (lf 105015240155279)) (node (lf 729159) (lf 6567833613938326896676) (lf 729159) (lf 729159)) (lf 3375425)) (node (node (lf 10035389090457605750796) (lf 819741997224329246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 1004392886789505044) (lf 1499191) (lf 1499191)) (lf 123709957996704) (lf 3416479)) (node (node (lf 3959676955) (lf 7822320299542938452008) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 7010555456314998652936) (lf 1614019) (lf 1614019)) (lf 131957100675276) (lf 107214598045750)) (node (node (lf 22542605918217) (lf 123151745237044) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 87970862792724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3514795) (lf 8855148803294062952464))))) (node (node (node (node (node (lf 548869) (lf 8264898028930557345808) (lf 548869) (lf 548869)) (node (lf 57728185999397) (lf 113254932676660) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 6493992585651732906004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3178765)) (node (node (lf 7379454317793767399558) (lf 1080947480969183256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015105904783) (lf 1080980466318344250) (lf 105015105904783) (lf 105015105904783)) (node (lf 581655) (lf 7010564478907416199204) (lf 581655) (lf 581655)) (lf 3547567)) (node (node (lf 88520417992841) (lf 927828389891833886) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638307680295) (lf 950363984912433172) (lf 34638307680295) (lf 34638307680295)) (lf 942187) (lf 3506559)) (node (node (lf 1269899) (lf 8855446054063609479208) (lf 1269899) (lf 1269899)) (node (lf 55531042086981) (lf 7231979435594699227144) (lf 55531042086981) (lf 55531042086981)) (lf 69826438094895) (lf 107214598553654))) (node (node (node (lf 1089541) (lf 1080943082922737680) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 1080977167783411764) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192781) (lf 801722101290909716) (lf 62128917192781) (lf 62128917192781)) (lf 3440927)) (node (node (lf 81000834017446539126980612) (lf 8855256894083166552088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 1008919572671742016) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002143725928598) (lf 8781587021274110623786) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3539279)) (node (node (lf 7674638256168252833928) (lf 927828389891932190) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772715033) (lf 116009483534372) (lf 31339772715033) (lf 31339772715033)) (lf 6778560549) (lf 878288798956634136)) (node (node (lf 86441664369572064459407374) (lf 113254932676652) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 7010429357724455305228) (lf 13893181639) (lf 13893181639)) (lf 16175145169) (lf 8456265792))) (node (node (node (lf 13221666949) (lf 954842291477413904) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 100064014368822) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595473) (lf 765703206855852070) (lf 132505178595473) (lf 132505178595473)) (lf 3244331)) (node (node (lf 96216999387275) (lf 7822320290746845429784) (lf 96216999387275) (lf 96216999387275)) (node (lf 132503030800529) (lf 8265096220299510841420) (lf 132503030800529) (lf 132503030800529)) (lf 1777817) (lf 3490139)) (node (node (lf 954846693886673028) (lf 8855392005370522796062) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356211759) (lf 116010423058482) (lf 35738356211759) (lf 35738356211759)) (lf 13282160193960349040680) (lf 900827138461597726)) (node (node (lf 319523) (lf 1080987063388209196) (lf 319523) (lf 319523)) (node (lf 8560262142083443769540) (lf 7231871351402665394188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023543) (lf 113262784921678))) (node (node (node (lf 79790579942186610048679940) (lf 7379409281792660979736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61027123585063) (lf 116553870213178) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728659) (lf 97867272749106) (lf 1728659) (lf 1728659)) (lf 3424567)) (node (node (lf 9346855575561) (lf 8855446045267516456984) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 122606285062156) (lf 31339638579221) (lf 31339638579221)) (lf 778319) (lf 3482023)) (node (node (lf 10330573028832560988180) (lf 819747499614322728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642808479) (lf 738678308946083848) (lf 105015642808479) (lf 105015642808479)) (lf 1958123) (lf 13087260716)) (node (node (lf 88859811120685952419553314) (lf 8855446057362144362542) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027432139) (lf 855760902799474700) (lf 14027432139) (lf 14027432139)) (lf 115457101795695841518534718) (lf 8264825971336519286800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080943082922672144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 8456241204) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 7674584206371291693076) (lf 1712209) (lf 1712209)) (lf 3457297)) (node (node (lf 2885787659) (lf 783709906502271000) (lf 2885787659) (lf 2885787659)) (node (lf 131404458746023) (lf 131949851967546) (lf 131404458746023) (lf 131404458746023)) (node (lf 1827033) (lf 90167738564644) (lf 1827033) (lf 1827033)) (lf 3375433)) (node (node (lf 114910844559503) (lf 86869874737182) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 116009886548010) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925351) (lf 878301992559493136)) (node (node (lf 1269909) (lf 1008901980485435436) (lf 1269909) (lf 1269909)) (node (lf 97926681115943859833552900) (lf 8781587002582412951560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1080995317913600174) (lf 113262784528442))) (node (node (node (lf 1409392645) (lf 8855256889685120040976) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 116556688949300) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 936830091722686484) (lf 53331750363153) (lf 53331750363153)) (lf 3178789)) (node (node (lf 13758505101) (lf 918817891968040984) (lf 13758505101) (lf 13758505101)) (node (lf 35737416605713) (lf 1080980466318344256) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288969) (lf 96764808331312) (lf 6510288969) (lf 6510288969)) (lf 3473749)) (node (node (lf 12013756563) (lf 7527172388865490616350) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 950357389318963242) (lf 35737953443865) (lf 35737953443865)) (lf 1876165) (lf 918841536568459288)) (node (node (lf 8191210140627843104918) (lf 8456241196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 738678309214519308) (lf 1646665) (lf 1646665)) (lf 1085498367650955440) (lf 954873085252239432))) (node (node (node (lf 2617319431) (lf 7822320286348798918672) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 918834387998048310) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353741) (lf 801734202898137130) (lf 132506252353741) (lf 132506252353741)) (lf 3408175)) (node (node (lf 96217938927759) (lf 7600977376260437671960) (lf 96217938927759) (lf 96217938927759)) (node (lf 131953274978448) (lf 954876379156611150) (lf 131953274978448) (lf 131953274978448)) (lf 679963) (lf 3440993)) (node (node (lf 3691241495) (lf 92363272060968) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956079) (lf 122609506091088) (lf 69823350956079) (lf 69823350956079)) (lf 13282160193960214593576) (lf 1008913529518686238)) (node (node (lf 29140078338053) (lf 1008901980485484590) (lf 29140078338053) (lf 29140078338053)) (node (lf 8560262142083443769480) (lf 792710503989641228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023655) (lf 1080987068958376032))) (node (node (node (lf 79791760605869320014209028) (lf 711652312464211992) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318524510375) (lf 927851479636181050) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762089264516544363790356) (lf 10738368568) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211577)) (node (node (lf 44531361898505) (lf 86865713922078) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 950357387305697292) (lf 64324987412501) (lf 64324987412501)) (lf 1827023) (lf 3309941)) (node (node (lf 720660063086346376) (lf 92367432925224) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819218590) (lf 936836692550746120) (lf 12819218590) (lf 12819218590)) (lf 16040943787) (lf 107214061682734)) (node (node (lf 100617059377319) (lf 918834384642424884) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758931085) (lf 792721504877281294) (lf 13758931085) (lf 13758931085)) (lf 7584096321) (lf 711647909451644944)))) (node (node (node (node (lf 1597573) (lf 819734300642934800) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 1080973869248479284) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412361) (lf 765693304271880212) (lf 53331750412361) (lf 53331750412361)) (lf 3375385)) (node (node (lf 13624254603) (lf 927825091356950552) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1008916274136809536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728711) (lf 7010555475006696325162) (lf 1728711) (lf 1728711)) (lf 3539273)) (node (node (lf 114909770817673) (lf 819742002056183838) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161190) (lf 950352990869733412) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1925315) (lf 918841536031588368)) (node (node (lf 1319053) (lf 8456142892) (lf 1319053) (lf 1319053)) (node (lf 117111747289221) (lf 7674485122781442850828) (lf 117111747289221) (lf 117111747289221)) (lf 7584211049) (lf 13087260730))) (node (node (node (lf 4630814725) (lf 918813493921529872) (lf 4630814725) (lf 4630814725)) (node (lf 11678343306) (lf 100059853570102) (lf 11678343306) (lf 11678343306)) (node (lf 114912858317001) (lf 765702107344224292) (lf 114912858317001) (lf 114912858317001)) (lf 3309861)) (node (node (lf 17043571204103) (lf 900803493190172696) (lf 17043571204103) (lf 17043571204103)) (node (lf 62126769446953) (lf 131949851967552) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564368585) (lf 104461389774904) (lf 14564368585) (lf 14564368585)) (lf 3408215)) (node (node (lf 46732801155093) (lf 900806795349000222) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 950373881993625642) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7047274535) (lf 1080947480969109528)) (node (node (lf 10805829785) (lf 109959619084332) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 882793497290637324) (lf 44535120437257) (lf 44535120437257)) (lf 16577880243) (lf 927853686511222860))) (node (node (node (lf 11208302727) (lf 8265096187314162008080) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 8855392018564662329398) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178546321) (lf 1071950180540858410) (lf 132505178546321) (lf 132505178546321)) (lf 3162419)) (node (node (lf 113810124955787) (lf 918817895323631640) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031319406406334308386) (lf 1008922873220038740) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 104576584825608356753915930) (lf 3195235)) (node (node (lf 10671546515) (lf 783718697629237288) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705591) (lf 6493884492663606050824) (lf 69823216705591) (lf 69823216705591)) (lf 16175145189) (lf 1008913530189774888)) (node (node (lf 11275640964) (lf 95661807058990) (lf 11275640964) (lf 11275640964)) (node (lf 7181295691) (lf 792710508016173068) (lf 7181295691) (lf 7181295691)) (lf 16510681304) (lf 6198790635077291409424))) (node (node (node (lf 92918464454789) (lf 8264898033328603856920) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015240155303) (lf 954875276826345530) (lf 105015240155303) (lf 105015240155303)) (node (lf 118761551708308) (lf 765702100364902436) (lf 118761551708308) (lf 118761551708308)) (lf 3440955)) (node (node (lf 44533509398541) (lf 783713200473751582) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 122606285078542) (lf 64324987297813) (lf 64324987297813)) (lf 123709622460577) (lf 3449251)) (node (node (lf 972865490711117960) (lf 1008898681950699560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362543153) (lf 6494019600652427411464) (lf 4362543153) (lf 4362543153)) (lf 1974501) (lf 116561319460916)) (node (node (lf 1035927981531652230) (lf 4295442484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644900102929465414) (lf 738678309751390228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3293443) (lf 7526983229984559317008)))) (node (node (node (node (lf 1204363) (lf 918813493921480720) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 1080976068271767604) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412305) (lf 6567833605142233874452) (lf 53331750412305) (lf 53331750412305)) (lf 3490073)) (node (node (lf 13624500363) (lf 83571339853848) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365801) (lf 1008918473160097856) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826967) (lf 1071950177184972842) (lf 1826967) (lf 1826967)) (lf 3408207)) (node (node (lf 7674566190327676371080) (lf 1080950779504181278) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558581) (lf 950363985986175012) (lf 35737953558581) (lf 35737953558581)) (lf 7852597349) (lf 1008913528579162128)) (node (node (lf 10551960965571011592206) (lf 131948912001068) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 6272559594774731063308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584161841) (lf 116561319460928))) (node (node (node (lf 13221568645) (lf 79173293391888) (lf 13221568645) (lf 13221568645)) (node (lf 128654538793098) (lf 918834384642506806) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573321) (lf 882795697656070180) (lf 123709085573321) (lf 123709085573321)) (lf 3260711)) (node (node (lf 43432789794827) (lf 1008889885857677336) (lf 43432789794827) (lf 43432789794827)) (node (lf 91882494649641645491191848) (lf 954873080621727816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1843417) (lf 3539287)) (node (node (lf 14295408787) (lf 8265069173412979130398) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 122607358607408) (lf 35738356244535) (lf 35738356244535)) (lf 15638257863) (lf 107212987269150)) (node (node (lf 15100813465) (lf 1080977167783411756) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485861384) (lf 87970326413324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1675403390463279156) (lf 112163273293900))) (node (node (node (lf 22541666230281) (lf 1008885489824694288) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 1080963974583681078) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 882802294725836848) (lf 696403) (lf 696403)) (lf 3391797)) (node (node (lf 6420178585566483398790) (lf 927825094578389016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 133053122240658) (lf 950373879711924232) (lf 133053122240658) (lf 133053122240658)) (lf 6510321749) (lf 3211625)) (node (node (lf 31337759301641) (lf 954855485616848936) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638307647519) (lf 7674485120582419595272) (lf 34638307647519) (lf 34638307647519)) (lf 132506789159081) (lf 109964249595948)) (node (node (lf 15302172804) (lf 1080959575597252654) (lf 15302172804) (lf 15302172804)) (node (lf 8634004080183119200394) (lf 882782497342423052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16510681304) (lf 684626312492679184))) (node (node (node (lf 110512261177481) (lf 83567179038744) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458762415) (lf 1008919572671742010) (lf 131404458762415) (lf 131404458762415)) (node (lf 729111) (lf 792723698129174564) (lf 729111) (lf 729111)) (lf 3408193)) (node (node (lf 10035389090457605750792) (lf 86865311334430) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638441930803) (lf 950352989795991572) (lf 34638441930803) (lf 34638441930803)) (lf 843877) (lf 3359103)) (node (node (lf 3959644179) (lf 7822338313941447966760) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 7674638242969750470664) (lf 1630403) (lf 1630403)) (lf 1957999) (lf 900827140072210486)) (node (node (lf 31338833174537) (lf 131948912001076) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 936836693356052500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3547567) (lf 711647914417700880))))) (node (node (node (node (node (lf 90119) (lf 756683910691487760) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 116553870213172) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 6567779561946705330196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3244301)) (node (node (lf 7379454317793767399556) (lf 83571339788312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458746027) (lf 116556688949306) (lf 131404458746027) (lf 131404458746027)) (node (lf 974871) (lf 801730901410463780) (lf 974871) (lf 974871)) (lf 3178821)) (node (node (lf 97316511015049) (lf 954849988058710046) (lf 97316511015049) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 1004417076045676564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 106994141370981130044981282) (lf 3539327)) (node (node (lf 10671579283) (lf 1008898683964227624) (lf 10671579283) (lf 10671579283)) (node (lf 46734412128261) (lf 7674701293364533772296) (lf 46734412128261) (lf 46734412128261)) (lf 132507191861423) (lf 13086752826))) (node (node (node (lf 872488965) (lf 79173293342736) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 113258154016820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395921) (lf 7010564470111323176980) (lf 53331750395921) (lf 53331750395921)) (lf 3473695)) (node (node (lf 9887797121270128132100) (lf 819738703521300504) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605737) (lf 1080977167783411776) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 801737494453698608) (lf 6510288981) (lf 6510288981)) (lf 3211601)) (node (node (lf 1204243) (lf 954849988058808350) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 122606553301028) (lf 35737953542185) (lf 35737953542185)) (lf 1908965) (lf 878301993096364056)) (node (node (lf 105014166282383) (lf 116553870213164) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 7231790286609372577804) (lf 15503794375) (lf 15503794375)) (lf 16175145137) (lf 13087260736))) (node (node (node (lf 13221798021) (lf 1008885487811166224) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 8855337975369133785142) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085556937) (lf 792724804620124198) (lf 123709085556937) (lf 123709085556937)) (lf 3260715)) (node (node (lf 113809185431691) (lf 8265042148516679974936) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318457376912) (lf 8855392030659290234956) (lf 97318457376912) (lf 97318457376912)) (lf 761931) (lf 3318163)) (node (node (lf 1237015) (lf 954849990877544478) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 116011227922488) (lf 35738356211743) (lf 35738356211743)) (lf 108807456308923179341512744) (lf 918841536971112478)) (node (node (lf 352291) (lf 123153758814252) (lf 352291) (lf 352291)) (node (lf 7969930299079227113608) (lf 747674511742386188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523800631) (lf 1008922877850550356))) (node (node (node (lf 79791760605864921497911300) (lf 7526983234382605828120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 123151745286202) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 855781796473192498) (lf 1744981) (lf 1744981)) (lf 3506487)) (node (node (lf 26939175854093) (lf 1008889887871205400) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 1004392886252634124) (lf 64325255864371) (lf 64325255864371)) (lf 1040479) (lf 3178869)) (node (node (lf 84628054252196339615170568) (lf 92363272175656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015575691422) (lf 765699906710355976) (lf 105015575691422) (lf 105015575691422)) (lf 1925323) (lf 107214061174830)) (node (node (lf 88859811084653856798556166) (lf 1008901982499110958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 8781532961585907662860) (lf 13758980293) (lf 13758980293)) (lf 8523751521) (lf 8855121781696298680336)))) (node (node (node (node (lf 1106053) (lf 79173293277200) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678565896) (lf 918844280247222324) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523156041) (lf 738671710534139924) (lf 44535523156041) (lf 44535523156041)) (lf 3522833)) (node (node (lf 2885804043) (lf 83567179104280) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 918844280247222336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777863) (lf 936838890231824420) (lf 1777863) (lf 1777863)) (lf 3408201)) (node (node (lf 114908697043081) (lf 819741997492781086) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841255) (lf 122606956314666) (lf 105015642841255) (lf 105015642841255)) (lf 1990887) (lf 107212047859728)) (node (node (lf 1269901) (lf 4295393324) (lf 1269901) (lf 1269901)) (node (lf 125908377215173) (lf 936823497069035528) (lf 125908377215173) (lf 125908377215173)) (lf 1080995317645164718) (lf 116561319460922))) (node (node (node (lf 2483134469) (lf 819734305474789392) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 1080987063388209204) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843385361) (lf 81371645542420) (lf 62127843385361) (lf 62127843385361)) (lf 3195173)) (node (node (lf 918813498284261508) (lf 1008889885857628184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446957) (lf 116556688949312) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 7674701315354766327856) (lf 6510288921) (lf 6510288921)) (lf 3490133)) (node (node (lf 1220629) (lf 7600959365160463040542) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617616424) (lf 116009885696042) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1876133) (lf 927848735823216664)) (node (node (lf 8191210140627843104910) (lf 927851479636181036) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 765699906978791436) (lf 40136939708425) (lf 40136939708425)) (lf 1990771) (lf 1008916280780783688))) (node (node (node (lf 4764803079) (lf 8265042144118633463824) (lf 4764803079) (lf 4764803079)) (node (lf 34637904994347) (lf 8855364996966898057270) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085556881) (lf 93469226237994) (lf 123709085556881) (lf 123709085556881)) (lf 3457327)) (node (node (lf 113810124972175) (lf 7822338305145354944536) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (lf 1007691) (lf 3490145)) (node (node (lf 10671562903) (lf 1008898681950535720) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 5239505895649074839560) (lf 69823350956063) (lf 69823350956063)) (lf 16175145191) (lf 1080971123556745246)) (node (node (lf 88253503491431971867082756) (lf 95665967759406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443753096) (lf 7010555458514021908492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023607) (lf 123158389571680))) (node (node (node (lf 84122371432583) (lf 756688303771942936) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015240155307) (lf 1008916274136809530) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400632852) (lf 882809991307231294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3277113)) (node (node (lf 44533509398543) (lf 1080950779504066590) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 950363984375562252) (lf 31339638464533) (lf 31339638464533)) (lf 1826975) (lf 3342709)) (node (node (lf 972865490711134356) (lf 900812289283194920) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015575691422) (lf 738665109437841416) (lf 105015575691422) (lf 105015575691422)) (lf 15772246187) (lf 107214597963828)) (node (node (lf 819750800968704134) (lf 1008906378532012084) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 936861435992506508) (lf 87970460139534) (lf 936861435992506508) (lf 936861435992506508)) (lf 3187075) (lf 711647909854298128)))) (node (node (node (node (lf 1138823) (lf 79168729939984) (lf 1138823) (lf 1138823)) (node (lf 128104984289447) (lf 109959619084340) (lf 128104984289447) (lf 128104984289447)) (node (lf 62127843434569) (lf 7010528441314304147476) (lf 62127843434569) (lf 62127843434569)) (lf 3408153)) (node (node (lf 10403045515) (lf 954846689523826712) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1080973869248479296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2023635) (lf 792727000690589738) (lf 2023635) (lf 2023635)) (lf 3375437)) (node (node (lf 114910844559497) (lf 86865714036766) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107986125593821334) (lf 950357388916310052) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990851) (lf 927848735286345744)) (node (node (lf 1220749) (lf 100059853537324) (lf 1220749) (lf 1220749)) (node (lf 8412670172896167502018) (lf 720657313635139596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7584211025) (lf 109964249595968))) (node (node (node (lf 9463472261) (lf 954842291477364752) (lf 9463472261) (lf 9463472261)) (node (lf 15704899755) (lf 1008906378532044854) (lf 15704899755) (lf 15704899755)) (node (lf 123709085573325) (lf 792723705108496420) (lf 123709085573325) (lf 123709085573325)) (lf 3326245)) (node (node (lf 25840603766799) (lf 918817891968090136) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695639569) (lf 7822338331533634011208) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777877) (lf 114356994572344) (lf 1777877) (lf 1777877)) (lf 3424599)) (node (node (lf 46732801122309) (lf 7822338308443889827870) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 1044951123436044330) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7449927751) (lf 1080947480969371672)) (node (node (lf 10805829777) (lf 1008918473160097836) (lf 10805829777) (lf 10805829777)) (node (lf 57729259970569) (lf 936836692819181580) (lf 57729259970569) (lf 57729259970569)) (lf 135256239390898) (lf 954875284275494988))) (node (node (node (lf 11208351879) (lf 8855391997673941401616) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 954863185017077814) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 93469226729514) (lf 132506252353681) (lf 132506252353681)) (lf 3195187)) (node (node (lf 96217938911367) (lf 7822347312344609701912) (lf 96217938911367) (lf 96217938911367)) (node (lf 92487031301390908245950482) (lf 1080980467258097748) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1728715) (lf 3260771)) (node (node (lf 10671546503) (lf 783718702595293224) (lf 10671546503) (lf 10671546503)) (node (lf 34638576082975) (lf 7674476113383164837896) (lf 34638576082975) (lf 34638576082975)) (lf 15638241449) (lf 4295327779)) (node (node (lf 15302197413) (lf 1008901980485533742) (lf 15302197413) (lf 15302197413)) (node (lf 13893214411) (lf 801717703244398604) (lf 13893214411) (lf 13893214411)) (lf 2015464) (lf 684626311687372816))) (node (node (node (lf 110510650499205) (lf 756688308737998872) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524477583) (lf 1008918473160097850) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112082825364) (lf 7010528450110397169700) (lf 117112082825364) (lf 117112082825364)) (lf 3506491)) (node (node (lf 44533509398537) (lf 783713200876404766) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363446580124630417428) (lf 950352989393338382) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 123709958062288) (lf 3187075)) (node (node (lf 1269787) (lf 1080956277062369320) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 7674611221371986198536) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1974477) (lf 123158389325876)) (node (node (lf 1384489) (lf 109955995090996) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 765699907515662356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3318163) (lf 7822131135164449013776)))) (node (node (node (node (lf 1597579) (lf 927820693310439440) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 112158642372660) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434513) (lf 792714902036152340) (lf 62127843434513) (lf 62127843434513)) (lf 3522841)) (node (node (lf 1155085) (lf 819738699360550936) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 1080976068271767616) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023623) (lf 93466273447978) (lf 2023623) (lf 2023623)) (lf 3440975)) (node (node (lf 7674638247921714299016) (lf 86869874786334) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772813337) (lf 1004407181514620964) (lf 31339772813337) (lf 31339772813337)) (lf 7047258149) (lf 1080971122617221136)) (node (node (lf 10551960982613777399830) (lf 8456192044) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 6493920523659648335884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194345) (lf 123158389325888))) (node (node (node (lf 11074117765) (lf 900799095143661584) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 927841584031465526) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595529) (lf 936838893184614436) (lf 132505178595529) (lf 132505178595529)) (lf 3457321)) (node (node (lf 43432789794823) (lf 1080947480969347096) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318524493969) (lf 8855446071655795523656) (lf 97318524493969) (lf 97318524493969)) (lf 15101272217) (lf 3359067)) (node (node (lf 10268876933) (lf 8855364983772758523934) (lf 10268876933) (lf 10268876933)) (node (lf 35738356244527) (lf 116010422566962) (lf 35738356244527) (lf 35738356244527)) (lf 15638257831) (lf 107212987334686)) (node (node (lf 15100813457) (lf 1008922871206674476) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035269) (lf 738667308461096972) (lf 128107132035269) (lf 128107132035269)) (lf 13724904574675183108148) (lf 954876383787122766))) (node (node (node (lf 40133852274697) (lf 1080943083862753296) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 109955995140154) (lf 61026049810471) (lf 61026049810471)) (node (lf 1745107) (lf 936845490254381104) (lf 1745107) (lf 1745107)) (lf 3506485)) (node (node (lf 7600770206283894702214) (lf 8265096191712208519192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16241811602) (lf 1004417075240370184) (lf 16241811602) (lf 16241811602)) (lf 6510321741) (lf 3309929)) (node (node (lf 31337759285257) (lf 1008898681950601256) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672815) (lf 8781289765007005958152) (lf 69823216672815) (lf 69823216672815)) (lf 15638012073) (lf 112163272884268)) (node (node (lf 1368103) (lf 95665967857710) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1071933684510556172) (lf 1679437) (lf 1679437)) (lf 1900760) (lf 7526956208386795044880))) (node (node (node (lf 110512261243017) (lf 900803493190008856) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 1080977167783411770) (lf 131403519221903) (lf 131403519221903)) (node (lf 680007) (lf 7010555471708161441828) (lf 680007) (lf 680007)) (lf 3440961)) (node (node (lf 10035389090457605734408) (lf 86865713987614) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 950356288330924052) (lf 31339772796967) (lf 31339772796967)) (lf 876645) (lf 3383707)) (node (node (lf 3959644171) (lf 927833890671411240) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 7674647250169005228040) (lf 1663171) (lf 1663171)) (lf 62129856929871) (lf 918841538581725238)) (node (node (lf 57728185999399) (lf 8456192052) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300559) (lf 1071944682177413140) (lf 114912858300559) (lf 114912858300559)) (lf 3178761) (lf 756683905725431824))))) (node (node (node (node (node (lf 155655) (lf 79169132527632) (lf 155655) (lf 155655)) (node (lf 31339370061833) (lf 123151745286196) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125265038) (lf 738671706507608084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3375377)) (node (node (lf 1138699) (lf 8264925054926368129048) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1080987063388209210) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038938879508502) (lf 855774093315080228) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3195205)) (node (node (lf 114908697059465) (lf 1008893184392462366) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 116009483894820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990885) (lf 878288798419763216)) (node (node (lf 10671579275) (lf 1080956278002286632) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 7674728314962298044424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080995317913796814) (lf 109964249595962))) (node (node (node (lf 1409359877) (lf 7822239221555506102288) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957384) (lf 1008922871206674484) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843418129) (lf 801722105317441556) (lf 62127843418129) (lf 62127843418129)) (lf 3490079)) (node (node (lf 9731940491) (lf 83567179153432) (lf 9731940491) (lf 9731940491)) (node (lf 26941055115281) (lf 113258154016832) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973385289) (lf 801737498480230448) (lf 5973385289) (lf 5973385289)) (lf 3375445)) (node (node (lf 3422724115) (lf 1080950779504230430) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 950352991003951142) (lf 35737953542169) (lf 35737953542169)) (lf 15638241477) (lf 107212584730648)) (node (node (lf 105014031999119) (lf 123151745286188) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503843527) (lf 7674512144379207122956) (lf 15503843527) (lf 15503843527)) (lf 16174948529) (lf 918844288233209928))) (node (node (node (lf 7231862348606289805445) (lf 1080943082922835984) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510409228) (lf 7822338321638029361206) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178579145) (lf 91270202982438) (lf 132505178579145) (lf 132505178579145)) (lf 3391789)) (node (node (lf 87420906365063) (lf 8855337958876459368472) (lf 87420906365063) (lf 87420906365063)) (node (lf 131953275027624) (lf 954875279644983372) (lf 131953275027624) (lf 131953275027624)) (lf 761883) (lf 3375457)) (node (node (lf 2080579607) (lf 8855446048566051340318) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956087) (lf 122608297689144) (lf 69823350956087) (lf 69823350956087)) (lf 13282128667113555558440) (lf 927848736225869854)) (node (node (lf 417827) (lf 131949851967532) (lf 417827) (lf 417827)) (node (lf 8560226109437932765320) (lf 765688906225369100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13798732086116386390070) (lf 1080980471888609364))) (node (node (node (lf 79791760605869319544422404) (lf 8264852997332330070040) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91276186993368266130636814) (lf 131948912050234) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 97867273240626) (lf 64327135043605) (lf 64327135043605)) (lf 3522871)) (node (node (lf 44531361898509) (lf 1080947481909264408) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 950352989259120652) (lf 29140480991253) (lf 29140480991253)) (lf 778271) (lf 3195253)) (node (node (lf 10330573028832560988168) (lf 900812289283145768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819284142) (lf 792721504474628104) (lf 12819284142) (lf 12819284142)) (lf 1925291) (lf 1008913530592428078)) (node (node (lf 88859811120682653817520134) (lf 1080959576537169966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027432133) (lf 738678309348737038) (lf 14027432133) (lf 14027432133)) (lf 8523751489) (lf 684626316653428752)))) (node (node (node (node (lf 1138821) (lf 7822203192758487072784) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 954873077803057204) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750412365) (lf 6494019607249497178132) (lf 53331750412365) (lf 53331750412365)) (lf 3195157)) (node (node (lf 10403029131) (lf 900803493190074392) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 927851479636181056) (lf 131404458745999) (lf 131404458745999)) (node (lf 2023641) (lf 7231979452087373643814) (lf 2023641) (lf 2023641)) (lf 3424585)) (node (node (lf 97317584773261) (lf 819741997895434270) (lf 97317584773261) (lf 97317584773261)) (node (lf 135801968418983) (lf 116010289201200) (lf 135801968418983) (lf 135801968418983)) (lf 1892547) (lf 79169334018064)) (node (node (lf 10805747853) (lf 123151745187884) (lf 10805747853) (lf 10805747853)) (node (lf 117111478853765) (lf 720654015100207116) (lf 117111478853765) (lf 117111478853765)) (lf 1076488969238724782) (lf 123158389325882))) (node (node (node (lf 2483200005) (lf 79169132642320) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 123153758814260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 7231979442191768993812) (lf 62128917192721) (lf 62128917192721)) (lf 3227941)) (node (node (lf 1171471) (lf 1080947480969297944) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 1080987063388209216) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973286937) (lf 855781789896474674) (lf 5973286937) (lf 5973286937)) (lf 3539285)) (node (node (lf 46730922074131) (lf 8265042151815214858270) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576115755) (lf 950363986388828202) (lf 34638576115755) (lf 34638576115755)) (lf 15369543845) (lf 954870333587488792)) (node (node (lf 8191210140627843072142) (lf 1008916274136809516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453641) (lf 792721504743063564) (lf 44535120453641) (lf 44535120453641)) (lf 7986913395) (lf 1080973874818842696))) (node (node (node (lf 2617368583) (lf 7822338300747308433424) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 927841587252805686) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178579089) (lf 882798996190953514) (lf 132505178579089) (lf 132505178579089)) (lf 3506479)) (node (node (lf 113811198713999) (lf 8265060162915189489688) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439284441139) (lf 1080977168723214414) (lf 32439284441139) (lf 32439284441139)) (lf 614427) (lf 3514795)) (node (node (lf 10268893319) (lf 1080956277062205480) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148527) (lf 5460866824533992112136) (lf 34638576148527) (lf 34638576148527)) (lf 15638257865) (lf 107212987940894)) (node (node (lf 88255274414894044227608610) (lf 819750793585803310) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 7231916387398939181068) (lf 1663051) (lf 1663051)) (lf 16577880247) (lf 131954482593904))) (node (node (node (lf 92918464454791) (lf 7527028270378879615000) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318524510351) (lf 1080973869248479290) (lf 97318524510351) (lf 97318524510351)) (node (lf 118761551708356) (lf 936856485370658884) (lf 118761551708356) (lf 118761551708356)) (lf 3359035)) (node (node (lf 26939175837705) (lf 86869874671646) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 116007872921612) (lf 64325255864357) (lf 64325255864357)) (lf 1843297) (lf 3252619)) (node (node (lf 972861642219094152) (lf 918826688061112360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356228145) (lf 7674584199774221926408) (lf 35738356228145) (lf 35738356228145)) (lf 1974507) (lf 13086703668)) (node (node (lf 1035927981531660455) (lf 1080963973643681844) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 936836692953399310) (lf 1695823) (lf 1695823)) (lf 3195139) (lf 711647910256951312)))) (node (node (node (node (lf 1204359) (lf 79169132593168) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 927853678659469364) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523123217) (lf 7674611227969055965204) (lf 44535523123217) (lf 44535523123217)) (lf 3424537)) (node (node (lf 11476787339) (lf 1008889885857579032) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 109959619084352) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728663) (lf 801734195918815274) (lf 1728663) (lf 1728663)) (lf 3391821)) (node (node (lf 114910844690577) (lf 918821190502924318) (lf 114910844690577) (lf 114910844690577)) (node (lf 1107989974220062870) (lf 116009483042852) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1089999768121016514) (lf 1008885487810928656)) (node (node (lf 87971266199692) (lf 100064014286892) (lf 87971266199692) (lf 87971266199692)) (node (lf 7822338331541218279556) (lf 6051198665889813790732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7584210993) (lf 112163272884288))) (node (node (node (lf 10000343173) (lf 1008885487811117072) (lf 10000343173) (lf 10000343173)) (node (lf 128654538793098) (lf 1080963973643714614) (lf 128654538793098) (lf 128654538793098)) (node (lf 132505178595533) (lf 801730904363253796) (lf 132505178595533) (lf 132505178595533)) (lf 3162407)) (node (node (lf 43432789811215) (lf 927825091357048856) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446929) (lf 927851482857455688) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368537) (lf 7674728344649111994430) (lf 14564368537) (lf 14564368537)) (lf 3473751)) (node (node (lf 10182981059645083369476) (lf 8855355976573503766558) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751532957843482) (lf 1071972721200316458) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7449927719) (lf 1080971123154092056)) (node (node (lf 15100813471) (lf 1080976068271767596) (lf 15100813471) (lf 15100813471)) (node (lf 99135164195684672269221896) (lf 1044923083876270092) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 64329148440629) (lf 1008918479804039244))) (node (node (node (lf 7305658333200028598407) (lf 954842294296150032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123601455) (lf 8855446061760190873654) (lf 61027123601455) (lf 61027123601455)) (node (lf 8265082710607389065360) (lf 801737501433020464) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227955)) (node (node (lf 113810124955783) (lf 8265069170114444247064) (lf 113810124955783) (lf 113810124955783)) (node (lf 12215279762) (lf 1080987064327864416) (lf 12215279762) (lf 12215279762)) (lf 1663131) (lf 3309923)) (node (node (lf 12282224791) (lf 92363272126504) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705583) (lf 720654014831771656) (lf 69823216705583) (lf 69823216705583)) (lf 16175145161) (lf 4496818220)) (node (node (lf 125355601207428) (lf 95665967808558) (lf 125355601207428) (lf 125355601207428)) (node (lf 13758980235) (lf 7010564465713276665868) (lf 13758980235) (lf 13758980235)) (lf 2015448) (lf 6715299469142098378768))) (node (node (node (lf 92919001391241) (lf 83566373732376) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221927) (lf 1080976068271767610) (lf 131403519221927) (lf 131403519221927)) (node (lf 729171) (lf 765702104391434276) (lf 729171) (lf 729171)) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 783713205037154334) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11363716797751741530132) (lf 950349691261059092) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 123709958062240) (lf 3219847)) (node (node (lf 2080595987) (lf 92367432974376) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 792708304966385672) (lf 565315) (lf 565315)) (lf 1876173) (lf 13087260724)) (node (node (lf 31338833174565) (lf 113254932627508) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 792721505279934484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3350935) (lf 8264852992934283558928)))) (node (node (node (node (lf 1597587) (lf 954842291477315600) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 954876376337989684) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750395977) (lf 7674638249566820237332) (lf 53331750395977) (lf 53331750395977)) (lf 3359007)) (node (node (lf 24740152582149) (lf 7527091320773662916632) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941189365777) (lf 112158642372672) (lf 26941189365777) (lf 26941189365777)) (node (lf 1630359) (lf 7231979454286396899370) (lf 1630359) (lf 1630359)) (lf 3457359)) (node (node (lf 7674638256168252850316) (lf 900806791725056030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737953558569) (lf 1004417077119418404) (lf 35737953558569) (lf 35737953558569)) (lf 7852564549) (lf 79173293465616)) (node (node (lf 10551960982613777399822) (lf 109955995140140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 6567707499954620760076) (lf 1630279) (lf 1630279)) (lf 16175194321) (lf 131954482479168))) (node (node (node (lf 13221601413) (lf 918813493921579024) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 954863182198341686) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858284177) (lf 1044925284241702948) (lf 114912858284177) (lf 114912858284177)) (lf 3162411)) (node (node (lf 43433863667727) (lf 83571339952152) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849705) (lf 1080973870188331080) (lf 132503030849705) (lf 132503030849705)) (lf 1777865) (lf 3391835)) (node (node (lf 14295441557) (lf 927828393113272350) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244511) (lf 950363986925699122) (lf 35738356244511) (lf 35738356244511)) (lf 16040911015) (lf 107212987383838)) (node (node (lf 1008894837821472912) (lf 1080980466318344236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912455598217) (lf 738667312487628812) (lf 114912455598217) (lf 114912455598217)) (lf 13724904574675183108148) (lf 1008919579315667022))) (node (node (node (lf 40134926016521) (lf 6198817661073102192664) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 112155286831162) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 1071953479075741744) (lf 1728707) (lf 1728707)) (lf 3359031)) (node (node (lf 7600842263877932630150) (lf 8855392002071987912728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 950340894631034892) (lf 133053122240658) (lf 133053122240658)) (lf 6241820749) (lf 3342697)) (node (node (lf 10330428896601853558792) (lf 1080956277062271016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216672799) (lf 666607515399782408) (lf 69823216672799) (lf 69823216672799)) (lf 8855486620552901755048) (lf 113262784528428)) (node (node (lf 30239724216359) (lf 918829989951537198) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493458500) (lf 76973599031308) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8523833403) (lf 7600743184681767469072))) (node (node (node (lf 7379382255801213173892) (lf 927825091356885016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105904807) (lf 113258154016826) (lf 105015105904807) (lf 105015105904807)) (node (lf 679959) (lf 792723702155706404) (lf 679959) (lf 679959)) (lf 3473729)) (node (node (lf 79724190736521) (lf 900806791724957726) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930791) (lf 1004399483859370004) (lf 34638441930791) (lf 34638441930791)) (lf 876647) (lf 3441023)) (node (node (lf 1302683) (lf 8265096200508301541416) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 936823494652919816) (lf 1613893) (lf 1613893)) (lf 62129856897103) (lf 1008913531129298998)) (node (node (lf 31339370061861) (lf 109955995140148) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967695) (lf 87970863284244) (lf 131405666967695) (lf 131405666967695)) (lf 3211529) (lf 756683906530738192))))))
set_option maxRecDepth 524288 in
private def p17175 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19545bf81fd16de021c5bd81ff040508960f7824916fe021c5bd836f0caa07f45b781ff047a042431686f70ca20aec15c8225051a2d6c0728d0a844b09545bd41ef96fe021c5bd836f0caa07f45b781ff03de2dd411e824d021218b437b86510576089412ac5971715089629f808716f607bc5ba824d16fe0dbc0fe8b6f047a07fc32a81090c5a1bdc32882bb0b221b620f7cb7f010e2dec1b7865503fa2dbc0ff81ef19ca2d6c671809116aa080e12180e502120ae4680862c83df021c5bd825704aa33c20e6c53d0cd904265bf81fd16de021c5bd81ff061d021e32a81fd16de34245aa802d03de0704043812905ba2e342d685210a160742051c09909b1021e5b0825903fa2dbc6848b55005a07bc0e0837116ea2e3412081cd0c5618b431786310dea1bdc37786e116d618fc36d86050dd207f45b78d0916aa09641b88b750482021c290802d03de16ec2e085030a02119c5c3852b0406150c16482c70212038411280a3061a005c1ee85788a8716442d2854317110dc6136832d8ace08d2101c1fd16de07041248279045e02345ad41ef84b22dfc0fe8b6f03ee080c5b881ef17110c3e0fe8b6f038234840e6425984b219545c28b7f06e2263212cc1fd16de0c3c5c28259044a2b74130c56704c109660fa865516fe07f45b7821516e20bfc12c866906e20cb2187cd0316fe07f45b781f716e2080c5c4853d0b4a14942af84bf0bae16cc18782d89a3304a416e85b30bad340e5c2865516fe0dc44ab466d80aa07ca334c1c10cd219b437a86e10c6e18c40f181e109f600040e8410983fa2dbc0e082c9058e042410a8b5b1a322dc232acb7f03fa2dbc1778b8c83df0c3429e821504e607ba12ec56104b919065c58b5b04bf158412f808d045d096e13a853d042a340a0e7c04f04b6070432081e509f613fc0e786551a3119060e086370c721bd437b862b0c82073c27e8d188cd70cb431686f70cd53466046825b045d097612e85371a31347e2e684bf0aba176204bc0971a3d1a2627f81e88cab195431540898d8a1a22043c087011602245ba8b5b0ace347e137823695bb2dd41208d0a95b72b6c56e8d0799e6159c2bb84d88a1718c43708d06802f142c28881f3002e0b7a127c249049e005600a801b03e6143416f424f849234a40f9801700aa0b7c5ad8511049e347a694c2490a1614fc11d8b8b04a22dd2693c1fd16de3496121823d16aa2dd4691c0910bd934860fe8b6f005e00b45b0819516a9347e11d8b749a3b2dec0ff8b7e9a3707dc5bf46ed8b3a157a329c2d305f62dfa2fbc2e9171917562fb86ec84c7175424785dc83fb2dfc0fe8b7b06e6194c131898c9a33071431b863f03ca345e002822e9a2b2e2c1478b5a9a2715845c54d1183860bf41694d0d84920a1c0278b851a1a07922f7c5ef0015343e0e1824903c60794181804f170a0a0c5ad46538a5a194a686c537050a2e2a143c24903860bfc0f181e10a6e013c5c5828716b5194e3298d0b96aa34260c98b6a873b0de41f5839c87170ddc28f84670715194e0fe8b7b047e2dd42b3865303b51bae1f284d88ca707f45bd823f16ea003c11c461d8dea194a2fdc1670beb17ec30e45bf8b7e04dc2fa86ea9a0f1ba42dd4d058dc21ba2681c05503e1340637b86508dcf1bd431b426384c633fc5b046e58aca136236cc5630b11184600d823884c7098c5bf41fd96fe33fc5b081fd04c70bc45c641fd83fa083c67b426184d608d20fec1fd1719096612c8b750492098c1308cf08b7b00f40ed41fd96e216f45be81fd05f233ba301c6550c0514be1bc80450a5e0e622f8c379008a14bc1cd45ed8ace08e20feccff16c207f423385ec83fb2dc40fe85ed970e0f36022852f03b507f60fe821b171214cc28d81f5038633fc5b080310c2216442a186d90db617b42f886370c1e0f3400381368c2307f410d8b890a6607d40e186110bda18dc0f183cd0492013c5ad8d0116d5184628d86e50b8107f667f8b6116fe33d45c3851f08ce07545c481fd0b8117d62fa861083fb07f429981c30dca1b9c2f685f10c6e1b6c0f185430492164416341d58a52075232ac6f50c7d16f60e18cff16c22dfc09385b105fa0b5432985ed0dca195467a8b870a3e119c2de465596fe0bf40e185b119fe2d8409382d50caa17c431c86530bda1b640fa821b1712146c29983cd0a86078c0278b6b0b2209245ad8d0182120b2267fc04119fb14b40ed4cfb8c721bdc32a4cf9896611ca67bc52d03a933d6022852f03ad33ce2b6809b047133c65ad8b8b012e1632677c2d705b2004428381da99db0714027825b03c933ae3038ce98dfa187a673c09b09b1339604b8ce38ace08ea670c48302c91a46371869084972dc45bd824b16e9337e0638cd899bb13a466dc4bb09ed33660bf81a899af13ac6654cd5830e00821e6c53303cd0f1e1e6848d078d334e28d85468ad315a426c4cd18302060c010454b8df21aa22a4c54b09f61522350c3d107c117e62fc86a0999f12e4274843b09e9333627583a307aa10cc2014ccb8746101a664c4e9088a13d22c6c56b0475162e2c6850b0b15331e0b38cc58c3e1bf43094cc3898605c20b9c6270d9e1c0a0b5c173092205aa2bbc099047115c62b885770a2d330618d833b059e0c2265fc345012532f60bf81aa8127052c0ce408f811e024c26c4cbb8082076a65cc12905b5) (q (ReplayFast.packedGroup 6 0xa0427b84f5100e06dc205805b11d6139c0b4859d039a11044cf89a1134612bc1d083d1016e0fd434c86fd0d16181c30983b901f60824376416990f60c0c237830309d212ec140880713520ad443d805b059613d427b81b711d6051c0b484e70816332421d89a113460f4405b80fb0c0e1bf430f869903420fdc2f089aa8ddb06dc37681668ddf150413146cd825a065a235c46b10f5177636689a8836313b40d8446b934e0c0c235846f86522632235c7590d9a26a42ee899f00c211ac4d284b50c7e11ba235c5dd133e03fc23545dd897e155c2ee46ed828e23aa042c4ed010903fe099898c814f13b412980a701fe00840a98cd88dd302ac0cb46d98eb204b40a0813b02c605140a388eb09da06d412986b08da7066c26783f48d530e8c21f83ca88df1174145846f0ba6050429386518aea0e62235c4db08b612b40af86150df21aa423583810ca10ae60a382b88cdb04b4099866c8d9b17944d546b1830e0082356c0a90282065a34fc0a700411a3e27583a30945112e3028620830f13b40c341cd89d2112a063c3a10d420edc0e686968183030406380208d1b139c0a3819c8d1317a42f589c68d071bcc347462786ea19140b344738ae611ca125c62704960dd2334c5850cd119c62e685da8cdb0a2c4d2466b8c761a2a334c4ed01b2332a333c45b08d5198e02f80fc8cbf1354251465987420ee232bc63b0c0d195609685f3896a0a2a049c0931355002e00586c50be5194e0a381628127139c1af80928ca315d44d0464d8d9e1ab2306c6830c1918ee37e869882d30c0c0418b7700b6017c43e415f82d211ec0af435d86ba18ea322c2f70cf9124624884a10bad0f6e26c856f0aea0f6a321c63f0bad19062f389c28c7f15cc2b782d28c77077c1854637887a335a317c6e30c990c4e1ea84d886230c44250831280e333440cb406d80e201b4010462982f2185a30dc45d19f1185e18483350cc2181637c867088d3116c1c084688bef1bf432f45ad8dfa1ac4243459d89d2114425c84f48b1b1c042a9c6e30d3d150e02e81668a7f115427c453982660582285c53d0abd140e221840689ff17342eb444b889613d227ec55308e715bc28b436f80ba0582197c38118dd0c3e255842b09e10c3634186288607252c13189510bd2179c4a6894f09d212ec2d184f485f71bcc33142f78de6185a169c5cb0b92145a15dc4870c261bf4358425584aa187a15cc4ad09c205e413e819c851711742394289815610e41ea83ec850f052c0f4428588ba11ba141c6cf0d990a060de84f680ab158c2ce805484ff04a416b427d998a058a137c14703d102160da8cbc8107020c006808484bf14e429286ec84bb15042ed4259898605b212bc31d0611095637e86c68123130c048425382aa337a0c3c187018206a2127c6830ccd0936366824b8d9e1a0211dc4e90376336a118c4bf0aae176a112c6fd0df5088609e81390041080e27484f683df0e8c1e541e989ce0cfc0bc819c839f0b3c17b41cd8df21a32095c6a90df21852084c14d02d902460a8816c811b1b3c31340878c3e1bf433c40178a2204ac16e4003802e2dec0fe8b6f1a4a000a00ac6cf0c35000e32a801716f6000c5c2801516fa07f45b78b7f05f607fc1b7866b061d01562928578802f000c5c2801516fa005c1978adb16e9005e00a8b7d171a16c40fe8b6f05d2000c5c282490382021c5ba801716e209d402a8b5b011a08c432186ef0cae194a00bc08716ea00545be8b8d0b6207f45b782e900062e1412481c106060b4c32c86e10c7619140488b5b04fa2e2c2b08537002d0246046804f0d1208c2043c01516fa2e342d881fd16de0ba40018b8504920704137826b04e22d6c5b88b8b0606013c29b82d319f607a202ac26b04ee344c5ba401783d200141184003800607f45b7801704e6346c5b84017800607f468e8b6e800700545be81fd16de07040018b7104e609fc145828916f62dd45c58b5b047a097c32186ef0c5e005a001c01516fa07f45b780030bee01545ba81fd16de0c3c0e7862b16b61bd4147825d1715000e02a8b75002a2df40fe8b6f038208f45bd827904f62d6c5c585610a6e33b431b86390dea1bdc31586d30caa2e3429085b103a2000c2824055802a2df40fe8b6f04da0a145bd8b8b0a6e343c31b86f50c560154121824c80ab00545be81fd16de005e2fb830e802b07f45b781c116fe021c5bd81ff0caa0894084862b0dea18dc00a8b71002e01545c2809116ea0a0c6868b5a812301545c28017002a2dc432a8225021218ac37a8b7f03fa2dbc0438b7b03fe09740e78d1480ab005c124801516e2195411281090c561bd431f863716fe07f45b7808716f607fc0e082ff050e078c0f08b7509fe345a00bcb7f03fa2dbc0438b7b03fe00541108017049619544a94017802e33945ad4017802a2dc432a8225021218ac37a863716fe07f45b7808716f607fc0e08253039e013c5ba81e50a6e2e2c2c6809116aa0dcc10140158caa089408486310dc21ba431586f50c7e021c5bd81fd16de07040f78b85061a093c0e68017002a015411d8b5b16ea023411784fd0a0616ec5c641cd83de2e1432a8225021218ac37a863f03fa2dbc0e0827f05160a243208b7480ab01540e6822903d908960438d2716f507be5bf808716f60dbc0f78249044a2dd41408b5b040609366918b548407) (ReplayFast.packedGroup 6 0x26ac1af858107090e4636281b702ee1b14222899f086a268c1d0887b095e01bc403805d09e6102c4758147016e0c3c17b81610cda26321c2c1a107ee0dfe2a98624825704ac0af432f86c60e120bbc0bd02ed0c3e311869d061d05de362815b82d204762ac826282270e8c201410d832217ca083c149063a059a081c3a107e902ee01d839680df01bc20580bb09ee06f405d40bd897613d205dc9a700de05a405e89a90ab215d44d0841f081e267c05d89a2817b10a420c899f134601ee03d84bf0aba1aa205dc07b097e1aa2039c4b1040501be037807189760782037c9a7023a21ec05e80710d960bdc25680bb00de0164083811302c101c637684db00e22692037c06f10f612b405e80bb0eb205dc4d281410276263403886cb05ee1b6418e8995020623ac039814702c101ce3ac80bb028204ec43d898d095a02f403886cb05ee1b6418e8995020623ac0b486c70c7633a425a815b00e6347c338828480e7112421c80ab133e268c1d080728207094c0ab86b080e70c3c05780bf0bfe0462038c4b50dda13744d083e7050901be05e80bb02d21d64081806f00e604340384103820605de43d84ad017a05a426d84f10d92152c333837f0602267c1c0817713410c0625f855d06020f2208ec12d0a9a040a089c145028e14fc47540bd817613dc08980bb17f602f44d2839110f605044c6831d132a173425a8c71050a1764177852703b630f2089c12d017a040e2f989a4817b269c05e832f09b621ec25680bb02d22dac278807b0d96267c34182f702c2120c08940bd934e136c43d84ad09e205a402c832f0d92152c333810313421b1c31d8ce9017602f408e88ea865f11941c880bb02d221ec3ac812d02ba2dac037807300f633444cf86e913420e5c1974229899e0fd205ec6c70d9218ec2a5866706fe040c05e89a1133e02ac14483ed0452046c4d183cf015e0fd21c8c0bb18d10e3e00586c0871b149c1cc438583d60c5a1c1c3d107e50c0624e85da84530e7c1d089a3019a0f54201412f8256199a089c6ef0771040e1bf8381017a267a07fc3e309b102f62ae83c6817721ec0da81bd11d6269c0a384ad017a044c08189a5017603fa081c0bd022e044c43d81bd134e06d44758147096a040c142887b1342137437686cb05ee12b433881690aba0e341c786d2820702f40de8177134d02ee43d84ad134a136c37686c70d921b2c2a582f702ee268411480bb0d86267a05dc63b19d2116c43d814709ce03840b481f50eae1d541d58453087e12fc2ae83c91352268c1cf83d1061e16b41f98049017604bc333846d02c60e0c1c285af020508a64d2887b06fe0eb20bbc44f0bb9040e2bf85810afa14142e386c10602002c0bb868c817b21ec0de89a7095a06d44758147017a08a425a81031342137437686cb05ee0584096828a820721ec0de89a7036a23ac0a384b5131a0e4c25681690eb202ac1c8810300de01cc03d84fd08e20fb409d83d700410e4e25686930bea19b40b0439182d21b3c2ac82c3072108a643d81bd134e12b40da88eb028e269407fc4db0dda1b2c17b80ff02c102f60de89a7036a23ac0b480590d9e156416180bd134a12d41c88393050a05a416185590a5e08a21c9c4b5079612741184391896a0a140b4839307221b4e0ed8228817b21ec25680bc8ce3263425a816910f619b42f9816302820c741cc89950aaa19c2367c1bd0d8b17744d340bd89b61bb436386c919d218ec2a580bd133e04744d086c387020eb607f8666823b21ec05e899f00b2051c0b480ab0a9a199c1bf83ad0512268c18780af017e04742ffc2bd1311153607f887a817b016443d814701c205a40fa87570eaa0eac25f855d0d520f2c1e389a3073e0dfc1878667017602f4097c027025e01942f785fe8a070e8c1e144fd933e0dfc01d852b076e0e641cf83a107ca100c4d1435d8a9a13f2187c4e30da5029e0da80a685ab17141ae42d189d6140a140c4e1061d07862748280833f139c0cf41c3838607820e3c1c705a908be0e382d083cb070c0f241e38386078a0e2c1c5045d0e1e1bb838687130ddc1c443f589c60fd2236c45b08d9068e27381a28337139c0cd41a189ce06822f1c4e50bc50fee27183fa87f3138c1fc43f389c60fca1fbc4e307ed07460e081d08d7f1b3c35f46b98d9e1ae22f7c6f70bdd1a1e37b86868c1f1bdc307462d8dee18b2305c6e30c1518f6371863c8d6b1bcc35a46b78df21ada34bc6f90d2d196e37c865a8c8f1be432346bd8dfa1af2337c6fd0cdd192637e86488cef19dc36f46018d8a18022e3c6e10de2171a282c6d50a091b0636b850489a71b0426946bf8d86134a35ec6bd09a51ade35f84d2890f1adc24346bb8d76121a35ac6b5090d1ae635c84868d671acc24346fb8a66079e0e181e68deb052c0cec4e703391bb625684f189c213c234cc17f036606ae0a681aa8cd3139c65f461f898619c22dac43d0cd10e2e018838a84a713b4129453f89da33621cac37907290e6e1bc839a89f311842da44f789d213e227ac4e909e911d622e847488e31174238439786f20e5a1ccc3790731100e2758402880b13ac202440189d61002203c4eb080d102627584088973054466141af89da06ba237c4ed197906a627681a8835713b40d541ad89da06b2235c4b9199105a60b4846a841313a40de853e82d313a443d83030976))) (q (q (ReplayFast.packedGroup 6 0x2a92658c38111b9273e1a289ce8a6f0cfc29b4c958082074a642c14b068a0682640c119024602bc20583f4961b0d345864c6f867e0d3453842b385660a944c14c2d819e16141684c27874210341db4a6b86aa27722bbc5770852104c53e457794d6106453745678ace15da061c11f0246030c028802084cf188431286050c5e0cc413382cd03ba0c52611c02903a1127624e83ec97172e2c0cf4c0d885603f24e7c349139d15360bc854c870710341c1466d8cda19e24d0c3a106fd0ea61af89a080fb01f41d4437f816e0f441bf4c058562260a5e9c2a510050dfe0d0837f17a52fee15080f897ab02dc07c4bd388220fd2338c42107a219c25e4c42101f92e3e30380fa971b0d341a489d6971733ac07c447d89ce0f4405b841116ea066c23e86b70c412ac6673823294cb0f44035498b94ca0a8c156898a94cb278c14e89c28b9f173c532834d1511173e19f835915611626287837b0a260df42c44311862e0c442e782dc971321c402f87e089a71ad426943bd8a560e52094c12905b90e361de838c970f051c25e461b8a5611d2297c61b0a5d2e162c280cf08092dfe20f842510312d6e21e8b5a96c310f45b047818f020082297c52f08e92df60bc8a3696f702d40cf4b77845a0cda475c50711d52c361a2833f147126664cc8b0d12392dd61e880b703360dfc1fa42b385660ab41814b71827605040104b6f86f6117c2514b6b892a118416e8314961b0cfc586406b88b6137c35b406980d200040354b618b0a171a1edc4d906fa0f6a5adc58519ad06be0ab8363035d2d5e0ab836308dd2d5626b81a88def137c37b4b0d86760d04489498d868e26321e3c4db078d1ac60a586b0843300e410c43d7894a136c1eb4253836a094a084c1b3021111c61e88470929b06d40bf894c95e7156c61682e1181916262c4840895bb114c1e242278ab2089a2a6c3590a9912de20583c30aea12dc207841f0f5112de3d984130f4d04fe25b813e95b70df422f817f09b10f161bc837b00f213041e243c386f20dec1e1451782f214f2281c5030bca17ac3d285168dc7130c22f837b0b9a05442514259829a096229ec6e30339140e28b879d0bce1f32222c79707021e6a1ecc7bb0f620e043e440c5818a0f642014333887a140a198c33309a20cc21cec551088907c601f852b0739075e29e820f0a52075c00681f08ea72c24588823d161917562ea863480db1d4c03649b582f21a324d5c529043a00e40eb49178682245a4d4c6330c02018a4d3c5a50595269627687850f4a0d643a049a3816e2bca4cac4ed132a268c4c6895392a624a24d1c99509da243c52189a186b228ca0f6c36114d1020601b808080a7014c0f6499f8a4216c42dd499589da26544ccc34d068e0d04486499589da265451c833f12252656276833b068a24724c6c35f06a624524c4c04b03c9254e1a88a688d83012c0f341c58ac20712132c04f04ca079229bc34d12d5079629b81e48b331b1c183c4a50d810c1618384850609025e2b3809688e30e8420983f4850b12d414243c18782149c01d839a827f04fc23845458b3215121e3c4a5078d254630686d08dc7129437146e9886a13d2326c23d047e320401e8bd484e309c411a456b939608b44fc42358ad608d210cc21903a5156e2ad864d190a0bc4602464d85de0bb4613455b9962308c1798c808993131427843a98ab61ba206bc0d701a600820aac6250aa6188c27380b707421ad426483f48183127c0aa840307b20082054c64d018219340d781ad02aa3352053c11f024202a405340c987520324201403d807a33f212ac2550dd9253e22583348d3f02a434f464d82a611ba0e7c46d0c9a073a36ec6010db923e60a4814711f1253606581ac9297113427b48eb8a2215e243dc18105ad201e5e9824119291d6611e824317911d5e007801b02851d561678c6484fb051c13e868c8dfb137c23646f9859e20a20b1c14902c51bde1c086668de7110427b465d861609942f1464d8c9a1972378cb8f16ae03bc5f546e9874610f41e546e384aa1b021e1c4bf0aae0f0a370c05b01f51b7e2ae89b28db315d44da416182c2059c36bc2e306691b562fb86128da71614367c43708091b362d282628d8b017c07d46c38da2183407d46c189b613c2358c35b016a06822bec355033d02263608089070d056e05b815b07ed12f605b819a872705e41c9406f8afa01bc25e820300de06ec2be43998a560e62338c0b702050eee1dd819a8cdb33a40cf45ff827e17ca2eec5750ae60e622e3c3a3080116be1e886bc8afb1b1403787590aab130c321454d816e067a1c1c3a10705141626184fd8ab2176a279c289093b14ac1cd444f81a20354010444984aa13c2222c5550a2d10fe21284f0878f0f1c23643d78cce0f1e2a586c909e10eee24183f4875b0d440bc86f482b7133c0cd406f82b601bc66e86c487270d64346416582920c740b24391807e0e621c2c09d0d9905de17b830e82d3035c29f4113887a044a049c3a1016e0c3c34183b880df056c36281b700de04344d2406f90f623ac0378391134205dc36289a90816201c2548169133e01741c083850b8617344ca89ab06be26640bc85df0126188c04686830e060eec2c985e2870b05dc27985d682d30e444d0887b028e05dc36284f31352102c037880702d210ec2ae89a30bb60f4405b85cd132a) (ReplayFast.packedGroup 6 0xd340a381a10c4a182c31182f70962123c27a840b10aa291421d8a4d06fe11e4355c6ab13dd215602e854306e603ea429ca41069a051c0d084b10b86123c23586e9148a2934257815490a3337452b46af8d5e254452b484f80ba3032258c4b114ae1abe3578a4090970c9c421c13304f91abe2f48a5a8d5729041938653025a04cc2f98a52896327bc4a889111482296c1a686ab14a612c42eb46ab948208ec4518327026612a45be827c8967051c19584b28d1f149c2e945f5897e1a3a1e5c3570b06177c2f143b78702107c27786ab0d5e1a442fa8ce1076d002625f83ca800b002400282fd038e14040f34835836614fa1bfc34d028e0dfa0b4c41f060d053e0a78168904f23fc1c08904903f05344b2480f829a06a23ffc15503450aa61548975055e1ffa154c2a70552211a400cbaf01c62d9a3fac7f51002243419e88f090030cec1a188f28feb0cfc4e74095812a05fc06e47e1986a31241208bae8db71484611410f93a623d41a889d08203043c08081a88967016c2548cc713690e2610d81d48707009c28d83b508ce0e2436d8546852b210c0b0c16110a617a442b416192a21fd441a833f02f212cc11d884f0fc226d40a386210c461894674860505ee154c33c80bd0816215c2f385df10aa1674220884b103e214425783a1064e058419a833707a20e0c1ba8801059e08ac12883f50af60a64413880f015e07ac14a4a3d888202f24a8c4bb0deb06dc101461b86860dd40438a3c8967215c2ba88550bce210a23ac36312a10fae18d824b0de90e4629282628517186c23a828b07d612cc1c848c391862006400806100b6212a461cb8911850e6e293839a95632a9456685e9159d074629082f3005e074228ec51d03a11b0617e86c094d307dc0e841638642058a51ec0bf029606822a1c4af0a85266626e84250dd9061634b854b070902060c281a880a30144040497197f209fc6314965836a14fa4a8c15701b21e8e0bf81b0825704ac27746f9906e1be441047a192a203e2360c6e70c3a1b0428081c687c3077c4ae4385870213bc1c283e08d0f05fc2768233030e125c5584049809200940718064870f0e1c34386388c5f0d9c23745178296145a2ccc40b0a7916362768ada8aff130c2eb41d98a5207622b6cc0705d6322a0d6c17f035914de6208bf308ce30ea185c5c50615132627184dd0b5d10ae2158cde88f7127c0d4419f8342067c2418485099e13441fd858d0bc50f1e3638964851f03846768a93085a2aba11bc56d046d0a360bc833f033d066e1e3808901c2132414681790bfe01bc2ba83d3060e10bc6768ab3199a10cc2ef8359015e15ec0cf8625061a18bc3828cd50bc6276c2e185c5051e05440cd43d3955a179455543c789921b1c674828d075a130c2ba84ff051f290c2f28a40851b29a42f2857514cd066e6668433051a0a3c18b40898112106c217819b0bd210bc20d8575159d0eee18d8374833b155c30f419b8aea2a92044c4c90112066c183819d0bd217fc565419d8bfe2a820cdc4c90112066c36386cb19d21a0c1dd8179075a067423d8483078e17a452785eb0c3e2b3c2a085590aae25f46718ab6878f33a41d68aa7147a179430f8aa50a8215642ab897119c62a3a1ddc08914c217a453f419b83360d6419f8aa6833729841a68a7e811313242ff8089060e066c66d85750b3217a415ac5eb15a9066e54285e914c5022605b84c90986139c1ee86c70da233a467883bb02b6183419c853702f2336c1d6857d0a9a0cfc0cd845b09b6290c3d087a313ba051435e85cd062e0f4c0f5897713322a5c1188ab30afe0ad45ea80fb004a01640b7812d078e0f5c0448a0a8a6f1b1c678815b161a17345c68537046231bc1a68d098bd62a2a044c51f0b6e0222637ca690b02299a5c6cb8d0bc229a229bc6c7099233c46378b0d0b9a0ce40a8831703d614da66dc359067e17fc55649658342067c23d8cda82b718ec674815a8a6f1b1c67880b70da218344b285370d8b0ac436249658da218344cc896498df31bc52e4b0d961a0ea4534499980be03ec153806e8def2c344cc44ef894e1bda036c07700d9055620b81548183054c06040c7881a031a264c19909de03840df44ab89561322681c4810bc5132621580b709913406680885d8bd217ac42e4d019092179442345999a0217942178aa70b322ab2680caa515562fc620d859992f21662264c3a1099125e620d8cf08a9f12fc2a74801900201744bc454f8a9e176a5c9cb9301de2fc267dc46308c20b6a65ec5e90bd628c2191c5751416179450442d586460b52640cc81197a2a52640c429190133e602d832302cd33c631d8ce9016e08a60d0819f090608a25fdc147034128ce05a8bfa86ab0d545194ced99da20f42178a9499db10ac21488468873033c21c83d508092f5620d8bd499cf0aac15883028d9f0f54367431389d60c4a1ddc41b016e18ec67484d1099a0eea369c3d50da51b6e34386da82b702dc0ad848307f115f60bc857c99c7017c1dc443387aa10cc2e34cdf80ba03ea264c62519d2154c36384c907e933561aa8cd499b3106c26e84f10d8e33a431d8cd8887f137421f4cdb898e13c266cc3d119af02dc1dd4cd5853e08b41344ccb8d8e1bb22bec0b50af933262ba8a00997b10a465e4c8188322a3a0b9c1730345027604e8c80997f15d43cf4cbd8826)) (q (ReplayFast.packedGroup 6 0x15042ed85c302aa1ad426584bc80e701cc086806f09560f1c2f380711015043603983c70976158c384864280e70a341e3810d00e50a3614684ab078e02f403785e707de0c0c02e83c7017a12ac03785e7060611644df899102570c9c0954459878e12ec05e84410ebe190a181c3c7060614da1f7c4ab078e12ec037834d017a102c07083dd07de0dfc2cf8cf108f2184c2ac875b0c8611622acc4ab078e01bc2f3859d137e2644210c3270266194a181c59d088226b2146c4ab078e0a342ce806f078e179c11d8882851b0f1c146823b10f90a3614684ab078e02f411d887f00de11042f38882851b108433886a3061a183403780b709560f1c25d85e7190a1b1414683030b4617342ed85591335168e1e3823b10f10dbe257836e8b3f0e841bf456384120f1a0bbc0b7082e0e840a381770a85152611d83c68a8f12bc02e80928a6f0f1c4d88ccf137512ae1e384bb0dea23bc11d8885028e01bc0f0880d0ec6098c2eb8643133a17344e3833f04de265c1b482b70c460c8465482f70596150c36f43c78956081426183c700de17a43b1864289570f1c344806e891f109429e43c780de27142f389c3040a1d842aa438d8c7e14121afc0b7095625e41e342d582920b5213ac31d06bd0816102806f138a179c4e188810ec2263c193811d0c86123c13a420580de14dc2f485eb110a27044e38993064e1d8c4c98205023a190c181848f071914de14283790a6e17a42f584b5138d14de1428379138a12d4320405396d2014c62344b5896a190a298c32b049914be02e83a10172105c07d865707f1149e19085198c8a150a1fec381018d00de01b8142825704cc09542758ec20edc4de8275060608c44d7806102561b621dbc4b5050a17cc2e9852704620504328438d895a08c44d98061076e0ff21afc35f0b8a05241c6450b895a141e0a48cf888cb19b41ba43fd8aea26e21f4c4a90ffd0f6e2e2814b068a0e362ef838b859e18a2126c375049a0c1a1c4c4dd09e109d609681330be626f2102c12d026617cc4e041838ac616842bc40db93b6278c2f489e6815b0fa41c64095824e1b02047c03903a5012610a850a801b023c0568241001a01245b2809504c502b6024800d16c61bbc61f8095843e269a024c00d011e0124120826316122c1c2d285250af21b940c58c39188201645f9816b02ba0bc40564049811e009402c800d186601245fa8c5505e6025462885a5189a05ac0ae80ad913622342f38898812b148417982050a3a18c431a8d050cee17042dd846508ce14046278cd307560ef2024c08f18663154290804908ca313417782010b82175436d404998aa00340478c33189a0bbc10086db0c6218cc31a8d050c0219dc04a8c5100920eac1da83bd189d01262a48cd3009216442998be9188609d416440958b4a23ac4cf81291895023e00680678712098a022c5470dba019a006c08f001a00ac2968cfd1976011401c8095047e2fd46278b6501de3154233852f052902560478bbb011e00340158cfd00722d440228bb30a5a32ec5ca846719ee07d404a8295055e03d45da80ad14520bc45d840ad8b3e168c5dc8bb70a620e0a04ac52d197614ba015c02b175a08f45d5402b848608fc619400d811e31245d78241186a14b465d81970302060c0bf8bf7005633dc0ed81f50a5e318400680450072316c5b384670a3e0a542d880a1100203c462b838b14e62fac62e82d70d0a08b404a80db07fe07ac3738c5f13123112047c03d0ea616fc28c8195031a141c42886e50af2023c05683db09b20a2c01a803f0de6214c1fe8c61186a0bcc2338a05144e17a451543fd847a14dc5b1829501d203d45f383fd1879141e2838519961e08f45834507832a214429588530a32141c04780ad00220b7442b823d18c200c462b4857988200c461b4853987608f462d485197ee08f45f945bf807a1d4c6248c33032a2fd4585808f015a3154145803f05e6313c233829505562812018c467006216c609385b105d616fa425c07719851a7e129869e9057057c322c64506e91ffe19f8179109508a634d862104511dc62f38a2e8e0308c450841af819606ba350c5cd0afd02761d083d1013a1a8234cc14b0b8a0d7c3ff413d847604f434c8a068dd70e8420b83f88d3308ec09e814f8eea28bc2f38555145904f6380814f04b204e409e81b3029a14fc34c87770ee217ac50a8a31089e1baa3b8ca0b0e03053c12c8139027a06cc0a6853f0d3217a43b889ff089e179450486eb8aae187c1b3414f829e1bac512814f0dd617a450146eb84b204e409e81b3029a14fc38085e90dd61dc422789c88dd71c042f486eb0bbe27ca380c777141617ac2aa8a308dd7104c1d081b3029a14fc05786990672160c1fc85530e02178c2e1857e829f053c0d9814d0a7e0364357c3670d31053e41586af0366053429f80d3029e08ec2f487750dd520ae0d9814d0a7e034c0a787710dd7088404846af8eee06cc0a6853f01a6053c11086ae84b306cc12c46af8366053429f80d903661a640488366873311742f9828500861bac1cc4663854e198a355c4b119d628ca224c57d084a1122258c34916f506ee1ba808704dd068652d8a410d5e24442f48a5700e220ac258848f1482068405b8a4d047613d4451843b148a12bc51b826f0c460bdc35541a194ae21440de81bb1056228c4298a491482) (ReplayFast.packedGroup 6 0x278a151c81105462162120c32f048231ec11f8c728483090c1208c90805700ac3f043958d1e0e521fcc76b08aa0fe43b3445588aa115e51e800288ab1d943b485e70ed5114651681c91305043e3fa810e888f06d434340318a3e00c21edc31b07b50ea623183a8878713741e142378b12000a04dc09b046d029e0da80a68753125c5b5437f869a0ea21afcc0f04822e72113cba117520b945cf4209892e1362001c44700061cfc10480030f0908260018793044e082400185e709d21b8c1bc87270f220a1405e81cd06be1e3422a876f0f121e1c181870c8413089c2658013003e007400c845104121e042f3878284131e0c0e6877d06be1dec104870b07420dfc11d872488a3089c00184cb02960d1405e8451039a0d7c22a87890f0e2684386445180061e4c2f38790888f2544113c003088e1e3a0f5c1eb044d11362f487b0888f000c3c985e90f090fe62f4876487ef052c29e422980d608a21efc33d16ed0f160bc814716e9058e05c83f681bf02dc2ef841d01bd03760bc8b86811312ac2ad82e505d215b2001c08900061e92044c003049e0374001872902c602243ce43c389be13f2044c14706b205e40cc81630996144c28a850f0a1212b43468ce90d8e0e242818088847312642eb42058316136206ec0dd040a058c00184cb0e2208e4127c58d0e8108e63ce841b06f205e40a583510a7a04fc3cd40dd840a130c0b180030996007400c879d0e221de437184790f4a26943a080dd0bbe268c11c819b0f2d08e626e83d10836138c0bc80b70452336423b86b6840b058c00184cb0a2614542878509040a1e742098379050a1e6c26d85130a2a143c2848503197e1e5c22283d104721a541ef423986f20a143cd845b0c7611c4057881f0f4a1d042ef8179099108163ca8add0a061e7a0b1c23b0006058c4a8874082c7000c26581630e5208140388710840b0de4142879b09be05e40d785df0f4906be0a3847c82c705e400184cb035e02dc3cb81cd0e521e7c0a3841d097a18942a9860b08d6058a0d7c797097608e438841638f2a0e8402e83f90b2e03ea06fc30d0e0a18942a9858106b2340c1fc400389960de4001858d02c6037c12782050e4a0a14243872f028a07a431083c3035e1caa1e1c17909c60f4403585df0e7106be2ba81af0e6d093e26580030b1a058c06f823b02f2138c1bc82850e5e1ce41d685df0c42179c39b81cd14ca1caa11cc44d09e9081611d80df8b1a058c06f800309961cc410287cd09fa177c1e8817909c601ac31086690d421dfa102c0df0f6e048c2ba87ca835f179c39c416381be1d2c001823b0e45037e06f81630bd21d3a0b1c163067e05e42f485eb035e14dc29e814b0d421e0a0d7c4cb0816104c20d84b70f5e0f1438e4163800605862f4873881bf17a427680030a2a007c39c86e303660b7c3c1877706360b3c631400386f2144c28a850f0a1205844a88503000612b42f485370f9e0a1425b83070d960bdc06f83d702c61e0c2e682310aea0f6206fc1330eed000e0b0895109fa145428485130a1e05844a885030f96116c25487cd088e132c3d683a10a2a1424289850f0a061f2c0ac84e300260064127877f035e1c6c03f841700ba037c001857508ad037e38d87cd0996144c00e850f00321d9c2c780df0b0602e45ae41af8f9a132c289801d0a1e06d40d7820504721d9c2c7822d0b06314a127c7cd068205242e286bb049e0f0a223c34106f20dec25f855708f20f243bf805902920c842e281670c2617dc1e1c2570ee90d7e22883c281130de414280890f720d7c3da408986f20a141be8089088e15d405587c70b320fb2223c379050a1c7414a835f896e14f2044c4cb003a0064070841b016e0d7c04480dd060e2fbc3d584470f8d0e26207838882c3152426581610a6e132c0b084a90ffe1dda2a4c4cb0e9e05862f485e70bbe152413781790c42188c31282f70c16058427e84a90ffe1dd20b0c5e709c60de425d80bd03c2102c0b0871d050a158c3e387af08d629943dc416189c60de42ce81cd0ab2158c38983d1050a01ac0b04563828e02dc42a455989c60de43d3828507a201ac3d5454986f21d2c3a6828500e215d42ce87490e0e1d143a183030e79073625d81cc8a8f114c1e1453786f20a143e444fd86f20a143e244f1859e0cec65744878b9a121a265c799099613c43df44cb89961cb43cc8379002600643e185e70f8208242ce8cdd0aea0a1438a87a900fe06dc3d9878b0f7a01743a3834109660e043a88b8302aa0da2265c4cb0f3213c62f487c2899708ec3df44ab8ab62bcc17182e71915121e27484bb16dd11e62e684ed02ae2dba091c5150a12144c287850280eb01d40914459859207ac16543f58f4213c21f7c33f15150f1e0a3854681cb03945a8432f97962ef411e8bc6861f0e841c083d1184e19ac1fa409389c610341d0845b09be0e0435985ad090e1a5c345855301250c0e02e812a82ab17340aa425782920b3c12b428d819a25920aac4bb09f902760a688348127309c02c809c80df01bc4a883c680e7055c2e6832e80df12ac039809300de23b2049c073078e12ec39d864280e70f1c25d8073012607343ae8642821b02dc34c4093895601cc049806f8bce01ba049c549095613941e384bb110626dc0a3846b0dd213d44d889bb0816113425783a11016017405b8093061e)))) (q (q (ReplayFast.packedGroup 6 0x18a1c5c5c909f1002e1b1800a870b137c1c2418589be06121a8c35107150f5e2548842878b10441e243c7867e12ca074c417078d0396378880101d203921e9c0b717150f06193815e866733a4199847f03d10efe2ee828487730d141f543b5867e0e6a1d5ccb3190e0ba465743a58bd228c21cdc68d064e092a1cbc32713d90e0e001844303e10dde15b8c04818b0a141bc84b4806b031401a43558806000a1a7c5e106e90c3e253840d061d0cce27185ae865f020401a4251864a094203ec4c100f901e603c845300110c7e20f824c845f021c11743178aae0cca17fc557097e0cca17ec2a513090b462f382d085ab179c47242d18bd6279215ac34707750a5e4138900845f0a9411742778d920e2212dc89706362282128c2a506e908be18f837484370f844f642198aee2a1c2bb8a6d0aee105453d42178826231a109c05d082e03ea108c14906420d1c313420f8d7e1a02105c5fb0d25081e2218b8484030e942c741ff819e33cc14b40df8a0e1b5416a40dd81be0372034c1790bbe0d6403441b7885a12bc02e80b7078e164c21683a10dd61a7435186830c1a0ee42cd80fa80431f2401040ef81de3162090c5e91289032606485e907a5032615a8aac80e301c454c40c1836e13da038cac700e224d42f489511585025603c809480e301c456185e9158d01c6563823b119a030456284bb00e2080c05e859d148e06f42208ab506420a540bb8ac08183179c5634071818201c414a40c192a224d406082ab00dd03061a680bd0816179c562859d02aa110455a897b1582017c05b8cf1171d00d60da80cd0886032406085a10069030606681d90886030201ac121006a047a0fdcc29190e0b9c65740c9819a110c20282d109ae11ea060c0cd004203045aa80c883ef0bcc65341f595ee2c541758b2283b30df40ec41f186f60df4200800283cf137c22a41d986f6076400141e389c629920edc2f118810766221840283af13e423941d5845a0d5c64940998466339404c81a883a326ac13141c7847e306c61082e5183907160e28c13193a0bac64b41c5838a30641718c98838b0bc41728c1083871734248831683830ffc2c3418f977e08fc63b41738bbe05e41ac894f072505c636486ec82bb0b9458a4143996630a41798c868053050c0148c2482870b841718c08824f08440ea41118702107c1eb410f85b20b5c288861081770a6407a80e9172502b602e88e8812b130435440698802100c2bd80af02e6178a032c2d90b6615fa031c17f0d59013e18d84f0809325c461c82e918d501163fa810f008a0d3c1ad8914808b0d5448740438086011465382e118fd011617782e518f1010e6558c7b05d2329201fc4950ad20b4a01cc32508c900b6263861680530bb4641402780820762012c5eb0341002e0ab80cb0361001e12881c48003001c000852d1625001e0008b13000e00e40ed4007965a000458983cd15b2001c59a80011626009457d815d0912125c0b7849316620f241da888f05e22ce2003cad900022c4c0128afb00162b9c003821100020754589402588ba118c24b84890082050c0c88170800f2c9c0258025000e2ca4077820702ba018c2fe802f16560b8c04a400b80022c4c29485bc800f0004589849509122ce4003800b04361762005c001192a2c4a003cb2d000e2b6457d802700022c4c22e8497091205740b7800b03ea083c10d8b27166a012c299851b07062cc42f883ab0089002e0038ad902ba000458984d508ba124c67a8b3108ce21c40fd820b164e2cd40eb825b04ee169459b840911c2237c2c088d4800f000410c8b128003000459640058a4a0122000c00500022c9c24a848900ca2bec0058ad91616001c59481ff0bb2117410b83c112b62cc42338b38800f002c56c8001164e04440038213134d002e0328afb000a0004593845d092e122402c820102ba05bc43688951672074423386331662180400382151652002c573824310ed002e22e803f073602b41d58b3301ea01a2003c49509121762002c2ed031d00060ee80010752070a000c02903ee0004003862b0dce1874319802d166200cc0e08b0b06ee064457d802f03ba125424b831516560bf400281270016071c027850115ea078c0d2824906c900be230846305b900b60178ae708ba00b40218ad9077e0f9c05d40438002012c0218471031f2bec032c1911615010e07180ef15ea2c2c1978b28805b00bc573802d03ee2ccc032803b00862b6457d804b01e211c2032cb3315ce18d433b86330c02135422e8065166a14cc2a283ab093a0e5a032c45d07820e6c56c83ab00960192017c45d03e1001e014800680030004014c5211671000600086390c5a125424b81dd062e070c003ca69005e00b457d8ae7031e2c2a000c495092e077418b81c3165e0bfc0fb845d000e187431580010df6079c59a84fb14d200cc0148b3107822b62000c1f708ba00040258a690a3a2b642918b3507822cc20e1c2e119f62caa003c22f165e0bfc24a849703ba0c5c0fb850108ee2cac0e38d11000e070c19e89e888ef125424b81dd062e33ea117cb2f05fe125424b81dd062e07dc230846303c6079c003822f05b62caa117cb2f05fe125424b81dd062e08bc1ab833d148511c60fc802905da05744d48a6888d3117426c4455894e11a2197c279034a0daa032c0f100c90a8e15182a1056e) (q (ReplayFast.packedGroup 6 0x12ec37a823b017a0aac05686f706d22e8c2f380b10166068406383bb0cfe04c430580c1076904c643483db115d031e5098909037a2262059c0a10556169c5e640b18816167421d81a1039a02c41dd81330cf221a467888d88163242423089fb144605e431085df03c502b605285e700de0aac05085f3017a067c05680b10166074c46f81b7128502ce2e684bb02aa020c46181af16a502c644a89051452283c220859f143d02b625d85cd072a0aac050840b018e02b40e9815b10d222bc3998735118e05e41c0816b0d562e2c5e78ba517c2198c44480b10166116409a813104f617bc5e1817717c9056e18183b4815b173420584bb0882055404180ad02b60e045e781af8b52174a0adc4e5118222a443183d1016e0d042ef8179045102b60998303169e016c05683e912cd031e0638a131132118467580c0818f11040aa80c710da224c0ad888e818f137c25482030bbe031c1e38179035e2562063c41712060a5c06388fe840727dc47d859f13e9067e03782ab014217cc05e840b0b3a10ec68f81d305962ba45ce819f039b237c4a18a29036f0e6c541419f89be067c0998869115e2364047c5df02f2023a0cfc909113211e41e3895e82ef18e4132416b8c12182c2a5867f03ce13bc178837482b7129c02f83fc82b312bc1058c26825f12bc09740e980ba0e8405b83c5061e298a01cc4bb014a02f4074823b0dea224445a87dd11a6219445583ef00de179c0bc83db0556234444f844102aa232c43780b7007103a666e84bb014a1bd40c885f300de01c40748a9f127228741f48a7881d312ec074883f1242280452f814702d604cc13a8179072628ec1eb86230b9a0ca417b85db12de0dbc2ae8a8c81d302f425d85e707de056c2ce844101d220cc3f983e9103503a62548159055603a4193813306ea19f417b84210806057a074c90101d206f4506415b943624dc1f48a7681d3206c5068901142e03a44f5412f89be04cc1c0812f0841040e2ce8ccf153a299c0e98927154a02840bc83d2818301745e440a584760292043c08707750296052846b0182040c3ed883d095e02f425d81cd081610d437a8203108e21043f78191074217cc4178817052a05e4099884908ce16040b9839307ae188431282e50a96154c1f941038182073408187e50bce1f9a081c4bb0406064437a81cd018217cc14a80dd0bce117206ec83910460fa43fc40c188d6030406e88b3017a12ec0e684350dea218445b80b7117a22fc2c086eb0d460c34238819e81bb030406e84bb12a20adc2f3886b1162226c0bc83b909fe229206ec0c108d6122403782ab017a07344a88cdd0816231c47388d910d2074c45788990322056c2a680b702f2177c2f986a70c42189423288df0c0a154c25383350dae040c172846c818311ac0bb825d0182122425d8cdd032217cc06e805d0576051c0db8aa714c2280c5508393198a121a15dc4af124624a447e892509c60e8422d84ff121e05242e282bb020d037648f8a5d152e0374547448989d210d41ea86e909ee122423ec18909b109760bb8951017a12ec2058435040606442f3847d0bce17cc12e81b714fe28941f48aca84bb017425782b7127e242c4a2891d064e04cc249815f122618642e6869104ba196223ec4bb04060644235847c87e711b41f9447d926617cc5388a1507d22aea074c5cd04ba03a21daca13126229bc18ec179076906f60a383450a4d05de060846b017a12ec0e6840b086a080c0c8847d152a28244938aa502ee03a418e8541037911f60e9849d08fa252224ec5f300de0aac25984b5093a29f451183e91591127605b815b093912d65098ab907d229ba259c9311286242402e8133064e20aa23ecabf146211f4567439b82f20e6a255c6f708e5127630382128183030437a817f091213a407f415b82b6178467844938642052419d851888db13142364487895214e201bc17f006e259223fc179077111f61938176866f177c19b447b84f20b2223cc5e713f500de0cb8153006d11de1ac835711e904362538179021903be077827916d22ec40718bec81df2da40778bb088e70dfc4a98a4288cf2124224c4490fdd0dfe1bf846688e3229c1ac886088cf26344874401869a10021f7c34d07dd118e0ab836688c32264484839313f511763fd883b104a0fa414a43fd89be0ff222ac22d16e511261ac882e81e703b40798b4c876703c45c84387884620fa040c15301010d561bd837d06a90d461c38d0107662112168c59503a5036e06d82d106a1080610084490bd6179c4c24449930617a44c343b38bce216a1c3cd0110b10d464ee85e513b108064ba89730bca25da004c4bf001207bc10041f987b62b5a0f2c79f0f9e17a43e541bd8bb617340d040a5837a252a045c14b06a1012e0d281be8067148c01981f900960ecc1c381e4800f022c00380a4872f339c5e9880884b7096c1908396885b12a42104093894e024a20bc0ad10c6017c42f440d80c21fa2056c05b015910264678cb11189005e00b84d888030d043f6408f87a2023a1f7c9171271074e20081d307de2aca201c92b0fe60174432416b82d62a7c19f8a788803249c4a483411235074e1a6835914cd05ae1a6835914bd001e3018006811f139c35b86210d36335a020c08f03a601040b543ff80ba016c4b643eb800603340ec823687c313742244063836a) (ReplayFast.packedGroup 6 0xd720ebc0030441071e0018cd08377000c2b8419f818e29ac494418799022a4c5518415155d05860b0818705da076a0c3cc6b05e630e20b0c19f17fd0576676828f108905560aa8b1716920ba459e415582aa0574591415585c20bbc5a1408f838a04fc17882eb011d04fe0e38226802f00bc00b40a3891608e204dc09b014608ca091cc01047e2e5a047c64d194901fe0aa880718fd01b600183a703ad01a62e683668097000c129818716e10086047806e803f099418e401d8bce006600980311459004e1d28a088007093c0918003147a008400f801d00320dec0018013185a0fe40ec80af07d606ec3ce87410f2e0d841e1841f04aa2fea010c0190f49007e00c879d003a00641bd8003002630b41fc83eb088613ac1bc81bb003e1b8c09f836d0ef21e5c222841f196e0d6c3a0401f80321ca200ec0190026151c3ca40198026151c00c844d0f5900661bd8003002630b41fc83eb0a8e13ac1bc802100321ce43a786e3037606e409f834906da0f64636401980420dec0018013185a0fe41a585e909ca0dec0018013185a0fe41c1857b07d6110c2758379003e007428780190e621d2c371813f0376012c3bf820b03e60db43e287b70296178c22d8381094e1c0c6478cb70d72077c1d7806d170500861bd8003002630b41f580210bd21d2c0dd87b709fa04bc3ba404b8bbe1e3a010c37b0006004c61683f903b202bc1f587cd0e9e06ec1a48bfb0f7633a41e1841f1995004e0018013003201a41078161046e01fc0108217049e1eb43ce805d04ba10dc11782030f9a07c41fc85a10095097610782370042093c3d682170f6e05843ce84fd06061dd2025c2a106962d9c0258b78849f115c10742178042083c0018a3d0e35008610b872102c2083c10b8575046e0de4009801f003a006414280210f621eec3d283030eed085e2f48216846f000c1bc82fe842f093c0b084ad041e17a438885750f2e10fc3638ce907261e120b0c20f00d2000c3948a3d02c21cc2107c0310245079609983c08247048c0f24069846e000c27586e300d20534107862e80d3145400f800309d61b8c11b82df19ba0de414284ab06d201a43c187930eaa1dda034c21700d217a43bf4069842e01a42f4874a80d3085c03485e90f1d01a60a585c500060df41bd817907b601a4205825c842f000c1be837b0e821de43c2821702961714205806884cb0a74037425d8eea1db43b983f70e7908de00184eb06fa117c23e422f800610dc2c281f0845331e463f82eb1805085e3ce87410ef21e6c28b8784841f004c00f81350139082e3bf85c50f99080e0018237086e0d520f6c1ed11e6275c1a689d283db080c1a481ec840724741a5891483ff0cfc19e88f683cf06e442540a9836a018c0544079858a01e416341e18ba214340948314833f067c5fc41d385d230e20e6c2ed18fd06f646b80bf110d06ee1bc8289000506de53a8a6d03ce2a020d7c9cd07c228720d6c5cb0a9d02d64ea8837016a2462038c4dd09b601c2045c5df0b8a022a0cfc2ef17e500262b48008831f179450541778b6a280a0b9c42f070d05ae20d8aa482a7054c20c821682a7236421488c082270e8c0b58112806b110c0b9849f02a600d20b9c0cd030e0cba0b5c4bf0cbd02f616080bc800f08fc00340a786aa029a0adc179066500fe24c803e82ab1d640c7413581b2000c227413186ae0cda095c5e5117d04362c1852e8207112c19b40e983662d5a061c0a1018101d622982c100ea030a06ec3cf040e235a063c34108ed01d62298074817b16140ff8206816706d44b28463035902c625880b504cd02b619f822f050d029619f82a5065606ea047c2c505361152043c4dd01420fd201cc0870d6100c625d81e1097600e466e823b0dea06440c9806f0be600c404788bf1092282c55680a1026602c41b484731745023e66e81910be612ec37a823b011e11743f3408f99ba06442f9806f032612ec37a823b01420aac04780b10dee0da45d180a510d6226c458847f1149029637b8133121627f44f8826f0642092a047ca2b11c2251418e8a84806333740c885f309761bd411d803900620a5404787db0fde205c417844909520e4c0b98179026618841eb854b05ca1bf2047c5f3052a029404785e70165023e2f9829500de02f42ce8441011e0da41de80ad0faa1f443ec83db0fad02b620084df08b612a40638133015a0e0461740c789ca1fac40e8819102a204c47c817907a20e842ef85c509a502ce06e87e4811f100426f845b09ca02f42ce844102aa023c05987df0fa21f643e983d102f2177c1078250816702b4095812f081902b63f883e91061023e3ea87eb103a20643fe814707020cac0308158806301bc66e81930322062425d86f5047600e405284e9014202b4047859101620dfc1b48aed174623ac3728be305b215e45eb852b00622f82058c4bb09fd023e05085f3017a023c1bf8369174602c42ce84410166031c45c892514c609d451f40c78266218445388b3116e043444e40b194122aac09988bc811f02842f980bd097617340588395011e2a545048aab117a0e040998ba4811f102c2208155010602cc04788b9124a2a440748aa0811f116c26f80c710c2229c04788b6818f04cc1ff8b4e8167223447e89ff01d2280a058c0bd0816167468f82a9020502b60378039014233740c885f30326))) (q (q (ReplayFast.packedGroup 6 0x225c001882100e6272c51782a1021a1c0201ac0310012281c09e8035112e00741958037823a257201ac06f001200c4503813d112e000c410803513da055c3d1833906c6272c15083750cfe182c33e82f70cf2089432489f9145e17342ef801d09da15ac01b8a21022628442a184850bc615ec36780c3143100de2c180b904d100d60378035001200c4503813d112e000c41089f906760aac1ba867f0c1619e411284931422052417c801d145e0d9c27285c50bbe2d6c2f18a21018a289c2ba845b095228642d6841101420fc407c4035801200c4503813d112e000c41089f90556124c508801d0f461284118401d8062002400c8a06800700c40048a07000600663b88018800700c4004813d003a25940ab809d036a02041078145112e15d400180351432289c510803708a628441c0815900b2018408c82c312b900de004809d0062047c08d82c1058601644e5821b00a500760048031140e28bc00e80310012032c4e580cd144228bc2c180090062281c2ba89cb036a01bc223856b053a312462985730305002601b8009140a00dc50580c500d90026004805f006e282c1ac85df02f213840388a010bca0064037808714060254302806b066e0cd41e7822d059a27241c58b61040e2dfc29e814b028e07644f4861f111902560bc86210d921a341d68169111a27a40ce89fe810f12940f1827680e300dc191406d8bca0062034c35902f208b4081857c8013002400c8037031d002601b80a7027a22340378069036a05fc02f8003006a15d45028a03140201c420783d1001227fc0c28170801300d4501817f09da155c2298a0b007e0b044e48447016608b42c1800119460414004403f88a6155c2d58573007e08c2034c06f014e00dc40b813d111a12b450585e50032021c4e4806d13d2037c034406d806e04f444684ad102e01b421f8cc880db17340ab805f006e282c04389c906ae205c14f822d027a223427686c70da219bc31d860d02620cc426782cd012a280c05480af19ca01b421580010162128a054c5cd02ae00dc09e888d09da044c4ff884f0142332204ac41b0b06058a043c037027a22340628a0509b6205c04a86d10c1a021c4f4815706c601cc23a87a312ae280c05780a8812b04f444682810dda27fc20d8176810f00dc36582f70a1601a608e895680bf27cc01bccbd018a15d401b85e913f900de01b80a701aa01bc2f48a1d00be2094034841f142a01ec2ab8961012a029444d4069806e029c0688a2b02f201a202fc037014e034406a85e91456129450e806f035e0aac21280a1087e161406080870da2226c057860d03e618dc07e896100be285206ac5750bd200dc06880a713fa28ac5128a1d02f2103c034c53d0296051c4f886a1113500de2f58019006e17cc101819102760504250853f026a01a201bc13d0bd2226c03789fd145600dc06a8339067a0cec4e689f1129a01cc23a8157104a258451287a300b6106c05786c3060d03562f580190bd203542ba8a1c81ab17a40378037145604f444d85eb00320304412803501aa2894161840f0a622582060c4250142266412686d106420cac30689f112c2030468f8a1481ab04f444d84ad02fe06d401a8a25081e0f441c48c5d0d92114c0c28a14806f04f414c82ab053a20944e681b501960204107803702310346053834d067e27f2034c4a100d211ba058c4bf13fd02a620d82a70dc1029e018890711fa17a4485406381762e4c0718bd0809706d40cb400380060654145400380c6000c22983be8007000c0da817f032e012c0d380a70582000c0da804b034e02ca04ec03104b6281a01ac1b50069026647388bd0bd2026204dc32912e9019611d8012809f06cc04e401381362acc0058013151601940c886a1013a013a032c09b1566002c0098a8b09860424350804f834201941b4804e8137026c00585e90bfe2aaa04dc00b0bd21a845048a6703420d4c167809b013a0da40328c64813b130c0bf814d035602741b380d101aa075c0b6409b837206cc42389270336052c0bc848f15390266018800b80de02645438019155e2b5c1a0800b02f202c41b982b31a3e02a455e88e3095e0fa404d827c8163026400c8a87155e2b5c1a0800b063a1a8447140a98d42026604c8947008202a404e80d101aa075c12c40a98342006454388e3155e0cec167814915ae171466086610c0a0cc42fb86790cb60c6c1dd823d05ea04b409985f315a1026600c81a1155e07e45434039868600e2020c0190132010456b894703422abc1ed8a8680832abc4f18099128e0d24020409993c62abc56b834b0082026204dc65515a101062e68aaf1316278c543822d00160c744718151013621640f381b913060b1c2288041064a31ea04dc179016102660d080990d5e238a04cc149155e278c543822d059e0cc433982fb01523302005c947155e2a1c0ab8ad70016278c4c5809b045a026435088e3064e03a442c828d159a162c2c18c9a81d303841648c48801705fc55780e9001601cc1b188e310b20ddc1658327195107a619f824b03d1026e54381b311c606d415189e309da064403782c9045a17cc5688133181e2bf404d40a98b8a2b5a001c0030151083e001869e81af000c06b4075800601d2105c00305a500fe001803e8407000c1db41f380060e320f8c0030739077e001855483b7000c32141d98006) (ReplayFast.packedGroup 6 0x662178419108100360188187000600340058931082624f2006c0310032003420a892e803310a420c892c801b00c449d80031545002601887f7108a000e00685e90006003400e80010bd600d40048099003e279a004c001003a000c01a80c50012222c1f489e08013000400e806f006a0a7418e8009023a21d2004c001003a01bc14e822d067e0724128867b0c8e0912001c019018a0034001800900490066004800d00060094004800d003a05e419f80030332000401b85e914aa01bc1f488a5003207cc0e482a508ca09340578039058220b45f88425149e1b4c525403986d233dc63e4037801200340018001064e0c942f48019914a07cc4b14009806a00240a3800d095a0004193801d04de188c17b816700b20cfc15c812d063a0a642f585e907d217cc00c80a500dd00d60ef800d0bd60192010cb091622090c5714009801a00740bc833f000217a42f5809900de031408e800911c221d43f3832503920ac4128824d08ca19ec0738647048d002600685e9003a008404c800d067e0004062811d001215d447088751192234c19282a5063d00862f5800d806200340058037006a0b52006c03700de00e42e68035003a05e419f84e7033200c401d800d110e008401f87e300d2239201fc06f0062221c116820311ba116c22188e506d615d42ef8337119e19d426f86bf079e00fc11a85a103a900fe20285c719ca0ef42048c9e8043221c1168179067e235c0de803f04d2192c3278605011a0f7c2668020807f221c2c188e4801b00c401a80370072173410188dd00de007419f800d0aea233c26f811d10e623942ef845b02f2139c00082510cf2056c06e86bc801b00040378035006200dc08e887303920c94472803b003a05e419f8199037e1f8c12884650cf219ec05780b70cde191c46b8337048e1b4c115800c807700c4152811d10e500de037801d000200c418e83e9014a00dc156897f023a002a01cc035003a000c000803111420c741f48a51006f00c403780c5055a002a01ac0030d4200c40ef800b0bce2962010c0bf034609a4241864f0bf20fea00ec021003a130c2f581db00c9008600e800300621a8451a401d8062007403788ad00022a242e785e700160314540842d05ee19f408e825112d1007600180010bd217ac4588a39151601bc06284ad064e173454284db085a04cc30a861905ee0474118854b0c7a1b2c4b58a710cce1bb40e482a500c20ec41064019930207ac56a400380de066417c83690032000c0a58345000217a42f5801d151603142ba8a8514f2129401080bd001229fc5388389081e0f4409786c90a7a22c434b854b02ea06e41c24021800617a40cc82f906d200741a280190bd62a2c2ba8a79018a2a14000831b13ae0a7430d83bb0772093453f867d02ea107c17b8a71085a01ec2ab83a3007e01e4458401d800617ac2f4801900020c6c0a58345059e05e40f483ad015a0a6414e86210c46189432d860505f6154c198833519820c14115823d099a170c24081dd05ea04b42f9801d13ce25544f0850507d2222a00ec00100620a4414980af019e15ec1fd8acb156225f41f4850511b500660018001003217a40a5831b03d220ec00e8003068a000400c83bb0cf233a464280af0d020a0c1dc84c70bd2052c18d81e905f206642f5803912f20a0453f806514e201f421e8b5b199a0b141b689df084a32b200ec003068a000400c83bb0cf233a464280af0d020a0c33e82f70772131c2f48035003a00e44bc82810042222c46d8b5b119100d60018001003217a40a5831b03d23422010c4ad0dda03ac083401980060aac00c801d833221742f487e7018a117200cc2ab054a000c42e85e903e62012001c00300020c6c1a2803100320ab400582fd151207cc0bc88e507ae031456940198006000418d814b006207a4544400985820072001c009033200c42e2814b00020c6c2f3800b01160be4001836913aa20dc05e80c5058215d453d8a8114ea0064536801d807e06240c6818100e900660008031025e024c0dc88ac80131714000831b02960d1414e82b5077219e42688ce90bee089432e8c848007066401885c50296000418d85e70016022c1a280e105560ad433c867b19d217dc2a58c85061202dc0578001006202d453d80c516b61b4c5408a6d036e29d417584ee800300c40048a070002053c44b4001801200c45038019001200c40008907140e01bc4fc80a5006d000603780310012281c09e889700062084000809d13da052401a8053144203644e582a106860dd433e82f70a86284425f867f0c1602bc00e8591087a155c18b81ef0076016406b815f01ee03ec0b381250142027c21884a9026e183c3524001801200c451789f900de002401885cd02ae00d40298a2101b2272c0698a07045a08cc00085e7008217d408e8009006204f444b80031042284402e803500a6288406980d90466272c4ae80830041014e0188009140e00640048031140e04f444b805313da052404e84e30006208451783470b8a27e403780c50556289c249837508b612a450886790b5a084425f85570bee08941cf805900b60f2418583cb12ba0f340ee89cb057e088a029c009006228bc0048031140e000c410805312ba0ac409e8897065600d4057805f1422084c303860b0c7619fc1a786ea80bf173411840538b9a00240188a07027a)) (q (ReplayFast.packedGroup 6 0xc041428003001a2e9c60f823f182d001e009806f000a33f40088cff0002003c005803d00b60b7447583dd0a22098c67b855100460f3414281d1032e135c0bf83ed000600240e08bfd172a2fdc0038bf480270174002400b80ce0012001c0130002000c00580c902660262005c0130002000c06485eb0bca04cc45f4003800200c403c81331552000c018812112810016037800f000a002c000819503260582005c0010482002c00780050055002e03f8061009a0bc409140058d9a00dc00282630aba08540008017014601a4248800f0062002c06d82c900360dac02981c310f609fc16b82d90732017c00888eb002a08b427982190031002e01b800504c615442ae8001002e028c0098069072200c415e801d02fe01cc372827f05b215e400a83130032161c012800a803b001415e803704c6085400080170146004c0348031007606fc0c5827f1a3204a40e1801504f209ec03e801e802f001400080310026098c10f8215002e0af41a8801d007606fc096819501de070c024401d8062001400b82bd06a209241318551042a087c01b80a309220e44000817f00e201cc37284d903e215e41f183d507ca0e2c1ee858704fe00fc00c80f1177a2f6c036803317b9005e00282630aba085424882c9002e006e0bf81b5010a01c44b2828d032e042c016401786d6070c0214005800a01441c886cd0146063405580370dca15e2002c00100621b34100800506520c9400d8001002604ac0204005800200c4366820103920b1c0288b1716320e4400e80050af215941028017011100161c88b190922098c58b8439009e00142af853b0042045408580ff07ce015c0c5803480433224013894d00190076131825f009e015200dc031002622ea00ac5a701fe23aa007c06f0ace33cc2f6800f002a11a40098756802b126c00d400f8bda003c67e8021065a1b341b8827119e6025c0228d2304c2159c0008031002a065c6838013037e045c00e82bd000200c410081c9163a0b44590401b8bda003c67e832d00420dc400d802104d609b46798097008a012c000810f00ca0814014404b800200bc1d484ab00c50116276817f008900560008497092a00bc18c87a30956005458182e7167d0086691800119e6159c2f6800f19fa008402584d900b201ac03a8b2480d7090c03d405995c22bc41798ae48097000401781f500d6090c02540219a4633cc2b385ed001e33f40c8803700421362023c05906a1011610481b0808700041b28045075609fc0a14035808e071a00dc01b04d60c42016c02700de064415e8031003e08640c8832d000200c406d822d186631341778c54803f007c0004027858e09ec13c82730922098c033896506d217342eb8027072212fc0f0855e804f00042eb807d0031004e24884c30086004c350857f04c617240168cb9004e00d2021c26309861a842bf84910b920644016c00102de26ac01640138986000400986a10afe098c24885c902de0874016c2d90111004e0c88081010604e426185d700ee000401885c90b9a0b6c03781df0026074401680428107020c10f826281070644040c4911985018603082f105de300a030c1cd18410136026806080f300c403c407d891a12fc203800c80f72bfc1798b3a80cb13b44ca836900c900a62558369005101e645d800310cd01d603a82ef05e62c0203acaf905e22c62038c17f03260404237847b035100d601a8000806f00dc000406d978a2e641788bc080c30bcc1af404d848608f41798b9a802b125c00a40098232039402680030011014636682ca809f06b425f85d70b9206ea016c2af055a013200acb1b063212aa004c7fb00da00c41a8804d0bd21c5c0288829068e0004004806f0df20c6c41b80c5052a005402787e2802b177c2e284a9029200b400a4051806201342f48351106e0d0400480510fc604742e68203052a0004193839710060dd433e82f703ca0184118884c80a305fc2e6850503660144407404d809a00c40ef8350809b00c41a880c50fb6205c0188351052a04cc03840158266116c27285c506a60b3c0a481cf04ae185c2dc85b70cc2199417d817b02fa196c30280150d721bfc17a833102ca178c0e58561009a14d41c74071908a15cc2ba856f107e082c1188111107901b638f806d0bd21c3a028c4b901220674028406d80621c62035cadf15de0bac575405b811e071409f805b047e329c1718caa80b7023c02d8bde80570644015405d823a33da02dc08f044e0b8c5ec403580d200d202cc05903fa01ac02e8b5880b3016c02c406b80d602ec0fe406b817603ca034c089032201ac034806b01120644620406b8112064417782e118cd01a61728c3680cb2c745a082e1168d00a601481fa80c72cfc5a282e11635017e60a8ca105e631d202ec0ed01ce2d4a02dc0eb00c501665c980f50765014e0f6819f018e07fa025c2290096306c1748c2080970b9c0fb40418136026201fcb6d16be0bcc5c0403b800200c40df8160807305fc0254037805e055201acc6b03a6318a012c00100620c9c0a9825a803f31c463482ef1879007658f8b0505e62d2a00cc019181632341788c888033006461882ef1855006617682f31969002e005801902b9002e00e8845084e002a00ec4250846211a00cc01d003210cc0b98a9c803300640b58846803b002c54d843300330064551841d1089) (ReplayFast.packedGroup 2 0x14018801300de33f40088cff007a0744005800f0002016c13180a3092200bc67782dd024e0c444758007031203fc0018039034a011a001c013000a01bc67f8001001e002c01e805b005e33f400882dd11d6028c003818901fe0c4c67b83cd03a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17175 : (runProg 6 (evenMask 217) (s17175,get4 s17175 0) p17175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h90 h92 h94 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u125 := (R u126 (R u118 (R u94 Z3193 94) 118) 126)
  have u128 := (R u126 (R u118 (R u94 Z3199 94) 118) 126)
  have u122 := (R u126 (R u118 (R u94 Z3202 94) 118) 126)
  have good : Claims4 f s17175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R (R Z5609 u90 90) u96 96),Z1003,Z1003⟩,⟨Z2043,Z7189,Z2043,Z2043⟩,Z3357⟩,⟨⟨Z190,(R Z4961 u86 86),Z190,Z190⟩,⟨Z1186,(R Z5738 u93 93),Z1186,Z1186⟩,⟨(R u43 Z2222 43),(R Z7434 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3618⟩,⟨⟨Z382,(R Z5239 u90 90),Z382,Z382⟩,⟨Z1367,(R Z6196 u92 92),Z1367,Z1367⟩,(R u49 Z2496 49),Z3884⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5407 u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,(R (R Z6846 u92 92) u122 122),Z1742,Z1742⟩,Z2795,Z4500⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4833 u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1036 u92 92),(R Z5633 u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2062,(R Z7236 u122 122),Z2062,Z2062⟩,Z3462⟩,⟨⟨Z263,Z4997,Z263,Z263⟩,⟨Z1209,(R Z5768 u96 96),Z1209,Z1209⟩,⟨(R u107 Z2240 107),(R Z7610 u122 122),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3686⟩,⟨⟨Z404,(R Z5269 u96 96),Z404,Z404⟩,⟨Z1419,Z6340,Z1419,Z1419⟩,(R u49 Z2531 49),(R Z4048 u127 127)⟩,⟨⟨(R Z749 u16 16),(R (R Z5465 u86 86) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6907 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u118 Z2870 118),(R (R Z4585 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4861 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5668 u96 96),Z1101,Z1101⟩,⟨Z2083,(R (R Z7305 u16 16) u122 122),Z2083,Z2083⟩,Z3519⟩,⟨⟨Z328,Z5022,Z328,Z328⟩,⟨Z1237,Z5817,Z1237,Z1237⟩,(R u107 Z2277 107),Z3737⟩,⟨⟨(R u78 Z503 78),Z5298,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1576,Z6504,Z1576,Z1576⟩,Z2628,(R Z4216 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5498 u86 86) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R Z6949 u92 92),Z1879,Z1879⟩,(R (R Z2972 u60 60) u62 62),Z4660⟩⟩,⟨⟨⟨Z161,(R Z4927 u96 96),Z161,Z161⟩,⟨Z1165,(R (R Z5710 u93 93) u96 96),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7341 u16 16) u122 122),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3574⟩,⟨⟨Z353,(R Z5046 u127 127),Z353,Z353⟩,⟨Z1309,Z6036,Z1309,Z1309⟩,(R u45 (R u43 Z2383 43) 45),Z3823⟩,⟨⟨(R Z587 u16 16),(R (R Z5351 u90 90) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1592,Z6758,Z1592,Z1592⟩,(R u49 Z2694 49),(R Z4352 u86 86)⟩,⟨⟨Z957,(R Z5576 u127 127),Z957,Z957⟩,⟨Z1965,Z7009,Z1965,Z1965⟩,(R u64 Z3220 64),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4808 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1007,(R (R Z5613 u90 90) u96 96),Z1007,Z1007⟩,⟨Z2048,Z7194,Z2048,Z2048⟩,Z3393⟩,⟨⟨(R u1 Z195 1),Z4975,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R (R Z5746 u93 93) u127 127),Z1191,Z1191⟩,⟨(R u107 Z2226 107),(R Z7447 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3639⟩,⟨⟨Z387,(R Z5243 u90 90),Z387,Z387⟩,⟨Z1383,(R Z6236 u16 16),Z1383,Z1383⟩,(R u113 Z2509 113),(R Z3992 u86 86)⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R Z5421 u86 86) u96 96),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1755,Z6869,Z1755,Z1755⟩,(R Z2835 u127 127),(R Z4524 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4844,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u92 92),(R Z5639 u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2066,(R Z7249 u92 92),Z2066,Z2066⟩,Z3467⟩,⟨⟨(R u78 Z284 78),(R Z5003 u93 93),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1214,(R Z5774 u96 96),Z1214,Z1214⟩,⟨(R u43 Z2246 43),(R Z7644 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3708⟩,⟨⟨(R u65 Z440 65),(R (R Z5276 u96 96) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z6402,Z1427,Z1427⟩,(R u113 Z2552 113),(R Z4084 u96 96)⟩,⟨⟨Z772,(R (R Z5469 u86 86) u96 96),Z772,Z772⟩,⟨(R u107 Z1828 107),(R Z6915 u122 122),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2885,Z4596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4867 u96 96) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z5683,Z1148,Z1148⟩,⟨Z2088,(R Z7320 u16 16),Z2088,Z2088⟩,Z3536⟩,⟨⟨Z333,(R Z5028 u127 127),Z333,Z333⟩,⟨(R (R Z1251 u86 86) u96 96),Z5839,(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,(R u45 Z2306 45),Z3759⟩,⟨⟨(R u43 Z522 43),(R Z5309 u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1580,(R (R Z6562 u92 92) u122 122),Z1580,Z1580⟩,(R Z2653 u60 60),Z4232⟩,⟨⟨Z894,(R (R Z5511 u90 90) u96 96),Z894,Z894⟩,⟨Z1887,(R Z6969 u122 122),Z1887,Z1887⟩,(R u124 (R u107 Z3028 107) 124),(R Z4692 u127 127)⟩⟩,⟨⟨⟨Z166,Z4933,Z166,Z166⟩,⟨Z1172,(R (R (R Z5716 u93 93) u96 96) u127 127),Z1172,Z1172⟩,⟨Z2176,(R (R Z7356 u16 16) u92 92),Z2176,Z2176⟩,Z3581⟩,⟨⟨Z359,Z5199,Z359,Z359⟩,⟨Z1316,Z6053,Z1316,Z1316⟩,(R u109 (R u107 Z2409 107) 109),Z3847⟩,⟨⟨(R Z591 u16 16),(R Z5368 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R Z6769 u16 16) u92 92),(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,(R u113 Z2719 113),Z4408⟩,⟨⟨Z962,(R (R Z5588 u90 90) u96 96),Z962,Z962⟩,⟨Z1982,(R Z7055 u16 16),Z1982,Z1982⟩,(R u64 Z3274 64),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z5620 u90 90),Z1019,Z1019⟩,⟨Z2053,Z7216,Z2053,Z2053⟩,Z3418⟩,⟨⟨(R u65 Z226 65),(R Z4983 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,(R Z5755 u96 96),Z1195,Z1195⟩,⟨(R u107 Z2230 107),(R Z7568 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3656⟩,⟨⟨Z396,Z5254,Z396,Z396⟩,⟨(R Z1407 u92 92),(R Z6248 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2515 113),(R Z4012 u96 96)⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R Z5439 u86 86) u90 90),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1774,Z6889,Z1774,Z1774⟩,Z2840,(R Z4540 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4850 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1068,(R (R Z5649 u90 90) u127 127),Z1068,Z1068⟩,⟨Z2070,(R Z7281 u122 122),Z2070,Z2070⟩,Z3493⟩,⟨⟨Z302,(R (R Z5011 u93 93) u127 127),Z302,Z302⟩,⟨Z1218,(R (R Z5782 u96 96) u127 127),Z1218,Z1218⟩,⟨(R u107 Z2269 107),(R (R Z7695 u92 92) u122 122),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3716⟩,⟨⟨Z469,Z5281,Z469,Z469⟩,⟨(R Z1487 u30 30),Z6422,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u49 Z2576 49),Z4104⟩,⟨⟨Z776,(R Z5477 u86 86),Z776,Z776⟩,⟨Z1849,(R (R Z6922 u16 16) u92 92),Z1849,Z1849⟩,(R u49 Z2902 49),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,Z5693,Z1152,Z1152⟩,⟨Z2092,(R Z7327 u16 16),Z2092,Z2092⟩,Z3546⟩,⟨⟨Z340,Z5032,Z340,Z340⟩,⟨Z1275,Z5853,Z1275,Z1275⟩,(R u45 Z2311 45),Z3764⟩,⟨⟨(R u107 Z548 107),(R (R Z5326 u86 86) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1584,(R Z6715 u16 16),Z1584,Z1584⟩,(R u124 Z2663 124),Z4288⟩,⟨⟨Z907,(R Z5522 u96 96),Z907,Z907⟩,⟨(R u45 Z1892 45),Z6976,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3045 107),Z4734⟩⟩,⟨⟨⟨Z178,Z4946,Z178,Z178⟩,⟨Z1178,(R (R Z5724 u93 93) u127 127),Z1178,Z1178⟩,⟨(R Z2203 u110 110),(R (R Z7386 u16 16) u122 122),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3591⟩,⟨⟨Z366,Z5223,Z366,Z366⟩,⟨Z1323,(R Z6096 u122 122),Z1323,Z1323⟩,(R Z2457 u16 16),Z3855⟩,⟨⟨(R Z616 u92 92),(R Z5375 u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u64 Z1632 64),Z6800,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u126 (R u118 Z2768 118) 126),(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R Z985 u81 81),(R (R Z5597 u90 90) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2015,Z7112,Z2015,Z2015⟩,Z3320,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4829 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R Z5627 u90 90),Z1027,Z1027⟩,⟨Z2057,(R Z7225 u122 122),Z2057,Z2057⟩,Z3436⟩,⟨⟨(R u65 Z237 65),(R Z4987 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,(R Z5762 u96 96),Z1201,Z1201⟩,⟨(R u107 Z2236 107),(R Z7586 u122 122),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3680⟩,⟨⟨Z400,(R Z5263 u93 93),Z400,Z400⟩,⟨Z1412,(R Z6312 u92 92),Z1412,Z1412⟩,Z2522,Z4031⟩,⟨⟨Z724,(R (R (R Z5454 u86 86) u93 93) u96 96),Z724,Z724⟩,⟨Z1780,Z6903,Z1780,Z1780⟩,(R u64 Z2857 64),(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4855 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5662 u93 93) u127 127),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z2079,(R (R Z7297 u16 16) u92 92),Z2079,Z2079⟩,Z3500⟩,⟨⟨Z310,(R Z5015 u96 96),Z310,Z310⟩,⟨Z1222,Z5803,Z1222,Z1222⟩,(R u107 Z2273 107),Z3722⟩,⟨⟨(R u78 Z486 78),(R Z5291 u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1572,(R Z6442 u122 122),Z1572,Z1572⟩,(R u113 Z2602 113),(R Z4120 u127 127)⟩,⟨⟨(R u78 Z814 78),(R (R Z5487 u86 86) u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1862,(R Z6929 u16 16),Z1862,Z1862⟩,Z2966,Z4636⟩⟩,⟨⟨⟨Z141,Z4894,Z141,Z141⟩,⟨Z1159,(R Z5701 u127 127),Z1159,Z1159⟩,⟨Z2098,(R (R Z7333 u16 16) u92 92),Z2098,Z2098⟩,Z3559⟩,⟨⟨Z346,Z5038,Z346,Z346⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),Z5978,(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3793⟩,⟨⟨Z565,(R Z5345 u90 90),Z565,Z565⟩,⟨Z1588,Z6736,Z1588,Z1588⟩,(R u124 Z2672 124),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z5546 u96 96),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u109 Z1931 109),(R Z6990 u122 122),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z4740 u93 93)⟩⟩,⟨⟨⟨Z185,(R Z4954 u86 86),Z185,Z185⟩,⟨Z1182,(R (R Z5731 u93 93) u127 127),Z1182,Z1182⟩,⟨(R u43 Z2212 43),Z7423,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3614⟩,⟨⟨(R Z377 u16 16),(R Z5235 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,Z6176,Z1360,Z1360⟩,(R (R Z2485 u110 110) u128 128),Z3875⟩,⟨⟨(R u45 Z634 45),Z5384,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6821,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u118 (R Z2783 u86 86) 118),(R Z4476 u96 96)⟩,⟨⟨Z992,(R (R Z5603 u90 90) u93 93),Z992,Z992⟩,⟨Z2021,(R (R Z7178 u16 16) u92 92),Z2021,Z2021⟩,Z3337,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1004,(R (R Z5610 u90 90) u96 96),Z1004,Z1004⟩,⟨Z2044,Z7190,Z2044,Z2044⟩,Z3372⟩,⟨⟨Z192,(R Z4962 u86 86),Z192,Z192⟩,⟨Z1188,(R Z5739 u93 93),Z1188,Z1188⟩,⟨(R u43 Z2223 43),Z7436,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3620⟩,⟨⟨Z384,(R Z5240 u90 90),Z384,Z384⟩,⟨Z1371,Z6202,Z1371,Z1371⟩,(R u49 Z2499 49),Z3885⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5408,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1748,Z6856,Z1748,Z1748⟩,Z2807,(R Z4512 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4834 u90 90),Z35,Z35⟩,⟨Z1038,(R Z5634 u90 90),Z1038,Z1038⟩,⟨Z2063,(R Z7238 u92 92),Z2063,Z2063⟩,Z3463⟩,⟨⟨Z270,Z4998,Z270,Z270⟩,⟨Z1210,(R Z5769 u96 96),Z1210,Z1210⟩,⟨(R u107 Z2241 107),Z7620,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3688⟩,⟨⟨Z405,(R Z5270 u96 96),Z405,Z405⟩,⟨Z1421,(R Z6342 u122 122),Z1421,Z1421⟩,(R u49 Z2532 49),Z4056⟩,⟨⟨Z750,(R (R Z5466 u86 86) u96 96),Z750,Z750⟩,⟨(R u107 Z1815 107),Z6909,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u118 Z2878 118),(R (R Z4587 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4862 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5671 u96 96) u127 127),Z1107,Z1107⟩,⟨Z2085,(R Z7307 u16 16),Z2085,Z2085⟩,Z3521⟩,⟨⟨Z329,Z5023,Z329,Z329⟩,⟨Z1246,Z5823,Z1246,Z1246⟩,(R u124 (R u107 Z2278 107) 124),Z3739⟩,⟨⟨(R Z509 u90 90),Z5299,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1577,(R Z6526 u122 122),Z1577,Z1577⟩,(R Z2650 u60 60),Z4220⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5499 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1884,Z6952,Z1884,Z1884⟩,Z2999,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z162,Z4928,Z162,Z162⟩,⟨Z1166,(R (R Z5711 u93 93) u96 96),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7343 u16 16) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3575⟩,⟨⟨Z354,Z5047,Z354,Z354⟩,⟨Z1310,(R Z6040 u16 16),Z1310,Z1310⟩,(R u45 (R u43 Z2393 43) 45),Z3830⟩,⟨⟨(R Z588 u16 16),(R Z5362 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1615,(R Z6764 u16 16),Z1615,Z1615⟩,(R u118 (R u113 Z2708 113) 118),(R (R Z4368 u86 86) u127 127)⟩,⟨⟨Z958,Z5577,Z958,Z958⟩,⟨(R u118 Z1972 118),(R Z7014 u122 122),(R u118 Z1972 118),(R u118 Z1972 118)⟩,Z3237,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4809 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1009,Z1009⟩,⟨Z2049,Z7196,Z2049,Z2049⟩,Z3395⟩,⟨⟨(R u1 Z200 1),(R Z4978 u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,(R (R Z5749 u93 93) u127 127),Z1192,Z1192⟩,⟨(R u107 Z2227 107),(R (R Z7451 u92 92) u122 122),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3652⟩,⟨⟨Z389,(R (R Z5246 u90 90) u127 127),Z389,Z389⟩,⟨Z1385,(R Z6242 u16 16),Z1385,Z1385⟩,(R u113 Z2511 113),Z4004⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5426 u86 86),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1756,Z6871,Z1756,Z1756⟩,(R Z2837 u127 127),(R Z4528 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4845,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R (R Z5642 u90 90) u127 127),Z1042,Z1042⟩,⟨Z2067,(R Z7251 u92 92),Z2067,Z2067⟩,Z3488⟩,⟨⟨(R u78 Z288 78),(R Z5004 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1215,(R Z5775 u96 96),Z1215,Z1215⟩,⟨(R u43 Z2247 43),(R (R Z7650 u92 92) u122 122),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3712⟩,⟨⟨(R u65 Z449 65),Z5277,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,Z6406,Z1430,Z1430⟩,(R u118 (R u113 Z2554 113) 118),Z4092⟩,⟨⟨Z773,(R (R (R Z5472 u86 86) u96 96) u127 127),Z773,Z773⟩,⟨Z1837,(R Z6917 u16 16),Z1837,Z1837⟩,(R Z2891 u128 128),Z4600⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4870,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,(R Z5686 u127 127),Z1149,Z1149⟩,⟨Z2089,(R Z7321 u16 16),Z2089,Z2089⟩,Z3538⟩,⟨⟨Z334,Z5029,Z334,Z334⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5842 u127 127),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,(R u45 Z2308 45),Z3760⟩,⟨⟨(R u43 Z531 43),(R (R Z5317 u86 86) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1581,(R Z6668 u122 122),Z1581,Z1581⟩,(R Z2654 u60 60),Z4236⟩,⟨⟨Z900,(R Z5516 u90 90),Z900,Z900⟩,⟨Z1888,(R Z6972 u92 92),Z1888,Z1888⟩,(R u124 (R u107 Z3033 107) 124),Z4696⟩⟩,⟨⟨⟨Z167,(R Z4936 u127 127),Z167,Z167⟩,⟨Z1175,(R Z5718 u93 93),Z1175,Z1175⟩,⟨Z2177,(R (R (R Z7360 u16 16) u92 92) u122 122),Z2177,Z2177⟩,Z3582⟩,⟨⟨Z360,(R (R Z5212 u86 86) u96 96),Z360,Z360⟩,⟨Z1317,Z6058,Z1317,Z1317⟩,(R u109 (R u107 Z2419 107) 109),Z3848⟩,⟨⟨(R Z612 u92 92),(R (R Z5372 u93 93) u127 127),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1622 u93 93) u96 96) u127 127),(R Z6773 u16 16),(R (R (R Z1622 u93 93) u96 96) u127 127),(R (R (R Z1622 u93 93) u96 96) u127 127)⟩,(R u113 Z2720 113),(R Z4420 u127 127)⟩,⟨⟨Z967,(R Z5590 u90 90),Z967,Z967⟩,⟨(R u118 Z1988 118),(R Z7056 u16 16),(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u64 Z3284 64),(R Z4771 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4826 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1021,(R Z5621 u90 90),Z1021,Z1021⟩,⟨Z2054,(R Z7217 u92 92),Z2054,Z2054⟩,Z3432⟩,⟨⟨(R u65 Z227 65),(R Z4984 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1196,(R Z5756 u96 96),Z1196,Z1196⟩,⟨(R u107 Z2232 107),Z7570,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3660⟩,⟨⟨Z397,(R Z5257 u127 127),Z397,Z397⟩,⟨(R Z1408 u92 92),Z6298,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2516 113),Z4020⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R (R Z5442 u86 86) u90 90) u127 127),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1775,Z6895,Z1775,Z1775⟩,(R u64 Z2845 64),(R (R Z4552 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4851 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R Z5653 u93 93) u96 96),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z2076,(R Z7294 u16 16),Z2076,Z2076⟩,Z3495⟩,⟨⟨Z305,(R Z5012 u96 96),Z305,Z305⟩,⟨Z1219,(R (R Z5785 u96 96) u127 127),Z1219,Z1219⟩,⟨(R u107 Z2270 107),(R (R Z7746 u92 92) u122 122),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3718⟩,⟨⟨Z475,(R Z5284 u127 127),Z475,Z475⟩,⟨(R Z1488 u30 30),Z6426,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u49 Z2579 49),Z4105⟩,⟨⟨(R u78 Z804 78),(R (R Z5480 u86 86) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1850,(R Z6925 u16 16),Z1850,Z1850⟩,(R u113 Z2934 113),Z4624⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4889,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z5694,Z1154,Z1154⟩,⟨Z2094,(R Z7329 u16 16),Z2094,Z2094⟩,Z3553⟩,⟨⟨Z341,(R Z5035 u127 127),Z341,Z341⟩,⟨Z1276,(R Z5856 u127 127),Z1276,Z1276⟩,(R u45 Z2312 45),Z3767⟩,⟨⟨(R u107 Z551 107),(R Z5327 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1585,Z6719,Z1585,Z1585⟩,(R u124 Z2665 124),Z4296⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R (R Z5532 u93 93) u96 96),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨(R u45 Z1904 45),(R Z6980 u122 122),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4735⟩⟩,⟨⟨⟨Z179,Z4947,Z179,Z179⟩,⟨Z1179,(R Z5726 u93 93),Z1179,Z1179⟩,⟨(R (R Z2204 u110 110) u122 122),(R Z7413 u92 92),(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,Z3593⟩,⟨⟨Z369,(R Z5224 u93 93),Z369,Z369⟩,⟨Z1327,(R Z6108 u16 16),Z1327,Z1327⟩,Z2479,Z3861⟩,⟨⟨(R Z617 u92 92),(R Z5377 u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u64 Z1643 64),Z6806,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u126 (R u118 Z2771 118) 126),(R Z4448 u90 90)⟩,⟨⟨(R Z988 u81 81),(R (R (R Z5598 u90 90) u93 93) u96 96),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2017,(R Z7173 u16 16),Z2017,Z2017⟩,Z3325,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4830 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,(R Z5628 u90 90),Z1028,Z1028⟩,⟨Z2058,Z7227,Z2058,Z2058⟩,Z3437⟩,⟨⟨(R u65 Z239 65),(R (R Z4990 u90 90) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1202,(R Z5763 u96 96),Z1202,Z1202⟩,⟨(R u107 Z2237 107),(R Z7594 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3682⟩,⟨⟨Z401,(R Z5264 u93 93),Z401,Z401⟩,⟨Z1414,Z6318,Z1414,Z1414⟩,(R u49 Z2524 49),Z4032⟩,⟨⟨(R Z746 u16 16),(R (R Z5460 u86 86) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,Z6904,Z1781,Z1781⟩,(R u64 Z2858 64),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4858 u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5664 u96 96),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z2080,(R Z7300 u16 16),Z2080,Z2080⟩,Z3503⟩,⟨⟨Z315,(R Z5016 u96 96),Z315,Z315⟩,⟨Z1223,(R Z5806 u127 127),Z1223,Z1223⟩,(R u124 (R u107 Z2274 107) 124),Z3724⟩,⟨⟨(R u78 Z492 78),Z5293,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1573,(R Z6488 u122 122),Z1573,Z1573⟩,(R u113 Z2604 113),(R Z4196 u86 86)⟩,⟨⟨(R u78 Z816 78),(R Z5490 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1863,(R (R Z6930 u16 16) u122 122),Z1863,Z1863⟩,(R (R Z2968 u60 60) u62 62),(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z158,(R Z4897 u127 127),Z158,Z158⟩,⟨Z1160,(R Z5704 u127 127),Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7336 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3564⟩,⟨⟨Z347,(R Z5041 u127 127),Z347,Z347⟩,⟨(R (R Z1304 u81 81) u90 90),Z6006,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R u45 Z2330 45),Z3794⟩,⟨⟨Z573,(R Z5346 u90 90),Z573,Z573⟩,⟨Z1589,Z6742,Z1589,Z1589⟩,Z2673,(R Z4336 u86 86)⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R Z5547 u96 96),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨Z1939,(R Z6994 u92 92),Z1939,Z1939⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z4741 u96 96)⟩⟩,⟨⟨⟨Z186,(R (R Z4956 u86 86) u96 96),Z186,Z186⟩,⟨Z1183,(R Z5733 u93 93),Z1183,Z1183⟩,⟨(R u43 Z2214 43),(R Z7424 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3615⟩,⟨⟨(R Z378 u16 16),(R (R Z5236 u90 90) u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1361,Z6182,Z1361,Z1361⟩,(R u49 Z2490 49),Z3880⟩,⟨⟨(R u45 Z637 45),Z5391,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6823,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2787,Z4480⟩,⟨⟨Z997,(R (R Z5604 u90 90) u93 93),Z997,Z997⟩,⟨Z2022,(R Z7182 u16 16),Z2022,Z2022⟩,Z3339,(R Z4783 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4798 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,(R (R Z5611 u90 90) u96 96),Z1005,Z1005⟩,⟨Z2046,Z7191,Z2046,Z2046⟩,Z3375⟩,⟨⟨Z193,(R (R Z4965 u86 86) u127 127),Z193,Z193⟩,⟨Z1189,(R (R Z5742 u93 93) u127 127),Z1189,Z1189⟩,⟨(R u43 Z2224 43),(R Z7442 u122 122),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3632⟩,⟨⟨Z385,(R Z5241 u90 90),Z385,Z385⟩,⟨Z1381,Z6212,Z1381,Z1381⟩,(R u49 Z2505 49),Z3886⟩,⟨⟨(R u109 Z657 109),(R Z5411 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1749,Z6857,Z1749,Z1749⟩,Z2823,(R (R Z4516 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4837 u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1039 u92 92),(R (R Z5637 u90 90) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2064,Z7240,Z2064,Z2064⟩,Z3464⟩,⟨⟨(R Z272 u14 14),(R Z5001 u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1212,(R Z5770 u96 96),Z1212,Z1212⟩,⟨(R u43 Z2243 43),(R Z7633 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3690⟩,⟨⟨Z406,(R Z5271 u96 96),Z406,Z406⟩,⟨Z1424,(R Z6344 u122 122),Z1424,Z1424⟩,(R u118 (R u113 Z2549 113) 118),Z4076⟩,⟨⟨Z758,(R (R Z5467 u86 86) u96 96),Z758,Z758⟩,⟨(R u107 Z1818 107),Z6910,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u118 Z2879 118),(R (R Z4588 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4863 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1117 u30 30) u54 54),Z5676,(R (R Z1117 u30 30) u54 54),(R (R Z1117 u30 30) u54 54)⟩,⟨Z2086,(R Z7308 u16 16),Z2086,Z2086⟩,Z3522⟩,⟨⟨Z330,Z5024,Z330,Z330⟩,⟨(R (R Z1248 u86 86) u96 96),Z5824,(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,(R u45 Z2299 45),Z3756⟩,⟨⟨Z512,(R Z5302 u127 127),Z512,Z512⟩,⟨Z1578,(R Z6538 u92 92),Z1578,Z1578⟩,Z2651,Z4224⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5502 u86 86) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1885,(R Z6957 u122 122),Z1885,Z1885⟩,(R u43 Z3018 43),Z4676⟩⟩,⟨⟨⟨Z164,Z4929,Z164,Z164⟩,⟨Z1167,(R (R Z5712 u93 93) u96 96),Z1167,Z1167⟩,⟨Z2155,(R Z7345 u16 16),Z2155,Z2155⟩,Z3578⟩,⟨⟨Z356,(R Z5050 u127 127),Z356,Z356⟩,⟨Z1311,Z6044,Z1311,Z1311⟩,(R u45 (R u43 Z2394 43) 45),Z3842⟩,⟨⟨Z589,(R (R Z5363 u93 93) u96 96),Z589,Z589⟩,⟨(R (R Z1619 u93 93) u96 96),(R Z6766 u16 16),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,(R u118 (R u113 Z2713 113) 118),(R Z4384 u96 96)⟩,⟨⟨Z959,(R Z5580 u127 127),Z959,Z959⟩,⟨(R u118 Z1975 118),Z7019,(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u64 Z3272 64),Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4812 u86 86) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1015,(R Z5617 u90 90),Z1015,Z1015⟩,⟨Z2050,(R Z7200 u122 122),Z2050,Z2050⟩,Z3399⟩,⟨⟨(R u1 Z206 1),(R (R Z4981 u90 90) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,(R Z5753 u96 96),Z1193,Z1193⟩,⟨(R u107 Z2228 107),(R Z7477 u122 122),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3653⟩,⟨⟨Z392,(R Z5247 u93 93),Z392,Z392⟩,⟨Z1397,(R Z6244 u16 16),Z1397,Z1397⟩,(R u113 Z2512 113),(R Z4008 u93 93)⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R (R Z5433 u86 86) u90 90) u96 96),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1771,(R Z6872 u122 122),Z1771,Z1771⟩,(R Z2838 u127 127),(R Z4532 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4848 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5643 u90 90),Z1044,Z1044⟩,⟨Z2068,(R (R Z7255 u92 92) u122 122),Z2068,Z2068⟩,Z3489⟩,⟨⟨(R Z296 u86 86),(R Z5007 u93 93),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1216,(R (R Z5778 u96 96) u127 127),Z1216,Z1216⟩,⟨(R u43 Z2249 43),Z7661,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3713⟩,⟨⟨Z459,Z5278,Z459,Z459⟩,⟨(R Z1435 u60 60),(R Z6410 u92 92),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u118 (R u113 Z2555 113) 118),Z4096⟩,⟨⟨Z774,(R Z5474 u86 86),Z774,Z774⟩,⟨Z1841,(R Z6919 u16 16),Z1841,Z1841⟩,Z2893,Z4604⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4871,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1150,Z5689,Z1150,Z1150⟩,⟨Z2090,(R (R Z7322 u16 16) u92 92),Z2090,Z2090⟩,Z3540⟩,⟨⟨Z335,Z5030,Z335,Z335⟩,⟨Z1254,Z5843,Z1254,Z1254⟩,(R u45 Z2309 45),Z3762⟩,⟨⟨(R u107 Z545 107),(R Z5322 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z6713,Z1582,Z1582⟩,(R u124 Z2659 124),Z4240⟩,⟨⟨Z904,(R (R Z5520 u90 90) u127 127),Z904,Z904⟩,⟨Z1889,Z6974,Z1889,Z1889⟩,(R u124 (R u107 Z3035 107) 124),(R Z4708 u127 127)⟩⟩,⟨⟨⟨Z172,(R Z4939 u90 90),Z172,Z172⟩,⟨Z1176,(R Z5720 u93 93),Z1176,Z1176⟩,⟨Z2178,(R Z7370 u16 16),Z2178,Z2178⟩,Z3585⟩,⟨⟨Z363,(R Z5218 u86 86),Z363,Z363⟩,⟨Z1321,Z6070,Z1321,Z1321⟩,(R u109 (R u107 Z2421 107) 109),Z3849⟩,⟨⟨(R Z614 u92 92),(R Z5373 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1623 u96 96) u127 127),(R Z6783 u92 92),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,(R u113 Z2726 113),(R Z4424 u90 90)⟩,⟨⟨(R Z983 u81 81),(R Z5593 u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1991 u110 110),(R (R Z7058 u16 16) u92 92),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z3318,(R Z4773 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4827 u90 90) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1022,(R (R Z5624 u90 90) u127 127),Z1022,Z1022⟩,⟨Z2055,Z7219,Z2055,Z2055⟩,Z3433⟩,⟨⟨(R u65 Z231 65),(R Z4985 u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1197,(R Z5757 u96 96),Z1197,Z1197⟩,⟨(R u107 Z2233 107),(R Z7576 u122 122),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3671⟩,⟨⟨Z398,(R (R Z5258 u93 93) u96 96),Z398,Z398⟩,⟨(R Z1410 u92 92),Z6306,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2518 113),Z4024⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z5444 u86 86) u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1778,(R Z6901 u16 16),Z1778,Z1778⟩,(R u64 Z2848 64),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4853 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z5658 u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z2077,(R Z7295 u16 16),Z2077,Z2077⟩,Z3496⟩,⟨⟨Z308,(R Z5013 u96 96),Z308,Z308⟩,⟨Z1220,Z5790,Z1220,Z1220⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7757 u92 92) u122 122),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3719⟩,⟨⟨Z479,Z5286,Z479,Z479⟩,⟨(R Z1489 u30 30),Z6430,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2587 49),Z4107⟩,⟨⟨(R u78 Z805 78),(R Z5483 u86 86),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1853,(R Z6926 u16 16),Z1853,Z1853⟩,(R (R Z2942 u122 122) u125 125),Z4628⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4890,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,(R Z5697 u127 127),Z1156,Z1156⟩,⟨Z2095,(R (R Z7330 u16 16) u122 122),Z2095,Z2095⟩,Z3555⟩,⟨⟨Z343,Z5036,Z343,Z343⟩,⟨Z1278,(R Z5859 u127 127),Z1278,Z1278⟩,(R u109 Z2322 109),Z3771⟩,⟨⟨(R u107 Z556 107),(R Z5339 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1586,Z6725,Z1586,Z1586⟩,(R u124 Z2669 124),(R (R Z4329 u86 86) u96 96)⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R Z5537 u93 93),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨(R u109 Z1918 109),(R Z6982 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R Z4738 u90 90)⟩⟩,⟨⟨⟨Z180,(R Z4951 u127 127),Z180,Z180⟩,⟨Z1180,(R Z5727 u93 93),Z1180,Z1180⟩,⟨(R (R Z2206 u110 110) u122 122),Z7415,(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,Z3595⟩,⟨⟨Z372,(R Z5225 u96 96),Z372,Z372⟩,⟨(R Z1328 u30 30),Z6118,(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R (R Z2482 u110 110) u128 128),Z3866⟩,⟨⟨Z618,(R Z5378 u96 96),Z618,Z618⟩,⟨(R (R Z1646 u16 16) u30 30),Z6812,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u126 (R u118 Z2774 118) 126),(R Z4452 u90 90)⟩,⟨⟨Z989,(R (R Z5599 u90 90) u93 93),Z989,Z989⟩,⟨Z2018,(R Z7175 u16 16),Z2018,Z2018⟩,Z3326,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4831 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5631 u90 90) u127 127),Z1031,Z1031⟩,⟨Z2059,(R Z7228 u92 92),Z2059,Z2059⟩,Z3439⟩,⟨⟨Z247,(R Z4992 u96 96),Z247,Z247⟩,⟨Z1203,(R Z5764 u96 96),Z1203,Z1203⟩,⟨(R u107 Z2238 107),(R (R Z7595 u92 92) u122 122),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3683⟩,⟨⟨Z402,(R (R Z5267 u93 93) u127 127),Z402,Z402⟩,⟨Z1416,Z6320,Z1416,Z1416⟩,(R u49 Z2526 49),Z4036⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5463 u86 86) u93 93) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,Z6905,Z1782,Z1782⟩,(R u118 Z2867 118),(R Z4572 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4859 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,(R Z5665 u96 96),Z1096,Z1096⟩,⟨Z2081,(R Z7301 u16 16),Z2081,Z2081⟩,Z3512⟩,⟨⟨Z318,(R Z5017 u96 96),Z318,Z318⟩,⟨Z1233,Z5807,Z1233,Z1233⟩,(R u107 Z2275 107),Z3733⟩,⟨⟨(R u78 Z496 78),Z5294,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1574,(R Z6494 u92 92),Z1574,Z1574⟩,(R u113 Z2605 113),(R Z4204 u90 90)⟩,⟨⟨(R u78 Z818 78),(R Z5494 u86 86),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1875,(R Z6936 u92 92),Z1875,Z1875⟩,(R Z2970 u60 60),Z4652⟩⟩,⟨⟨⟨Z159,(R Z4900 u127 127),Z159,Z159⟩,⟨Z1161,(R (R Z5708 u93 93) u96 96),Z1161,Z1161⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3569⟩,⟨⟨Z348,Z5042,Z348,Z348⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),Z6008,(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,(R u45 Z2331 45),Z3799⟩,⟨⟨Z579,(R Z5347 u90 90),Z579,Z579⟩,⟨Z1590,Z6745,Z1590,Z1590⟩,(R u124 Z2674 124),(R Z4340 u86 86)⟩,⟨⟨Z936,(R (R Z5550 u96 96) u127 127),Z936,Z936⟩,⟨Z1943,(R Z6998 u92 92),Z1943,Z1943⟩,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z4743⟩⟩,⟨⟨⟨Z187,(R Z4957 u86 86),Z187,Z187⟩,⟨Z1184,(R Z5734 u93 93),Z1184,Z1184⟩,⟨(R u43 Z2216 43),Z7426,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3616⟩,⟨⟨(R Z379 u16 16),(R (R Z5237 u90 90) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,Z6186,Z1362,Z1362⟩,(R u49 Z2491 49),Z3881⟩,⟨⟨(R u45 Z638 45),(R Z5402 u127 127),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6833,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2790,Z4484⟩,⟨⟨Z998,(R (R (R Z5607 u90 90) u93 93) u127 127),Z998,Z998⟩,⟨Z2026,(R Z7185 u16 16),Z2026,Z2026⟩,Z3351,(R Z4786 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4803 u86 86) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1006,(R (R Z5612 u90 90) u96 96),Z1006,Z1006⟩,⟨Z2047,(R Z7192 u92 92),Z2047,Z2047⟩,Z3392⟩,⟨⟨Z194,Z4974,Z194,Z194⟩,⟨Z1190,(R Z5743 u93 93),Z1190,Z1190⟩,⟨(R u43 Z2225 43),(R Z7445 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3633⟩,⟨⟨Z386,(R Z5242 u90 90),Z386,Z386⟩,⟨Z1382,(R Z6234 u16 16),Z1382,Z1382⟩,(R u113 Z2508 113),Z3984⟩,⟨⟨(R u109 Z659 109),(R Z5414 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,Z6863,Z1754,Z1754⟩,(R Z2834 u127 127),(R Z4520 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u92 92),(R Z5638 u90 90),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2065,(R Z7246 u122 122),Z2065,Z2065⟩,Z3465⟩,⟨⟨(R u78 Z275 78),(R (R Z5002 u93 93) u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1213,(R (R Z5773 u96 96) u127 127),Z1213,Z1213⟩,⟨(R u43 Z2244 43),(R Z7641 u122 122),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3707⟩,⟨⟨(R u1 Z414 1),(R Z5273 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,Z6350,Z1425,Z1425⟩,(R u113 Z2551 113),(R Z4080 u93 93)⟩,⟨⟨Z767,(R (R Z5468 u86 86) u96 96),Z767,Z767⟩,⟨(R u107 Z1827 107),Z6911,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u118 Z2882 118),Z4592⟩⟩,⟨⟨⟨Z87,(R Z4864 u96 96),Z87,Z87⟩,⟨(R (R Z1121 u30 30) u54 54),Z5681,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z2087,(R (R Z7310 u16 16) u92 92),Z2087,Z2087⟩,Z3528⟩,⟨⟨Z331,Z5025,Z331,Z331⟩,⟨(R (R Z1249 u86 86) u96 96),(R Z5827 u127 127),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,(R u45 Z2301 45),Z3758⟩,⟨⟨(R u43 Z519 43),Z5303,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1579,(R Z6540 u92 92),Z1579,Z1579⟩,(R Z2652 u60 60),Z4228⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5505 u86 86) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1886,(R Z6961 u92 92),Z1886,Z1886⟩,(R Z3021 u60 60),Z4680⟩⟩,⟨⟨⟨Z165,Z4932,Z165,Z165⟩,⟨Z1169,(R (R Z5713 u93 93) u96 96),Z1169,Z1169⟩,⟨Z2175,(R (R Z7351 u16 16) u122 122),Z2175,Z2175⟩,Z3579⟩,⟨⟨Z357,(R Z5053 u127 127),Z357,Z357⟩,⟨Z1315,Z6050,Z1315,Z1315⟩,(R u45 (R u43 Z2395 43) 45),Z3843⟩,⟨⟨(R Z590 u16 16),(R Z5364 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),(R Z6767 u16 16),(R (R (R Z1620 u93 93) u96 96) u127 127),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩,(R u118 (R u113 Z2714 113) 118),Z4404⟩,⟨⟨Z960,(R Z5583 u127 127),Z960,Z960⟩,⟨(R u118 Z1981 118),(R Z7053 u16 16),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u64 Z3273 64),(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R Z5619 u90 90),Z1016,Z1016⟩,⟨Z2051,Z7215,Z2051,Z2051⟩,Z3413⟩,⟨⟨(R u65 Z225 65),(R Z4982 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1194,(R Z5754 u96 96),Z1194,Z1194⟩,⟨(R u107 Z2229 107),Z7539,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3654⟩,⟨⟨Z393,(R Z5248 u96 96),Z393,Z393⟩,⟨Z1401,(R Z6246 u16 16),Z1401,Z1401⟩,(R u113 Z2513 113),(R Z4011 u96 96)⟩,⟨⟨(R u78 Z708 78),(R (R Z5438 u86 86) u90 90),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1772,(R Z6885 u16 16),Z1772,Z1772⟩,(R Z2839 u127 127),(R Z4536 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4849 u93 93) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R Z5646 u90 90) u127 127),Z1065,Z1065⟩,⟨Z2069,Z7265,Z2069,Z2069⟩,Z3491⟩,⟨⟨Z300,(R Z5008 u93 93),Z300,Z300⟩,⟨Z1217,(R Z5779 u96 96),Z1217,Z1217⟩,⟨(R u43 Z2251 43),(R Z7689 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3715⟩,⟨⟨Z463,Z5280,Z463,Z463⟩,⟨Z1477,Z6418,Z1477,Z1477⟩,(R u113 Z2558 113),Z4100⟩,⟨⟨Z775,(R Z5476 u86 86),Z775,Z775⟩,⟨Z1844,(R Z6920 u16 16),Z1844,Z1844⟩,(R u49 Z2895 49),Z4608⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,(R Z5692 u127 127),Z1151,Z1151⟩,⟨Z2091,(R Z7325 u16 16),Z2091,Z2091⟩,Z3542⟩,⟨⟨Z336,Z5031,Z336,Z336⟩,⟨Z1255,(R Z5849 u127 127),Z1255,Z1255⟩,(R u45 Z2310 45),Z3763⟩,⟨⟨(R u107 Z547 107),(R Z5323 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1583,Z6714,Z1583,Z1583⟩,(R u124 Z2662 124),(R Z4252 u127 127)⟩,⟨⟨Z905,(R Z5521 u93 93),Z905,Z905⟩,⟨Z1890,Z6975,Z1890,Z1890⟩,(R u107 Z3041 107),(R Z4720 u127 127)⟩⟩,⟨⟨⟨Z173,Z4944,Z173,Z173⟩,⟨Z1177,(R Z5721 u93 93),Z1177,Z1177⟩,⟨(R (R Z2202 u110 110) u122 122),(R Z7377 u16 16),(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,Z3589⟩,⟨⟨Z365,(R (R Z5221 u86 86) u127 127),Z365,Z365⟩,⟨Z1322,(R Z6094 u122 122),Z1322,Z1322⟩,Z2435,Z3854⟩,⟨⟨(R Z615 u92 92),(R Z5374 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1630,Z6787,Z1630,Z1630⟩,(R u126 (R u118 Z2762 118) 126),(R (R Z4428 u90 90) u93 93)⟩,⟨⟨(R Z984 u81 81),(R Z5594 u90 90),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1996,(R Z7062 u16 16),Z1996,Z1996⟩,Z3319,(R Z4774 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4828 u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5625 u90 90),Z1025,Z1025⟩,⟨Z2056,Z7221,Z2056,Z2056⟩,Z3434⟩,⟨⟨(R u65 Z232 65),(R Z4986 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,(R (R Z5760 u96 96) u127 127),Z1198,Z1198⟩,⟨(R u107 Z2234 107),(R Z7578 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3672⟩,⟨⟨Z399,(R Z5260 u93 93),Z399,Z399⟩,⟨(R Z1411 u92 92),(R Z6310 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 (R Z2521 u81 81) 113),Z4029⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (R Z5453 u86 86) u127 127),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1779,Z6902,Z1779,Z1779⟩,(R u64 Z2849 64),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4854 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R Z5659 u93 93),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z2078,(R Z7296 u16 16),Z2078,Z2078⟩,Z3498⟩,⟨⟨Z309,(R Z5014 u96 96),Z309,Z309⟩,⟨Z1221,(R Z5801 u127 127),Z1221,Z1221⟩,⟨(R u107 Z2272 107),Z7797,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3721⟩,⟨⟨(R Z484 u14 14),Z5288,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1490 u30 30),Z6438,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2588 49),Z4108⟩,⟨⟨(R u78 Z807 78),(R Z5484 u86 86),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1859,(R Z6927 u16 16),Z1859,Z1859⟩,Z2956,Z4632⟩⟩,⟨⟨⟨Z139,(R Z4893 u127 127),Z139,Z139⟩,⟨Z1157,Z5698,Z1157,Z1157⟩,⟨Z2097,(R Z7332 u16 16),Z2097,Z2097⟩,Z3557⟩,⟨⟨Z344,Z5037,Z344,Z344⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z5865 u127 127),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,(R u109 Z2326 109),Z3773⟩,⟨⟨(R u107 Z557 107),(R (R Z5342 u90 90) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1587,(R Z6732 u16 16),Z1587,Z1587⟩,(R u124 Z2671 124),(R (R Z4331 u86 86) u96 96)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z5541 u93 93) u127 127),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R u109 Z1925 109),Z6984,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z4739⟩⟩,⟨⟨⟨Z184,(R (R Z4953 u86 86) u90 90),Z184,Z184⟩,⟨Z1181,(R Z5728 u93 93),Z1181,Z1181⟩,⟨(R u43 Z2210 43),(R Z7421 u122 122),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3613⟩,⟨⟨(R Z374 u16 16),(R Z5234 u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1330 u30 30),Z6174,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R (R Z2484 u110 110) u128 128),Z3868⟩,⟨⟨(R u45 Z631 45),(R (R Z5381 u96 96) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6819 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u126 (R u118 Z2777 118) 126),(R (R Z4468 u90 90) u127 127)⟩,⟨⟨Z991,(R (R Z5601 u90 90) u93 93),Z991,Z991⟩,⟨Z2020,(R Z7176 u16 16),Z2020,Z2020⟩,Z3328,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4832 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,(R Z5632 u90 90),Z1034,Z1034⟩,⟨Z2060,Z7232,Z2060,Z2060⟩,Z3460⟩,⟨⟨Z259,Z4994,Z259,Z259⟩,⟨Z1204,(R (R Z5767 u96 96) u127 127),Z1204,Z1204⟩,⟨(R u107 Z2239 107),Z7605,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3684⟩,⟨⟨Z403,(R Z5268 u96 96),Z403,Z403⟩,⟨Z1418,Z6328,Z1418,Z1418⟩,(R u49 Z2530 49),(R Z4047 u127 127)⟩,⟨⟨(R Z748 u16 16),(R (R Z5464 u86 86) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,Z6906,Z1784,Z1784⟩,(R u118 Z2869 118),(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4860 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R Z5666 u96 96),Z1098,Z1098⟩,⟨Z2082,(R Z7302 u16 16),Z2082,Z2082⟩,Z3517⟩,⟨⟨Z320,(R (R Z5020 u96 96) u127 127),Z320,Z320⟩,⟨Z1234,(R Z5813 u127 127),Z1234,Z1234⟩,(R u124 (R u107 Z2276 107) 124),Z3735⟩,⟨⟨(R u78 Z498 78),(R Z5297 u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1575,Z6502,Z1575,Z1575⟩,(R u113 Z2614 113),(R Z4212 u93 93)⟩,⟨⟨(R Z828 u96 96),(R Z5495 u86 86),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1876,(R Z6944 u122 122),Z1876,Z1876⟩,(R Z2971 u62 62),Z4656⟩⟩,⟨⟨⟨Z160,Z4921,Z160,Z160⟩,⟨Z1164,(R (R Z5709 u93 93) u96 96),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7340 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3572⟩,⟨⟨Z349,Z5043,Z349,Z349⟩,⟨(R (R Z1306 u81 81) u93 93),Z6034,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u45 Z2334 45),Z3800⟩,⟨⟨(R Z586 u16 16),(R Z5348 u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1591,(R Z6754 u92 92),Z1591,Z1591⟩,Z2677,(R Z4344 u86 86)⟩,⟨⟨Z941,(R Z5565 u127 127),Z941,Z941⟩,⟨(R Z1964 u54 54),(R (R Z6999 u92 92) u122 122),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u45 Z3121 45),Z4744⟩⟩,⟨⟨⟨Z189,(R Z4959 u86 86),Z189,Z189⟩,⟨Z1185,(R (R Z5737 u93 93) u127 127),Z1185,Z1185⟩,⟨(R u43 Z2218 43),(R Z7432 u122 122),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3617⟩,⟨⟨Z380,(R Z5238 u90 90),Z380,Z380⟩,⟨Z1365,Z6188,Z1365,Z1365⟩,(R u49 Z2495 49),Z3883⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5403,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1731,(R Z6842 u92 92),Z1731,Z1731⟩,Z2793,Z4496⟩,⟨⟨Z1000,(R (R Z5608 u90 90) u96 96),Z1000,Z1000⟩,⟨Z2032,(R (R Z7186 u16 16) u122 122),Z2032,Z2032⟩,Z3352,(R Z4789 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17175 ok17175)
