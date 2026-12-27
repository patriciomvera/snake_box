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
private def s36402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291852512) (lf 8781415881189735350308) (lf 57349)) (node (lf 97318121824421) (lf 1116999922857476160) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 8265060171711282511912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851))) (node (node (lf 756688309476966532) (lf 3522875) (lf 8707908129171172032550) (lf 756688309476966532)) (node (lf 26941189349391) (lf 756688308603781144) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827885064449117683724) (lf 954868679756480558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 8707908112678497615880) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220755) (lf 3457393) (lf 7674728336952530599984) (lf 1220755)) (node (lf 105015642841239) (lf 9371873814539030609944) (lf 105015642841239) (lf 105015642841239)) (node (lf 696403) (lf 9150503900445091135552) (lf 696403) (lf 696403)) (node (lf 13577380159482921353264) (lf 1153018270220419084) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 4362330137) (lf 954870333990141982) (lf 1153025966801928252) (lf 4362330137)) (node (lf 69823350956087) (lf 9150449838557864919070) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 14965768204) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 9445498655749859262478) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3211529) (lf 855774093315112996) (lf 1204363)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1116987273641312300) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7010528434717234380808) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167751181) (lf 3342661) (lf 9445534699940041080874) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 864774695634190360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 1144030862041055278) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1071934784021839884) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282175639) (lf 3219847) (lf 1062947375842525234) (lf 12282175639)) (node (lf 66524279136281) (lf 7600815249972386922526) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 7600977402648716738632) (lf 729159) (lf 729159)) (node (lf 13724918087124272316500) (lf 134148203708428) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1466531) (lf 864785697394393132) (lf 1153051255569743932) (lf 1466531)) (node (lf 106115691405495) (lf 8265069173412979130398) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389402717) (lf 122607358148656) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 1044913185855340558) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 9445804912619148918820) (lf 11074084997)) (node (lf 1417261) (lf 123156242071648) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 8265006130714777223212) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 9002803816279254106120) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 3391829) (lf 8707718980185845383210) (lf 1006739465)) (node (lf 106114751766697) (lf 9150404799263056248856) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092016033906830) (lf 8265060179407863906358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 792724797103849484) (lf 7449731119) (lf 7449731119))) (node (node (lf 118757524684948) (lf 734173610880778264) (lf 9445795913116475555890) (lf 118757524684948)) (node (lf 34638576050203) (lf 774706005648179230) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023647) (lf 954875279510765644) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 1071984262045827084) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811120685952419553314) (lf 123158389325870) (lf 8781713136357328388164) (lf 88859811120685952419553314)) (node (lf 35738356260921) (lf 6862963506918730334248) (lf 35738356260921) (lf 35738356260921)) (node (lf 2089183) (lf 792708304429219848) (lf 2089183) (lf 2089183)) (node (lf 140204578824383) (lf 8707908115977032499214) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 1044926379994841126) (lf 11208417415)) (node (lf 59926672416781) (lf 7822131139562495524888) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 9371954890327439704108) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 1071931485487333384) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 401417) (lf 3514795) (lf 855780690384846896) (lf 401417)) (node (lf 12013838485) (lf 9371810764144247308312) (lf 12013838485) (lf 12013838485)) (node (lf 6510223437) (lf 7822338323837052616762) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 936842186350477324) (lf 7449944113) (lf 7449944113))) (node (node (lf 14765211796) (lf 107212585271320) (lf 1044949469739221048) (lf 14765211796)) (node (lf 35738222026797) (lf 8264961087021922041886) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 9372063005305799114848) (lf 15101272277) (lf 15101272277)) (node (lf 113643749955258445950812216) (lf 8781388847497343172622) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31339370061863) (lf 900827140340645946) (lf 9445831971600308535400) (lf 31339370061863)) (node (lf 17181450430) (lf 7379517376979811090472) (lf 17181450430) (lf 17181450430)) (node (lf 942183) (lf 7010402333927667777544) (lf 942183) (lf 942183)) (node (lf 8658083905) (lf 1153002877057728532) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 155659) (lf 1157564758855778496) (lf 7674638258362913259556) (lf 155659)) (node (lf 128104984289447) (lf 1144019866924638272) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 1008898683830009896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502150) (lf 3277117) (lf 9445795906519405789222) (lf 900812294652502150)) (node (lf 61027123601455) (lf 6862963498122637312024) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323595) (lf 1144019866924613678) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 9003074032256896827400) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295441557) (lf 3195253) (lf 8707800048277673082928) (lf 14295441557)) (node (lf 105015642742935) (lf 9371900836136794882072) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 927847084676726848) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 107756703383564) (lf 7852679219) (lf 7852679219))) (node (node (lf 6510092319) (lf 1116999920575774750) (lf 1071964470836232252) (lf 6510092319)) (node (lf 34638576148527) (lf 7822320294045380313118) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056415) (lf 950356287928270862) (lf 2056415) (lf 2056415)) (node (lf 8523833403) (lf 7674638246268285353998) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 1071946878650122276) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 954876383787122766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 8707628889501600137224) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 3490121) (lf 1098971775351849002) (lf 5301854223)) (node (lf 3288719405) (lf 954846689523777560) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 136347764326446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 81367887151116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 3441021) (lf 1062947375842558002) (lf 12282224791)) (node (lf 66524279021593) (lf 756691607138664478) (lf 66524279021593) (lf 66524279021593)) (node (lf 974919) (lf 918844283468480584) (lf 974919) (lf 974919)) (node (lf 16712114419) (lf 1044939574134423564) (lf 16712114419) (lf 16712114419))) (node (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 8560226103384309628990) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 8265096195010743402526) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 129756532932668) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792886373586534460) (lf 7674701296663068655630) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 8560054953404329705510) (lf 13221798021)) (node (lf 59926672416811) (lf 136352529088632) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 7600977387255553949740) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 74770817679368) (lf 16577781927) (lf 16577781927))) (node (node (lf 122889) (lf 3359063) (lf 9445615764733333897258) (lf 122889)) (node (lf 12886352040) (lf 7822257240352062128152) (lf 12886352040) (lf 12886352040)) (node (lf 5436465229) (lf 8265096208204882935862) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 882796790993436684) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269787) (lf 107212584632344) (lf 107756703416376) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 864777994169073694) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002143725928598) (lf 9372062994310682837068) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 1099008059235991564) (lf 17114783975) (lf 17114783975))) (node (node (lf 100616656707719) (lf 878304194132918326) (lf 8707908152260916215888) (lf 100616656707719)) (node (lf 4362592313) (lf 7600833269868454576168) (lf 4362592313) (lf 4362592313)) (node (lf 123709890961617) (lf 936823494652559368) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445881521099197104318) (lf 8781713106670514438158) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2751668233) (lf 3195187) (lf 936839987327369254) (lf 2751668233)) (node (lf 59927477723149) (lf 9371657641756916432920) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772278987) (lf 837769590141796398) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 8560145008904202862600) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3309923) (lf 1071953475719856176) (lf 1204243)) (node (lf 11946721428) (lf 9150485864056349065240) (lf 11946721428) (lf 11946721428)) (node (lf 663625) (lf 9150593969139103825978) (lf 663625) (lf 663625)) (node (lf 8657936489) (lf 1098971775351734284) (lf 8657936489) (lf 8657936489))) (node (node (lf 1802388) (lf 1144021517937393688) (lf 1099005860212703288) (lf 1802388)) (node (lf 1423172670715281452) (lf 7084387480700872769566) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272265) (lf 936823494854443016) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554793) (lf 747675607227482126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999399) (lf 1008913531397734458) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 7822257249148155150376) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 8707502788712033533960) (lf 1892581) (lf 1892581)) (node (lf 70926889590849) (lf 6494001601647080685604) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 9445525689442251440164) (lf 1138821)) (node (lf 128104447385737) (lf 1008916280780783688) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 819749693805674540) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 7674593206973476683784) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3408193) (lf 7231916403891613597738) (lf 2885787659)) (node (lf 61026049810471) (lf 7600833261072361553944) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960662733) (lf 954876376337989678) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 747675606019325964) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 3252619) (lf 8781695110963702595632) (lf 14295408773)) (node (lf 1107989974220161174) (lf 1116976278794076184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762089264516544363790356) (lf 954868682440998976) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 134148203675660) (lf 16577880243) (lf 16577880243))) (node (node (lf 794689) (lf 878304193193394216) (lf 1071971067906097212) (lf 794689)) (node (lf 69823216705583) (lf 9371846796239801221150) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728667) (lf 1153037512614084622) (lf 1728667) (lf 1728667)) (node (lf 16846315707) (lf 9445525677347623534606) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 129205167038635) (lf 113262784905294) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754491495030974873608) (lf 7084387488397454164012) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15369543845) (lf 6567833598545164107784) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3490125) (lf 936842186350624810) (lf 113810124955787)) (node (lf 4362477615) (lf 1143997876691910680) (lf 4362477615) (lf 4362477615)) (node (lf 114912858267791) (lf 8264979114614571089974) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307833036972) (lf 90163711868940) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1677893641) (lf 3359103) (lf 9445588747533616136242) (lf 1677893641)) (node (lf 11511308769138242289688) (lf 6862963501421172195358) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827033) (lf 1008916276016054344) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 936856480001851404) (lf 2023543) (lf 2023543))) (node (node (lf 11342749829) (lf 107213927448620) (lf 9003074061943710777406) (lf 11342749829)) (node (lf 140200551866527) (lf 9150593953745941037086) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 140751649374268) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186097745982) (lf 7674728318260832927758) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 792724797909237798) (lf 2617368583)) (node (lf 33538124898317) (lf 6346391613663047041048) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035209) (lf 9371864818334892130348) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032807) (lf 1062924286098341896) (lf 8121032807) (lf 8121032807))) (node (node (lf 663567) (lf 3391835) (lf 8781695107665167712298) (lf 663567)) (node (lf 11289920815357227327522) (lf 9371783742546483036184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436465225) (lf 9371954895824997842998) (lf 5436465225) (lf 5436465225)) (node (lf 139654017630414) (lf 1071947978161569804) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1269899) (lf 878307490654584856) (lf 130849266171960) (lf 1269899)) (node (lf 138001528610987) (lf 954849988058660894) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 1008919574550937678) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 6125057700878335901710) (lf 2039929) (lf 2039929))) (node (node (lf 1035920284480454790) (lf 927848737836482614) (lf 9445795929609149972560) (lf 1035920284480454790)) (node (lf 4362575921) (lf 774711503206318120) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764496) (lf 1098953083653816328) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023841401) (lf 9445831922122285285390) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 1153012772662378534) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 6862945483724127797272) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 100063880069166) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129425608) (lf 7674728314962298044424) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 882802288551755824) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8265060162915189489688) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 9372062984415078187066) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657936433) (lf 96761050169356) (lf 8657936433) (lf 8657936433))) (node (node (lf 105014032031887) (lf 819744752982736926) (lf 1153051255569743928) (lf 105014032031887)) (node (lf 1423205656265465900) (lf 9150422816960100646942) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 14564270233) (lf 1044951121154342920) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238745) (lf 8707610878401625505806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 7822284270745919422504) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 666607515668217864) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 8560036937906308562980) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1044925280483213348) (lf 1138823)) (node (lf 8560081976655523119240) (lf 927853686511222860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503843527) (lf 918828887084220460) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 6494019600652427411464) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3195205) (lf 8781442906086034505770) (lf 11476787339)) (node (lf 34637770711055) (lf 774702707113295896) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697860) (lf 1144027563506122798) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501035) (lf 855761998686830604) (lf 8389501035) (lf 8389501035))) (node (node (lf 3691241495) (lf 3449251) (lf 9445795912016963928112) (lf 3691241495)) (node (lf 35737953558553) (lf 756691601904173086) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 9371954901322555981888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415253) (lf 114354578489356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 417827) (lf 1008913530189774888) (lf 1099005860212703292) (lf 417827)) (node (lf 69823216672799) (lf 9150503881753393463326) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 1004399485335765034) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889558077) (lf 1071934784022183950) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 9445777891021384646692) (lf 2483200005)) (node (lf 1053944578930204834) (lf 116559172304980) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147973) (lf 9150422824656682041388) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719))) (node (node (lf 113259295359110) (lf 3457359) (lf 1098971775351881770) (lf 113259295359110)) (node (lf 401453) (lf 7527091320773662916632) (lf 401453) (lf 401453)) (node (lf 8781650092566125297862) (lf 864791192335286326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960495) (lf 1062939679260966924) (lf 7449960495) (lf 7449960495))) (node (node (lf 84628054252196339615170568) (lf 3473791) (lf 9445669812326908952626) (lf 84628054252196339615170568)) (node (lf 34638710399003) (lf 7600833264370896437278) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728711) (lf 1144024264971616328) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 1062963868517138444) (lf 8121147447) (lf 8121147447))) (node (node (lf 8412490009117514285188) (lf 109964249595950) (lf 9445669822222513602628) (lf 8412490009117514285188)) (node (lf 1144019871287689374) (lf 9372062969021915398174) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1040479) (lf 666607512983797768) (lf 1040479) (lf 1040479)) (node (lf 141304358985919) (lf 8707800029585975410702) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 9445534697741017825318) (lf 13355786375)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 9150539918246993887276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032777) (lf 855758700152324104) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435924489) (lf 3408225) (lf 9445795908718429044778) (lf 5435924489)) (node (lf 16308953267) (lf 7822284261949826400280) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 9371810782835944980538) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976913) (lf 93462246801420) (lf 7449976913) (lf 7449976913))) (node (node (lf 12550660251) (lf 954870333587488792) (lf 1062953972912341048) (lf 12550660251)) (node (lf 1126004372998078634) (lf 1144001175226794014) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 9371954912317672259668) (lf 6510288921) (lf 6510288921)) (node (lf 66528306077753) (lf 7231862345302922264590) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786663461) (lf 100066497888310) (lf 9003074085033454960744) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 900812289283047464) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843877) (lf 6272532570977943535624) (lf 843877) (lf 843877)) (node (lf 8658083961) (lf 792714902304587796) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 92919001325701) (lf 3277113) (lf 9002866883166711824422) (lf 92919001325701)) (node (lf 129753983303844) (lf 7600815246673852039192) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928820162573) (lf 1008908577555300398) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020815994978472) (lf 8707800026287440527368) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1243039678052057092) (lf 3285391) (lf 1071953475719888944) (lf 1243039678052057092)) (node (lf 34638307680295) (lf 7822347312344609701912) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912791199944) (lf 9150485886046581620800) (lf 114912791199944) (lf 114912791199944)) (node (lf 7047094321) (lf 1044931877552914444) (lf 7047094321) (lf 7047094321))) (node (node (lf 999903581552459918) (lf 878307491057238046) (lf 936853181466918972) (lf 999903581552459918)) (node (lf 35738356244511) (lf 7527136360068471586846) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 122606955347980) (lf 680011) (lf 680011)) (node (lf 1153058410315284696) (lf 765690006005432334) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 31339370061833) (lf 927848738507571264) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 9371810772940340330536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 6272631650169745866760) (lf 1892515) (lf 1892515)) (node (lf 141304358969569) (lf 765702100633337892) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 90117) (lf 141304291852480) (lf 9445498667844487168036) (lf 90117)) (node (lf 92919941079177) (lf 105564056027200) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 9150503887250951602216) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 8560027915313891016712) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 3178813) (lf 9445777892120896274470) (lf 900803497552822404)) (node (lf 61026184060971) (lf 9371702677753190219800) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 1008911876090232878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 9003056017858387312648) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 3482023) (lf 8560172052492199690288) (lf 14295408787)) (node (lf 135802505322675) (lf 8265096191712208519192) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 918839885421969472) (lf 1745107) (lf 1745107)) (node (lf 13577380159482652917808) (lf 1153019369732063244) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 6509813785) (lf 1008895937332641822) (lf 936856480001851452) (lf 6509813785)) (node (lf 35738356146207) (lf 864777998195752990) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 129756532932620) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 792711603769704462) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1335435) (lf 3293449) (lf 936838887815741476) (lf 1335435)) (node (lf 32438747504683) (lf 1117004870861127756) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 94566321864748) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7231889363602151653384) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3408201) (lf 93462515351594) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 900803493190025240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 1117015860944044078) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 1152999578522468364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546515) (lf 3375485) (lf 1098976173398360114) (lf 10671546515)) (node (lf 35737953443865) (lf 7822176178857304195102) (lf 35737953443865) (lf 35737953443865)) (node (lf 974937) (lf 7822338331533634011208) (lf 974937) (lf 974937)) (node (lf 13724936101522781798484) (lf 140746078781452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351717) (lf 878307491996762156) (lf 1153052355081388092) (lf 1351717)) (node (lf 106115691405471) (lf 9150512888952648220702) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 1004417077924724784) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 1062927584633257998) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 9445831934216913190948) (lf 13221568645)) (node (lf 26941055131685) (lf 123158389555296) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013061) (lf 9150449846254446313516) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 9445525674049088651272) (lf 16577847527) (lf 16577847527))) (node (node (lf 122893) (lf 3424597) (lf 8781505956480817807402) (lf 122893)) (node (lf 105564995944616) (lf 819738703387082776) (lf 105564995944616) (lf 105564995944616)) (node (lf 1712209) (lf 918834387863830582) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 91263223513100) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 878288798956634136) (lf 9445804920315730313266) (lf 972861642219094152)) (node (lf 67624193450027) (lf 9371720695450234617886) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023623) (lf 9371900864724097204300) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 1099005860212703244) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811084653856798556166) (lf 136352529055790) (lf 9003074065242245660740) (lf 88859811084653856798556166)) (node (lf 4362592317) (lf 7084324435803647606824) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 74770548883464) (lf 1826975) (lf 1826975)) (node (lf 140204310388927) (lf 8781695092272004923406) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 1062940778772758566) (lf 13356032135)) (node (lf 33538124849165) (lf 8264852997332330070040) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1116987273910353964) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 1098953083654209544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 663561) (lf 3162467) (lf 936845484885475376) (lf 663561)) (node (lf 16443138213) (lf 7527172385566955733016) (lf 16443138213) (lf 16443138213)) (node (lf 663629) (lf 8265060181606887161914) (lf 663629) (lf 663629)) (node (lf 8657952849) (lf 1044928579017981964) (lf 8657952849) (lf 8657952849))) (node (node (lf 14765211796) (lf 1143997876691820568) (lf 1062963868517138488) (lf 14765211796)) (node (lf 68723839311931) (lf 9150404802561591132190) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 1144037459111149664) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445145505848) (lf 9445471634152094990350) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26940786663433) (lf 918841538850160698) (lf 9445804952201567518828) (lf 26940786663433)) (node (lf 140750441922736) (lf 8264961092519480180776) (lf 140750441922736) (lf 140750441922736)) (node (lf 942187) (lf 7231763262812585050120) (lf 942187) (lf 942187)) (node (lf 70927023611969) (lf 9445777882225291624468) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548875) (lf 141303889002688) (lf 8560081973902582349860) (lf 548875)) (node (lf 128104447402121) (lf 1144021520621748288) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 9371954888128416448552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 6494001586253917896712) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812294652502148) (lf 3162431) (lf 6567833617236861780010) (lf 900812294652502148)) (node (lf 61026184060943) (lf 7084324427007554584600) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 1008916274136809518) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 9445795890026731372552) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220741) (lf 3228021) (lf 8781587024572645507120) (lf 1220741)) (node (lf 135802505322663) (lf 9150593950447406153752) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 9371873836529263165504) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 114354578456588) (lf 16577896691) (lf 16577896691))) (node (node (lf 532505) (lf 89620801880094) (lf 1153029265336860732) (lf 532505)) (node (lf 34638576148511) (lf 8265042151815214858270) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 1004399483456716814) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 8560081961807954444302) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1153011673150750756) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 1008919577168183374) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 7527091331768779194412) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8781415865796572561416) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301985295) (lf 3375437) (lf 1153014971685601322) (lf 5301985295)) (node (lf 3288719401) (lf 1008889885857529880) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 1144050653250650158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233612) (lf 1153002877057400844) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159239) (lf 3473789) (lf 1153019369732145202) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 9371702681051725103134) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 581655) (lf 8265069196502723313736) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 1062953972912341004) (lf 16712114405) (lf 16712114405))) (node (node (lf 10773348921001831055364) (lf 1008913530458210348) (lf 8707800055974254477374) (lf 10773348921001831055364)) (node (lf 140200686117023) (lf 9150539910550412492830) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 129757338239036) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 8560145012202737745934) (lf 2089087) (lf 2089087)))) (node (node (node (lf 882795696851320965) (lf 3227941) (lf 8707628905994274553894) (lf 882795696851320965)) (node (lf 33538124898341) (lf 1144050657881211000) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 7822338316140471222316) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 855758700152291336) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288457225) (lf 3424599) (lf 8707800044979138199594) (lf 3288457225)) (node (lf 105564995944616) (lf 8264979098121896673304) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436465229) (lf 954863184882860086) (lf 5436465229) (lf 5436465229)) (node (lf 139654017663206) (lf 936839987327189004) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3959676955) (lf 878301993096364056) (lf 114354578489400) (lf 3959676955)) (node (lf 105015911276715) (lf 900806791724908574) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 1144026463994871884) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 1153051255569743884) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005875314855) (lf 878307492667850806) (lf 8781695128555888640080) (lf 127005875314855)) (node (lf 4362592305) (lf 7822194198753371848744) (lf 4362592305) (lf 4362592305)) (node (lf 141302345474257) (lf 1044909887320064008) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881518900173848766) (lf 9003074035555431710734) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4899151881) (lf 3227955) (lf 1044926379994873894) (lf 4899151881)) (node (lf 97318390292645) (lf 6346436649659320827928) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 864791188308672558) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 8707718961494147710984) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422724115) (lf 3178857) (lf 1098975073886732336) (lf 3422724115)) (node (lf 16376021156) (lf 900803496679899160) (lf 16376021156) (lf 16376021156)) (node (lf 794705) (lf 1008908579434659898) (lf 794705) (lf 794705)) (node (lf 7315726417) (lf 1153014971685486604) (lf 7315726417) (lf 7315726417))) (node (node (lf 1302559) (lf 878294296917508126) (lf 1153049056546455608) (lf 1302559)) (node (lf 11658900736126696767532) (lf 7600896314765679738910) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16711950553) (lf 950373879711924232) (lf 16711950553) (lf 16711950553)) (node (lf 141303956300009) (lf 747675607495917582) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727112241161) (lf 1116999922454822970) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8264979106917989695528) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8781289765007005958152) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 747687701855387684) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8781451909986754379812) (lf 1204357)) (node (lf 128104984289417) (lf 1117002671837872200) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 837764092583591980) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 8560036922513145774088) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3440961) (lf 7674638261661448142890) (lf 2885804043)) (node (lf 34637770743823) (lf 7822194189957278826520) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629957) (lf 1008919572671741998) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 765690004797243404) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3375481) (lf 9445777897618454413360) (lf 1237015)) (node (lf 1107986125593821334) (lf 9372062965723380514840) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 140746078748684) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 878307491728326696) (lf 1153035862406725692) (lf 303139)) (node (lf 69823216705567) (lf 7600977379558972555294) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 122606552842276) (lf 2056395) (lf 2056395)) (node (lf 16846250171) (lf 8781451897892126474254) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 9445669804630327558180) (lf 1409392645)) (node (lf 129204227498123) (lf 1144027568137027662) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485877768) (lf 7527109346167288709164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 792708304966385672) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3359055) (lf 1044928579018129450) (lf 113810124955783)) (node (lf 401455) (lf 6863008534118911098904) (lf 401455) (lf 401455)) (node (lf 131405666967695) (lf 837769594571014198) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 90163980304396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410069) (lf 3383707) (lf 8781532982476628590642) (lf 3825410069)) (node (lf 1531963) (lf 7084324430306089467934) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 9371954905720602493000) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 1062957271447273484) (lf 8121147507) (lf 8121147507))) (node (node (lf 15369314469) (lf 107214866432046) (lf 9445804926912800079934) (lf 15369314469)) (node (lf 140200551833759) (lf 1008893186271871006) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 140752454680636) (lf 1810637) (lf 1810637)) (node (lf 115457138711701987074490430) (lf 8781532962685419290638) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 8560081975002093977638) (lf 9597689991)) (node (lf 59927477723179) (lf 711652307095502872) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906121) (lf 7822347323339725979692) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274569) (lf 1071931485487300616) (lf 7047274569) (lf 7047274569))) (node (node (lf 5436219407) (lf 3440987) (lf 9003056036550084984874) (lf 5436219407)) (node (lf 11289920813158002606098) (lf 7379562404179991855128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223439) (lf 1144014369366966326) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 1153012772662198284) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1532059) (lf 900827138058944536) (lf 134148203708472) (lf 1532059)) (node (lf 102816351084699) (lf 1008893184392413214) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1144027563506499662) (lf 5973385241) (lf 5973385241)) (node (lf 70926621139049) (lf 6272631653468280750094) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 8486322021408760414342) (lf 954870335600754742) (lf 9445804936808404729936) (lf 8486322021408760414342)) (node (lf 8657575997) (lf 9371720700947792756776) (lf 8657575997) (lf 8657575997)) (node (lf 1153045214564942040) (lf 1152996279987568648) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658083965) (lf 6494019607249497178132) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 92919001325703) (lf 3522871) (lf 7674701309857208188966) (lf 92919001325703)) (node (lf 96768634470564) (lf 7084306412609045069848) (lf 96768634470564) (lf 96768634470564)) (node (lf 42336231399437) (lf 1144014369366392878) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425576) (lf 8560172030501967134728) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1220629) (lf 3195245) (lf 936845484885508144) (lf 1220629)) (node (lf 34638441930803) (lf 9150503878454858579992) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 1144016568390221882) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315529777) (lf 855780690384781324) (lf 7315529777) (lf 7315529777))) (node (node (lf 105014031999119) (lf 878301993499017246) (lf 1099009158747635768) (lf 105014031999119)) (node (lf 1564735) (lf 837756400431480862) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1153037512211431432) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185305) (lf 8781397854696597929998) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31338833158153) (lf 918839882200645667) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 9445480653445977653284) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1062939679261130788) (lf 1204359)) (node (lf 1044928033423917192) (lf 954875282128011340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893165191) (lf 927836086473179180) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 6567806576947399835656) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3227973) (lf 9002803834970951778346) (lf 11476885643)) (node (lf 61027123585063) (lf 9371720692151699734552) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472298815690) (lf 1008922871206674478) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8389501029) (lf 936826793187459084) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893331) (lf 3473785) (lf 9445804919216218685488) (lf 10268893331)) (node (lf 66524816023607) (lf 6715371534432717832222) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 1116998269026631744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 127550328635404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 1116999921246863400) (lf 1153049056546455612) (lf 1351843)) (node (lf 69823216607263) (lf 918821193724297246) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810525) (lf 122606955495466) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 1152999578522812430) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 8781713118765142343716) (lf 4630683653)) (node (lf 1053936882281627786) (lf 116561319788628) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 110514274869385) (lf 7379562415175108132908) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463))) (node (node (lf 113260302033034) (lf 3490127) (lf 1153014971685634090) (lf 113260302033034)) (node (lf 4362477609) (lf 7600878297068635340824) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 8265042165009354391606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 1071946878649925644) (lf 7449927727) (lf 7449927727))) (node (node (lf 84122774184073) (lf 3506559) (lf 9003056040948131495986) (lf 84122774184073)) (node (lf 33539064487979) (lf 7822194193255813709854) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 8265069198701746569292) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 1071971067906097164) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368103) (lf 112163272884270) (lf 8707908145663846449220) (lf 1368103)) (node (lf 1144019871287656606) (lf 1144001175227432990) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 738665108095467528) (lf 778271) (lf 778271)) (node (lf 141304358953199) (lf 8781587005880947834894) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 91263492096038) (lf 10134610055)) (node (lf 59926672416805) (lf 7379409281792660979736) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 9371900847131911159852) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032745) (lf 936823494652952584) (lf 8121032745) (lf 8121032745))) (node (node (lf 401421) (lf 3440993) (lf 9445831937515448074282) (lf 401421)) (node (lf 12550824083) (lf 8265006119719660945432) (lf 12550824083) (lf 12550824083)) (node (lf 5436448841) (lf 8265042167208377647162) (lf 5436448841) (lf 5436448841)) (node (lf 7449976881) (lf 93462515236876) (lf 7449976881) (lf 7449976881))) (node (node (lf 12550627475) (lf 1008895936929988632) (lf 1044942872669356088) (lf 12550627475)) (node (lf 1126004372998078618) (lf 6863008537417445982238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 1117009264142909524) (lf 8120901705) (lf 8120901705)) (node (lf 70926621024313) (lf 7674584203072756809742) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31338833174565) (lf 107214598537270) (lf 9445795942803289505896) (lf 31338833174565)) (node (lf 141300197744817) (lf 1008898681950552104) (lf 141300197744817) (lf 141300197744817)) (node (lf 876645) (lf 6493893499862860808200) (lf 876645) (lf 876645)) (node (lf 70927023808609) (lf 81367887446036) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110511187370117) (lf 3309881) (lf 9445588740936546369574) (lf 110511187370117)) (node (lf 129754184655012) (lf 7822176175558769311768) (lf 129754184655012) (lf 129754184655012)) (node (lf 59929625468997) (lf 102262903357486) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 8781587002582412951560) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678253408260) (lf 3375473) (lf 1098975073886765104) (lf 1243039678253408260)) (node (lf 93696104730989123407855638) (lf 8265069170114444247064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329751244) (lf 900825486912454720) (lf 123159329751244) (lf 123159329751244)) (node (lf 8657707057) (lf 1062946276330831884) (lf 8657707057) (lf 8657707057))) (node (node (lf 999903581552427150) (lf 900827138461597726) (lf 1044939574134423612) (lf 999903581552427150)) (node (lf 69823350956091) (lf 7600923336363444011038) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 116010288283660) (lf 1007691) (lf 1007691)) (node (lf 1121531563521933528) (lf 7674611224670521081870) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57728186064937) (lf 954870336271843392) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 7527172394363048755240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 6493992579054663139336) (lf 1990891) (lf 1990891)) (node (lf 141304358969537) (lf 7674611236765148987428) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 90119) (lf 1157564758855778496) (lf 792723698129174564) (lf 90119)) (node (lf 128104447402149) (lf 107215269625920) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907571875973) (lf 8265096200508301541416) (lf 125907571875973) (lf 125907571875973)) (node (lf 1597603) (lf 8707601867903835865096) (lf 1597603) (lf 1597603))) (node (node (lf 900812293645844612) (lf 3195197) (lf 8781713119864653971494) (lf 900812293645844612)) (node (lf 26941189316623) (lf 774702701878804504) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 1116998268757737518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 9445777875628221857800) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 3506545) (lf 8707746005082144538672) (lf 10268876933)) (node (lf 100617327796375) (lf 9150539907251877609496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 13577380158383141290032) (lf 4026990604) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 532511) (lf 1008913529518686238) (lf 1044942872669356092) (lf 532511)) (node (lf 69823350956079) (lf 9371810767442782191646) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 129757338238988) (lf 2056413) (lf 2056413)) (node (lf 8389615731) (lf 7010555459613533536270) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1044925280483246116) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 112163273277516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 1144008871808188460) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 7674611221371986198536) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3424585) (lf 1044928579018096682) (lf 1171471)) (node (lf 1450033) (lf 918817891967942680) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 123153624596526) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824868412175078228012) (lf 765693303332175884) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159251) (lf 3391869) (lf 1153019369732112434) (lf 12282159251)) (node (lf 66524816023593) (lf 8264898036627138740254) (lf 66524816023593) (lf 66524816023593)) (node (lf 729111) (lf 8265060189303468556360) (lf 729111) (lf 729111)) (node (lf 13724936103172250566740) (lf 882809985133166604) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10773096719422698307588) (lf 918828892922937388) (lf 1153055653616320572) (lf 10773096719422698307588)) (node (lf 140200686117051) (lf 927828392979054622) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389369941) (lf 1062965522348212272) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 1071934784022216718) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 765703199876530214) (lf 11074183301)) (node (lf 33538393350187) (lf 1144037461594194016) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 864785694777147436) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 7674647250169005228040) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288457229) (lf 3473749) (lf 9445588743135569625130) (lf 3288457229)) (node (lf 11879678120) (lf 9371765728147973521432) (lf 11879678120) (lf 11879678120)) (node (lf 44535523156041) (lf 9371864823832450269238) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 91263491948556) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118757524684936) (lf 756694357796782104) (lf 9445831941913494585394) (lf 118757524684936)) (node (lf 94905178124558541550665754) (lf 819741997224280094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 1008918475039309900) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 1153049056546455564) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120682653817520134) (lf 13087244334) (lf 9445795923012080205892) (lf 88859811120682653817520134)) (node (lf 70922862583869) (lf 7379472340983537303592) (lf 70922862583869) (lf 70922862583869)) (node (lf 1843297) (lf 74770817318920) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 9003056021156922195982) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 1153012772662345766) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 9150296712871999160344) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 9372062976718496792620) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 1152996279987961864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436219401) (lf 3195235) (lf 1044931877552980016) (lf 5436219401)) (node (lf 16443138197) (lf 7822320290746845429784) (lf 16443138197) (lf 16443138197)) (node (lf 6510223433) (lf 9371864826031473524794) (lf 6510223433) (lf 6510223433)) (node (lf 8657952817) (lf 1062942977795899404) (lf 8657952817) (lf 8657952817))) (node (node (lf 1802394) (lf 1144003925751349272) (lf 1153035862406725688) (lf 1802394)) (node (lf 68723570860077) (lf 819742001921966110) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885013) (lf 1144050653250683000) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955257345633878072) (lf 6272640660667535507470) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727649128487) (lf 927848738104918074) (lf 9445831973799331790956) (lf 57727649128487)) (node (lf 140750441922736) (lf 9150404808059149271080) (lf 140750441922736) (lf 140750441922736)) (node (lf 942147) (lf 7674485120582419595272) (lf 942147) (lf 942147)) (node (lf 8658067577) (lf 9445795896623801139220) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 918844288233209928) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 1116985074887098408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 747672308692598792) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3211583) (lf 792726996932493354) (lf 1138699)) (node (lf 34637770743847) (lf 7379472332187444281368) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301381) (lf 1008918473160097838) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 9445831918823750402056) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408773) (lf 3277173) (lf 9445669811227397324848) (lf 14295408773)) (node (lf 855784546461073558) (lf 1008889887736987672) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 127550328602636) (lf 16846332147) (lf 16846332147))) (node (node (lf 794649) (lf 107212987924510) (lf 1044949469739221052) (lf 794649)) (node (lf 69823216705591) (lf 9150485867354883948574) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 950373880114577422) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 8707655914397899292686) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3326221) (lf 7674701308757696561188) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1008919579315667022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877828) (lf 8264961094718503436332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 9002776794681489833992) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3391821) (lf 855777391849996330) (lf 43433863667727)) (node (lf 3288719401) (lf 1116976278525034520) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 139646433460270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233580) (lf 765702099425329164) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 7674701316454277955634) (lf 6715326495144419672198)) (node (lf 11511308769138242404392) (lf 774706000413687838) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 103367511432038938879508502) (lf 8265096218100487585864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114389) (lf 1071961172301299724) (lf 16712114389) (lf 16712114389))) (node (node (lf 10773348923200854310916) (lf 1116999921515298860) (lf 9445669818923978719294) (lf 10773348923200854310916)) (node (lf 105015911309471) (lf 954849990743326750) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 130856849883196) (lf 1843421) (lf 1843421)) (node (lf 115457138711704186634747998) (lf 8781505941087655018510) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1105927) (lf 3260709) (lf 9445498668943998795814) (lf 1105927)) (node (lf 24741897609229) (lf 139651063988348) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 8265060173910305767468) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 936823494652919816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435940873) (lf 3490135) (lf 9445669807928862441514) (lf 5435940873)) (node (lf 1466419) (lf 9150422813661565763608) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 9150593966940080570422) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 1044926379994693644) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302683) (lf 878304192119652376) (lf 127550328635448) (lf 1302683)) (node (lf 105015911276699) (lf 918821190502826014) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 954876379022393422) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 1153055653616320524) (lf 16577781943) (lf 16577781943))) (node (node (lf 819747502366670982) (lf 900827140072210486) (lf 9445777915210640457808) (lf 819747502366670982)) (node (lf 4362575929) (lf 8264916056523206393896) (lf 4362575929) (lf 4362575929)) (node (lf 141302345441489) (lf 1062924286097981448) (lf 141302345441489) (lf 141302345441489)) (node (lf 9408965512754617893054) (lf 9445795893325266255886) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4899282953) (lf 3359031) (lf 1062940778772791334) (lf 4899282953)) (node (lf 130304007577771) (lf 756688303369289752) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 1008906378532012078) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 8781505937789120135176) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 3211625) (lf 1153018270220484656) (lf 10134659219)) (node (lf 16376021140) (lf 9371846792941266337816) (lf 16376021140) (lf 16376021140)) (node (lf 114912858317001) (lf 9371954898024021098554) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315726385) (lf 801737494051029004) (lf 7315726385) (lf 7315726385))) (node (node (lf 4228112399) (lf 878296495940796446) (lf 1071986461069115448) (lf 4228112399)) (node (lf 1423205656265465914) (lf 7822257243650597011486) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 936823495659749384) (lf 15101272217) (lf 15101272217)) (node (lf 141303956283625) (lf 7674593210272011567118) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31339370061861) (lf 107214866972730) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 9371783751342576058408) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9445372551661757775880) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 747687702123823140) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 9445534696641506197540) (lf 1335429)) (node (lf 792726454291169416) (lf 109964250021960) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794375) (lf 864785690750468140) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3547567) (lf 8560081977201117233194) (lf 5033517067)) (node (lf 61027123585067) (lf 8264916047727113371672) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132676) (lf 1117005965339246638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 792711602964119564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 3408249) (lf 8781713125362212110384) (lf 2080579607)) (node (lf 1107989974220062870) (lf 1143997876692549656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704738771141) (lf 9150593972437638709312) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 104457765879820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 900827139132686376) (lf 1062977062656868412) (lf 319523)) (node (lf 34638307647519) (lf 7822338308443889827870) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 1062965521542905892) (lf 1663131) (lf 1663131)) (node (lf 1144052310303654074) (lf 9445534684546878291982) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 8707908128071660404772) (lf 2483134469)) (node (lf 129205167022219) (lf 1008922877850550356) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135754527527676485861384) (lf 7600896322462261133356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 792708305234821128) (lf 7449944167) (lf 7449944167))) (node (node (lf 86871016292486) (lf 3408207) (lf 1062942977796046890) (lf 86871016292486)) (node (lf 3288703017) (lf 7084369463003828371480) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 8265006136212335362102) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307430383788) (lf 936838887815544844) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 31337759285257) (lf 3408255) (lf 9445615769131380408370) (lf 31337759285257)) (node (lf 34638710399027) (lf 7379472335485979164702) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 1117002667073142856) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 1153029265336860684) (lf 8523817079) (lf 8523817079))) (node (node (lf 11611185285) (lf 105564055535662) (lf 8707800059272789360708) (lf 11611185285)) (node (lf 864796144299327646) (lf 9371954882630858309662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 1153044112905076798) (lf 794719) (lf 794719)) (node (lf 115457101795695841518534718) (lf 9445615749340171108366) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 8707655927592038826022) (lf 10134560903)) (node (lf 59926403964941) (lf 6715326495137909162008) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 8265069181109560524844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032805) (lf 1098953083654176776) (lf 8121032805) (lf 8121032805))) (node (node (lf 106505) (lf 3318163) (lf 9445777894319919530026) (lf 106505)) (node (lf 12550856883) (lf 7527136356769936703512) (lf 12550856883) (lf 12550856883)) (node (lf 6510223439) (lf 7527136375461634375738) (lf 6510223439) (lf 6510223439)) (node (lf 7449976937) (lf 792726996127137804) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671579283) (lf 918841536568459288) (lf 140746078781496) (lf 10671579283)) (node (lf 138001260109995) (lf 1116979577059917854) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 9150593983432754987092) (lf 6510288969) (lf 6510288969)) (node (lf 70926621122665) (lf 6493992582353198022670) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1035927981061849222) (lf 1008913531129298998) (lf 9445831958406169002064) (lf 1035927981061849222)) (node (lf 4362543153) (lf 819747494782418984) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942032) (lf 6051171642093026263048) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841377) (lf 765693304271880212) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 110511187370119) (lf 3178809) (lf 8560145025396877279270) (lf 110511187370119)) (node (lf 1062946280693907620) (lf 7379454317788934766616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162629) (lf 864793387331960878) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 8781532959386884407304) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1243006692703223812) (lf 3244397) (lf 1044931877553012784) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 918817895189413912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322191048) (lf 7822320312737077985344) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8657903697) (lf 882802288551657484) (lf 8657903697) (lf 8657903697))) (node (node (lf 999886538786652302) (lf 878304192522305566) (lf 1153052355081388088) (lf 999886538786652302)) (node (lf 35738356244535) (lf 9371783745845017919518) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 116009482878988) (lf 761931) (lf 761931)) (node (lf 9445854497302812360920) (lf 9445480641351349747726) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 9150449844055423057960) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 8707529810309797806088) (lf 1990887) (lf 1990887)) (node (lf 70926620958785) (lf 6494019616045590200356) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1098968476816965668) (lf 1335431)) (node (lf 1044931881915957384) (lf 954875284275494988) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486430125394151096454) (lf 954857684640055340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 765686707202113544) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3260741) (lf 9445525692740786323498) (lf 13624500363)) (node (lf 61026049777679) (lf 819738698689396760) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 1117009263874179118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501005) (lf 1044913185854963724) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671562903) (lf 3506553) (lf 9445831940813982957616) (lf 10671562903)) (node (lf 31339772715033) (lf 7084306415907579953182) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 9372062987713613070400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300565) (lf 129749620326412) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368227) (lf 94568939110444) (lf 1071986461069115452) (lf 1368227)) (node (lf 96111964126363120197550110) (lf 9371864810638310735902) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 116010288349232) (lf 6510321749) (lf 6510321749)) (node (lf 70926889361469) (lf 855761998687207438) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1144030866671910996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035271) (lf 7527136367765052981292) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375))) (node (node (lf 113260302033030) (lf 3539279) (lf 7674701312056231444522) (lf 113260302033030)) (node (lf 401449) (lf 7822239225953552613400) (lf 401449) (lf 401449)) (node (lf 8781650092566125297806) (lf 900819989354315830) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 1153011673150554124) (lf 8523735119) (lf 8523735119))) (node (node (lf 119307280490633) (lf 3539327) (lf 9445777898717966041138) (lf 119307280490633)) (node (lf 33539064487963) (lf 8264916051025648255006) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 8265096220299510841420) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 1153035862406725644) (lf 16712130803) (lf 16712130803))) (node (node (lf 30239724216359) (lf 116561319460910) (lf 9003056050843736145988) (lf 30239724216359)) (node (lf 1144019321196298398) (lf 774711497971826728) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843423) (lf 747672307484426248) (lf 1843423) (lf 1843423)) (node (lf 141304358953151) (lf 9002947934765865107470) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 855775192826708006) (lf 11208351879)) (node (lf 33538393350157) (lf 7526983234382605828120) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769480) (lf 9150593961442522431532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 1044909887320457224) (lf 7047028777) (lf 7047028777))) (node (node (lf 663565) (lf 3473761) (lf 801737494722134064) (lf 663565)) (node (lf 16308986035) (lf 9150449835259330035736) (lf 16308986035) (lf 16308986035)) (node (lf 5436448841) (lf 9150485882748046737466) (lf 5436448841) (lf 5436448841)) (node (lf 8657952873) (lf 855777391849848844) (lf 8657952873) (lf 8657952873))) (node (node (lf 12550627467) (lf 1008913529116033048) (lf 1062957271447273528) (lf 12550627467)) (node (lf 1126004372998013082) (lf 7084369466302363254814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 1144030862041382996) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 8560027918612425900046) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 22542605918217) (lf 1144021519950659638) (lf 9003083092232709718120) (lf 22542605918217)) (node (lf 12953567408) (lf 1144006672784932904) (lf 12953567408) (lf 12953567408)) (node (lf 942181) (lf 639585917635510280) (lf 942181) (lf 942181)) (node (lf 70927023808577) (lf 1062930883168108564) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 8707800042780114944038) (lf 110512261111941)) (node (lf 26941189349415) (lf 8264898033328603856920) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1144016568389681198) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9002947931467330224136) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 3408241) (lf 1153018270220517424) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 9150512885654113337368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159329751240) (lf 7822338327135587500096) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577380159482921549904) (lf 1071953475719790604) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 8191210140077751713934) (lf 918841536971112478) (lf 1062953972912341052) (lf 8191210140077751713934)) (node (lf 35738356211759) (lf 7822284265248361283614) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608356753915930) (lf 122607358050316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410315186392) (lf 8560054940210190172174) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 57727649128457) (lf 1008911880586788928) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 7822320299542938452008) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 738665109437841416) (lf 1925315) (lf 1925315)) (node (lf 141304358772929) (lf 8560054952304818077732) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 155655) (lf 141304291655872) (lf 792723698397610020) (lf 155655)) (node (lf 97318121824393) (lf 1144019866924613667) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 9150593959243499175976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 9445471630853560107016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793297612932) (lf 3244349) (lf 9003074048749571244070) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 6715389545532692463640) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 105561438289966) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8781713103371979554824) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253525) (lf 3178869) (lf 8560226095687728234544) (lf 1253525)) (node (lf 135801968418983) (lf 954846692208443416) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 8265069192104676802624) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 104457765847052) (lf 1990771) (lf 1990771))) (node (node (lf 794655) (lf 1116982328389730334) (lf 1062957271447273532) (lf 794655)) (node (lf 69823350956063) (lf 7527172388865490616350) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 140751649374220) (lf 1810587) (lf 1810587)) (node (lf 8389615675) (lf 7231916388498450808846) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3178765) (lf 1062939679261163556) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 1144026468625399884) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 6863008545114027376684) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 8560054936911655288840) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154370575) (lf 3457353) (lf 1062942977796014122) (lf 3154370575)) (node (lf 3288719405) (lf 927825091356901400) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 1144037459110920238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 792714901499052044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546503) (lf 3416479) (lf 1044932977064640562) (lf 10671546503)) (node (lf 66524816023577) (lf 9150341752166807830558) (lf 66524816023577) (lf 66524816023577)) (node (lf 680007) (lf 9150503904843137646664) (lf 680007) (lf 680007)) (node (lf 136905641320661) (lf 936853181466918924) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348923201055662114) (lf 918841537910636588) (lf 9445615775728450175038) (lf 10773348923201055662114)) (node (lf 106115691372703) (lf 9371873817837565493278) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369933) (lf 129749620514872) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672121417788) (lf 1152999578522845198) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 765703200144965670) (lf 13221666949)) (node (lf 26941055131661) (lf 1144037463741677664) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9371810775139363586092) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 9445534681248343408648) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435940877) (lf 3490133) (lf 8781532978078582079530) (lf 5435940877)) (node (lf 12886352044) (lf 7084387477402337886232) (lf 12886352044) (lf 12886352044)) (node (lf 53331750412365) (lf 927841587118587958) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 855775192826560524) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118757524668552) (lf 878294296514854936) (lf 104457765879864) (lf 118757524668552)) (node (lf 94905178124558541550600218) (lf 837756396002197534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 9371954907919625748556) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 1071986461069115404) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952352403462) (lf 139651063988270) (lf 9445831951809099235396) (lf 88859811120685952352403462)) (node (lf 35738356228145) (lf 7527046293573482151976) (lf 35738356228145) (lf 35738356228145)) (node (lf 106390194929471084095537232) (lf 855758700151930888) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099733975230) (lf 9445777878926756741134) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3162419) (lf 855775192826740774) (lf 1122313)) (node (lf 59926403915789) (lf 711652312329994264) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1144008871808827436) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 7674701293364533772296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 663601) (lf 3228003) (lf 1062946276330897456) (lf 663601)) (node (lf 16443023509) (lf 8265042148516679974936) (lf 16443023509) (lf 16443023509)) (node (lf 6510223433) (lf 8265096210403906191418) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 1071950177184858124) (lf 7449747505) (lf 7449747505))) (node (node (lf 14765211796) (lf 1143997876692082712) (lf 1062977062656868408) (lf 14765211796)) (node (lf 68723839311917) (lf 9371765731446508404766) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368537) (lf 116007603994632) (lf 14564368537) (lf 14564368537)) (node (lf 141303956300021) (lf 6567788565847425204238) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 31338833174537) (lf 954870335869190202) (lf 9445831974898843418734) (lf 31338833174537)) (node (lf 17181450416) (lf 9371765736944066543656) (lf 17181450416) (lf 17181450416)) (node (lf 106994141370981130044981282) (lf 8559928836122088685576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889590881) (lf 6272640672762163413028) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8781442902787499622436) (lf 1106053)) (node (lf 128104984289445) (lf 954873085252239432) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 1144006672785571880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 747672308961034248) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3350935) (lf 7010555475006696325162) (lf 1006739467)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 112158508154926) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 738668406630367244) (lf 16040943787) (lf 16040943787))) (node (node (lf 1745045) (lf 3309941) (lf 8707908134668730171440) (lf 1745045)) (node (lf 1107989974220161190) (lf 9371954879332323426328) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 129749620293644) (lf 16443662515) (lf 16443662515))) (node (node (lf 6510092313) (lf 1144021518340046878) (lf 1062963868517138492) (lf 6510092313)) (node (lf 34638576082975) (lf 900806795214782494) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056403) (lf 1071979316391034894) (lf 2056403) (lf 2056403)) (node (lf 17114816699) (lf 8781442890692871716878) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 9445588739837034741796) (lf 2483101701)) (node (lf 102815948431499) (lf 1117005970372755534) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 9371765739143089799212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 9445498652451324379144) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723245044522893318) (lf 3457357) (lf 882798990016872490) (lf 81605370723245044522893318)) (node (lf 4362477615) (lf 83571205586968) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967751) (lf 7084387493895012302902) (lf 131405666967751) (lf 131405666967751)) (node (lf 1067481769849749676) (lf 792723697592205324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 3539325) (lf 8707718984583891894322) (lf 1253401)) (node (lf 11511308765289750265880) (lf 6715389548831227346974) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777875) (lf 9150593976835685220424) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 1153025966801928204) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11611218085) (lf 94568939749420) (lf 8707908142365311565886) (lf 11611218085)) (node (lf 140200551866551) (lf 9371900839435329765406) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 140746078969916) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 9445588727742406836238) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 792724797640802342) (lf 2617319431)) (node (lf 59926403964965) (lf 6198817661073102192664) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 9150503889449974857772) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 1044909887320424456) (lf 1908841) (lf 1908841))) (node (node (lf 401423) (lf 3359067) (lf 8707908131370195288106) (lf 401423)) (node (lf 11289668611578869858322) (lf 837753101896597528) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436465225) (lf 1008906380411404342) (lf 5436465225) (lf 5436465225)) (node (lf 139654017663182) (lf 1062940778772611084) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1269907) (lf 864780748853870616) (lf 129749620326456) (lf 1269907)) (node (lf 105015911211163) (lf 927828389891784734) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 9371900865823608832078) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 8781316789903305113614) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1035927981128999074) (lf 918841538581725238) (lf 8781713142954398154832) (lf 1035927981128999074)) (node (lf 70922862567481) (lf 9150359772062875484200) (lf 70922862567481) (lf 70922862567481)) (node (lf 9445746397716005191888) (lf 1071931485486940168) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2105473) (lf 9003083042754686468110) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 1071947978161750054) (lf 40134926082057)) (node (lf 130303739125925) (lf 6715371531134182948888) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1116992771199516718) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 9445588724443871952904) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013707411) (lf 3260777) (lf 855780690384879664) (lf 12013707411)) (node (lf 16375906452) (lf 7822338305145354944536) (lf 16375906452) (lf 16375906452)) (node (lf 123709085573325) (lf 1116994970491748410) (lf 123709085573325) (lf 123709085573325)) (node (lf 8657936465) (lf 96760781733900) (lf 8657936465) (lf 8657936465))) (node (node (lf 86441664369572064459407374) (lf 107212987285534) (lf 1099008059235991608) (lf 86441664369572064459407374)) (node (lf 1423205656064114732) (lf 8264979101420431556638) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16711885001) (lf 1004417075240370184) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283609) (lf 8560036925811680657422) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 26940786647049) (lf 1144021520219095098) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 7527136365566029725736) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 6272559592575707807752) (lf 1876163) (lf 1876163)) (node (lf 70926889394241) (lf 7010510435711887654948) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 90163980468260) (lf 1597573)) (node (lf 1044931881915957412) (lf 1144024269602144328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13490512007) (lf 900814488306303020) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 9445480638052814864392) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403045515) (lf 3178821) (lf 8707655929791062081578) (lf 10403045515)) (node (lf 61026049810447) (lf 9150359763266782461976) (lf 61026049810447) (lf 61026049810447)) (node (lf 990906280989769924) (lf 113258019799086) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 78069352218636) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 3424633) (lf 9003074054247129382960) (lf 3691192343)) (node (lf 35737953558569) (lf 6346436652957855711262) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 1008911877969543232) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 107756703416332) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 1008898686447255592) (lf 1071984262045827132) (lf 352291)) (node (lf 69823216672815) (lf 8265060166213724373022) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056347) (lf 1062972118612672548) (lf 2056347) (lf 2056347)) (node (lf 70926889558125) (lf 78069352562702) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 9003056033251550101540) (lf 4630618117)) (node (lf 837764100167843978) (lf 1117009268907638868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614661) (lf 8264979109117012951084) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 7010555456314998652936) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394254614662) (lf 3440975) (lf 1071950177185005610) (lf 927828394254614662)) (node (lf 4362477613) (lf 7379517368183718068248) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 9150449851752004452406) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1044925280483049484) (lf 1957999) (lf 1957999))) (node (node (lf 3825410057) (lf 3441023) (lf 8707800049377184710706) (lf 3825410057)) (node (lf 34638710399019) (lf 7527046288075924013086) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 9372062992111659581512) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 1044949469739221004) (lf 8121147495) (lf 8121147495))) (node (node (lf 15369347237) (lf 107215269134382) (lf 8781587035567761784900) (lf 15369347237)) (node (lf 1144019871287689398) (lf 1116979577328959518) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 778319) (lf 639585914816921608) (lf 778319) (lf 778319)) (node (lf 141304358985967) (lf 8560226076996030562318) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 9445525690541763067942) (lf 11208302727)) (node (lf 33538393350181) (lf 6862900447727854010392) (lf 33538393350181) (lf 33538393350181)) (node (lf 7969930299079227113608) (lf 8265096202707324796972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258185) (lf 1152996279987929096) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288440841) (lf 3375457) (lf 9003074050948594499626) (lf 3288440841)) (node (lf 12282388627) (lf 7600923333064909127704) (lf 12282388627) (lf 12282388627)) (node (lf 663631) (lf 8265006138411358617658) (lf 663631) (lf 663631)) (node (lf 8657952877) (lf 801734195516096524) (lf 8657952877) (lf 8657952877))) (node (node (lf 10671579275) (lf 927848735823216664) (lf 1044939574134423608) (lf 10671579275)) (node (lf 855786745484361882) (lf 86869740470302) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 1008922873085821012) (lf 8120967257) (lf 8120967257)) (node (lf 70926621122617) (lf 738668408241160206) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1384489) (lf 1116999922186387510) (lf 8781713156148537688168) (lf 1384489)) (node (lf 8657575993) (lf 864783491727212584) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564909264) (lf 6124958618387998687240) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023841345) (lf 765693304540315668) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 110512261111943) (lf 3211577) (lf 8707718977986822127654) (lf 110512261111943)) (node (lf 129754184655018) (lf 7527028270378879615000) (lf 129754184655018) (lf 129754184655018)) (node (lf 44535388872717) (lf 954865381221548078) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129196200) (lf 8560226073697495678984) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182981044251920580612) (lf 3309933) (lf 1062946276330930224) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 9371864807339775852568) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 8265042170506912530496) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8657903665) (lf 936845484885409804) (lf 8657903665) (lf 8657903665))) (node (node (lf 999903581552459926) (lf 864780749256523806) (lf 1153055653616320568) (lf 999903581552459926)) (node (lf 35738356244527) (lf 7379562407478526738462) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007709) (lf 122606552645644) (lf 1007709) (lf 1007709)) (node (lf 1153058410315284712) (lf 6494019603950962294798) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57727112224777) (lf 927847087293972544) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 864783495753891880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 765702100364902436) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1153011673150717988) (lf 1597575)) (node (lf 1044931881915941000) (lf 1008918477656555596) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1646665) (lf 1008900880973807660) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 765686707470549000) (lf 15906709733) (lf 15906709733))) (node (node (lf 909820593553129611) (lf 3293509) (lf 8707664936990316838954) (lf 909820593553129611)) (node (lf 61027123585039) (lf 837753097467314200) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472298815684) (lf 116556554731566) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8389500973) (lf 1062927584632881164) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893319) (lf 3187075) (lf 1044932977064607794) (lf 10268893319)) (node (lf 66524279136297) (lf 7379454321087469649950) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 1144019866925105216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936103172250681444) (lf 130849266171916) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1400995) (lf 107213926809644) (lf 1099008059235991612) (lf 1400995)) (node (lf 96114251527134608588390430) (lf 7822347315643144585246) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321741) (lf 116010288382000) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 936826793187835918) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 9445795905419894161444) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1117015865977405536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455614601) (lf 7822284272944942678060) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 3375445) (lf 8560145027595900534826) (lf 927828394254614662)) (node (lf 532529) (lf 8264961083723387158552) (lf 532529) (lf 532529)) (node (lf 8781650092566125265038) (lf 7822338321638029361206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 765703198936973324) (lf 8523735087) (lf 8523735087))) (node (node (lf 84122707067016) (lf 136352529055779) (lf 9003074055346641010738) (lf 84122707067016)) (node (lf 34638576115755) (lf 9150359766565317345310) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 9150539935839179931724) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 1062977062656868364) (lf 17114800375) (lf 17114800375))) (node (node (lf 88858040197222780681601030) (lf 123156241842222) (lf 9445777908613570691140) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 6715389554328785485864) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 765686706262343688) (lf 1827023) (lf 1827023)) (node (lf 141304358887615) (lf 9445669792535699652622) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 936839987327336486) (lf 13355835527)) (node (lf 59927477755949) (lf 7600770210677578252312) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 1008900882853265452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 1062924286098374664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5436219405) (lf 3490145) (lf 96761050234928) (lf 5436219405)) (node (lf 8929061901273685835922) (lf 864774699660869656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223437) (lf 9371846811632964010042) (lf 6510223437) (lf 6510223437)) (node (lf 7449944145) (lf 882798990016725004) (lf 7449944145) (lf 7449944145))) (node (node (lf 1261716) (lf 1116999920173121560) (lf 1153029265336860728) (lf 1261716)) (node (lf 1126002723126591642) (lf 7822239229252087496734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901657) (lf 1117015861212676192) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950943288) (lf 8707601871202370748430) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 57727112241189) (lf 878307492936286266) (lf 9445804950002544263272) (lf 57727112241189)) (node (lf 140750441922736) (lf 7084369471799921393704) (lf 140750441922736) (lf 140750441922736)) (node (lf 876647) (lf 639585917903945736) (lf 876647) (lf 876647)) (node (lf 8658083937) (lf 1062930883168141332) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 9445669805729839185958) (lf 110512261243017)) (node (lf 34637904994347) (lf 9150341748868272947224) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 927847081589604398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 9445669789237164769288) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3441009) (lf 9445588746434104508464) (lf 10268876947)) (node (lf 105015642841255) (lf 927825094444171288) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159329734856) (lf 8265060184905422045248) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577380159482921549872) (lf 1098975073886666764) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 253977) (lf 927848736225869854) (lf 1071961172301299772) (lf 253977)) (node (lf 35738356211743) (lf 8265006123018195828766) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 14160461836) (lf 1827037) (lf 1827037)) (node (lf 1153058410180968664) (lf 8781415869095107444750) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 57728185999369) (lf 1008913531800387648) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 9150485872852442087464) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 738665109706276872) (lf 1925283) (lf 1925283)) (node (lf 141303956119745) (lf 8707628904894762926116) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p36402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x396c1978e790d4a09a46e4432f9cb60bc46e4832f06da0dc4199825105be3894010868904790cbe1df82c6858738443098df31c9a0b0c0eb820f1cee18343ac863710f6142c2868e7107da0124318840d083e1984477881710f20cba43dce110586083c73b86371c9a1d6430681d70e2e06543098df31ad621ec73883ed009218c44758661083e103420585af0a3a15942b08e23065a21d443b880f1026214c419845f0002001c07b4e23877e202c92248eb832a23ac476880f1026214c419845f0002001c07c487b8c2637cc01d83f307d60b0c1078e770c6e06d472687590c1a075c0ca887b101e214c0e0832f10ee204c44c890907f2388c392432f865e3932711c1b51c4639e43cf8e5a9c4718ac35686830d12388a43dc3eb0c1a225c48383fb10f61c92161c6131be606d472692591ce20fac30c803b0a1a497c73b875924de1c941618853101e225c1fd887b88da1a743588e78858739340f4819508be001c16140f7a3de03da161cdf31c9a0b0c1df832d23de21ec07b8819106d49be0f48909102621dc19683bf05851ad66e4862b1ce218640da86b4a4bf184c6f981b524b239c4286861924c2391438b86251b92396c62586b5a4d6389404882510d6a11b492f4c4b9b9239c46b58e79093211f41348c4b0b62147a936c91f10b549ae34486ac9217396c30c83eb1c9a39fc92287990eae1c94485890d102a205c443889d06e20fec134825108da39e471286890d5d49860ca86131be606d472680eb0e120bd41698867101e225c483926124b239c41f586190076143439083f90ea21d6420f86771ced498672682f5032a1c243098df301d60b4c433880f10ea075c1078e770eb20cbe8f7832e8c2706d4726819b008a184c73c862b0372075c100820f05c20b9c7088e771cb6391473e81950c6e0bd438486ad0d061a2473d8e2505220cec0e082d1189f2154615c92110d1184e6e492611c4a01140da8e4d05c20b9c72d8e451cfa09a43cf81990e12184c615925903ae08041078e111cee0bd43ac871f120e203c429886708be001c1694c2b9cfa391434b81b51c9a066c738849908fa49ac0dc8201041e384473b82f50eb230ac6278743062614dc3bd526b836a39340cd85e90bd618940d98e77178e07a4708926983a2498e00c823aa4c3024412a92611cb5127e29b83148933127c2c18498a4ab15c422e48f7a42e059a0dad2551ce218c41388e791cb637241358e25036a024433f824124c237cc9318e4505c639f43098e7d0f3e37cc01980910cfe09046b592690d4a028c47b882b91aa20aa934c3ed08da102c20792678ac649962d8851ca4c700cc1f68091032e0cec075822b10b6203c4138831014603e4236850b081d498633f819705c20b9c7268e451cfa0cec309879f0e1208ac42d885f101e2054441890710d60dac38f831b05a149566e4826b1c4a02441388e790cfe065c72d82410c2a11f401b925f1c8a0cec115925510b5497e01b83eb05c20b8c6f98e7d0a1a028c1fd925d9052226e488889aa4ab203c92a525b8122095405152598336012431881b8989302446e449a590a6203c43a832c851330644d28291053a38946f28289013208da144c68f1cf61a4c3488d6b1ade30641448e110536399c1a5834f1c8a166492c8c491855496617a8e4c98a324444254c4987420eb461e8b37031216b462642898d1e1a4c60c8c491cf61a2473c85f3134a01740ea81d118a2399c1448e3b04121b5473b4c518742396c72683cd1879312673d8d6f1bca12f414f8c491cce1b0c0568c5107622cda92bc693013a08f292ac8270145239e40a88e70bcd494e6f28e7b01321a3c11d52519b9203146f2524f8b5215842e846b18d6217ac35a524d832e014414781c2a3f318ec8fc8e7d0eae393205ec595092d02ee05d80190179492e27484e309ae3482924c32506360c9c5375247863e0ca455a52459cb639fc1e78e4ca4871ba473c5241809e18dc0e1523f8ce2083c30f8278a47b06d408582eea47714c4297923982a2395604e8598914f1c3c310872e903b207472b87551ca920763ad87591d19206e04c8689047d19e633c8b1f0cb62e32295c91b123a206c40e88a7107610cc2958138a46f240c45352359c2238ec13e8e24a467296c32c8a649ceb007c007862d0819388e71182911cf6109473a4e239c4a109471146798cba196459346778cf217a433b52318b7a140c2b08548a45f07940ec8e02a45b05340ba52038b7e480a21cc44908721522915c68f0d9948a61a582df0bf608fa913c691047548961af87938f261e4430351fba3f605f4911c1570051117e31b81c488b3117c2998458a4430fb428b862d081d487e3de8808a43b029c90c521b8d1a1a2c2cc521994a602ac52f5217829e054401452158ae20512909c8d92423249c460520f82ae027a906c92711b1482e34e8ccea41311ac26052078336067410d48bb903a22ea902c5bf0826118c27684baa407104c25f52018f1e1f228ffc5bd09e616ac2e746d18d1e08fa367c6d10be61b3a8fec74b07710d662b98144828f08dc11d81530d221a4c2cc413f828e14dc09f435786b2165c1ab51fb824605540be51f98c4219c28fbc15902ed47d62af83210ec147ce36f86d9232947c60a68176a3df37cc0998e4ca3db39ec73c86db1c7547ae0cb8295066e089a8f4c1930351) (ReplayFast.packedGroup 6 0x71a1cec16d07394ad69368846a567235444f52b1817e38041318e5aa5371aac2f486270d9639f43df929aa55f187c35552ad8c3639f2955c869108d4aa60c981aca54f027c2c18164a54b02fc70082631b91071e1468337044e08942ef8005038d4a8e0d080bf1c02064c11f802101320b7c6f282f100a20712950c6d51cf54a7e20b8028a53b0244051529b8f3239fa42fc22710be244442581a6a5331b340b584a1015d4a5e0d085f30bf6075400d82dea52b39ec73391eb8d0247aa40ac1a1102a4a4e00c802103aa17d416f481583424a4c0ea801b00ba0b7c6f285fb05022052949c5f30c8e08fc73d82831c494a4605f8e01006a3722947c1930c36069a946c0bf1c0209646e4528b90b6214c11382250bbe00140e15289909624444438368902b08fc71242f3812202fc70080350326211c17982290bb606b2179c847017e380401a819310be205443582f31c2206940ed8e4ca50b158c2a442f3908e02fc70080351cce4a1473b82f30ed23912943c6210ce91da6320819d017e38040c98d6b1ade06b40d286090c3618740eb8e7d1ce219cc33a876908720c1403081d285e7211c05f8e01006a064c19f81ad0bba0b441798e4ca50b211c05f8e01006a48860c9861103591dfe02392208eef1ddc29a877ea5071a0c356528182ba056c014527f832e214c42d81c3000a08a293ec5fb0d5949ee42f880f249949e68f7832aa4ef017411d85f303a949d61998368a4e718ec4844811832a0bd4168400d90220032938c62b0d5949be4888886a4d305cc05a52618d22166292fc3eb0c3214341fd44938926122c2cc4867923e219a929c33706d1388e2368e22817f372405f80db1c75388e285850d189f103c7384c4b80be1522487c3ed081d242e031854892131efc36549078c7619d2479c63b0ce523be47c890c91d701740e84885839a073c00c85f3047d220e3208e7690f7054c0af4869923e214a42bc76d0ce520c623680a2901f205442b480d87de017c25b864508391ad633f82268c271bdc36587bf1cfd179635585e38d0a1a1c2cc445f8d061b2a161ce251c7648d413f82ff1ccd06d6095831481ef2154490885c817f06d40cd80bf0402204c71280f71cce117c0dc800f039a0bfc72282c30676396a161c1b5017e204c712820101ee399c0cd845f0372003c0e886471cf61a040e682ff1c8a372404882f11062184c6f982c310d6396c40a825110be08aa07bc0bf1062203c07b445f8c2637cc3178e7d036a02fc10092590c4a11642f18e4d1cee1d6430485e9102638944188e7100760fac0cd81cf03a2013402e8de50126179435a8e6705fe39140758709001a1c8422f880c8bcb0bc43098df30c5e39f40da80bf0402496431284590bc6393473b87590c1220c407b8e6705fe1792409c2010336204c0dc85e90bd649a2418c201036a066c0cb81991c4a391440981b90bd217ac0e782d50471204e007801103a217cc11d480f840206d40cd83330d6a389411c82370bd600440dc46b5866e396a2f2ce450e120b0c390886708bf247c48340f78c2637cc0da80bf04024964738845f1cfa14340cd80f705e2396c625862b0372003c0e640f78c2637cc0da80bf04024964738845f1cfa143407b8e5b0d6a312a07bcdf31cfa143401d8e4501d60b0c433880f106203da22fc0bf0402184c6f981b51c9a066c31781b900220b8c6e48e451cb603ac19a82f307820b3c433880f11060da413482511cf23894197c689047502fe05f8e5a858703ac16740fb851a204c71240bf817e399c07d8e7d065e0cd4161432f836a02fc1978e2501f639f44348e11036a393405f8e6705ee03ec73e862f032a184c6f9819b002202640dc8de503ae083c17180511cee391422f80eb0bc921a60cd8237244e0b8c41bc15306b5204e14d829924a50cbe72680bf1cce0f047088195051a0cdc1978dc88bcb313c167432f812209441b4822524da220a05fc0fb1cfa0cbc72d8e79017e3894129867f1c2206543098df31c9a0b8c72280eb05ea0cec167886b102a217c144cc49045502fe07d8e7d065e396c3178e11032a184c6f981b51c9a066c14481b903ae083c1718e771c8a03ac17a80bf011a02646f28dc900a200cc22f885510262044434800d0bca0b4a05fcdf31c8a03ac31b81951ad635bc11d82370bfa1a4c3478333069e39ec1678869102621540e0845f053a01346f2802901e215140b984b9017d0a2673c819b0022012411d8dc91ce21264347847d04d20a2473d432f865e396a40cd1ef01e90cbe07d8e7d0c5e06d4197926b1c4a09446e44817865a219c48f8874865f06d407d8e7d0c5e0cbc9358e24865f03ec73e8e110c2606d4726832f23de04fc1718e4505ea0cec54383a115110cbe30981b5065d0b0e1718e4481f738443098df3036a39340cd82c305ee399c07d8e77041e189492c81b91ce200ac2868dc912160f6c165460da4da209a07dc1b51c9a0bdc7338e5b0c2603ec3cf87991cf239fc31583db0d5a1a24712832f9c9a37248f7813f04a20f3454540fb9c9a1d6430686131be607a431b832f0cc2107c2f18725121e206441b86131be6372401991ef01f5178e285850d1ce20db61f680490c621032197c1b51c9a1d6430692611c8a184c6f9819b11da204c44288f312121c9438f850b0a1a178c3838e7107da0124318840f08da)) (q (ReplayFast.packedGroup 6 0x19ec34083b5253239ea057c09306e60a4c91440139c9a0bc417f832b0782399a000c1a100023844057805d081e004c71282411c9a396c28a884b1222221c14481d505fe399c1e0925285130174921840f0a2a213447c8835108e247c42d85f50396191c73d868110ae068405f8e0103260b7c1998288a487103c28a8847123e216c0d081d1039a191c17f92949107190410488ea881f39340d080bf1c02075c0fa888303a102be0008e11081e004c71281a11ade37940578293052e399c73d82ff0c8e1c8c0ea81d70412018c36586cd1cee12ec3df84631cb639fc92192918482393428a884b1222221c1e7929b06e102be0098e2501260004708840f0482068405f8e010326396c948922905fe1454423891f10b620bc11482250d020ccc73d86470d9a1c8c0ea84a105820134057816b0769145605f8e0103261452914c241017e38040c99228a523393405f8e011cb6000470880131c4a09040c981d703ea39dc32087232453399c179c337044a216c48f82f31b9100060098e250482393405f8e0103b622240008de50bb3014414781932452070c2ec85df034e4ad471152298326214c42a891f1242211c42e81a70bb6388a444c0bf1c02076c12081931cce0bdc72d81c7123e211c28ad2910349000672680bf1c02076c0008889002638949568e7b081e06ec3b48e7f081e090472680bf1c0249149148e770c761b2c05f8e011c9a09049148e77081e004c0d08dc904f200d430f85151092248443b832d0eae39f43878607003e00944e583b301694ab672680bf1c02076c12081930d020a4431c88190382247c42a88471242217411480030a29222600081bb081e02fc44492ad1cf61da6939821b0ed14ab672680bf1c02076c0098e2504821a041488819123e211c9568aa1079a396a956c0bf1c02064c8f781a705ca4ab293cc0b523f3016c2a448899cfe000417888751c9a02fc70081db081e004c712824107ae47e419091ef0e0e0ccc72d9279251e1e64426836b0e3f23e4444470781de068405f8e0105be1c1c3878e7d1cb6186c9478799109a23bc38f51f99c9a0f5c05f8e0103b606ec6b58d6f154229cc148821b1cf618ec36586cd0f861f0425a84b70b324ae452c81730a9247e456d87eb15bd47e62b5856923f22b7295cc1870b5a2b6a43ac34d02e20ed2000ce4d017e38040ed840f002638941208d6f07b60b0473f800110ea4ae495d8a7d0fd62a0295dc5d70ad629fc3f28a80a573393419091ef257616b495c52bba3de35bc2ea92b99c9a02fc70081db031a05fc5ed8c07164a0b9414883ab0eee39ec951c63b0d9521d6537818d25722f8a000c3bf1c9a02fc70081db03260bc493f887510f2247c47c8853109a06940d380010bb2071293fce4d065a0cac3ab91ef24f30b9473e5229832618443ad81a7065a21244908876881f103c6e44e2381260a3c1144c4f9cfa1e7c1b8490d9c9a0f341b448198522206242bc0e901de00e240cc63924fd00e605f8e011be600e440c476987b60b22391c1a105fe073a207c67b0026389412080bf1c02064c01a8091081e39e43418e5b1cf61454423891f10b608ac11491eb06660a447338e1105fe4a5a28ac2411c9a02fc7008193035a069430881db1cee1da4708450b8b521472207c0bf00261a5c13c40f98ade19bc3bd40138482068405f8e01032609b472d8e791b92185c01a81ad1096213448888f911ea20d495d92291be6103c11982df0042004c01380e905de08fc36880f90bd619ec73d850b0a2a1a943cd86d50e5e39fc3b68e768a2b11b423e8c4e881f02fc70081930c2e00d40d6884d11f224344258911105206842f685fb0c021c1c387823f1cfa0044046879f0e46388c051423385e2372405f8e01032609041368e790c2e00d472681ad109624444148847123e214c0d08d6b1ade215c0088025011a08cc05182ef08da11f4738862d081e102c30385150c661d3420a845d0a92190431d83011c2239ec95f8e6690af0bc46e48e5b1c9a02fc7008193048209b473c8617006a06b4423891f10a6213447c88351092248443b81a1047e1b442f585f30bfa19ec73d92a30f3e1e6c73e8e7f257a399c1e0927903ae07d442b8e76a4f349e472652bd85e237cc05f8e01006a39340c982ff1c22076c31c81c5000e2062951c0bf1c02064c30b80351c9a396c0d6884d11f224344258911110e23d46b58d6f06e21a9436a83c1248a11b423e8e771cce39c418083030872101c338850b0ea21db43928e7ca453393405f8e01032609041368e790c2e372401a8e5b035a211c48f88532576213447c890d1096244447a81a101de0b9473e879f257a4b0473392c31c22076c91482f105b24a8c11f86d10bfa39ec0148639009a0712951ce4d017e38040ed8193048209b473c86171b9200d40d6884b122223d4423891f10a606840128233254618cc2ef86370c0e1a9473b847d0c4639c2914c0ef1c9a06846b58d6f05be48a43838713013a026c38f85990ea21d5c73f85ad07b6202a961c1a105fe0b7c91485f500320752960c79f017e38040c98617006a39340d6884b1222221c1e08370a57f064c0ed829b03814af605f8e010c2e00440238e7108fa1a9433d823ea57702fc70081930c2e00d472681ad1096244444383330696399c1e08368a57316b42ea52b7813208ea0e3c85310b6) (q (ReplayFast.packedGroup 6 0x8960d0929281f7013472680bf1c02076c0fa8e11002639da026c769009a0b5407d83bf009a0ccc11281d7053d0bce937884a844b03ec1df804d0666089414fce5b25121452112ce4d034202fc70081db0449071e2b7854881f7399c0008e4d034202fc70080fb038e396c1e08c2917860bdc112c1f51c2239dc32081ce838f0b5402640fb809a0ccc7338001034202fc700819303ae071c71282251c2203ec352928a844b075c10480bf1c0239dc30881c71c4a013400082d50666399c0d080bf1c02064c11281d50c8e39ec340829510bd08967338e4d00ba37941498c150782396a0e3c04d1cce000472681a11ade0d5472d83c105aa30a417b8e11182a0e5c62381ad1cf61f3414f8649060506b6323868f24c60752026ce67009a396c0eb81a1254a14544258911110e39341e08001035a39e40e392531c4906b60eb92a50a2a212c4888887035a389419b890c835b06b473b8001034208e434792a0838f1a2411c41ad83ae08247088e5b0342000407d8e4d05ee02fc7008193254a1454423891f10a6071c0e08e250c7239ec3478238809b013473380011c9a068405f8e0103260bcc0ed81f5035a384473b8e251106379414980931cb60f0495283371512089418e885d124222341ce47bd8b66125a179ce6700020bcc7128e5b254a0cdc5e042f39cce0bcc3b4d2a51cb50bce00081a105e51a9648f88470a290bce5de8237047203ec00c85f303a23842026ce671cb64a9402686a51c4a0bcc0d6c0011c9a068405f81ad1c011a960d092a51c9a0f0400080bf1c02064c6b58d6f066e2f040ed81f51c2239dc32088831bca0a4c049822510ba248444686a505e20e72352cbc10342309c0e9831f0036018c0308c3905be15cc3888548809b068472d92a51c9a399c1e0812f0002075c28a88471092247c490885b10ee0cac02682f105ee3894708833723d6304c73d8293079f191c181cde5060301740ea42f38a2a21244908877009906b60ed82391c2217cc0d642338e7e1dea0d6c23700320742026c12f1cce000472681a11ade08dc11c80190022008401280990bf61a3c16f8de51cf60bc4090829f065647ec60983791659004e0d082ff0c8208240e740018002090405f8e010326396c0098e2504da39e46e48617006a06b4425891111ea221c0268e7b0cfa08cc73e879f0daa1a9473b86d708da11f473f8e7105e60ccc1b88e4d1ad635bc1df83c11cce0c0c1e7811d06020ed21e7c62307da10e4203840b0ace011c0a143038c7a1c4418187bd0ed61d3a179c0bf1c02004c712826d1cf2185c0c982411c9a396c6e48035035a212c48882331cfa1e7c44383cd06d508ce38780bf1c02064c1208e4d1cb6004c712826d1cf2185c6e48035035a213447c8835000204bc0d083cf05e60f04733834b04650f3e38780bf1c02064c12080131c4a09b473c86171b9200d40d6884d11f220d4000812f03420ccc119c2e51be608cc07a80e905bd0bce0098e25017e38040c982411cb609b473c86171b9200d494481ac809b004c712868f1c9a02fc70081930482396c1368e790c2e372401a81ad109624444438d6f009a39fc1798e670782313c1208e5b002638941368e791b9202fc70081930c2e00d40d6884b1222221c93a870f002638940d0823f00420b7c172823285e71a3c0d0834b0f7e08fc36586cf0132027432284ba809b02fc70081931c9a185c01a81ad1096244444383cf1031004e72680bf1c02000409782411ad635bc0098e1103b622242ec85151bca211c424891f124221dc02682c104361da473d863b05e639fc922832b06620bc43a8875710ea39f4417867b0cfe1b2c3668e790f8212d440e8598905f004c05f804d043609047088e4d1c02076c28a8847123e1da473d82f31cfe00040978849124221dc92283310eae39f4310870f06560bc431d885b044206840c98dc904f20244341822b0c0e0ccc01382de903b188435585af114d20663cd83708ed31a0440c42f3809a0b041208e5b1c9a02fc70080131c22076c28a8849124221dc4448001025e0f343df83310ea2200a026c2411cb6393405f8e01002638440ed85151092248443b888904420004097804d052239ec1798e7f0ed2103e341827885e70f3c19887510eae1d6c73e8e770c4223ca026c2411c9a02fc70081db0a2a211c48f885b03260134144cc490451013605f8e01032639340ed82410a2a211c48f928b06662124490887710a6222433d85df0d02070473d82f1009a0edc36583bf07b618ec1988e7f0eb639da026c2411cb6393428a884b1222221c424892110ee1efc73f924506621f941b840139c9a02fc7008e5b048206840c9804d002607d473b864111061c8c6f28e6701260a4c1794013800204bc1208515108e212448f892110b621dc00981a1017e38040c99243039e006c02e85f50c8e0b7c6f28e7b0666024c34082970459013605f8e011cb609040c981d70a2a211c48f885b009a191c1448e7b1bca02be3408297012608a2026c001025e396c0eb8241017e380428a8849124221dc0098847123e20bc42d82091cee0b040d081931ade075400d804d00ba018c6f28093015e399c20782971cf62074199822b0cf619fc36586cd1cf21efc25d8e7f08c64a4240ec0bf03420b7c1db870f0f7e0bbc73f881d0e0d103e04980bf1c02064c11282290666) (ReplayFast.packedGroup 6 0x16e439d87af072e2ef291ac5c3246915062a08547246b0e8c8fb450b8a06142a422c895108921be48c886e9073246441c52298d3a4792906c7410e7a181a081c103005147ee0c28b16a3d7062c5354c4f85121cfc6278bc30ff61de429b85730ad629ac5e691eb23df17041d587c70b2e05da8f6c5c1075647c28f5c183162d39f63c6878b0c0d39ee14b90f89cef17043c783b10f9939c6281851c8a330ff428c4e118c3e1ab26f9c5030a31237e47088de9adf042428e4c4f8b8206446274d6d824e022e20b854881130224007808a9ad318ec30f8674982b1ca4395860685130a245e985c1182a313e5e6856b0ff220ea624c2d506ad30560c38b17182a311e0c88bc298531e1c1b187a4982b0a245e98bc98ff624261d583e085130a245e848438d7e1ec2144c71710862f043968bcb05122f0c40e8bcd0faa1e242d2854d0b72061c58b814d1212171c5e38bbf0e760d0c1c6889f0f5d0d0e2a685010a2603cc1a14bc78b860e9c09481769213210c5e0872d1796169438b8289178620745e6854d0faa1e244848187162e05343d0850111b2249c460851301e6058c2d9869d178d242638b884317821cb45e58289178620745e687d50a9a169428087890b722494496892711c2236449a88c70b8e144c0798343162e215c0c18bbf14d6212e2b9839e868705340b185b309c22f1a144c5a50a020dec1b183430c2624b429188e1118e144c07985a510962efc1448bcd03122c5c0c7812914d623d62b9814090a705340b2484390862c5c47a8bc3121229ac0a9810710a624362d68162921323d45e1884303022c5a439c89510e523d640e8bcd02a6210c58b818314d6230e083815e913f1454460481d8b7a15ac40e488d91ae222e499893091130b5418848758b721cec1c087ae90872f44421815902c92176083816290871cb45e588430b5a2f343ea81590a021c5c2a6885d11b2249c460851310bf03cc0af485d8a9a16143c185010b721c5c2e3885f10ba24c449988bf124616cc28787a108ea2f1a42fc15906b60b940af485d8b720dcc1d687af0e762efa42dc10902c5215e2dc873b07321eba429c1891799212e39d83810c25212608280fd00510a2642185bd0b5a15ac2e885d30ff22f445e9828906e60e041c38bbf162e04a48f842898ff22f4c1a1892d11c2231c4928927126a16e428086130512148c5e4850f09e213bc5e283f5178d210e2d28bd0907716b42e9483588261172418c927124920be46187a5123224a240ec5ad0ffe174a40cc8c1102b249c45147698ae60f3a383c91911851ad61d6812923ed1a965e284f3178d184e2dc87830fae0d0c3d789250a2b249c49a447b8f1e1cfc2e087fb074a1f1a1ebc8c1124e20f21e7c11d02810f1e31d87c487834834492439f824205021cec8e110850dae46f88e112390d0e3eb87830f490d0608e91f6860b16f492743018e5a0b0e2b28778835300f40d4429f8ac616c428d42898f9e1fe45e88bd30d7a1e0c3d8427f8c9619242a4422b8d1e1b2a112c78f03571d2c3e340fb8bfe17cc02b81d0812b238441d404d8c3e19ca01cc26d24d5002e12086ac8007064c0d540019c9a02fc70080011c7607b40018215001608ac91a82731779000e01c800b009a211c48f885b000238ec0d080bf1c02064c6b780031cce0bfc40a9297044a025411f8de51c4a024c05782291cf619fc3238e7903aa073c031821f0d9a187c25d84630d55000e05f80011c76068400182f11b9203146f2809580ba03ec10f81cc801700049468e3a8007000471d80bf1c02064c1158e25048609fc0268847123e216c0018e7b0d020a22001c2c31c9a02fc70080011c7607b41158e2504fe0f1c121804d1092248443b832d0ea2213c46a889f108e247c445885b0342064c6b68d6b1ad235bc35b8647053e39e430b86ed0cfe1ad43788e7704520d041a18003001602540498de500ba03ec05a8305060e05ac1cf87ab0e6a1b2c3d685eb126a19c4493841f08722344738857d08f60fda14fc647000238ec1158e2504fe39341e380bf1c02090c0f6804d1092248443b832b108e247c4458683053d0b0e0008e3b0456389413f8e4d078e02fc700824303da0134424892110ee0cac423891f1116216c0c9808d045219ec3408e7b0c8e0a7e36587ab02fe0e7a115c0011c76494401c80010342026440d86d123d900e672680bf1c02000471d83330072399c1e38e5b04ae4a24026422785ee18e495f40fb8c820c02026ce4d017e38040008e3b03da145201cc3331c9a02fc70080011c7607b40c9834b1c4a090c28a8847123e216c01c8e7b05061a0411340399c9a02fc70080011c76389412181ed0a2a211c48f885b009a09cc01c404d800238ec05f8e011c4a090c0d081930456089c049923505860f3a01cc0011c7619ec33f8e790d5a17a430f86131ced000605f8e011b9200d407d804d0002064c01c833306964ac471281a50122211c425891f1222216c4148887045619ec33f86811cf239ec4188e5b25361abc1b585e91212491201cc0fb1cb64a9428a8849124221dc1ce8e7f248a00e4178927e807303ec0d08e5b254a14541ce8e7f109a23e441a8e4d053e1d5c73e870f05ca0b7c0748038853f396c95280fb0a2a2124490839d1cfe21dc383829e873b01341ed8001058d0c0e04d8598853f39348f783d70661)))) (q (q (ReplayFast.packedGroup 6 0x21f2447c88f11e1228644788a090472354411487991f221e22f3c91f11c6179a469c8e90bcd234647285e68afb234c2be48cf919e15f2465c8d10af914b6465852c919b233429653198c6e07160ca81c4a51b16d494645198ac616bc28c5317829a4c5608e81768f6716e43d951f58e7247d21e3c5c1078d4c4e2b992d6853f140c14f525f8076497a057c197015d4ade0cf92b691d70674475522d8b8648b240dc19f10354c46323922aa44f067c91352018b824802904c5bf24111b460cf86d0880f0fb4203440d87da103238ac5070e2903c628480f08373066c0dc41d3833a074a0eac19d03a908de0cf82368bab16f42ea45d18b7a17422e7c5bd0b9d07460ce81d0839f06740e741cd833a073228fc5030a3d146e281851a88130fb4204440b87da102a25dc5bf0975175e2de85d6883b0fbc20e423f833e08fa11cc19f047108f60cf823c8477067c11d44bd8b7e12f225cc5bf097112fe2df84be898316fc26047cd8b821f323e2c5c10f891f262e087c89c0302fc7004e458002391216fc1a105bd4bb6090835882f7170c0bd41758b8605d20bbc5c302ed1f1e2e087c68f9717043e552e18ad24b82441c19d1105495e0cf9256902709ac40951ff8ad247fa545ca8b25d94c3e2d685d38b7a15a42e9530d8f9e20ea985c5bd0ad6174a984c043092d2a2e2d68a8b02fe214c5995307802202da982cc150eed05f62e1817ca6070dcc8f8c5c323e114762b2851ca6031a748b8451d8b62140c087851ca5ff16140b152fd882a1522217c3f5085d4bee2d98160a5f3137c34e91d08a3b1cb428e52f7829a05820bcc5c302f14bd69528760a5e3170497852f38c421cbc2fa8672a5e304a41d991f0a5df045c17e43c78e920f1a976cc41031a2a2a975c6771c9d4ba62df84130a914b9e0a0813f0a8e019c3bd864f08694b862de92e0a58f0af438148a5a58e2292458c8e111614b96463892c902b205445652e38c4a19d2970c5ab09e6174296fc5ab25bb13bc24a52db922a1d7296cc919114924c63b18913122324cc2dc89310f5d21ae488886a90ff1e242dc838d0e761eba28ac51510fd4b5e3a1877ca5ab14242a452d3863e4b4639c87628357170c1d981aaa59f118c24d45118a021442966c5bd0ba54b2e1fa91bea593104421952c7923223fa962c19b05d54b0e39f8778a5830fd4216529785d64a5c17642258b82089295fc50101e6144a94bc0450371246e3b186bd252e246a463c8e1118d4af62de856d0ba522ce49988b2a57718ec36452b58b721cd495a432f833e0cba95cc39724894ad635f87030f664ab644588fa8a33140c28c52978e0624064818900a4df14dc2a3877886830ec42e08340a3ef170c8fb52518d7a1c0a432c89510c949160de82fc924b24e4431c90310c50c3e1878924912320c44484111a5621d82081c111020547ee2318598a3d7165424e4c478a0616c4087929697a71694460430f924e2452186c30d0a8e0c3a460c7830e6a14042a8871b11812f46922875c979f0424090856702812f362c2858706b52f2e280871b0a251ad62e186b4844b0ebc1124bc38ada2c5e090925094d712cc05d434385aa0bb2144cc47162e29ac8f58c47162e16ec1a18289179e04849568bcd0b7a15b42e987cf23f62f0c3fe814117a22f4c079810924de1cd43c18bcb0a0215442d288c18a262304463892711c2245449a892d0eba1eb436a87a0a3f7311c8fd52b1a4222452956cc47030e2c5a8f5cc47162e16b40c38bcc988f0d0c5de8bc323d6311c5e692a18b5a4ab2623c343177a311a935c7350c25499e28192668d4b249c43f434386862c5c3528a6b82fe29aa5dfc50107ea143a461c5ad02c9215e3c188568d4b1a945e685ad256121b6499886c8d4b0d0c58b818314d6041c0b48343162e060c535858711850d0e35285c306862f4c8f68537177e2f342d687fd0ba52efe352834317a647b408e926a86870d0c94c8bcc868749ac5e885a105122f3c2ab87830b72170c9508bbf0e7204748f883730f5e24c449988bf11ae171c0a683431796216e2d8885a86872f442d08289179e1c6c1a152b1820e05a2956c14d10b94a964458912919324cc464852c8e8b1d143a48606a5430a245e787e517a14a662d68852a4cb140c93252978ace14725e0c0f302c51a965e191fb252e2efc1448bcf17860c6c39c85c3188e2f342d69299031629ac2b6811d23e217441b98bd110060afc9498bc106c60f644488893124e2464492891724de30a43b085a70ab61a92937c289179e1c5c38d926ea53724e445cc90311714a666238bcd0b5a170c5e185d30ada47aa94bc289179e1fcc5e152958cb21a748ca52938b860ec48fb528b8ab6313e32c87628513313c58b8289179a20740c28bc2989f0a245e6881d1786498c8f548438b720e6c4214bc587420f72144cc4705122efc5de8b17030629ac083884a977b05345e3428985122f442d08c4f17a61e0c3e785b9030e2c5c5de928b126215bc4998bc511ae4a32948c107027d4a362aa84e50b8d4a2e929926aa513141c2cc527f8c8219d2937cbcb1adf140c6b7524fa42e0592144d26f162e493c40e8bcd0512060c53592758ae61de42a39250a4df493c40e8bcd24c649ae0c68a6aa4c715cc929c11d24a3041c0a0524f988e2f3441dc5bd0ad620ea922c5290865490e3a18778977b) (ReplayFast.packedGroup 6 0x24442da541b957e05fc5b0541996de05fc56554178b8617041de541587ea1442a09c17f161150463c192f50f5d503e46f85b4a81b1d84a05c36b0b69502639a87391589501e39a873919a15016a028a65030e2c2aa02c18d02fe2ec2a01cb11280305fc5db53ff8b6605929fec2c104f54fee439893ca7f316742da53f78aa24fd638d85a527194bfe2cb92fea7e74a9443f53c580fe048490a440382a64f1214fc403021a0a7a9f1d3e308a94fc61d082d51799244648888d6a7df1c6c3b053458022020a467c54f268911ce23988cea7db1afc3d953eb85661afc38153e9813200a29f3c0770051238e04c88e2a7cb1a24938536fa6de12b29f1c043121d4f861f88598a7bf18bc39753dd8cd61dda9edc77d0f8e1f2c39593d98c7639f29ebc7c70f964f2c3be878d0f1618ec3108606a7ab0e449b653d39cfa1f129dcc7f127714f4629b8535074222229e7c6670cda181a9e6c6830c0d4f2e3fd92c2a7930c34175881306ad4f1e0a993c691a7234c95983f69067004441953c785aa4f163c7835aa7871e0c39a87a10eba1b543d653c18652196c3b253bf8cde1df29dec5b30b314eee3f28c5ea7731fac63153b7a5524ed64508850a7671f3c9cc53b18ada4e629d7c6c70d8a181a9d6c157016205d220ec41d0a914e662d692cc80f74e6403d53ab8a1e22bc24253a9916224ea958d2b10eb94de63c388ce80f701ec2d68168923b4b64296843302264de2466c8cd123924be08c88570e7614b449b4881910224ba545c467093901ee03d8a8b274f04242d88168a7471e3c3e6537980ce05129a1c413097131160908144988715ec2414c418d3a4de423f4c3f88c2233a61ec73d0e2930ee2ca849a97a3104497344d98b3a153426c83f526852cce2068629093523de02e81d4906716cc47b40f581ea20cc43b465f80da197c5e849198e7e1f1203dcc4100f630ec2728c3f0b3a15345458c450fd64a3446d89191886484c9a680f300ce04fa48ccc41187e167403d8c3b188a1fac94688db25b2236490884e50a9a24641fa8c3d27462ccc9cc93a58b664bda9d1c1871881246654585110a1e03cc38b8918a73f12b40658702a7371cec99c537d8cd6181a9a6d2d911aa4d32618c4630981268e318890e93430474916487b85d2229c177485f9172237203dcc41187e1534275859d10f6310c3f885b511b22a2c4d089a3188a1c6c9cd807b00ea485c42f487b988213ac54585710b3a153462287eb0b6a236446e883112024e649d18c3d0d3a4e7c9be87a10f0e21ec61853a3951626844d185b3027e01ec03a88f6a743104c27d537d8e2e4df29cfc64f0cde1c1415e8288a73b1adc3e6539b8a9a2a2c90980f3027d4e660838a8aa72f015c10b539587e61c5c6f95393876605da9c8c8b912721eca9c7c083007e05829c6c1110a254e2e0878160a713043c28d5325821e4c929c3c50f25cb4b943d053858b72045c39d88cd12761eb242fd21110bd4e0e253929b0f594e06059922ca6ff151c0bb485f8b4a217c289537d8eee1dec9bdc73f100d4de62bd87a0a6ef072c3a6864ca6eb014c04153698fca1e0c39a9368a6e70ec49b8c78f0f8d4dbe45c88408117016c04552bf8e2e4afa9b6c6bf0f614dae3c187aca6d31af43d653678a861df29b2c04309311d1e3a382d90e294d8e2bd87ac924f15844935361917212aa9afc7830e6a1eb29aec15902f94d6e01f8082903317d439742d7886a20642874125824a0b5a9acc69b0f414d5e34b8700a5a30c849685355882612ea9a9c6c101563eea9a8c467092d4d3e0218408a69b1c6c9a5c65917a14d2631386aca68f11942cc4921825624829a2c3f50a2211fc457c8af11894d0e2889211268323642da48bb9176241299fc10f0e5d2056216881508fd4cf60918028a6771cd499cc7830f5d4cde0bd817502b20eda99ac69d0e014cce327877a85af0b5c07853318c5a102a997c46309714cb636084aca65716b42e85327821e4c9a994c61123d1484e2ce87e70e3616d49098512a64f0534992c5b102c14c8e09180f0a437486c3664c4f8fe2313a990c7890f5d4c7e00080bf05d54c763a587c6836b07240da531b8eba14a421652e788c2129a95cc2e1040a0c4a95ac2d5061949de35f83970f65491e2448598a4831e0c421523f8c46101a917c7430ef5388e01f80430a3535b60958bd380b21522499c6270c521dd42a18454924f16a42e74921824a00a248fc47f094e22cc45549198ae64b9a48bd23f0ced240e34186ae91f31f6495a48c18fb22302295c55d0a55051e0cf814691e31cec95c48e98fb22f4a0d4c61d035123962e18d6c910b067c44248e3833e49da470c1951c4506b60cf81ac912b0c9492345c783c648ba169c1eb248106fe0ca81be8333066416942d183320b42167c199059d070e0ca81c2838306540e04229832e08a2116c19704590fde1f583f687f30fac1fc43fb87d60fea0d3c193034d12a62db84a88a271404289450f8a02143a2dac5b50b8d1ebe2dc87ae82df16ec0b747b18b721ec23d6c5b90f591ed62dc87b4895b16dc25644a78b6e129a255c5b7095506960c981a49103225444048cd91c22332454c8e11151234649088d0801b2484006489992422262419c921106522be48188ae8a5b246429648d59232245a465c927119522b649388ac919f24cc467487d9266)) (q (ReplayFast.packedGroup 6 0x54de3f887e5148554d60bf8984aa67289c50b83f51479229626792c9114a1c129bed4bd0d561a143e253358a9a16d2972c5a525ca144a43ac4e32669146e2d4851a8a2f145c20647a98fae21d23d1c66526f915de3d185770f5154c634f8700a427155c909552f81324fce347823aa5a3157c9f992d0aa5b524c175552b86ca5062a94c44b092d549e0c68a68aa17542c3ef87d91945324e0548c92aa4308dc11c80112a41364e58e8bf3030629ca6c2c0ab174935de6c98d811aee09946c255258342067c1af46958e2a181a169c6950c0d06560ca82d2aa47015c04055218bd606e2a8fc641039d547631282111b2f01040dc4d939b26099c1318daa9047208c4274d939b2609a46cb551b8b8216f4403486b866e5062168c88710d60b42a8ccb7d07ea2ddaa8bc393195d17762ee8198aa2b19fc1144cd98b8653c466c839b07222da266cc5c10b862e141c78cd8aa2732945ab8183155d544668b81871705543e35e8c96aa1b191c0e7550b99561fc4653550580ba0732a78d4f12a0954261cd8cd8aa0f02a463f55058b82170ca828c7d070e2d1aa82c5c10b860de41bd8b58aa0700fc042550180ae0742a7fc057039953f602b92ab8c8207425f3d2ab16560e545f352ab87360e5c58d4b218156029c5904051a556014267ac55519e953ee0e8801f0c0d53e61cc838d16d153de2e085c318ea2d241c98c88a9cf013ca7354f58c8e0742a79c7f70fc21fb46b154f18b82170c1c2838306ee2dd2a77c04f038953b6340822880a3014414e94e6a9d7145ca5d54e98c7616fc2e086830d91539e31c81c2a9cb1a9c30354e381321b42a70d4df164a063452754df830e05fc53e54dd820e057aa6dc2e702c5536632388eaa9af00d40d2457f8b1615fc0b254d58ae61df2a69c1f103ee38ca043c56f0ae6021aa1cc13b2871534601791e8a99f1a2413692b6a99b1a0c32384b30d99532e01a91e8a9931b0c3d854c78306062456c4a1b943a286c01454c58e6a1f643d654c38ada0502a60c5470f8a1f1c323830903a9348626f8d20a97f13242678d249a43134c2728d20a97b1a0c35552f98fd64be2907c0b1241d4cee3e8933aa977112c311804308194eae2a793aa8eeb187c3138774a973155426685b4a96f1554a5ac5a10b694f563c493d4a967134c35e94b10f5a148c29485b510be129aa58c939127622e446f84a70a4216d2a57cef1200e099c87b54ad84f608e2a55c66b0ef520463848810a953010c311844b08151abe344862b04de1abaa53c18714a905a639a8168a0c328fc4ea89991382196c18f81bd20c15296084851aa947528c80c8ff103ce380aa51d4a303b607cc70954a39c9e07748304947933206344a354a192022372a4fc41f0ce13fa67f481f103ca07f46fb4fe99fd207dc0ef8e0a9fd33fa46fd549da022098c780549b89761b32a4cd4992046093478c549984a2092c75a5497a1623b841318ffaa92b0bbca49c0ef05bd4516a4991451db6093c759514584aa4512a49cf1d204e093485a5491a92209441318ffea9233b941258eb8a91f09548c754858aae137ca42548d83be07948034f2ba91a523c86082511e55523e12982691db952368be90ad04aa3c52a45ca3f0cb22842a44d0ad049a3c52a43d4851311458e8b091650dd2458aa42c7f12819520e782875b1e45520627785cea8bb3c8c12690baa83350640c6945ca8ff408c78c825921e545161338ff8a27b066c0cf9002a2771fc44ea5125a8161d8a891c68f04713fa60f58fe8a23f447c89291450eb244f288fd12322761d5c88f51238eb61d5489148f78c8e23daa16c5a90ac24b32a04c7ab281250b23e4c7c90f961d2473e53218e6a4c82a3ec59f0b6951ee2cf84df0b6951e605980b1005151de2fb85fd0d9951d62f586cca8e716c46f954718b62511aa37c15302c951ae2d3946aa8db15ec253546b8f061a742b085a9259a1f3c18284c308c24da449a88ad106211fc9ca87a0a753118435e848327521eb2a34c5850b0e0d720b4c761254a1eb2086c5b1021a05a2911c12302f605e4093922282bf057c2c38168a8cf1e1c3d24c438f4202846215465a21a035c79e54638f122442a30c15902f1517e29b854508b551760c38a56824705540918176a76b4ed41fb532382aa4c8aa2dc3a302f151660919234a8af1d8418787a88a831e3c2a087c6a8ab12cc27d545388c212aa99ec12726790f8e16083e2a8a31ff4a284d4f85821ac2650cd4f0d823282a28d37f259a513e29a853723dd23364668762a89b09ec40d8272a6ff161c2c283ab26fe512e1d587c6a8931e1c34e87a6a6df4dbc0b7544782a6058a9d5c5a307ea4eaaa22c18d14cd510e39c93f6a8833144414543f8d461e9aa1dd43b288250fc84682631da95106121825904ae3b6aa1fc24b049a3bc2a1dd43b200e3abc1288ff4a87750ec756825d1ff150f6125824f21ed50ee12382451d6550e6076812ca13743ec77f8251213550dea1b839b07222d6aa1bcb45072631a2a1ad435071a0e645a35435872a0e241cb8b74a8672c3ca18c17f1769509e2ab9426a85f011c487542d8e762b02a15c7b3111b22342da54298232045c53254278aa2157c581463f889a10f42a4463d8c7e18f42a454258b3a144aa11cb050ab235521b8c4ed092d0bce0d382f306e150862ce941f89d62442a0ec73b1223) (q (ReplayFast.packedGroup 6 0xc3c3d05437a01a50dc84b55a9a29e429c19d9120a1f7041c97a50e18216057a860c15102c9427e0bf89789dff3bfc860912f067645f277fceff216a0cd484f4eff867e0cdc89442db87de14142a440f185b603c2753ceff0a1a3a9a078c11b01e111ae0a8846b013d3f660d0819d06250f4687890fb0a1a3f621e5c3cb079a0f5487e43cba1da0f448aa43c987960f341e483d521dd0f2e1e590e107a2451a1e5c3cb0786437aad3c45d08ae188c48755a5a19a44e419d9192ab4714042d188caab43514c45d870292371cd448d475f8ebe148c3b2559f8e6a567635e959b8f664a6ca29537982964de2aaec5512ab9566617782e90e1e0b7a4b8c97112e600a24c5c98b131a00a2acbd2ad0e0121760a9885ca5eb01fc09f46138e36154439a83870c264cec1e692f4ab2b484cac9c0f302bd4e2e2d881532715184e39a85a30e36184aac8c56909e21742ac7c7171ce14e763c0939c9ce316b4738558d830a299aac2c5330ba139c62b0810f1ce153e60c28a50a82b168ca0a40ed824e03b401454f78cb6196453a54b3830a064453154498fbe52ca9e0c5a72891313e2af93c08aab155462749338c3e24caa69c38129f1336666c94f6a97f134ca5f543d83ea534a93bc73b24ed15061d88540a86f090ca1e5423a84e508aa1ad4370f5650d2920c7d324811f763ee9584aae71704ab953358b3a4cd228bc62d0a2d1ea63c187a8a98318ec02654818b565202a1cc06129814f1e02a9438a41f11ac90753518b664d429c9c3af278d06a609493928327064c0d4558b8b7223a2ac4c11d2469146e2b0851aab0b1e241bd9584ab0f0484a6155858e6a1eba272d28d09ca560e46e958192021c12942c5032509044638d81110a1d129e2668411094d247e230891eaaff0bbc174870f0e5d55f60ac8174a7130fb42d89388aaf755ec3f787e7140155ee50287f5149155ce28283ef0ae6558639f8548aabf1e24a59553386c65122a52c9a713621a8451254858bee17bc339540f8bfa17bc35692dca753503c49652df8986125a4d3c69d0d3e269a96ec5b32aa9470e338948b23b146f62d9849ca3771c6c8f24fcf926a3ef641887a09e9f13249d44a178b625292460c3ed0c0217bc40e957311822074a4285fd0bee16b47de8f4f142e1a742e987fd0d921ff4012816b003e02dc7e791c3145e292c05491ba9f9f3f2c0b680cf23620f6c88b4f4f804a05ac00f88c1016e0fb4aba85fd0bee28ec518817f015225849d887fd149a1b2435e8fcf1f6614340838f4e9f7b230440e8fbd144a05fc97089612abe1ff49d84fbd8b5a00940b5801f118202dc2fe85f7237a470c7de92e10ba628643fe80a9144e1b2435e8fcea37b16b440e948507da0fc424e8a22a3771af47e44fbd8b5a2304a4283ed07e2470c24e802502d6007c05b84f9249628640548fbc91832074a4285f70bde55dc3388a1b23762894abd91c3118146ee40e85ef0bee55dc33883ed2aea521450b8a49142a28ec0bf865907ea25848dd86a11362041cab04a1b87da0fc496f48c18fca0fb4aba8017004e009400f85bb0b5a4b7450d8a0d0b4a154432c91e1237a1ff4a99873511821d740798913288e222c4f1839326754b761f683f125b955ee1f683f125be288a50bc81d142e05fcabcd4dd12bd285e8e18a16aaef15a4278932aa3870fb4aba8601004e1c6c0bf8959020e2f0c2d6944705be0bb250bc81d0bde17dc33887e50d3a169c23683ed2aea52142dd91e523b2470c3fe86592a66285c3c1817f01e61e844a994c3124604844458857139955d62b085a91be555ceab7872eaae30fb4ab7c5610b524e22ab6c71b23c155ae1fa86a31e6555a63ff856b2acf16ac96655658e7e1feca6a556387da5292ab0c017003e04fc17781af0109557e2fb85fd0d9200940b5801f016e17bc338955eaab31e542cc54858bde17f43558ff187da0fc42d9815f02ca125c2cb9559103a4b8427794850ffa4b3429a8ff0a90b05fc0839484aabf29245268a31142a19648294a17941e285c4748a12aabb1c6c972555b8ae64f2aaacc15f020e5532aabc23f04e555561f683f10939472e03f9498a393472488386db2395554e36584c0aaa30834177554f841a06e2aa6c18702fe2572a42c5f70bfa1b24012816b003e02dc2f7867112d23fa44ab90538d7a02a47e14ff1a8ee1f127f4c95f0cb2254a4e3c6c10d7a271a709c59f2909171e7f490530b8e3fc40f78e12a9330fb41f7857108b5525ea4c9496aa9751dc48c5549834645141329490aa8f0d3c2cc5545a95a09d2a9dc74b2a7552962b394a4a3df47bc3fa87e3149547be50087db1415414e7f48e3d201607748294f658f9e181ca9b8f650fd61fdc3ef91eeaa87083c94b55418b2e05928f7ca49140a293439f95410a6e15cc4b0818323de2632aa0c5c10e7e141401383ef003e152448483e107525374096553f83062582a9ec5730a0a0fbc3a1953b82421522a9cc129062953ee0d782c1043d3d963038f6513fe1fb45214f658c0e3d94a9b8a3f0f9e009c1f095391ecf11ec1d482de9ecb181ca9b8a3f1eca11eca9c4f65aa7654f430389e9004a007c4e0823f2a7e26ac160899929f6290c3e98a4707520eac4ea8985016a06f40538f6b1eca0cec7b3553f8446090452186ad06ca1a7c85a553d8f9e0f82a9dc7cf07cd54e652387d31485) (ReplayFast.packedGroup 6 0x4cc428d5285888e388c20551738d420ae40508efaa2db157c08a8138a243027411f4fdd882e4a122bac689047912160cd819f04e512062408575090937d66fa8fdc9a9f19648e648ff82fe2c321a4c5350a6e0c4a15dc15f057658341a488fe98ef1ff41d295c125992fb63fe95ce91d30acc47c43498b5a51bc079834918ee1a742d6875117da1ff447485d30ced31de23695f306921c5c0798bed0ffa0f9c1f095ad075254b25f6c71b17da0a940bf8a7b15922c2455484e30cb60e4c47c4bed87ba0dcc38d869d27ce4cec49c890102fe29ec27182bd0a2b196c38243498e361c5c0798bed18ee0b040d783e707ba0bac13a87fd06e60b34110817f15922c241a4851526750d260a58787069131de38d869d0b4e31dc1528d4f0eb205fcaeb84e321d756044954d4fa2e21ff41ed8d4f22b205fc1c98ac898ef1c6c34e817f159245b45494bed8b5a1c5c23687510d6257cc16090c122e60f725f4c3e707ba0e944004be1835e4ff247fc2bb0e365834238c17f16050aee0af960d08e20aec63b85ad01e623fc2d687510ba645dc33b808923c23a3409b94f6857731dc2d6869d08da1d44aef92f305ca23a4a3782ba91d31ff42e983e122e2476ca7b83a90cb2196c1908be085771a7407985a705760dcc87542bb8d3a03cc2d385bb05764f9c4748fcf07262b241948be88577453c8ac912122ce0cd432d8bed0e6a0aea63bc5ad0d3a03cc63b92b323ca23fe3fe946f0d3a169c9f38fcf072623fa9f3c69d1a9d4ace2368c770b5a1ac416083dd28de16b423686b1218257cc3a891738202042c0d782eb0342524c17f8215042e187c35585f30bfa4f9c3384bcb8aa22f2a63bc0f308da1d443bf95df2be20b941738c7722d316b4a374c7783ae1a741df8c770ffa0f9c8e291a1228240fc160803d0c3a000c11c884d21b21c7c125833b06d131de2d3869d18ee0dcc2d3869d21d73f3c6a7d5fb0f0e5574a094c7787ba0b0411c8eff2bf623fe2dd88e91f9e0e6c63b44738f0e5572238c47308e25834a13815f0d3a03cc2d3875111fe47948b788012bde353c9c98bcb2aba48443c389151596313c5f548ff88e611c434e85a708da1d4495988ff075257bc8bb87bf07b645cc87586e122d252b630f9601009923fe2d3815f0d3a11b435892b308e2583407983dd054a09b447f8fcb82a61e3c1ae48ffa84e1a742d394df2bde1d2c6a78bcb0e0e23fa6a7cb0306523012239c4712c1a057c34e85a708da1d44aef92f32be20b941738d4f08e60ea41d295ef1f9645c4ad483db295911ce2d3815f0d3a11c43a8846d2c1a577c9798d4f05ca1dfc07985bb08063f2c0a587872aba1e845818c0512460ca42394fcb95962fac32d832922cd353e3a8880107c2476c1b9865b1f9e302a238d60d02be1a7407985a708da1d442388d4f10025844358916f1f960ea41d295b89f97467c8b7816b236205b47e595ed02a61e3c1ae809927e602d43e6805d0e96421c17b941aabdb05fcaf656118ea22004a1382c107ba0ea41d287bf2b7243ac8b986e10ebe2454908883117961e843c38ce69a9f0f9c6a791e488e358340af869d01e6169c0b5846d0ea2577caf882e5256658441d483a52b7245c41ed8470ac230f7420182c10472583e77f9418ab7356e4b0787872aba3322b07d5b906421e1caae8b02a56705ac3a88801256650cab06c10f02bd582e0bf8a82ac1318a434386aaac0f0b041f352b39f9e0dcc1f043f9807a18741fc92b3109e000ab02c6890d55580e30f86712c0317cc35553c987422f1416a93c8abff1e7c8ed515d8a6a14dc1884da7882e01dc22d44a9815212a2239d15d1b4e11cc78755fd80a602027e7c7831f9d57c62f585fb0e5d37d609981371be956b613886b0a2db0ae4af844718d3a509c2d385bb02d60f741b983a90f7e45b4adc95fd2836052c3c38b031556046423880a7107a05ba8b6d0e722da5064a0d86e10f0e1ce4ad655fd82d60c84a0d55dfabe6577aafdc17f15a157e61598c6cabef0acc55555f58e961f2aadccacb064232c2876d0ed22ea1b848b54fcf9f9e4ceaa6fc16b2832537c3c3865b2b721e82af7d5ef157e0c7c53e55f38bda17ec35555f186ca43daaf7c32106522f8a7eecfdd02623942af6ca952bd70d9456553798b764de2af4c5510ab634b2a58c461098e1b0ca5887b2abcf1a2411c55e5898e51f2af1d42717962c0aad5d5ab0ec15786af08393073631e2af0cced071e329aaefc6270e5d577620d84c0abb716c42cc55d9874a4802aebcac9287e2a4aaeac59502c5574e0358cbcaba31a5c13d54fb87222442a1fc787287d127e29a849ea72f53ec0d79397010504960a78124ab9f0e941f055cd87264c82a1fc365287d572e0d78216ab93061c0c68a54ab8f0e949b855c589c224429d0c45b27421162ae1c7831221570629a9370962f15c458b55bf8c5250ba238c8312422169c2a8871b0a1e11c4ad14c43897a130420984fe88e311c43d046a3906222b42d386a3188556f60cd82e8ab771c5c62355b9861e1d7a204d0e1081122461ec88910aed56de36095b12b6b22ec38055b389c61b04ad888bb10e956c63609452a73b003c00880b491ff1a742d388ff125221d49ce87a0906b15a42788834857703cc08793f717d10ade15d82b7051156be27180a10d42121438288b191622412ad6c75d2b57))))) (q (q (q (ReplayFast.packedGroup 6 0x15b439a9587183a0c1426196a325c213bc60b8c1b0cb21af49b48411126e4e0c2bc891cad47308c3e985c518320aec94c8b2cab0f308c2d2856d0e36562c2a880f32b0e3044b5183cf16595a8e39a87d30732215c7e789370d3a235460c875d25c2196460b56a1983251ac60d431182560c42b4fc7eb190d5a763f58cb8ad3704847ecc7431fb119a633486631cf9582600e8023016957a62d087eb2c5956c626495b0aa671fb4a9949338ade24caa12c54d284953c62ab95e88917122cb0454158a9e505266cd4f119b144863499120923b156c48e5061a90a41829e1c7d127854e7e26b939e8cbf156c32f534d8a9e4d32497c5b9125d0b5e2a782d6aabf1f7caaf55338b4e54cab1bd637092d5a6629487b4ad2f1e7c72053678a664d9a64ac0a9014e3252b4ac64704555a4e0de8f74ad23054c97d568f8fee3442b46c7df16295a2e32e84e49d67098475956898e821df25fec06b17f95a1e331877cad0b1e0c3d356839d36035c7c456818f061ec2b3fc7eb1a3559f63ef87eb1a3d59ee68e87d51a3559e620c84baacef1f7c3f58b14aceb0c7447856738fbe2c4ab38c7eb0fbe3592aeec4632bb9356e2d0859d1ab54ae63a182eb0eee1de431285370ade0c4c95c927eacdf007c01283ef016a12eab0ac4c72c2959b60858166ac8b1964b22566b818239bab34c1af05d132be1c78caea7c314149f0509d84a242723afc5a10f4d0c96192875ea7bf4f7c1745667893a126423184fcab7b0684ade566588c612f2b31c5090a0e0b7ab16c7870d3e58b28fdc5bf23f559868aa917104a642aab2fc54300c904960808124a69701ac9a5535788c613b4b2a849b0d6e4d5ab2ec69f2cb70ae438256598b661aa413d863109394c269848166acaf1c6c3ae565588c613b49a152898c0e1e4c94456538e960ea43e555d5abaa125ab28c65909c94ac69588512ac9f19dc8b548f9855a23e2b26c4190a914e4635e939125cd52c62cf94b0ac97042409f56498c52243aa92c1532a49591e417809b047559160338432ac87185c0d3564186360c9c55f4517808e145ab12c1c900c90dfe1bf962492631cd449840f181fe03c2b1fc7310a912b8e15d8ae2a4cf040c933563d8342067c1ab563b83022b9ab1cc4c91a0d491608c8395248922ee36088baac5f133c20880ad2c5d58de31486acac6b0e3c64456338be61ab21a3c14b0f0e0d1ab18c93711aa1d7244fd33b113e2f2a984c5b30b2a4c2490b48818b2a05921a3c38f04460d9434f834711021e9ab17c38f0d824dba996c411265958b61b287a6a3f3017c8fc41118e6a1e0c08855ab90020f82088c111281a11d4ad5562b98764ffa9f7c55127dd310638d931a82b7169c62040f182b603c2599cb33092d58a60548c96ac4f1c6c6145625870631a242ec5ad10b94aa630e92a8ac4716b4a23562180ba02d2b0cc3f52c322f462628bd0979716945e548cd8ab6196420885011199587e2d28c2897f7196c32c8bfaab0b16ac2779585265d3f7627785d0853f0a7c7ee8102ac3b054c9ff540d8aae503245dc703117612b2b0dc4af0a911d9632c855b11aa1d94294928aa637136c98d55178732545ab0cd5cf2c314c6e2d183f5263558662a885a30a1d585e7808e4301823e421a1c10706854bf63a692fc8577537415d531b8cb24c6aac7c74b075e4e8a9d5c629080d4c6e2ad931aa5a7196c9694aa78e72515a309c0a701522a9a15dc2bb2756184a960c4db258155de2b484f10b9d4c6e28788c5242248dc48a931aa75706149d5475f8cb61d7a216d2d90859460e8c1847d1e314eae0bf8adf0d3a4eac56b80a927c62a829d5d57702fe2b7c34e84e30b4e2b4c2ad86592b1e2b641fa871b05ae03549d5558f82fe585c0bf8adf15a6196434e84e30b4e563c49589010e0a0acc5505617958e054c9ca558f8f0e563c3d056158a524b9aadbc569082613c422b529f87de4a7a9f1c4e3056656da9cac10f121920d627884130ad24f8c41a476591aa4b643b293950859584e9d787c4a7271d2c3e24e55900650b2417ce55028d184e0bf8b0d02fe0aec417938b16062b6c309815f161e03cc9c98abf0e720c6c9fb56118e720c6c3b0482f82fe20bc58655e38c3e19c2417c17f15960aec56d85a706c61e1c0af80f3021e2c0caf1871b105d50fe2d3943eac0351040d255ef8cb2136c38155ed8da24484aebc1510b31573e45c88c49fbb24847ee55c18bd25802adcc5f70c021d3c16d55598c0217f41f89558ab5f17bc2fb8670ab3f18f43384d6d82a216440908fd905b635b442455538bee0fbc2fe83f12aa54e362a8938cab0333441ca8ca68577537415d54df84da1ac2965c053016923a60368a7a85770aecb0694df02fe16b42368751160e168c47487fd0ba62bac32c83f52b022a6420496070cee4b2aac0c2b92b5d23a615d94df02fe16b458a88e92b222bfc27180a92b3e0e4ca378ace91d30aecb06817f160e11b43a88aeb0cb20fd420488e9150219dc044806d1ce523a615d960d02fe2bac32c8b0707ea168c47482a5058256bc54c48e995d6196458a84db07ba0dcc4748aae934701244d152cb8cb24b2aa9ac689047d54b60368e848afb14b42be54df857623faa4ac2b3194d504e2288676a7fb06bc17753e7a92a0baa998d53512b94ace32c88e88a3707340e7806104fd142e08785610a16) (ReplayFast.packedGroup 6 0x1d648cd40138c360bac17783db00260b64815907103b62f6c1098e65026e3d9e0838aaa85b30bac16c82ef01de3d9a9dbc1f303ce3fb27cbd06903b6408a30dc2ef07b6186c8aa9153276e4534b5282c11e0a030c06e80d51f2e452c724805308a2540ab52c61b07b645548329153276e453430f8ca50d5a1f943e986850d06328c48c8ca6a0cb5c0c8a9461b85d60f6cb84861b0582419230dd70905d60f6c30d9065983e41943cc8ca4a76f193c3aa87771945419680f824b04ca42acb5291708c372f6c1ed861b0eee328c32d97068c3709045ed970905d60f6c009970b194619dcb7e841f20ca407c0ee861b1cae1144225916522be138c01e93b707ed5c2e175801317b65c2417783db194a1e64832901f03ba395c789803f01863e6c93a95fcae130bac16c82ef01de0f6c8bb8f67adfa328c7b38ca72e0b1f4c65256a58696579a388cca507b61c44651836518f20e8c5a992752aa305fc55547118e2231b418f832117b62aac083955125211c461d0970085b30b6460f97052d490b663888ca30bea17b41ed82c117b619cc32d9707063e0b646365707adfa45aab82c2dd2e035c0463c56a58e225a94b7f8ca2ae07453c3cb8ca4adff0f6c8aa96fd8fca3292b52c2d918da1c44651870f0bea0f6c18f832117b62aacb5296fd191619648cc875723355bf6b6e92f500fe0754170821aad4b328c18f8bdb06422aac10992908e231c3c38885fb0bea17b41ed87790eee5a942b78aab19160b6416e8c6d18f25bf4b7f831d17b60b041098c1f047201acb808dff1c3e09346e2570186ca3292b7fcc8b15560f6c3bb96ff0582084c60f823900d63874724824b1bf95bfe1ed86750eed5bf61ed87772df7083c33a56f982fe2d4a16bc3f505ad4dbe20884d101524dbab7bd4d50c42556ab7ac61704ce532aabec11d2af95bce35e84d70f0621d447d8fdd9166222c97385290f5905de2d58fdc81db05640bb94af021603b40b2809928d15bc61178028addf204c1ee56ed87460f82b75c5b310a55ba61e0947cadcf18ec36585eb0ce54db63c1936c835706ac2cb81a8adcb06bc3d18216a68f4d1c30348898e862222b71c06303a14cae2b6932aadc30eb498b56df825247c2b6ec11f00ea4852b6dd1a12056093c85d56d98e56187c3bb56d78f061f4c3d64c3f898e51f461f88d691a70fac469527ba4f62382b3ec73f0f952ff632088ea85a71414283858d0b1e0b4a572d67d1a321f4c68b48e991d201a45fe48e991d22b92b6ac6230819175e2b685d6ada718fc33b567bacf61fcc3f887d91a314bf6090857125f955eeabd96d193fe290c3f48a3e990b5b446428ca30fd2320a642c7ef0fce3212b68cca9194a1fd4643405180a2000ab67c01900220212b66cbb117661f445da56cb961e2c343e88b0aa92300640088080a28b4514a48826904a63ab2b42c709033153be17a94ee8387070c0028228a9931f5cb4252858ad2173a593c7d310e90c16a6e8a7f060a301c0bf9299164d159e94d94c8860b53740c68a7e827f311c50b862d021216c42b3813f250a0c12a38c10928e15676264959cad93062ca7c505783ba07bc82b53a1ad8a4e8427f54b3a96629640c38adaad8f3994214918aad8b15bc2b584fead871a841fb56c188d213028f1c6e10dda478ab3dd67b0fc21fdc6b0567bacf63452606cc0d17e61fcc603539189924e42606c7f11819557e230955e981b1fac60656bf97721f545db51258aae4492b5ec099047d087e10f821700ae0752a77c86910ce53bc2f0819886d7155c32c928d06d61d72b5dc11d23d95ae604c8236ad6f5adc88986df22195ade37386e123995ad63e68800ad67052c08c838b02dd4036307819507ee226442a4eb3a01a3aca6b7c5671add5a86a288c252d423074b59958b18455ace07985ad25ed5a863a887ab285a308c40185b9150a5a840bf8b2cad4350b43ec855f0ea21eac3c188032d42305c32c938b177a304c6088321071a24c2b50c30525c213c4b5056b18b8605349f056af820a057ab56c7fd28594f5e1d4874b0ff615949eb56ab837a0a8ab0ac88b11661b0cb0a87acad5315ac2eb56a7897212f420d80b4ad4b15cc3bc54af829a05e2806d00d295e095c12c8f1ca95f403477d8263295d4036132826704b63bc2759d00d1d663abc13494ae9d67097c759500da01a3ae412e9026883b09fc20e56a38d2208e2addc11d242930fe2db859f187d491639c831f2489561e3a587cca7bf08943a5823f0d221f1298dc78f0f894a9621483f69c270d2c3684c1b8ae60484976884b0e864c4c92182e5042653f41894c19831601ea42ec3bf030a062c5968a85262e21745e183b6933f15ac3fc92cc8d271a4c11d499da7be0bb2192c7fd07c101e63f28185165a1c6c2a8807918261ad41a08c11184a58440aad2a50f5101e62a8871b0b4a1f940c28b2d133e26746148923125a24a444588c711aa1f745e583252c223094079828918221d2c0d483b3036a05540ab813f00f200a2448c7e500f606145968c190b4e1a744488c1d0e36306c48a883118521e84609878306823092448cc19179e3044add873900f60c6c34e87e5030a2cb43a88e13183e50b4401834118260d8c1ba82bf1121306e3f2871b0aa2584498d83251822305c9e28288923b15ac3fc93988b7316e440e8c208b73308c3e987830b72)) (q (ReplayFast.packedGroup 6 0x24d438d8fbc98c74b840bf85c507ca2a3c40e82bb152d2a3654685ad02fe214c59a43e598c60f9498687e518cd4c363ec8c63a61a318a632c7cf2599318e1f28c650fa6318a1f2d30d07ca5aaa963c3b32be90f961f29451261a4b1c59f87cf02fe513a963c3e528a24f6c963817f2df159d60bf8b3eaa8714d43e2544fa7622a5a95ec5ab25794b1e96383e4a7b71f945a0530da61a0f9220ec90b08394eee2d2970e98ab047c0a243e587ca31543f587df18cd4ee608b967498ab0f9462f87d318c126c61cb838d182526beaa182ea93530e841f04621830e12860c68a5087cb12841f29707135e26c43e793b90e7e18845a083ab289e4f6c96146218306537454c44a187ca317a216c8b70eaa10b21aec03106b90f969dd87eb29ba2a543e784a10eee1884b6182c500f65c541f24621935626a43e7866b2e2a4f62250d4dd152a5c4c0c5807b135626a439f87cf2e2a1f1c3c6878b094231549d786210efa513cb8844a18e7e1f3c250817f0d9a2cf431d944f0ef95c4ea6e8a950f9e59f40c5971315295c56b61971380f60eacb88c17f167919a639f856f0cd21df2729ce531c3a0a5c6ee570f8a9e144ab86d3b71c1d4f6639f967d27b21f1ab85d0511f060a3c84657098b82543428d858f12315c1eb61807a90e321c41ce96b2ae0705ec0bc85470b2e512ab80c1cf2a0a07342fb800f24455bfe543811914a15be63f28a989ce70fd473956c38fda1fdc62f53bba7724eec62e56ab80f61fcc03d87ed18c55a9e2d685d4ad4b1a0c9a456a1ad4e02eab3fc42900621a8480654ef81d653ba0e2c04f0c6e07ac0e25633a976084c2258c47011158c6104927eaa9f22844128070904301c441088992d854a86020954e9cab107c0414ce59a9606145ce8ce503224a846a34ce5830a2e740a68af7064e063c6a385ad178239546a18185173a169438d87e9271a2f2c39c8707198a24a435a961f19c939563a883bf2c6239546a35631831e537457b56138ad2200c9cc55ff8ade1d0c9df54b9a67a1522a0ec74b0629134620884d1095950463c4941ca5ef219445e41098b62042497b53638e361cd4a0844a7a9721b0c46b88b311164d8c25355cd8e7e4dcaaddc5ab09de125a952c66f2549556e3ff930aaaa315cc0a154b18fc60e14a585265821e4992a9dc56f0e7e4f2c3be872b0e5219a4b0953818ade1df2980d08d07b642ea963c7cf27614a962b7845ca4d712cc367525d8b66220424e524da8d251ba470cbdb030e063458c931714d917860d0819d0619177e3ef87d318110d7630792a4833305643c783b106b90026004800505ea06642f081c4838718e43408291038514fe434926d249a177c47044418a7e14cc2a285390c7a084c2208674a42b42cc835828f1f413ec67db8de508523ec28f9d1a321760a4483850658b4a1c6c9354ff580fe4852693c2ab2d55343e15686c1054533e63f8967e9847047c9c04c21a4ae1a24181823c983f196c963491b89ae246a5add4410145183630682289177564c9fb437f815622ea1bac37f06ea2d6c1bb8b4486eb0dd41be8b46983b49740514c1b8192030c6e04c178b8254ea4bbc14d12f225dc90b4bfb9a1e0fd467c48bf97f60c1432e8d2686ff0de41bf489384aa3fd2448c5e92c652176af893488ecb376c06a8e948ec331d45a4838b18d516e619f828d05f231a203cc079183d0f660a98351105d01e603c8a8507b230840c5817f00f65a8459643d9923a217440e807a80f301e4610891d184a21742dc807a80f316b45e18c110ada4b343b0807b06361f3c2e884c30ea2308c401889100f206149708c1d165a305c3b28341057e224c609836306ea0f623b0c5b90ffa3092396c2252d46448c3e241c78cea19cc3a181c68e231c448f9918d0daa463a388d191232e1bac8ce4013802631e41d187608027004c63683a716a61c4465183db18365542009cca502be4c045559065194e1e2439d87111946004c38b837301e61cb464d85a50aa6144c45f888b0fa61eba09cc31d00d204e2980d06505e20ccc1de871124c6328a94bd1552056076c838506587561d865a9817f20c91c46a6e8aab0e22329c1d596f88e231f6439a94dd1556157c38880130e2e0dcc3b0891311164cec65247118e222aac19096a48e231c4494b8b53074e31b418f8bdb0cb2322c03f95baa52f1c4432d865917b64c04645471180261c5c3889065a9ba2aaa388c55f064231b41d383a907422d4c653871118f13d9e128824b1d6d1c4639a87d92c625732009c3db00263d9c3bb8ca30e220b041388bdb0cb63294b8387e505b257fc8f0471187b63d9c3bb8ca3183e1c4483297070cb2322c98096ff252e2d4a980c17f21f62aaa94bcc1f07465c02832cc1f20ca4a5c009471187b63d9c3bb8711194541961ed8f670eee328c009862b20ca1c4638882d8a0cb3294832915522ee1e7c8b85065994a1f448328ca706ca0e9463c5297937e4a5a7b3d30116a60eac65397051ecd4c067b396fd194632943e98ca72ab655427b3c3db00263d9c652820f17b65374555817f16a60e9c4298c6d0b660c749808c8ca52f4a5c93ac2e102bd3d9e107861b84e20b12009c3db05de186c0098711183e0b045ed8f67194649d4555831d2d4b31b41d396f89ecf2f6c1948f668027186c1ed80130eee328c16cc2d90eb61d5c8cc42d9a34a) (q (ReplayFast.packedGroup 6 0x15bc16d9477004e007cb2987cb075604b217cc56f277d074e516873f29ba12a44f28333002e17f430080270c0a17dc2f7801f13fe25743fd93310756512c2cb8a2f05be28442b78f6503a64efc04041d38ade27541f683ef0bee007c22d866f1332074c0348e171cde0be47234a11895228b439f89e513fe2444a6e933107561feca258597145e27544ae8017004a007c0418a1100d602e44e080ab07123782517c025003e04a405c817c945b53745168a2f193e06344aa4c9f89525374516954d0c020ccc2fe87950b665ac40c68942946706344a84a2f945a244425494dd145e167caaf4a2d8952180419985fd0f2a27944ff94dd122228bc0138a332d6205345de85b305be2754510873b071a28b40bc83e1014a1f3cace4a2d922217f401285f7003e04e405586c30da602e40ea8a2c946753742549330946306344b04a2f92d2063452348458b422112516cf931f320bd47b94a29aa924512251d08520fa128c7b84527823a149a50cc7fb2cf9211600b8027004a007c4c544a993ca244450c881d066628a450285bd2a7a272c05496b3108222e441e814b0f0e21144fa84610996169c25448458f0e16f4a9e89cb01525acc2d584d7108a267c5054a1993ca286440e8333145327e44bc4a1993ca20740bf8950908b211449e884111721af41c996990959279650c818513c928660c8818b0666498c4ae89f98ad6170c28285ad029a4e643fc955893cb062ca6e894292ff0dec4bf49d1823a55ca465c1290a4f009400f8c9c895316dc4658527095125fe3c486bd0f61255e1f683f10b661252488ca19146628b4488891d145d244650c8a33145a3ef4a6e8957122227e41f68327145225fc7ed89e514624bc44e887392ade327a7edca19146628b4788c78f195716f42d6815327c1286650c8a30945353744ab8911030227e250cca2d1f7a53744ab891113f23c445148a19124624a444588d50f523f6c4e88a2f0e8615ac6554a19922227e45168a1906c645a44f24a199e2228a42d2891113f2532451685ad0d2e1a74aaa8a189e230fb4ab78a2c995732ac7884a2da9ba255c4888a2d13f13f6e193873527dd3ef6a6e8957122227e47de8a2d831e28b27dec91113f23ef43f08a329f7b24444fc891d145e1fa45184f11830225fa64fca2927de1c6c48a88312c3d26762e1815927c124464888a3082231c6c2d087e70aae0442488c99d2716564c4888a2f14521c6c64f8a2d133a054c3f38557284a484446c947b27fe286264fc99d122228bc1f686010bde16b463b9447146603cc99f95752b1628a24ceca31122228bc64f89d10e72009c30082df133a255c1908f111f7a25fc99388bb14513ef648880270c02327c16f899d12ae23040c18a2c9e2328c44888a2f0fce1f445168a33118251444bf499d87da180450b81071339327ea6e8957193e28b45de818312fd327e5de88c112fd327605c922c922328c440e8a2d122232744bf49119222279440e8a2d2b1206344ab49118a3a28a440e8a2d0b3a153428283330f0e327c4bf85c3177a05344e88bc91466556439d838d0faa16cc48884df1431327e40e8c9e9a170ea41f04cab8b8604a416d4c9f945a32760c194dd12ad32662c785890a9131ee0548c9898df329c1bb8cec98d3342c3608c88984b1fc46054bdb9e221d6c7a148b18e861d2c40444ab8bc63842241c69d0b4e118426488b1095622d445988ad11f6120c06d870091631a742d380c3019e21d44588482907311f479143a784d64a8209cc3a7184a04e441c8c6f24c6405241cc3ab0272309441c8cab24c63f7241cc37318f604e49938c250faa4e6c49d88df18d22f6c9318839193931a60c6813897b72aa441cc4eb266904e663d9299027216947de413986e631ec1d59299194e1f4c1d38c6d0e764ce449b8839126a20c41d18c790f0e3094651962d00f25bac646869d0f421c5c993926319362aac2a9811718d257cc9f381af02be2f6c079813898d3004c6368c6917c22f6a634c2bd063a439a612d2990ea23094a6e8fda984b0eac63d87e507460e9c1b985570b4230946348c7d09d61cecae14c2598f616842ab929907561d4440087e5074e1e1c64f8c7309d616d446c88db10622354af492d3184a581c5ee4c9f8b42155c1b98735283d31ee99383ab195a0e8c1d3837327b61f7c63d8c71193e1e2439d854d28414f6e94c8ca4a73f1f9462053618a9e1964b2b52c9a73e4b22986ce35227b033c6ef4bd9a27a29b40358bd8a27b01a40368aa29fb70e9c1d5837318da329c6518aab1fb6329280ac18d15393f760c68ab09fb7157c19087d126c63ef69938c9a9e9f04cc44f4df18fa24d8a633c19b034240540cd902b067644f2631c54d1221317e62f8fdb026e37c262fc133026239225a1c411099e1af4a3694c496830ea43a587fb0cd21f1a54cd4dd15322d0c0bf8b4096872d0c94c8c5e968753740c68a9886b301fc1ac4b398f06169c34e84e308c21af4b798fdd01b622ac2414a8da9ba2a3459c8b4318c52a9e18d85510e362a9a631d2e1151e01ec1f285ad0ba6564454882bf15325bcc54d87f9152e53e49788a8706361ce445d932715252d0e60c8b3996722a3259fd36908c21af47a796f3127203149b04b39a53215a497083e518c62d0459b85ad103a4e642d39591167e1a743fe8b39168651ac9b487831676) (ReplayFast.packedGroup 6 0x257c0c58a0086730ce44c4833d030e28fa19ec339131206144608a008673074c4f582db804a007c05c957c83a70fa40e98aa7147e29243c3891107da17f430086050bee17bc7b28bc714460b6c0a5818312be285c51b85010a9a30fa16dc3e903a629243c38aa7147e24442d08bc714461184a248a4b0d3a17bc2fe86ab0c0218142fb8f6505b60ccc2db802713122ef4a6e83ab23da0b7c4af85370ab24e24af28a3711b220c4ad193c106720cf48974bc787d2074c16d8ff12dd62622553c2db07d2074c5e381d307d20b6c2d683330bfa18043ca96b1154d2f1ea288aa791822622519c71b146928be39a8a118aae1e243ed94fa933326644e6c3ab262926665e389cc87d32664a6e954d07d113d68e68ff109e926b67f88a2093330fa446082da932b196432d899492f7256438d896092db28f438d8a4c92d71c6c50a4845831a26122e9d0b12126095c7fd44a3a8a255621f4c2db066614141f485bd0b5a128ca2889988947074c16d83e92ae224442fe86010bee17bc4c0898d0e5e1f9438d84a312f656bc32c91e10ffa1b244c786bd23b9128e4c687e50b5a174c97087fd12fa2ce44c743e992220fa44c285570fe2134c251896b29ba250c4b688450b6925b63f888db11aa313c4c6871b2c1a2602251c91107d2261426987f10aae0b6c4c687870b4216d446c88312c5a25b416081af2ba21e8438b871b09460bba2aac7f10aae16842da88db11aa0fb4a43855527de1c5c4bd89771301128e087898087d30b6c012801f29ba0fa41d584a291975bac35546998fb23092251c0b9295d0fa62fe8505066605342e195590b660b6c5de84a303a6180440083e92b72009c16f8025047e074c2f785f70ce60fb400b801f010213eca2f924b2a6e5692251d32707d20b6c5de81d30b8656e42fe85f70d920ccc013860105be053448883ed0a0a18141f780250bde2004aac872f07ce0f84b0385b305d626bc0b9823d0d5a529427d8201223e56a4251845505ea492c89d95a487d3009400f853719390b6e16d89ad030a062c1f489850a4e25721f4c3e90b5a174c3e792e105b6062c34c818529ba250c4b089552ae2232c1b185a70d3a2564553894a935b064416d493f927e589a4bbc56328e524fe18793ee8fbb15c460b469983a655e40c582da8ca717f430086050bee17bc7b243e98fba074cad782db12220fa42fe86010c0a17dc2f7880b14223d944bb8a3f127e284c6ad8a49146e134ca5b878706c623644188c290f4e58b438e87190d3226b4517865d0ca61b544cd85e7035e211c0d39477208125de30086050bde1f742fe85f703a60b6c4058a111eca1cbcad789772916290cab68a3492ef180430285ef0fba17f42fb81d305b6202c5088f650e5e56bc1f68a33142a28ec32c91bf23c214347f1810712ed28ce48881d305b61f744058a1109a653c430086050bde17f42fb8f652b5e0d8c2d085b511b220c4614871b141e19648cd4a1183a624442fe86010c0a17dc2f78f65142228fc5098a4909a652dc3c383630b42236441895330f4e288c34b85af2aa928462d88a110c0218142f785fd0bee3d940e995af2ac63fa44b08a2f86c6466a508c6010c0a17bc2fe85f71eca074cad7832722d6063ca4549cd823a56e23eec5bd066614142d689cd0fba26660a6955892ff062c4b447dd939a0b6c0e989110fba284c52589890822133c3f0897f0d7a24e445c80a909591f764e682db12221fcc508897b131e1f7435e893712724b6445c8901133128460c282da939b0b6c0e98a1114261fcca6e89531426157cab88a15141e060438d961f12f624a497888d52c222732508ca1105b528b63f98a48942316b4012801f14225ac405c922d295e14dc3dc93989423537400b801f0106074cad789110c0200942f780b72ae21cbc5088181131226344c0806b0cb21c6c7414a118c0217bc39795af12c2257c4a1895901523fa438d8fc4939706144a1499382fe26224bbc18f12c1231e1b9931685b7537416d899312a201a40e98a010652007c00b80810bee17bc339865b1c9d1f2e2b193888f4b1c6c4fd44a9829658ba16dc1d3122225dc2e087cb29ba254450083ed002e0fbc00f8a050f0e1f942d6957113f60b6c327865913e215a422a84f313ea1a742548bc12ab90b6e5008a050fca55c44fd871b0b4a16b43c3855f09ae231c3d282db125a24a42b488a911aa4d2c4f848c7940228144fd871b0b4a1f943c385ef06ca01ec0d788c70f421a5c34e955513e9231e49688c7179603ccabf42db8abe2844398873905b605fc4e5812912f128463d2883125b51f2e0e989110f961b044db47cb940254dc4ff891109ae0fb41f787cb13f64cd446b88db11ba22cc96c8901133227c44f2895100fe15c4a4c84570c9e13ec37e85b30d2e55524f2c18d13fd1f2e4ff83ed0f9525de48884d703a628041f68a0b0f121f6435e94c51276237c4f289ff266a25da4f2c91103a6280450587d90d7a1e24a62893725b224e445c89011332584c4f8499989ae156c32c8411259125de4fd87cb942e28ca254c17f12ed05ee094817a83a72794a6e81d3146628bca6e801f0f9624440e984d5145a12a419985fd004a17dc11f8949142202ac0ea8998945f06340e94a118ff651dcb294999804a007c05c85fd0bee13f43668f7b1eda0a447dd47cb945a1fec39f85c129ba)))) (q (q (ReplayFast.packedGroup 6 0x27b4ab889c90fd2279c39c8bc127e9120e0b4814d03a604440aa89e90b5a14142e1955886fb05a40e9811102aa27a42d6814d0b8614142514155a9ba04440b482db090625745218155177a48d44ea85370e720c849c48a3502be03cc9fb87cf0fa215045234155890604440b48a4305b653744ae855f0ea227fcb688327094e275439c8117099a055451a93ef122621b444587a9148e0ec420182cd05f60df44e0415594860fb42d8851f133a1c5c3c7961102aa291a266c95d13aa1ce44ff83270ea25b4452180f327ee043c51a44a78d6a05a2241c16902b2230a19cc8b7126e2d0a088c1690222537419c82db03a6244424189d1129a27845de89c90e720c8426689ed0b4219648924483831a129c16d848312f5129e3e584a705b62444293896112b258744aa84c72b29149e2538bbd06720b6c488852713a628ec39c83210b42503426386d28a4f129c16d8bbd067224442ce85572b26144c908891511b247d4af2961d139d129e19c82db03a624444a684a713da16843e589e7029a2ef44e48739064250349c684c701e64bec4f144a783a60b6c24189e70e3627b2241c71707da25da088c16903a604444ef89b30a4e05a2088c33905b6244424181110322282c39a8a050b424e242b189f1094e26da088c19102211b4eb0e8a1c82230b6c08886010ea217bc39785c50906201419c89fb140a1c6c36989b6822304442418a0b147a0b6c3fa961d19c91fd652682db1222131c90980f3288d044624185b30fea264419c891105b6155c3fc95e511ae222c088853726064cea3fcc5b3032227d2369c9110bfa17dc36186d323cd044624185b302221fd65058a270672244416d85572bca236c46a896d2c221ad44ee41118b66120c19c82db0aae244408889f5140a57943c188d72c2a26da088c2db0e6a24440888a1d296226f2088c2db0d6a170c3a895b9023a063c4b0894b12aa0c6c088455592d6283a241c5c505b61d44949854710164dca1a1c3431ced0ce616d875103a61f3c3fa833913be47bc1f4d3730687151c949433985b61f9c0e989ed05b61f6c3f38a4d0f9e15020b4c3e912860ce44888169130a134c16d95370aae074c4ba8751002e009c012801f131a16842da88d711164da44c78225068625c21f4c339122205a44c284d305b654dc2ab81d312ea0fa44c7898d0b4222349b443e98ea20fb42fe86010bde285c19e89810d56271c4c6872f23750ce64888169130a134c16d83ed0672285c4c0959513190ce60e98975122205a44c284d305b61d444a1833910021d4400b8027004a007cac78971131a0d0e39c83210aa90ce64888169130a134c2fe82db2a6e074c4ba8751002e009c01285f7003e1adc36487bf067a25f44c6885f0aaa0c8420182d512e105a64c6957105b60ce44bc81d312ea24444c0871b0aa218043a885ef0e5e1fa465587810f1e263c1a181690d8625ba1a1c017004e009400f831b064e25c41a189428673074c4ba82db2ae216b44c0944718ee2634079958b131d0b6e19c83e9103a120c16d81d312ea24443fc898f131a25e43f082bf2de658744be448387d206144d6848313f23c4450549f987d2207419c448387d216b44d68185122227e451887cf09062812518c33926160fa24fcc3392ab60fa24d6c18506720fa40e9881d13bd25fe0c0894c8ff30fa419c85fd0bee1cfc3fc86cd26350fa616d83e90672074c4f4897f148e261423d818513fd25fe1f482db130a0ce448885fd004a17dc00f87ab13f21b244bf80a9016e363c7d6839913aa54f4aa6497f8c0218142f785fd0bee0fa47b2897f13fe0b6c4c281d313d224441b983a113822754056873b2b3a26b24fcc6bd122125fe1f482db030a261216dc3e903a625fc4f489f905b625724fcc18b146127be0508f3892ff28c419c81d313f22a9c4f782db12fd2a9e3fc899f0b0a552a4fcc9f912220b6c553818b12c12a9e3f082bf2de658740c5895494630ce4518881d154d2ce63e98b38954f15ac0e9891113be281465593990f1e1f3c50584838d7a587424189f494630fa44ff83e903a627a44e8c3a302b2009400f80b902f126ce0c7894c90bf131c2cf85230a5216d442f92e69313060c4ac44d583f607d46fd43e987d20ce44c484d493273cf4062910c89ab264c2e284fb003e009405b891109aa17f42f786ab13663ee40c389c792fa1a744c649b3815206444bc49938b8a13ec00f8025016e244426a81d30bfa17dc4c9847b0d92271c054897d131e26cc4c649c789aa271c7dd49938bde17f435589e313da25d4054869d1f71262619c83e9154e26244c995891461264e19c83e9154e26460c88a049313244426a85c503a60fb400b85fd0c0218141f785f70bde007c27d89891eca264c4f088dd0ade115c22a89010c9e19bc040899113a20af492889ee954f17140e9891107da005c1f7801f09f62a9c4f18989136627844f7856f08ae11544e8866f01012a9e48882db031a06444aa8951136611ec4b44a4b8ade116a4d9c59f08c21e0ca2443e9ac3a0fa24c9c6010c0a17bc2e285fd0bee3d941f6818d266a253450b89e69313171448884d5083e13f40e98911004a007c4d980b928ee4d4a1f4c1d307d206344a643e983a6149c0c38974867b1e3c2e083f10a0a054c9de4339867a074c4f581530672257c012801f0172516c4c9433d8672) (q (ReplayFast.packedGroup 6 0xc128dfcb2302fe4ec453d51bb816248228a2cbeb031a29c289dc54d28210c46600818d14ed073e0e781d10e960c42470c8e1262e0e245f1ca6f031a2f8a897c4eb2751447e39f87c69657582c59550eb831a2f8c6058c0118121ea45f3c6bf24ee265e9568874928b265c4a24bd58fd6303a536c17f14d92c6e537817f163518e65f3863917a9265e0c68996a1cb29dc1fa8a7aa033164c3e084c08e2b0b7438a4df38b5e15946f9500ba03207cc0fc900aa03343940f79018a1cf17442ea856b100542a6b6b92ad0df9425e09b8a9ea0ab13bc2d585d4995f096ca1b4761a9661d840c6817f16fd1d860c594b286eb0dd43b08caf07120e545b44caf995e2d7218bca7f24920c5a820d0a921561d54852431786460c5c560501f8f461dda80ec05309662f925fac615006e0fda5f2c099017129fe5f28a73249229fa5f2cbe517be0c845fa4be5863249245f244f9896613e280ac61103ee47a2806c681052208a27ffc09103ba093407b4ffb8b8216fc36744398c4610e42a486711f8b15942064e139f8a320c3f68ca48d2b067c70986948f8716cc96740978c761a0c36587c30f8253a43118ffb1fc6025c24994bc9ff7188c21c85490ce2159420693ab273a05c42494ff18b5e4b3a7f5c2e702bd3fa631296fa9fc7016c9344fdd8c4a083c3394fdb9e7a035473f4fcf8ade115a7e2c7f72d3d3ef6a1194270a9a154c5854f738fd63dca7ccc38916a53e4e7318e650f2e397a19fd18122560cfc85d4f7389be5ba49e04d8f9b1e383a1e0c3c10f413dc61398eb9a8760f926c7cd8f20d53ab6147829720dd3a9e828829d21f139deb1b86b09bf738d40f590f49b1f07dc7f64d6d89de4b3a5eec69d21d654ca31ccbdd07322c62143c2870c7135261308da899cb0a1c6724d0590f22162319c633083e198267dc64703a933960f082f50c7318e40e04cab8b221604a6d4c9f8086592264ec41f0111313e921951e8a0b18ec28249dd88522772282c5070a0a187c9e64c3f8d061b32614c5910b020582612c5910b02059260bc5b309352f1e1228f1c97832f045e38ed504a63bc25e3c26904aa42325e0cefb212e094487b425b84b6096413082471ffd096e12d8eb904863b9212dc24904b63ab25dfd2111461283e5078d04954f270490f4a3d8bd217ac3654a358a06576a519c01f004a02d2518c54f177d289e3f087ed1ac928762d98b329437138c2758d248a87150c3e184b8942f285c79a91b908f2471250bca1723a211dc7a54a1788ea11f479e4a0f99ca3522505c099016927b61da93930771271667d83f51a21008600d80210169103e365822b081d270e8fe83b481ef1a0414880f693831d0c39f83ba81ef539c07b8228937b0d44aa3488d840e22324ddcf1f2052099c8ce49b99d4e3bd24dbc9b722221ba488a49b78dae1b74887496f814e58a24a4c11112de27044dc89bb09de16ac2ea85d10ffa15b44db818b129126e64b78111138a27b44e185ad2ae256444de939f137127b64e0891d12dd27064b7801f004a1a4c94c80b492df27044f6818d030e25244b789f982724c5a4f6c9c1032226da4f4c2bf056626da4efc7d32de51d861ba876093bb00c4806436b8fe20daa4c4c2b3131122de01e88b68a3f038c28f49d387565c0a4e8c12128391cb63a5872c939f1cfcb7b49c98dee478a419c0251065271e13793e493671a0c70847d18fa24d7a4b6c3f112d91a4eaa98110813b027434942af94360442153c2af054e01ea4d6c55b2695267616093969323162c6b6498f8d1e57b24c6c5512561262605595b292ff1324ad0497d8fca4d324bcc7f12ca125de05593e292eb1414aac49718fa23f3a467c5a3119d20ce011883292db59bc088496b870e545a3d6c7ad253613424aac70329424cd2485d41703aa0184485494d8e821904a6a49118b6616c448748b78c3a4ed40c9488d80ae53d2402c56d0ae6202a30bc61723d11fe680f90190eaa40723fad01903d63faa3e5c4f92ace13f23d4c5df18151b4e27584e315e115060cf8011004a02649114527ad7208dc0ab81788a3f038406a8ef689eb13d4842828b1ee113d614382851f91133613084cd050e0a1475044cd9da20a2c74844c79d823bf414e8e94894f415488a829d1f19128e31d83ab0455120e5d48bb30e362ec21becb8316fa1c6c5c042db8fda0e149b641d380524a7c03241a99466290a0b4c1af10f505568e691d10daa474a088c1a902223fc40b4938b05b604440aa94dd02d224440e9953f0e3626220e9d53f0c021d442f7872f0aae1f9c0e98a1d12b2579446d88d523ea4f244e941d3ab26484c263818312a905560aa811105b617f430086050bee17bc7b282bb144106a60b4811102d60b6c3a889110c0200942f7801f03520df450289ff195655c43c7872f13f6282c38d87d1016e02a44018fd08353061c088416982220b6c0b4848303521d4446088008353120c0b4811103a61ff44f494dd0351120e0e989df06fb0614088416983a60df40b4811113d2277c9d8897e86fb074c0b489df031204420d4c183129905a608888c105b6074c0b489e10cb2244426787512b5e0444a9b84f482d3057c07981d305b61d4448883ed0c0217bc98789e909a627b499f921312ee279a0aac8c102230b6ca6e81d302aa25342af811113d205a40a685ad06fa277c19384830352) (ReplayFast.packedGroup 6 0xe141bd8b468e0719643814df1a872086a5a1c4d70cb20dfa3f4c73906361fa2381c6bd0e0623ec459888b168526662e189988fd316943f44317877e0c5a2a8c5511be12b96a798ae4a02b00bc80a4bf588fa2fd238ac7910e29273e3fd89ce9067006441949ad8fca22ea48dc7d9123503b6b1e80ec927f13a44d647e98fd224fa4c8c7fb2a7504f609e899098df492c637530b8fca4d82981c1e729dd4b9e0ce9700883b16f49708177083905760ae846725114b6e0628deca59332545aa80ab17451d362df874d2c994afe2588548a56704ac0e48312a563295c1bb8a52a40f1db490347938f264d1a951c7f70fda351294fca2907c94a6e6468cc1037a3002949c4bb02213ba634e8ee8a50f1fb467552818d4e555a2f1c5e30d59482690482ea82fb16440be5269837a4172928ccd1181606f4653524b870a0dec63c504f837a36766ce851b209d49268fe8312a43f1b3c05d8f8ea4134afc174520189de4cba8fec54904fe5b8a8f7d3330e09478e2d58279093a126c279836c99331de4943877c81e34a0409082d501e20c4c0149501045e192c64c835ea3bb197421a51bf8d525392056c4cf0159456e9b990f10e9248aa6b6c5ab1ad9451611d8011037144ee3a583b32a7144965e090fc9cf73e0c73d908ca1e30ec49004ea79d4e3e0a875d3730762151c9ae4fd58bea3f52872ce7d123142e69d780baa13716440ba5035a0d61ba48364fd58bf61b3277ac7f70fda333a774c4df0e013b9634e86fe9dab4eb4059802889a31b0405584d089931324a29437f88220dfa47cc65b11f12e7e59f8b9e9d831a8454c45d38cb6174a59fc73509c61a743c187d30b4e2cfa650cf011d46034c79e4c9199421af435f8c909d5f17e42ff86cc9caf1cfc6d0c77526f9350e62184fa9a831b7c87a4d3f82fe2a4a3d6c6bd0f590dfe159837e9a7b13a49f54d2389d24aca67ec5850b26125a056c0ad26593386312862f0ef532fe0558f8e972b022472b4aef8e7e1f32508c7eb2d1d128e7578da1172a33f46708ee51a863b0469e8ed515de2ef44fc8cbf0e7635042d08ee91a7e284427384a31a453ba66d08b951daa498c5774ed59d82063469e4cfd9d8234f467e8ec11a7a36845ca95891da933f60c88cfc9dcb3b946d08b949dcb3b94757ceaf19f93b967608d3d07564c5c76ac18d15dd3b066d0929917293ade0dd83112b9536860bf8da09d5f062c6d0d4dd15dd366e6cd8da1204a09a475b4da184ca099c78d4d9b9e7e40d413191949b33077c7064d8186120c2c20e4579a70615e49c24d539b02354c3608cac9b031afca874d7d8b5647ea6bcc5ff0be21ab2657ce65205607dc8cd4bf99e46468412a90ba97c72fe43ea8bf2977f161c1af45d38e724492121c5d3177e092c1214bbf977e408a326c5330a6a1932145d0b705163de25e3d0f11dea09448484bc1978242ec12e8eea9783091c1228f22977f174c1229008848742c412190f296570fbc1f884b9022128c62d18a3096532ca4a4e825704ba3af2594cf232056096487e4b19963257845a9839117692c8e84d8b231e42091c85c4b2384ba09147744b2183ce3b0258fcb1f1b4235f41288d98963f2c7c6cd825d1af12c7e12382451b0109265e08249163e091c5e34b1f849242d412e8ee48493097c13082491db52c6e1429046963357845b7448189b60fd424048938fbe51ea098c893026204cc70e48939bde04dc7ea425b84b6224a540c5570b6929ee34192a2912732bc53d8267112529ee757824f1da929e6a328e7e94ef0a9407280cb2d0520662f4881894eb0c441ee46738c4a19ca4e8c3a913a129c639f9380928f550c28d411b8282046cacc48e180d62c7a0e7c1cf06191f2e95a958f05aa073e32381ce8f53163cac345d789d61c12254c053017602e40ab931529210c462eb84a92dd61ea427f83110947041c536431189525bac2eb87a909f613fc5de90e1264e0b041528947128a128c05980b100524cf4a2c812323da0dcc09c8311228a2f8c87588e114f9128e209814d2dd60b04a5781750756049c99e80812412483c0af8a3d094650bca2f47a9895205345de90e12dd6175c16082a50f9652bc0ba89a107b60eac09c812701021ea23e5d4dd0f9529b62b883ce8f970b042eb90e12bfa12a43e583e102720eac5de96eb054a1ea2470c4e3031a167c5418a7b0fbe44ea3d4c31109c63f6c87596770f511f2e254814d177a438499396eb0bae0b041ed931523e2048c4a395fd0a6e151409395a7128a00a48608541016251a4925914511c2399c06a8f268baf4a64254c4a923c6175c31cc3a90649175e16091e3103a0c142548bc31656057c079810f0bae05fc594958b164512a616091dd0b5a51bc16084a929ba2cac58d881d060a18e41de83e10f9e057c079810f0bae05fc2af832116524d8c59145d79502562c53d44a98582478c3fe930f09521ff4b5691bf17da2074a6e85ad060a19dc58d80890baa13bc20487cb0bae2c7c527867900d60c8472745d7903a19dc182817f014e29c453b94f714ea4394b5985a323de456c41e8757177d12a616091e317da1ff498780bb0bae022440e8b1b09521f2e5368b1889532c843e5817f023229c453a84a914f11f2e33b8b1f149e01ac33c8de68baf15b43e585d6a3df171440e91e785760c128f1c2c123bb5374a7046998d32))) (q (ReplayFast.packedGroup 6 0x2c3c5788be71619283e2bc96ed139a2cdc08e8ff5039915e6b768cff196a320c2bc82b32326283c68c86bf24ee24e448088751a2d283e878945521d52736164828521f92666a678fa69247484451848e5896648aa3a6ccff1a1a0fd467b416d82da02ca142c2bf057a2fca0b6c16d050a43f415f82b319050a160b682c90ec243ec0e6416d924605b414290fd17f605fcafb428585820c441f083a50742004ca19941b0d7e06f48d1950d20e105b61f3892328e2581c188816d1f4e0f840e683a12a0a455483892972536079c0f489a304e239948cd8451142d05b61f0816d039b13fc142919282db0e8400996dd058a0734188816d20e206f45b042cb8ade2392073c241059502ce073814d118602ca1e7c6912d7902ce0598998828352fc69584db1a7502ce07383cf23260a1405981410af20afc87e82c9278a062c36942858e9a283a059c0b302820a124d6c0d11f4d1d3626d8a1a8af3138c67f43cf816605040a6828502520f3c0ba885b28aa468c35f8d1903162c3a1e7c14101660a1409484ff1b6226846118571016251549e2874d059223ac1e783cb19050a161db918118de29142bc8c828167050414289ad01661cfc27f8db12d8a4ba44e694af28aa59f24e6c17314d902ce1428141016626b68c986d3139a062c67f40b3850a05040d580b3166e33fa059c141050a06ac27f8a6d01622cdc05989ac966f2cdcb209154966f062c58549ad93fa27fc65a8d151a2e2b6c39c83210abe46c42d39457135a1c5c9338d0c94db3e9c50fc0c31e45216e641818b15550a166d8811d18464eb442d82850ae61cfc97484ff13990a16611811d275a216c14289cc90b7287c5108a0f109229b2142c11d275a4c5c1d98c23029a216c4d081411b6213fca2a857125d21cc43a481d5050a0f3e4d091f3033e5af42fe8849079d0a166418ca318da329464d831b135905064cc8141232603747914141921205340a08bbd26c60a148c08579166d0a1609c86bf234612cc7d38175024e33ec838828f050a42ec87e912304d64e0c1885363961e3344a4a90fd22aa0c741888922966f31e41c68c6c948b33b46688389194d05069318141133313ec8c984e3166d050608e8c23275a266450f8a211092283c2b88140933326644e6c4e32325266608e93ad184605344e689a113f213fca2a85712346266435f8a4510920502571cae315d1293e4708a5b00da293a470c06911c14d1e9a380a72a0d4d1e5bd80ab1691479e2c29540a27f43f406d8f229b5f01b4573416d82da460406780a7002643f26d0cad505762b72692caa505762ab266ac24d1e453106446907097f70acc5a948bf8d124484181823e8e0b2fec15d940488df0a9438240e7a9ba039a207c5731cad039e073840f08de22fc5b7938d125624045d9913f2342248c5cb84e323261dd4a028b53056643f4382c70517ff196c188446f881e039c45f846e92471ac476091a088df50645fd82bb280a23fc6d785a70d3a4f048d0892308de4de25fdc17f15e122fe9879399103a14d49c291a10d62580c9be88bf2c0e18ac66a48bf8d62580cb0388be8eeb1cfcb628da088df1cfc9be87750c525b148c5846f23252cde27d8d3b09ae464a507c4ff1a4a13a48c94839971e0fd45d6440f81ce1d84a16840f030a16b4987899f1072062c5338a6514c2310452d483983162972207c761285a20e49878409081d20e641c942d0b5a4c3c204899f23160aec5fd483982fe2b5227cd347175d103e9b1918a81cf039c20790fd0b5a4c3c2ea92cd0ad620e4b01919b0dc2468c27c80cf1f4d20e62d692cd0ad64c3c8d08b37234243f437686db2336468c31d86710c4a09ea207c0e717fe50b42d6930f08124b348c5856b1072468435895c12b5a537cb018241141e3c8c81590bb012233540eb81930772103c4239181234649b414a94ec99ab466c0448679195e479a41cc5ad259a15aca16930f0812462c41c8a0f941e0ee48c08cd516f20e145a64cd5870e0e4c66a48bf917e466a5ffc0e7270a46849c990fd0d6250b4b03930f103a1024b0180892336399433c88bf2d8e07f415d8bfea7271ac4b0395ad06224c3c40e9603011232ba9c2d385166f2cdc54c934b0d4205fc5cd4b378d3a1a7c547817f166d4e16a169607261e207420486772316466c41c88be81cf1d840739433270a0f9a9c6cbb327822e5a9c2d5c10d6256b458c840f2302468c35f801281cf1d8407391a0a4c3448493040e7a866039c87e8b192302004c35f91a31e460374061919314d63e9a9c1d15520564a5c0f9888d1cc9039e07380cf0db6464c9b6cfa728aa468a89fc69d172d3b0689f8ec11a8946c634e8cfea27f1a7c34e8c4ca10f435c89f91b10b72421a9a3d34717714da65b9887f16c949f62f6927ca6c754645bc53619e0a4d7e80b824d21454d76782901704ce453a9a9c1e31fe54d361cb939aa6971a7c3508af498f71a7c3508d0291f340a478f824d216d1eb61cd88f88d7b029c63d44c98d7a1322381c6bf0d7a31fa361c93710de23c22bcc391072e32c2267c7830f0e33c2265c4cf0aba1cec35e84110af110ce36184cb0156566a19cc6590ab613a439a87ad0672104438192d9019610ca9a3cbbb173a4e7c5c8533387b6437a2b3c5672b61208e017807110464052998c1bb042d4cb69739066885b58642168bd0a497) (q (ReplayFast.packedGroup 6 0x4684057919b074e003489f802d1cca22348388197008212a40eb80b323423c8c23683eb090e3e9c85d808f051e0954a8a88611056496c01b8579120512a60cb913f001a4684057919b1e4600b4732888d20e218dc1d3888d20e208341f58fa7090e42ec33f825524f5121e13582c487d712cc535926b05920eac254402da34202bc8cd802d074f1bac8c9402d874e41c47918ff5227e003405991a1015e466c791802d032e11b46d88db314d649ac93390bb24b620a4407889b032a0d74146918b2302121c24681710f8216621d3d13f001a3c8c0cb820129b23fd20cbc0af2336003489f902b032e32bc0ef8c40832f02cc00691a11e4600d4133846d2dea213c41585af014642ec046808f0da23e9c87d8a6b11ca49ac3219372815f003489f80b30c76065c83883eb015e3fa49278a0e815f0fac0eb913f015e065c83883eb2056077473280b3227e003479180352342099c0eb863b08da48ac4cc8fa7240a023c33a80a30c4620a41d3918a933348ac231822b00a6239404c82c9016a4dfc24d43eb816644fc0068f230c7646841f5902b0c4a083c7f489cd21762664507ce6517f6112c24c4999816611b401689991052496a4e6c26b0d1e45124ccc41f11362fd406c918b088a464a1f5c0b3001a3c8c31d91a108da099c01a96f5109e20ac2d780a32176023c9158fa709663fc48c9849901b252ec73243a7807a44aa0cbc00d0c7644fc6d88db3041254340e8801900c601840e38625147a089436880af84f20b12006d13f016611b41d380af25c63994006919b032e41c479180c11f4e533c8f989dd2316123c5074197a27e0e9c05780eb84e20804162400da27e0e9c05792e31cca18ac13891a3016611b41078f23037249644cc802d008a462c7f08c032176273483891f3009e003442a924f29cd00360cb83eb1132003492f80eb142e46924e6d13f1e46220c4e64c03815e271c1d340af874e44fc81580af143e3e9ca67945c8c1b026c9ff428981823992057d02b016611b4057919b0c22183485d828920e2077c79186818b5e5104a6542898d023994637913f040e4a6c1444681816611b480a8c03109d183681580af18de0e9c815919b016611b41978f23011a00d4051882918a24882057d02b074e468c89f80b308da403485d8681015e47cc79189990c1a16ba057d13f234602cc23688831f4e02bc4308c039056300a895cc51255140361d3902b18de1a247084c6f874e468c89f80b308da09041368f232176266434085af1052209c628926d045202bc8f98fa71106466c308929b29950e9e1d38241234640348d08c6f227e083c162500d874e46848158d6f84ce3c8a1d3d1a323420e9c637c6d52335300e79185af806a4a721d3d1a1234644fc059846d18de18941078f23225639941d390bb0122300c838900d10c220ac0518033006e3f848c582e72976112c2d78d6f0111300e8d18c030db2464a895d13f1e46468c059846d005a44ac107881304d641c4144924f83ce4552637d1a1234644fc059846d20563c8c01a8c6f225742ec04880a3104e49b405795151f4e220c8f94c6fa05602cc89f91a118de3994791803508da44ac9278fa7011e028c4148c51252e5bd2927c21300a602649658be52caa540c042808926ca1da4a09512b842653f27fac0c11f4d33ee1058bfc993f014c0424c0388a249fa5fdc4511845285e171912a9207021402989cc90b75284a3d427f88a213fa059cbfb04fe462c42d862919f6111ca549193233602cc6018ff4816709fc8c58cfb2952466c5fd84472326216c314902b0166090448186df234502ce13f918b19f652a48cd8bfb088e464c42d8c9f0b62010c1f680b3142e3fd637c90fc942f184479180351332285c4148c5123d2077c838819d00ae493a50bc4e10145216e13f918b17f6468467d84472952285c8c9427f97f633ec13f8f2321fa216c228919b016617147fa485ba1fa3c8c06f919284ff09fc67d885b23424b8e3158c0384e24a8242dc27f19f608345fd841f1e46216c971919308a2466c98c824104aa4a8485d862f102641c48aa877703d20b6460153198c2a02cc2e28c1d0daa023c9b652e3a5c6090412a92a1217617ac95b80c71f4d4b8e30a8c1d0db2024404791a321763e9c933c26b2a5d09fe67d8f2317f602cc2e2827f21fa037c8c9845123363fd606286e126d909fe7918bfb19f63fd48d0902b04fe0934a6f90ba84ff3c8c5fd8cfb1fea46844cc902b0c3a107c05985c5183a11dc8c98451089e466ca6f90bb24ce468c536827f253707d48aa427f8d0236c46d98193108e21a493681c3045241c414a820711d654148c0830904fd499ea2a888d1f4e41c40ef853f2363211c0c94c1d806e30741fb4ff5a05600dc20f885b17ea099c450882d0146024404790bb1f4e3fd487dc0dd23253fd6228901d23361b548d14d2b808a057a67dce6518df03547914c238c76084497148818b0622025fdc0b30b8a13fc2759192966f090435849998122023c4cc90ba942f1bac8cd4a0f81b2464a4e6c0c31f4d216e23c847d232615e6223918a86b339948158caf03ba187cb18907082db0bdc98c40b3816645a40b6431995c6296a0e6ccb5190606f45f9416d82da02cc35a80b302da5bb44e68a0f063204741ac81cc8633283cae685792dda455415f885b0632062c55f43198632) (ReplayFast.packedGroup 6 0x32a4045920122464fcc34795c7004a06cc3a2412d801a23cc01b82c107ca3fc4806922519523fd4891952f0531008600688f3006e48948cd82c5195209ac01082b71ed64804045d4552dd629aa010c2c504d617040069221106641c4b2989031d5a19dc7ee844d075600843a4863d29ba022c096519b801a23cc01b82c506221fbc8cd941320291c8e8f389190f8e191ca86872302be0b9c95c529f801a2b9433f927f8c8e543493f81d0989f313c3bb49478b82240c8f38946a53b19047ee529b8efa15bc0445297911a594ca7f527f80320894368527b82be011417381b924f318943bb527182be0b9c9e587770ade499e3128906a28b09546e24e75841e45125e6cbcd28dd11d610d877729aa1df401f85650ade020c73a9666858700347f8819f0586086c3be85652d8a15bc9a7847485871e8c33782c309fe48fc23a525f8b66587492dd0c10da10a661d2829904cd493e89e901502be4974a759632a46b1cfc89f4ff5abb25ae47fa5201a40240d2916d677161a1f4c5875225a44a59c46b087d31abd48963ec87f10fca358a910d1a3244136b66d586d71b5948868ca86d7232d480690a86e9216a0a3c7d151a5a29e1ba48a651a38dba1ba48ce4947aca6251a345c8331ed6220c104868d0c8e5364a8681d107521d2c03187c70b261a2ca4d519b9f2e1bbc813906d03b6453a7cbcf9722951a3631d86cf0d9628f43469355120d32a68c08ca30fd632a28c0c7f12df9191632284baa27b1fbc1884cf9a02a0c42479ccf911e634543f68d5e91e71fcc47950fba0d242c41489190a0cf312c93c4a41a9aa4dd410d4a0394061fb43fb8a40940727f43f58a02a02f13a450d5015a02a5c3482d5015a02a07749db9016a02b37fc0ed8e489f3b3e7436b902720da077472f4f9da0de40a40ee8e609ed73dac8c786e923193dae37786f5232920ce41991910dae463a419c6e30dde46720b3c5b302ce20cc2c881469bbf4d9c9524be39c3e44f473047efa1f646048a681db20491f8e72d8dc5018e377a149c2931f390a6614c90148faf1f8c5f187ef0fae302a149c2931ed60a347bc429385320a4c823424f9bfe397c1278e1e9f3b3e74833828f21593fb67fc8fed051e3d5a8c0d18121f5460e8c190251bfe07fc80b5183a30607cc0fa8e5ca30745340fb8e48a30307a40ef9016a2ff030c06a8ddea28b3fac3bb512b9e3e3b141488eda88ef043c4d1447588ea463c23b8f1c9b1f44ac6c742679f463a5c1338f56a02b40848be82671e293fd67fa901504ce467414e8fa2a27f1f1498d96a2a01b4034836512ba256077c0f58dfe981f25bc5ab47e39812303c3f18bf6a27b0a44707512ba04a39740ee906aa0e344ac838906f051a42da895d0ad22fe0a4483350fba0d63fb40fa905aa0e30a6c14a904688ef11dc8c35015a0520a747ab500d9d8a099c7f64ff59e3e0a7474b4be5813a5ae404c8be500b6017c25c923501753fc613c929e88f3463c81182671e3111d68c1847908ea3c5a5f2cbe5016a12e42a292349d5b3ab48379047052e3daa756cff11d5a0a447d24ff1a16e0a747bc47e18fa61f8456f4db3811e307244dc6c51ec918762d9889b2ccd0ad69518d030fd633fa059c5b32aaa36ca01bc2b5001a00dc87b86e90dde43d4879863b01662fec71a861d11ca3f8677880c11f051dc677880c31f051c9e3b8854885871c9c16141f183e207640f2902483e33fb40f8906a8c8718ec321877c9b6716cc23186c7275e39f42838db29f4f18bc3bb4c2383364c140cd8c2308a630549614db3995e1f1a15ac037001a02cc37886fb056a3c748c78bfb01aa397a11cc241047133e63fb8cf891e71f9468b42b78c4a23ca15ac6f10dee4652153c2b7054e0ad45eb489b8c62226a6d8c8332d2208fa657c9bd131d31be28e89a29897170ca5c4b1ba67a48b2140c72d035909f61408f7904fa3daa140c2811635310607280d71e31300e10b8647043d0d561aa871305bd2fd60209522806f00dc87b800d0dae43e250bc9210625283e900853329012736024849c935b50b41b6925c895302dc2548c4a933324642cb93fe920714ec2c787c49137012428e840c90c31f6c5dd482d92324bfc1738776901f0264b10467fa3ce246233ac0991fc5187613b824907c900de01b800c8b5f4ec498780888af307f40f1906a8953016c05b4487a4da070a0fdc1fb1cba07e48a641fb83fa07ec724440b81c244f2145c15324490a0e145828305023e921fbc3f71bfe07f481243f783e207bc72e43a78b66051a144c41f081502ce759827b07c900de37886e5233900b60c99186801b44fc006802d0d0600dc01ec27124e100de006913f005a02cc236902b006e075c1448e65111a41c40ef919b1ad2107c228844b2326462c1d3803d0c3a0fdc85d88a1105a3c8c1acc24d0b5d0a26815868300ce0774657835920e218ec44192050d9900de815802d001a44fc059846d006e39941449193074e42ec7918035049a16bc4148c5123d2064c308918b2336084c2258d68874f00b489f94cf13590a26016800d227e02cc2368db11b66123c248918b1e4602bc85d8197849a16bca208192815f1a0c13695e72c8e1e3c51e86ac806f00dc8c980d91e4500de033902b005a02cc236848f23163c8c30e8037217609342d7944129a100de0168f23227e533c1448fa6805b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc147403d853200f401c802114f649ac364c6c90df61bd487a46c9a1e61bdc8c641419a42050214cc0210d9200f44e3827d05311b26364803d03e20ada364c02100721a0c30f863b1ad21b2490286aa8c8b363c188403d804200e43228683007a1fbc15b4645804229ec01c4193a04a064c8c2404d809a23d43224947848e3c6233fc5b32ba90fbe1f783f1252501364a38e96807301341f380390cfe23ca3f1c689033e1d1498d881a8c8b3e0c06390f2809b00e4010804d0d1209b432295d9047a026c9ff94de8c8b0084026803904da48d44794039807219143f149479de2034c78c4645809a00841368689244a15e6b6c86ac8a8719142bc8542920f00649a2403995ca00e41f348f581be03147cf48338b664c2201cc0210c3e00e4026427f84fe20cc8798c411cb520ce06c80df1c6915e606d864484ff3bc46208dc4809b0134010827f25c60f9c2bc427f84fe23d4010804d0af220cc1f348f585322f8c06a912a810f0104043457980420134315827f15ca24642cb873f27fe4df20f2c1e50af24142419c2710c56170448189190b0a165c2f147e38fc643e436e90f48fc71b9437b91968af307942bc427f91e609fc1f345798af2383a30dcea91e2e1434790454381c2371225cc4b90a8610649e9427f809a0084138827f11e64b8c30d83e1075657641f2929119521f8c85b82232831186e4198f1f01aa398213fc0210c3601367b8804d004223d413f82c107ca23e448387e38fc632a213fc8f50042384c895827f11e626643ba490792325b6434286ac91eb013457282c107ca23e43f182989067542c3f1d12b0dba03545f1821320d60a44859429985321f7cb824299994e1fac656427f81ba43ea026cf7104fe013414c473d8dba1b8e8128f1b049a42ca2efd489204101367b8804d0fdd07460c6922c809b1cf480a804d04fe00841f081d10dc63e5a0e8c1d108a2177c02980892a063f8c47a473da0de40a40ed9150809b1fbc13f80210cee01342f992251c2252b41e38cf90b0a164ca09952888831fc4b3941f183e24144a4690f484ff0b2413982c91d71074630f844104fe114424481d08e473de47ab824d1d2d0a0e1418e7a83f707ec87a90df03fe38d21fbc3f7200e38d40fb90f4835b06b41d091228d1b520c78d447588ea1f8a345c04100ae2fd497e8084810f021c3be4663a62625340ea440b88164c32322c43d1c69102e2058fe08c7f42c4a478f18851f0a3c76d463d883e13fa29fc53f108d1876071918e88eb11d423ecf1901823e7a23ac0d9019a3a5a235cf9f051e42c2226c05517a509f613e970a887b035477841e59bf607940f18e5c85a7016462542c3a2fe3a5c0648dc485330c4416241d3a54254747d341d1898213f20e3c09d0d9e08aca9786448167038c6e2408b8c7648aa01bc5871875008601b800d0042022c059820904023dac91087771fe2191c347822b0e7e1df42b796c50b6636c428b96668167022c010800d006e02cc7f881d3038e191ca86868b03a23fec3a1806300c20a642b7844c8533313c6558548838f00340598ff10116067401b9221106636b431286411fd20b4c21e92ab2a3e01840e341d3801a02cc7f8808b00422b9439f87228167022c05982992d2a00dc006808b01661a2c01092211b5a220c955951f00c21d0c0e984450c7e16042c6828b893a350a0e9c4fd2bba13fa059c021253e022e0108037058639d41618021006e022c135927a81170b0c059802108ea49c401b82c308ea1b3c00682b700420b1412081d31ed640d48d2808b089a13b40f4841f18de465478d8fa1230a185423e8db283a702cc1618475147a1b3c010863b120e1b2c2fe828b01162fec235815f03360114173926f0202074a145c63b0d9617f43678a3d120e15bc34683e10336057c02282e724de490c1454475858600840068833089a11d42b7815f05ce4b0a23ac00d244220cc01082c3089a1114331856f0c4a066c0598feb0ef249bc921873d1eca0f842fe819b02be497402284fb08d2310c145c10105c23b5414583bc889b187427f42c38166008400680371fe20b0c160844d0d1e448c9f98019002211d423d86ca88eb1d0431d82f929aa020c10d444d87ca35dc7f89221106626ec109866f0dae13fc6d48f1d1cbe0e9c04c80c104cd0b0e0068ff10166008401b82c3089a11ec368912308ea5594a488cf888eb11ec89186d129c6448439f863b245611d467c85df88a25b3a23ac4bb0a66104c64c444d858600347f8822b056e18ec3f742c3801a3fc40598021006e0b0c15b831124690b0e0068833244202cc01b8f9d04fe493c16242b78bbe2f5460540b38042003401b80b3056e083c81a91a50eee2b9439f877d0a6e0b8c18982c305ea44a4374912685873bd4b4e8cb4816700347f8819f056e0084572844d0d1e1cfc0598f6b0efa5b142d984751b6102ce0068ff1033e0adc0108ae5089a1a3c39f85c10c7619ac9158f650166180416182b4889b0084006922112321994335878d0f163d9215bc2c9006d0a06a37925a825b04b43f687f7181104b65f987eb17ed0086006803711e600840968201253a48949108d0b2a1904b6010800d11e600dc7f8812d04120b0491082812d2904b6010800d1fe223cc0968299a4fe251a096d2250019008600688f3006e0084160812d0336083c7b59221244a) (ReplayFast.packedGroup 6 0x464280814b0a9e1044296857d107e1294b59496b8b0e47aa4aac18d03222b7a4a6c72b27b924ce0c38b309253153467a491f8d3e13923e5c3af0f95134e26986c112a9240e2d991fb2435233e0c58b0c919b062c565417b876605ea464c7eb0b4244bcaf441478a5e051cb51923a91571f9415d489b8316296a216c3f50a9e1044216482d87ea168c416447f88c2104426288c9115611fa44ad2db1ba5077e0ef8e16911f1f4c69b482d8822247a26ec7f3105910be2ae806b09ba10ba428c74302420c4a419cd1d0fa6346a416c7e50fb2347a3d9c7b316221f4c58947d78fae2eda406c7e515bd1fbe3f68b14861f1c6c2d293ef061e519a3f1c0c501be3efa3eec7e115c11f5e3e98bb88f671f943ec8b1486731f6419c47a789d239fa13ec5a504f91c0e3818b108eeb1584711873d01051dc63d887b30f061e2439d8cb28ecb0e1c925473d80aa01649184707829a1c1c00f938e8e0f05349c78907001e00740298b1a8af7169ca0a88cf0e0e15ec49487a68e4f29a415d8af68e07299c15d8af48df705fc5dc46c9825e225418e8cb68d632b1c43f8ab48d334cf48f840cf819e306c3b240cf81c2033c06d8db687270e4c1c88b488d2b1c0c634464b8c96036c0708dc68cc7198c6e380c31bc1198e06a80c91d31192e77980d51c6d150e2a180db01c2370a324cdc301863772322ce4b01aa3c1a235c96b08d5190e563839314b118ce567839314cd15e60bf8b108a8738cc06a8eee8a5713a432c806b0a564a2a29dd52f28c112d62db88cc88d7534c5ae440f96260e4c566440b8e724bba1fbc0691c950f7e38d84a2879f061452e42b7a55a54c2147c4e30d4227ba13fc18514ad09f62d384a283f7034c06f8db683e3036474a41e5912a29fa0c9cda114b104b60c5958c81f716b48f885370ba103ae0c5818514c902be034806d15d1021e04380e31f75021e06680c11e7500f601e8ee1019a3a4a01ec0c101b23dea006c021001900e6682832a804300e40438021040e0b2401c808704fa008601e88f315ca1cfc01096d926fa2664010803903ca5334059403d81d600e40f28087110600f4a6c95052ca602ba01ec0eb00720794043805d00420b0401e922511220754b2983a90e961a0ca6686cd096a1f1c2c28e76807b0f94a6788830eee5a9401e40eb8072021c0758020810f00e40f28021032604b447580fb0bd217dc1f3808729b209fa043c8eb0c920174955808711e504b601c81e5032601741f392ab03e20fdc09641f1807207940c994d900ba4aac1f381f103f620b460641f1807207940c9805d25560f9c0fd87d6832707c401c81e50042150c10183e715ca064c39f891926360f3c7b8427f95ca1ab43f1827283cb00e416181e5040e0b24161803903ca09f61039297041648920f2c2c300720794a8094ff0c8e192c13e827f190a59ec141890327be52443ee96ce84ff00e416181e5041509f601c82c303ca540432394ff2ca6082ca85869905561dc2105d5010c92015c9558663253507960f281f187ce23ca0f2c02100720b0c0c9820b00ae198c1f38ae51c261cfc48c8a7105064c6c3428907047d064e101820b0d06191c60186cb044a064c47983a907bd064e60193132bfe241c11f8f70815f460c15b4097a0523d5c14b8ff8807b1cf447c4039815e064c01c82c903c900e60578193059200e401081931ad21a0c31d861f015e23cc501803d03e21b34259889b0c02025c9ec41f1809a114420541e5807a02bc479873f032604b401081f103ca271c043805304fa384a04bc73f0d0618ec6b485050d9a15bc25b92e9012e3f3c33a81731ee225b46114193807a02bc479873f1406008401c868304fe064c14782c704e202cc109805314e25b64a6a8a4126b61aac00b8832851f1a0c25986cd09fa18ec538419384fe02bc47980210072064c23a82130eee5a94136840f1c25064e13f80af11e61d440eb803d0b82008401c86830eea124424782c71c2609041368271051e3fb43f781930c22532c428888f08d61b3431984fc88d700e401e80af11e609fc010877514060b1c3f786a90d8e226c394877684ff14ec3648021007200f423580af11e61cfc50185c10d06187c31d85050cde1b34406889b0c021e2c9ec827f1ee219d404c87270d2909fe29d821104fd14ee23580af11e6280c01080390d0612cc08886cd0bd217d4b7286ac88d7013405788f3004200e43418579004200f405788f30eea1224248873f00721a0c3548e1304fa11ac29d84fd0d9a15bc321453b94061b1c44d446b8a0e1e2c47a87c681671bec06e80b2881f485437a846a85332b6c1908cb4815f0f9c01c8021015e0b141388299298244f214cc02107ce02bc1628271007a00e43418299081e44f401c80211ad218ec61f803d04e20f8490283ab19f24b2c2259350881f09c4355840f255e24cc0448644853300841f382c504e200f401c8775227a18ec6b484ed187d02be01083e705821ac401c86830d5a17a461f8463007a0f94315927d0bde5a942f8901f195202bc2d98e76815f17042598491053202bc891853b2b8d11ae235906891eb17043e08cae8a7f18ac355403d95ca00f41f34193a0d63e84859853f032500f601e8ae5004200e451e868305821ab214cc299051d1fbe10982c28df73c6406a8e5a85333fb412680c31ef10a3e7628d7f1d2e)) (q (ReplayFast.packedGroup 6 0x547c742427d928625043fd856f13225c2405d92191ee9085e18883e681af585c065c8950196035c7514179831a5374a534141ac1a050491281410f9e2424269814129ba05e410b8d210fca050210bc7e5161905e63f88141a9ba05e40a082171ac233346af8b0b194632dc2e98c06842f05040bc94dd07120f5c10b8cb1199e33246688abf148a3d3c2a8421787ae3ef413e8321022e37ec10b8d63194a33ac99092d1126e193c43788f108163adc6044217864237ec10b87830aa24cec4988c9b126e193c65b886f180a0c4420581af2661085e6fd81170642501c6ac944327de03cc489886d08160bf40dd82c1035e05a410b43d790025bb213ed6eb161a25745878b0315e209f467a871b1bf61a744b8414182f215fca6e8141147e333458584d3075647b467a83dd0a6e14f46748ca305820c4428d8c0c828305e440c857f29ba0e24b7583ab23da4384a5783dd024614dc29e8545024e0b04188851b01024184a3c84fb2b4e19dc0a08f7920be45840f58e4c871305e4a6e941b071205e4690838902f21ce4190817f11762ea21c4c17929ba2c3455f8a631a6e2c0cb0e815f15562b2c07980a717960f5cb594179a9ba3ef40bc83891ab61b0c0c696eb1582257c589940915e633d42708aad17ba518c56646c38712134ea6e9404871305e41c4818d09a5174e400960689a75bac77494dd09a62b144a58ab919ea138454e8a2f1565134eb7594dd09a6258467a8aaf17ba1f6a269d6eb29ba3ef440086d31f3a0f9a1c4c18d29ba529c0bc94dd19de20041f383e106220ef4679831f0d8505e640c857f29ba3ef443d96eb029a0eac8f6812302f243841ee85370a7a0a9416083110a36134c0c683dd062205340bc90e102465bac560895f0da62ab40de8cf528f23ab41c484fb20e5134e77484d3031a2b0c369831f0ba5134e0c686d30fce196c4a58a9d157a134ca3c8aba90f75374a0294dd1c860634a6e818714aa29847cc94dd1f7a061c52a8f7114c238dc18f84eb29c2484c0d780f30bea21ec10f4f71ac3a3dc43698f9d8fce0c427ccc311063e38da1e0c69d078251ea64ccbbb171e2d5c6918bb698ab498411f46658cca5a22483c71b12e10b4e0398c54842b19bc33287730eda1dac61182ef05d64f9cb31860112160854483935b19320b4a6b3c2ef01de0baa273c4e7296d082e1058d670a35303618e8c0c995b1d042b7968687334ab45934395872a0e646564f97994a358c400865b0d7e45acb739174948b29141c6839118d93de6194831f157d31e65b08b6f16c231e41ca8cb097b302245ec92ea9ee311ec5f44dfb948a37ec1c68c789ed73dac1cb839916a53daeac08bb4924b0e5c35f89249a1f56c497b8d0e9e771f4c67649d18fa633423d4d05d20ea4cb483c81f50f3e3fbc13890768e6f2744b6e857129ea1ea439b4f2187ba0f9c3fe83bc9e2f14cc2a2814486ff19741bf4ee98b3e16742514e7395e62c14574865d1ce51f6e58a8b11159e2c3457a87350fb6155c7744ef5831a2b0a778d5fd1c153ba63c48ee89ddf5b2c69b4bb9977255745d74ee98b3e5712252c4a526dd21c692280a710e1338e6748b6f0576338a76dc7fb26fd3ae647f8bb29d5b33a40c68acc91d3075c3f2865b1d0a478438d88e89d532ecc15d8d449cf714ac5c74e759c9606346904e4b99e62c325b1c17f16c5277e2d692e1261e56445cc87fd1746277c5dc4b6582fe2d925c4c52b1711390e0c394449c6f564ca2142fd99a2291492882fc96c338dc5b0838f18d938de1c58f989c6744c419d90c49c471e6c7444dfb872e29126efc7e519d136b62ca8587092d110622096ca83b307646d6905726a5377634e92e48e4f1c9c5894db3a1fe39bc06b8f2e83b336b470381d91c2d36b67219057202136863a293709b1f154c2894d379616298c15d8af09a4305fc5d94cf99e961e7c7a64cf5874603b40af4cf3830e299a3f3c5a10fce502c96946c38faa33cc53286c3155933ce3ea818714a64e2c36183970aa22982677c18714d132de9dc839727f64e6a361c1190d86215a469ca55072e294a3ebc7d70fca1f645dd469394661a4a39bc1210b821d2c8fe89d08e671cdc39988d294af295c52993d514d132ce3ef8cd2995f1ce498542ab8556413a5a2c7b127361afc5a24cab8fd61f7c5dd4ca985aa0e8495a8c492dde482264cc041007e0bba430d6bf0fce2182642c65b063e45aa38ec71d26b12f5e15e82b317ad31be39582ee98d317dc2fe86cb1655313e03691dc98831afca154925924a49da44fc373113d30ee8d683372199308e0d092c498371fc43f58cee981b0e249344bfb8daa442a5fac5c32a0a426c28d4be39ba63c4c0ff8f44903306842f8819b0c061cbc17545f58bea20649f34bdd872e0e245684bd587620d0a5e9cf130eb23d3229dc2d922a914c68b282f723590d0e1a1853b0331051e29881469067137441942d78b460b5a216c4c508590a66b208298905b153c96046c9898a20b2205c32108150c8e19186c8854f0904153439f825658920aec02302b9046e1cf811a96bb1f4c8544a718fda2f721bfc4e906fd1c5638a87a30ef52906a1d85751d6527be15985d693771fac7744925924a349a3b8c6bf0ee120fe3378dde8afb1f7c6794021804243f2256c7cf00410a8615092f7095914b6564871b15990e4e1bd8392894b) (q (ReplayFast.packedGroup 6 0xaac0af80f3288605fc0878b9f09450aae057832101fa04743fe81790b8a057c0799443021e128c15d8bae823b04bc987811c82f305e43e796a7042e581c2d784ef063a01a405d864882f3057c9ff85952c3a4b8440e81790ffa0aac26786fb02fe2e342658ba321c2043c2778a1c85574b840bc87fd2c3a04bc0a0815f01e60c8439c92e102f21ff40bf852b172105e6097811d85fa085a057c0fd103a0474057817901fa047405785ad103a1714a6e87270f060aac5328af310ae169c34e89351272484441888b90f421c5c7388b05063e2bf4ac88319064b564ca0a431f81521322155c11d01fa171440e94dd015e1c9c0af80f32b16043c25182bb14c10856b5785ad2b225b740888107037b2434ade9216815f2074a6e96ad0ffa4c3c10b96070b5e102433b81bd0fca02ba0decc85015f02bc739411d81fa207408c811d02f31f3c9d887b2823b03f408c93ff0b2a05240af961d25c22074a6e811d02f22994207942910ae24ec1ce90e1021e05bc50e80a909de2bf20bcc81d25c258740af811d02833c841de943505820c44044831f0c8904760798aed1626196439c810f1612169438d898c82334ffc2cb85950b2258742d6881d2d5a1ff41928f212d4e4e6427785350f8a23d48f182710bea30fa07ec119037a05e4b7580fd19a227546678cc118da274490595f909c61afc38088fb11164f5467a8cb081fb06f40a08179023208546698cb31dea31c435f96eb198627644ed96af134204743b484e101fa217c76a8cc684fb0acc35f89ba842b05e40de81410232063427587eb2dd6085413e82ab0d3a0cc454e8ab305661afcacb93d48663053498a89f906e60acc35f95970ee10aae9318ab884fb56244a58cf4842b498c5624179837a05e4a6e941a82f305e40dec119028209041df82ab037a358c39d827d2dd6351465284e3072e0acc35f8331161a0e2467587890f6a24f449c887312024ee46048a750622085c0d787cf042a4fac3808c030c16403c17990f887130e8cb76946114ea1f3c2e9433184fa498c0a0427d855606f45d9820ba9ba23fa0dec2ab023205041c6812f07325bac87081bd066237ec1c4813907ae0c4410b87cf273624e4480820b056609f460043d78fa632da1c4c12f23e229d409381d7063a02041fb4331adda1f3c1eb41bd873243840a096eb0b860e3409782ab0232291c6538d4719ea1a7467686c3037a302c1888217041706bc10a821f0be65704aa241bd9a8e138c653812f03ae0c741988069037a0f6c10583891a65082e2b7820b20be418c70684fb087e5b6435594bd2bfa5b02361ca7503ae4b9c6064399828214741c6812f055604643498f6b28621cec3c186c316a6260c1cc8ba905661afc3e985a52dae32dc49a8939164a20c448082c1035e2f8413986970d521a9c3d086ff241a36c438b864f021603e44ce46c382fe0e36155811902820e34b75851b24c648b45788aab2bee2f9a31ad4dd14c5146ea6e8b0e871b0464155851b29ba3dac5558af1161e48b41c6939a8a3753745878a63245a215c49d839d29ba2aac05396b32c3a2b2a1ccc78316a62e5c3e98b45071b0acc35f839885570634155811902820e34b7592630a3a2abc58a968d1dd22c1c1cb873b0a9a102a270c14d2dd65abc98a89f9134204243b483731dd203f420585210a9a28ec51c84a328f24e446a6440b89d631021c6c2ab030e04645dd8a67195613ac1c693691276237c99a93a717590e3639d94712c3a2eb47748b570a9a1382155c1870232050428e82ab0a36498c0c6838c87af0e8c67a8a75196e25221c6d6eb0f061cec3ea85a10da618d4205838d10fe518c49c893b0a9a240446f83d7155118d61d18cf528c229d44a485d3814a249228dc18d0e761e0c3ea85a109d61474a6e8a6111a6318a155c18d05550cc60eb831d055a06f487196c51b390aae0a0851b24c65bac28e85a102320efc584896712c625a43698af715621fac2a68cf528fa1a745ee82b312ee2b4446c88dd16021e1c41889010e3a1e844f788750e2e1c6432786350d6e1ae43bb88d10bce21dc42382ab05820c441ed92e7037a1ea2155c71724c62ac415990e10afe1d4412082ab15060cc494781af20090aae3278ab1056625a44b281d7037a5a2c576856f08261dec15591bb0a8e07fc58d8bf51de1146e0c3811929ba549a270c6bf072e50aa205c73b153e2b245ee8c6287af1f5427586bf05664cd459384a284fb1afc593411982821fec48494dd04fa506c0a087fb121209f4a6e8eb908f61fec48494dd02322d4c531840b07ae2e2a205c98513062d4c3fd873f0ade0be44c89709164a02ec5d0831d037a02ac7b4411982fe04621ebc2170713075c18e806f037a022470688852a1a54147294119823211ec3fd890918f2537428e873f15962aac581814b014e05bc41e88412422218c1c484ad0f320f5c5738a3127762bc407992fb25fe053c3e295990d6e06bc6938a7c87af25744ad87fb0e7e0be44c88a7d15f61b0469343898ff65374555890907122b9c10b960700da06f40448ded2a0a385a1c4caab12ba256c3fd873f0ade0be44c8970914fa02ecb49427d84fa05043fd94dd1212572213ec27d02821feca6e89091c850bf60eb831d00d22e5213ec141031a1fac3fd94dd1212061c52987fb042e581c0de827d14b60224527865d1c2e) (ReplayFast.packedGroup 6 0x44e0bf81450f5604fc0c380af177a047c58c94dd15962aac0898af102df4f5435f82b3132d044e2d980a70296147458185a50f061d0c9ff815f0b2a03cc9ea86bf0566044c49a893912764844480839d02de149428985110f3e0fcc96f87008227029c0a593d50d7e0acc49a893912761a94431839d068a0a8c0b782cd0376044c189413d8e86212c976813d27fd047e0a287ab023e04fa0a2c187027e0504057851b07521feca6e85e1223e0f8c4ae8acb155619a453e8089071e36bc737414188f6047a09fc18700de04aea6e8b0a823f02bc1d085e1015e04945de83a102a622249f88c490d2604acb3696f0823b1fec1f040fdacda14743fd92fb05ca4f2c3bb856f2daa35a4b3340958f9e342c912406f80de1d44912806f015e1f3c685406f8ea202bc5de809500de3aa407e880107ce085c160865b031a392c08e84ff09d619dc8e6411d962e02ba07ec0af177a02540378ea90ea20ea41ee8a750582196c07e84ff09d619dc8b0832929ba33ca07ec0af07520f741608bbd012a01bc75487371c8501be04a8751023a13fc037880107ce085c160865b0cee405c8e6406f812a047427f8751015e0ea41ee8a750582196c33b94dd011203f419491611c9e01bc50d411d812a02bc3a88bbd023a2004ad583e7042e26a41b982c10cb62c5c08f855f065245aca56941922e21e1c34e8931173a061c6a3411f8ea23bbc3698557296a235c445933b19dd047604a80af177a17043a583a90bc20f74160873701fa057c079811d0b62158c8609389053d04762af8751031a04743e58ce2823b1d443c3870509062ea46ee8b9681fb02bc1d483dd012a1d445de8d370da6155ca5a88dd120211bc34e818714b902560578751177a057c04a80fd023a20041f382170582196c33b916b0652041c725411d812a02bc3a88bbd07520f7453a82c10cee0474097832901120aaa08ec0af01fa2ef408e8bcf1c95047605783a907ba0a949ff85970e961f3435b8a750cb6057c160961d039e0b842c885b30b16263c13c86970dfe241446f809501fa53c4083811e81fb02540af875101fa20041f382170582196c33b916b021e1d4433b865b29ba02244748e8505ce07cc81c40fd812a4ffc2cb858b0b2258742d980af0ea22ef43a583a907ba29d43e682c10cb6263c33b80fd025e04fa07ec15f01e602bc1d483dd054a4ffc2cb874b0f9a1adc53a865b058258740e782e10b2216cc2c5898f04f21a5c37f88fd24222f2c08780af177a041c07e4095815e1d445de8095023a20041f38217058253747258329031a3e5a08ec09502be4ffc2cb858b0b2258742d980af0ea22ef43a583a9023a0f7453a87cd054a0b0432d86b7039e263c17082e504f2146434b94c11f7a1bfc48288df023e04fe1949157229a21ac852411f961a2c1c27593f8812b057c079961d015e1d445de8095100256ac1f3821706e60b0432d960d023e04bc2af832922d64554979941922ee1e1c3cf893102fe2ee208fc0af02be02545de87511002085c07993ff023e562ca6e80fc823f196c08f8d59030e2eba08fc0f30b4a1c6c4c68731023a33bc587411d824215c409e8144812b057c07993ff0b2e162c2c8961d0b6602bc5de874b07520f7453a87cd054a0b0432d86b7039e263c39b82e105ca09e428c86970dfe23f44829211012a2f2c07e818d065201a48b68ba881fb29840c38b02815f03f42d6885301fa02bc40e811d023e1f3c98782172c0e16bc33b8b630fca0ca432d95d31c9d047e08e80fd015e20745b1811d015e2d9407e80af023a047c0af80f3027e562c087817f16bd04fe0bf8b66823f20743fe930f042e581c194865b2c9d047605780fd023a276c08f8ac2823b03f4057881d023a1f3c3f293b11581047607e80af103a04744eb8ac1023f5abc083811e823b03f4057811d0b8a05040bc82152d5e04fc0de958b01e6047c4608972837b128c15d8b5e823f530c08f81bc842b295415d8ab882f32d9c15d8cc4828303f4057881d023a16b486092e12c3a05041de8f2114ea0b0432d8677286a3ca406a80c31cd24b2c7d5414181fa02bc08e94dd1589047640e94dd0ffa2b0498782172c0e16bc55b865b0cee54b2057c0fd0b5a214c057411995ee2ac44c48b00815f03f440e85bd015e04643e793b12d4e4e6498782172c0e16bc29785350a6e5b4c17e87b314ce2c445578bed10e22b3a08cc0af01fa207408c9401023202bc07e811d0ffa0504190873902be03cc0bf8e7a82831ce42d692e12b2205fc5dd8b9b174a2d5c1cb8432823302bc07e881d023253745884119815e0464a6e8a66823303f408c87ab015e05e410a94dd0281046605780fd103a171408c94dd0e05046605780fd0232537458a42158b8a0aec5f6961d072a323c6a58d231a5105e640e85c525c2085438140af81fa20742de80af02f21f3cb539399261e085cb0385af0a5e14d429b96d305fb0c74155c0691c9e05fc33c417981fa02bc0bc881d023a1ff415582fd063e1e0c8b4817f17322dc45c685a710fe1a7449a921110621e8438b8e71064a2eaa18fc81d0df50bf615580fd015e04bc2d6881d06420bf4a238163029e05fcacc81af0cee022433c88e11c9d0bf6190873901e6510c0bf810f17110aae07e80af02f216b440e9591055605fc5cc8ba313122d52155c0fd0b5a564405781790642)))) (q (q (ReplayFast.packedGroup 6 0x46c3c396ad05fa16943fe96a7151a514440e94dd07ca342c08b8a512dfe2a5c54385bb0576052c1c58739151e13bc2528a90822f01e43fe8d0b28a2207408b967506420bea08bc07928a22074b3a80790ffa342ca28811705f705fc597411780f22a64b5682fd0e36046c3fe93990a6a14bc2d683e5022e1ce48fa9443061e244c079886d02c616542cb87c50f8e23d41b982fb067642aa08dc07929ba5ab43fe85ad18ee5a9c17e8a8d28a220741f28a8918722cc408a82bb1a1630cc61384ef06421ce425a8c3480f301e460c833080f3537454a80790672317203cca9929ba2a541bf8c3707ca046c630817f167a053403c816f27fe313208dc7fb1212046c59e437f86fe0cc219cc3e502fe2cf419c8bbd264e30dc61682fd15320c8439c871b0b4a1e1ca2193ef01e624549d288311d821e821bfd711067330644d58cf48663537454a411b823605fc54a411b88f61fec08392910ae6273c1f392a102350ca69088ca8863f3f443cf8fcc86331c5c3cf91ee86231684ae142ffac1a0bf617f82fd18ae01ec188929916750c461888c5b05fa315c40e8c59151a2a643c183e50576128c19c8c5309de4cac69f431185fa315c17f807b28a2537469f8b3a85ff0bf462b85ad030a214c59d42fda9ba06345494217854a085c14f42d7adb60b5c81f825320050b5e125826521b10a7674281dd21050a5e14e8fe7052e3d4214ec29d05223d4a160d6b72236477c37c91d285570aac883910f0db24442155c2ab0dd61b7c88a42ab97f6442214fd1c90dce1bcc8eb42178dc21be48e742158dca1bc48eb420b84163a3c1348f5e841709941318e9e83e70914752850d1dbd06f612e82511fa6143484841bb88ca126a0bcc2a915610516134911882830944847413f826237d41298c5e827b026404e92270b3104968e882692325047e15c8978823b352c6ae84d91a7104662ac94b482274a0413d40fd814e324a057c2ff05d502561f6811109661252037d609146642e2034c0af177a01bc40e8639012a01a4057806f0c7216b440e8bbd01fa2edc5dd8b5705661afc0898b9b09c60464ac88b8f1932156caf783730722241453a8b731152313c0a99395107104660578bbd01fa01a4037881d0c72044c5cd8bbb16ae1afc1598bb7174a02ec36780ab12fe2ffc7c7411396ae2eec970961d19320e445b940fd80d202bc037881d0b8a2ef407e8bc302fe1c0a07ec06f103a02bc31c8069177a4b84b0e8bc3023a0b04188808901fa15e40bf8aeb155e18cc69140fd8cee2c546b28329055501a6057806f0c7220745de8069012b1f3c3eb93b100db05fc3d9406980de02bc5de86390d2616b4860881d0b7a2f0c09290e100da025407e811302320a94160831100d2047c5aa8b99130e277c35f898902de138c34e8029124219e433b808917462dc45ae8d7108364f44b1f411f8abe0ca439a865b0ec6246c489888b0fa21afc5a7959117b104660578bbd00de207431c90e100da03f40898bc507ba0dcc08c85ad023e564409e85a70d3a25c438b871b1ce22db40b78b50827b2d346918b86823f02ec367811f167e2dac0b78b4e823f2d345c982b30d7e32fa089c5ad16b22e744c48ba72b22142c27c40fd815e2ef4037881d0c722f0c036809521c24b849ff815f023a165408782c10622287433c8677011201a42778dcb0176030c6f3409594ca29a452982b30d7e1f4449c8901164e297497092331a7a296a036c17f00de02bc5e18639103a17145de809505820c4408f872701fa0c6433b80890cba01b474283db0225047e87092e127fe057c33b859501e6043c50e84ef0176047c5568ae906fe2bf208fc6cf023e196cac5905315f1047e5588aed16862c0204ac06f015e2f0c31c881d0b8a2ef45e283dd06e6047439380950b8a1c9c2d682bb154a029c15986bf1a462b8cac8921e823b01bc1f383dd015e2f148708bc3177a18e434985ad218220742de92e127fe057c24285910b2a165c90b810f124259642068a1d24ba173427788bf2b3e02ec6c08273133a0b84044965f249104665aa8b7102de2e62089ce690736349207ec5ad103a171498785692b221ff42e8811909861e0c07e82bb0f5a2a9207ecaad192a2bf4579839b0acd02565568acd02de2bca037c0af177a02540378bb329ba5112037c09500de02bc5de81130f9e12b43cc811d1762260c4c294dd0fa6298c5da83a927ae2d0407e83e317522e2c4708b97202e2c9432e82d6823b1fac089c095015e2ef408f8113023a04f40a08b6f172e138c4c28983025e2d4c0b78bb507521fec50c8b4107c6073c27f808911c2000209ec11d023e02bc5de8095022614745d485530b4a05045b78b5301fa0acc5da86bf27aa24d449c9211120216cc9ff815f0b2a03cc28883f324ba125c34b84c30e01047e0c6811d812a02bc5de8635012a044c08e811f015e2ef4a6e8a6914ba294c35f827d11f6241444588df26d6148c449411f815e2ef409e84eb2c3a295c49d851d11be4cd4530411d822602bc1d4811c822701bc0578bbd09a5025604a8187041502560bf8113012a53749164095823e025405781130f9e0ea423d94dd01fa447c2f083e315962aac4ae86d30cd229f4044838f09fe36bc733411f8fd6044a04ac113012a02ba089c1870226082a07ec5b3015e0ea43fd8a19223e0f8c0e7859701f9) (q (ReplayFast.packedGroup 6 0xc4403c809502221f3c13b8377051e13c4509427780de171438d82bb25322602135c1a9012a1e9450041a9835209dc17c826b13e90be603781110bfa17bc2d582af09de1ab403490e684ef01bc17d8277035201bc30080950bde1cbc2fe89f50d5601a43fe89a723c909de0d480950f9e09dc3f28a2284ef0be403741a98bde11b42fe86ab00de180404a872f02220fb413581a90d3a56dc41a89e9290a084c88b426b8bde17f43558601012a1cbc012806900f2269c11d919f21ae09447a441a9812a28044fd939f13e101be03781a9140a025450089fb0e3609ac13b89f4862302541ef8a2284f3216c4dd41a9832206a2135c5fd0bde4b74356869708da0c4419c82790c0202542f7872f0bee19c4037880b2af647847a6899503ae0fb48e3860f048219644f88c1d116e0afc0489043223a09ac86d43398bde17dc04a867100de202c0d483392af609e408f85551e8a036c27243398b3a168451d427983520254037957b0c0217bc3978a011ab6284c15f818f2d16257c4cd810727f906a613c92dd012a01bcabd89ff057e28fc0d486010bde1cbc405911d04f217f42fb86ad04da0c4448b948b23c109e65108095147e06a4521806f04ef55ec30085ef0e5e17f4355880b245101be0378277012a28fc0d480690c0217bc39781110bfa17dc13c86ad12ae13b48e1427980de09dc04a8a3f035201a403c86010bde1cbc2fe8a210d6602847a44277948601a434f807880df01a42fe85ef0d5a0e0c329809500de2004a0789a70709047e32c855480df01a42fe85ef0d5a0e0c3298079022201bc4ab833d098613b434f8095023e28dc13c89ea823f16842ab85b511b220c4af4811f13c101be03485fd0bde1ab41c1865300f2180401389a7070a0ce41f78b2b00de54bc3df8249058a0d0c13b8f2b040244ec16f84eb226e432c2dc907c867301a401285fd0bde1ab419c84ff0ca601a42fe85ef0d5a005c1c189a7070a02541f685f707b609dc0dc8fdd2542517c8e591f106fd0e1603480790bfa00947a591a104a208ec86c4377812a0fb451b837714450e0e3298385149a28ec04a8a4900d201e408885fd0bde1ab41c384eb266a2374480838312ae13b450a865927d625221c3c5fd0bde1ab41c3438580d201e42fe85ef0d5a0e141c3c0a125ba28921c2ca3b00d217f42f786ad012a292403c8111002e009c012801f057213ac99a88dd12020e0c4ab84ed142a19641c281872d76262a1c1c06900f217f42f786ad0c02025439794a51e92596c3ac8f0e86ef0284ab543718316254a17ec2fd22490cc61b9931d06e90be682a8110812b0cc417c94dd012a254494c819112b90cc617c94dd012a272c4a842f985f216b44cf82f90b5a04442df8331029a51bc4ba4331812a062c84f431182220fb41f885b306e10be604a818b13c902560348377062220742fe8601070e02543ca8c69058a1a4c33796b10b6613fa04ac06906ee0c4440e83f10bfa180430285f70bde1cfc3fd86ad058a0be41c189d307563b6c50c8331012a529480b8f6523a10e1e40e94dd06fe0ddc188881d00d204442df83ed0bfa17bc0a68bc912ea16cc359827725424e84634437788f60dda1c2c18d12b2254c4b085a5123d0e0e40e94dd06ff5534422894286ef01a42fe80250d2608ec1d1924c862301a42fe802506220ce611d8248866304442df814d12ea274c1d584b314310c4603485fd0bde1ab217ecbc1213a3c0213bc5fd004a08ec08d4249849209dc03c42fb82220fb41f895ba84f31534464418987a612b208dc279145201e208bc117168e31f41c38c74822f045c1c19508822f2dd41c28b6880f70de41bb8b5880f301ec03c818d29ba0c4408b814d264a0bf408d807907ca2a6c54b83ab15320d0c38d8a890f0e13ac0a5921305f62a3a03dd4dd00f2046c03d818d153501ee03c851d05fa153454c833100f6063c0c48a51029a2f549ff8a89151e0d8c7b943319792045a194c72b19c20bba17fc78f02a6170420183d906bd046e17f811b062301ec0c88078861f06cc637414b8a9a16741e0411b8662046c5de814b166a01e458b84a082370ca446b888b06220f9419c811b0652235c445831107ca2a649a68b2c82372a6418795890652235c445831107ca4d3408d8a848673215c54c432987ca01e499a84eb00f10c46187807902362a1cac48338861f01e42a6859d07ca0c3c61384eb0b6a235c4458328861f2a6439d80790a9a0f9427589b10621052e0a5830f00f216741f2928d11ae222c1bf927710fe304a1bfc3e5184e0ca69ea8c1082970c3c03c859d07ca4a3446b888b1532052c1944339830e2cba0a5c07907ca49dc0a59589031a2a1a194c07907ca304442b8b2d2b120634542430f861e01e42a6859d07ca4a3419488d8861f2ef403c859d07ca4a3446b830f165a0cc60c38078861f222c03c83e527aa24ca0a5c3e5248249dc597411b831a01e208bc62100f32a6408d82ff02be03ccac5807902360bfc54c815f01e62f2c9088915118a48dc38d830f151a045c1f284e9195e24fc9858c2f153614a42b696451889046e0af8079023601ec40e814b020e2a5a0a5c079023601ec40e814b2ce90c3e03c811b00f62a3440e854f0ab6157417e93a7152d0bee07993a48237046c03c414ba53201e208bc079022e01ec08dd29929ba5b2208bc0791532) (ReplayFast.packedGroup 6 0x79418b8a7f06462b723cac9a503811e4e607896f1b091dc690e861314a51da603280288ec739441298e1c83e33e4c0f88e231d1907c63cc879f1d1503960f880e48e8b042c08080288e6f040408580268e6b084c16441fb94ee07ea265c63b09951cb62ab87570eb2560ca3d47278ba61a4a174c2d505d11c7636893de8e330f0498d46e583da38f2069c0d3018e37020f8c0cd0dc90396b4180e503e11c5666c8db48e0b136c67b46f3a0161bcc0fb90048dff1fac66b4229806a08a22edc5bf2c3508a604883591052209c628926d23d2176c11446fb8922491a379c1fd2015063e530818f17510e261c484a28d932f4436488b50f2e248a088c547022247c2378c02f03491b9653b968301823bda369c62b0015149631586ac8557100c0ba429f8a5e141c29242178556085c376829e8d8743bc78a824721591ace0f39050848309045ea46ad84824a0a354c2410e590d0e12083428d4f09046bc42ff84820bfa09ec2410279044e1208a4080f3044c03c46a5a89a01e2034c06900f1051e12081468d43090444841c78482071a0e9c24103a51a66120913e8d27090491a46798482365a0d6c2410359059e12081668ce709045f2467184823b02334c24124f90e9e12083a68ca74ff403c4649acd201e2078c0f100f111e623c80788bc709042f1432f84820cba293c2410a4d19161208c208c8309047084639848239da2bac2410ae905a60b48078895709042554633848226ca310c2412541186e12089ae8c17090442e43f787ee01e2303c2412d45181612096b8813b090404e460184824d222fec241105d17de12095e68beb0904a8e45ef848254822e9c241224516ee12093f28b730904a97459d8482238a2bec241256d15e612092588acf090492b455fa47a01e22adc6a700f109c6138807884df09bc03c426d84da01e2118c23100f106be0d78078837309040dc42c584820b1211bc241046d0b1e12082c6847b090411e423b848208ea13dc27b00f115663548078836f06dc03c427384e601e2117c22f00f115560d0819b020e0ba2295c2e305c206f2292c3ed0a3711bc3bd451981360592289cd5f06ca33a2288c6410ce514362868eed048a3b5a286c25d04a2422a1e8c3d104ba09146df450b9cca38bc1288dd289f3374c79a8ed313ba3d121e8cdc104a238620f9d14f0eb246520decb23037a0f4430d82471fae143485741bd837a07cc4dc44e19886350c0d48f2722f209a48d544d3a35e42fc129917a890f21a424344cf895a4682265c68f07390c563a183ef0629005e00b94788993005c6d044b9802e1c5225ac0170971129600b90668943005c3e4449b802e285a24ac0171895121600b8b1a8907005c3c940f1802e03c223cc017237d11be00b920c8867005c80f440f802e19a2201c01726790fde00b96e481db005c07643f1802e4a22081c01702050fbe00b892087db005c3d143e5802e488a1f1c017279d0f7e00b93ae87b3005c60a43d7802e21221e0c0170e890ede00b8e7c8753005c90b439d802e181a014c01700510bee17d90bb1dd6098c8014325a4220c921ccc7d91a710e5673286dd1cb90e4e2d28906871b0b841ab428f88f20a3c13282691d690e2e3df8a3c87132ea415d8d54870f01a47598078870b09941348eb082bb005c2d9815c87070e4cb1a8b84839f0c340e581ce86ff005c34c431186221fac2be43778c8e30fa1b8c3651c850d0e00b88910d5a17fc34190e4867b57ac58642f987b601a417c8078867340041318ee686233cec67542f985f20bee17d824b19a90bee81582511d790abe157902b1d7a09a481f42af855e35bc8d042af84ca0aba17cc3db054a01a403c8eeb2006098c98042af84c63d2a147d03104c63ce212dc69f04b509de09981371b7109d660d8ddf19d509ae65581832ced096e3508b9a8353135c27184eb1a75047e84a8ee304ba42ca088c73f0e860eda082c78f2a4903ee0cf819b090a50ec03c409584ea096c03c4083802e075400c805d163501be2f49474804f005c0cf93e8804b098c7fe401f802e230c0af8105242d005eb0681a9002e1fb400b81a9012a28b200bc11100de00949d88017003e16b4abb80830bde17dc04a8671004e09ac13b806b01f63a1408f8a4884ef0094088806f0b5a55dc04a8555142503ee013826b09d201ac07d426b804a01bc9d8809512f6257a07dc027022201bc01293b1002e007c2d69577010617f42f78e7f1cca13bc3cf86ab1d15009e088806f004a4ec400b801f0b5a55dc04185ef0bee025433881a90c021cbc1f691e11d1a471c2148370804b009403785ef0bfa0bec355402580de025408885fd004a56bc278896d165649cc07d402583520efc04a880300de0abc30085ef0e5e044441a8027004a284c50a869d0aaa3c448cf836313c1009603782af03520efc04a8803004e1f3c7888025035202541f6826b06c61a7494a918707ea28da135c09513d64e7c4f340278bde01bc08888350352180404a872f144a0c445118a0d0cb246641b18f1113c5009603785c5012a005c0138025003e292451282bb2532262a0d4c06f02220fb42fe85ef0352281451d806900f2503c3598a25294a02841478f3309e20fd450a41a9835209ac13b806900f21a7c2fe85ef0d5a01bc157831100d201e41c280a10f323c7213bc06f00d217f42f786ad055e))) (q (ReplayFast.packedGroup 6 0x1ff4437901726aa06a2019c00700d20a3c08d87c910de186c431400780d20dc4270820d000e00e401987631c9100ce034837109c208341ed8007007200cc7148e1f04d236fa019c03300d2083410080e30c6e075c0e0806904a609446e640e39c2a383c1298e0880730f6c1b884e1000e08040eb806901c604c41298251037e3b3c0348f2b077e00e20dfc2510f3d04c6071800700d204c40cad14f04aa3c12098c00700d20dc407183db09c200cc10081d7026241b412a8ec4826304dc098806881c70f6c1b884e1000e00cc10081d7077e038c8519047215a04dc14a40e380d2001c1b880e3214e09a476c40e380d2001c1b883db09c200cc0eb813701c604c61168f2a81eb10a41ae80312a9d038e034800706e21384100904b04d23afa019c201041a083c0eb806909a600cc07186e32165038e1df80e3229a00e483540e380d20efc129916700724202019ce811cba094c713400789c20834107837100d2001c01988151cb900ce06a800709c2083c1b880331dc500e614680e28067001c270820f07b63ca42708033000e0bc4106820f06e20f6c146803881c7013c09b82f7065634140df4039a52216cc3b48f0d1e360cdc84b4033800e1384100820f06e201a4835904904a23b32003c4e1040208341b8806901c6001c7078e0904a236f2003c19501c6138410681d706e20f6c13b8e211b7e0bdc70f83bf000e0b9c1708e2d1c361d6419a88171021001e17b81311bde00e41958033000e03d213bc637032a038c270820d03ae0f6c034827704a2070672c82f7051a070442c8879077e0cac1968c5f0eb20b9c7314277832a038c270820d03ae0f6c31b83bf1b8e0bdc14681c110b221e4195832d04ee1d641738dd085372a8c0bf8b4a832b038c270820d06e201a41c68e4881c7035414d819505e20f6c071819506e23b62071c46d1e0e0a344ee8f09091e038c785429b832a1384100837100d2416c82282511d85065606a80690a4a0652116c04f077e00e20cac13705e211b4270820103ae0dc41ed822d1dba3b9c75f829b032a277442c8edf10f2123c0718526845b04dc270820103ae0f6c1df8477045a3b1414a8f14845b0bc4270820103ae0f6c1164477877e3b447968295809e00e60b682f7007108b603486d30cf604dc23684771d8e0cdc14a822d1d92123c36f8eca845b10a41ae8031112e22849368825045a00140384477826e11b41df8291032a277442c887901c6149c24784771e49149e1df8f2708ef0bdc19542f1ab5a0bc21c6ce1d04a2370a178c4e10402083410781d706e20f6c03482f1027e0b9c1c6847704a609a476c81371b7d11de23b9147026e396223bc52720b6453472490a3051a59fc23b91488a4f04dc8a28e1e871b14b41c687d1229d0e360348527071a04dc744452da2b204dc735438d80d20efc2938137071a38a41468e148a4f429c1288f0e871b04dc7408e150eb20bdc31b879485e3057c270820107b621dc1b883db071a01a417386af09c20804106837107b60b8417887fd0ff619c477f9087159633ac674871b2c96339a178c3db06e201a435785271e564a643cb82f11961149e1ed837100d2138410082e105ce1abc10687cf0a4e1ffc9488e7126961c0c77f852d210d149e270806906e20f6c10685268d5f17141b8819b07b601a469586af024652bc98b801709d64d2c27d8f39106a463a357c06902be0f6c1b8924d09c2083417085c50a4f4a449a5960e89c30b14034437190e61abc40983db00d20b14107820d02be21dc293929102be0b845e6886d013a174c302941909c2350c5b083710e2121b62d6886d118521de170830c8a4f066c29381b110e121ce437806890e347dc2a0840290df16cc9ff886da8de054411b486b8a6a15bcb5a4863898606a49019016908b5abc422485f8d12002a42ecd2b0371216e344864084cf099c034484b8dc64652424d14f03d241b23b4c38d288d14de29e85390a121da2032c5330a6e0192422d6dd104d21066fc82531c0920f68ca8e5f03fe453a41ccf39106b0944865482f82be4ffc01f83a8905320740af48278b6616da40ec62b008a06e240ace2704a2372a3f8ce751f9654aa371c6e31dc609a486746e384a6094479f4385870a4d72012c6e31ece00923f3cff71db2098c85147c98b5a16f4a3787c902351f6e7a3919d04c640ea3ecd03d1e92098c8cf47d1826e397a3e4c1650b220c0a3e3c25b02fe4d2a3dacda91b06098c6ca46bd8d7a2e9c0558b588f5b3a4c747824b1d2d1ea659b80688f4b02744de8302828f05941a781468ea71d4c7a18f0d0eae3d123a9cbd30eaa2f6a23fc8150ea611fa3d1c2451df10e161c28f0f04c6406a3cfc2531e1d14ee76c824b1d610b6629d82d9229a1d548a94303813a181c18182368eeb1a84af14267a5c22cda012c0251dc5082e1058266828b00840a28f008b530fbc96a8028865f02641974481a82a22bc240424d8b521dd2114c24d04510a7e611829e8d03093434043158bc20c5228dcc230a35052e3f5814a84f31fac13c416f8fa605ba3cbc33314890bc61788dfa83f7130c0fd40d3819a034a0b6c1e902d9132e0cf84ca835b06b4034423b847601a2345d43b04e516de1d4816488ff16dc23f46739ff6240a30dc67300d1072e0e5868a896b12d425043239846186a13dceb304f50c5e2c28bbe83cb) (q (ReplayFast.packedGroup 6 0x16442c585b30b2e19141738b23029a5834a6e8fbd09aa047c31987752caa39d4a02822d0176099c38d828319351356327800702be1ea49ff815300d2054408985910b1616cc2cb864507ba0b9c591814d29ba1494a02822d0eb209dc99944d39216113410e4293a126094477b427784ee091c370825d216d047e08f829286db268c970836c84cf39d4464941882831b0c0a08266826349d4098806909a613549ff87a889ab165c2c585910b0e0d4c32244d3800e09ea24fc5bf257d11de9588a58883b130c24c8862804b183c01243e5831a064453941e9a94607d40f443e38b0616cc6a143db83222eca1ebce4f287a37f21dfc4df0e0909567a0825521a1063e0c78b7c87370534953848480171ff4005416187520582189c8b106250816102851084bf097c130825d2341097e7a5825f1e450e4668b81871706498c4aa4025885218dc0128660871b0dccac3837484e709cc45f827a8713203456e43859066137451343718336067c04a424d849a3bda14ad6af104d05de0bb8294847b17ac11e424f849e2104132824b1c510be68b882691e25038e071936083d740e47f981eb1c0d0bde75e80c31ec507a60f481ff1bed065617b819504aa09a485141959db2094c0ca42f7a14e3c3c128914e804b23b444c80a106b9002e17b800b0bd60be4012811b07ce002c03481b305890ce616c832b04a64104869875721a90be6ae3823900d10096ae380690bee002c30f862b0f525144034891d2d4e0f9c0da84ef004a0be2005c00b184656f4301891d267d0cb674a8e97048a3a4a005c00b07cd0cae194966122de1d548b34329865247943ac91da86531d6c3ab91d880170ca48ff832b00d2002c4d6432b865601a408d800b80161ab43c687c486530ca43d4811b0657571c03485d30d310ca619487c50b2e230a194c0690c424e64a2885ad0baa230c42e8d2b14d60ea410080648647084c3be431b9c6a1acc86f40ed876203b40af42f78a6a4e62178d2f10ec10ba618d85508243164422683a881e315cc3a1832902425544b4d82d505d2214410180410cf2015c078409f8b22163404f853685bf189419142dd85ba35fc6c1825f1af50b7616e8d491b3d0b7612e82691b490b4e04f802884c716342c08496804b009405d82630e464b24346875b26bd098e05d80e30eb64b243d6825104c5038e07182510fcd047e08f8251048e43d2131c2631ea5075601286dd03a905de5e3824704ba42ba0a0c17702810a6e295868a852b2f1c1228ede851b0a3477342939dc61e8c78d428d9dfa091478f427784ee091478d86e11e3d09de77386e11dc5099e36181771de5096e3fc825b20861d6c81b425b8eb21d5c81c424da1e6098c8044241a162251c87941d591f20ce4128824b1d750706003800c837f30241b28bea836b0f7400383e082ef09741228edc8263001c345410383fe135207ec0692c3a2cda031c25b2696060c338403981fa2d4c0558ba080673dfc7be86df1ef5001e03482c5006600e435380070ada0b4c00f4007806600e413387ff0ffa001c1ed87cf00c601a459b85ab0eea1a843538697058a0a94436924d02be4ffc0a88853004a03cc081821b021e127c41792cb0ba205dc0da84c3187e1cc4098829b0cb22ab40bf8b5482630a4c09881c1037e1afcacb93ec83830d941118d53218506fe678865919bd04c609881bf071e57ea0dfcbbb06ca2dd2098c39107362dc45b6958b16e5040e0348b3727fe05440af86a7058a07243a24063806600e413380690ffe1dd43508669166e1ff4162800707b61d3c436924d11024ffc0a782df0b22040c10d81d500c601840079231083a173450e4103849a182c1754039826200e40198069058a001c1ed886f249a4ffc0a885b310a6165c08186a70d42211413b9419045a177c5b09587187e13b40df410380d200e443785b310a60f6c926813100660b143e786a7108a39d4a0c822d2bd224b449588df1202040c2758294820701a435385b327fe05440af886f000e0a943e7866f0ff615bc012810309861b7c0df88f8820716cc34b949726ae4cd4380848f1922369c0814131807200cc34b8069058a0f6c15287cf02620704353924d02be4ffc0a896eb051a0b743fd82411cea50642d095e9125a24ac46f890102324a343808aed0d7e2a8a16ec06929ba0a5673a9419280a57a42ab892d11be52d2146c3db006601a435380392dd64ffc0a88131249a001c16282770ff61dd401294dd0fe25064a0285df0cb20a6c1c78b8a84ef057c92688011632177c116824187ae15cc169422daa5639d2091c123002e0f920e0c4c3007200cc0af88810b66125c31480472c1a10320dfc6a10d0630fc2318638826301a4437803881c714ec78240398f5200ce03482c5000e0f6c15287cf070a046c04e8033098600e43e4886f02be13ec27f8d43082618142be946f179a17ac34885b110d650bc098845b0cde229c400824101c6501473a87c70fb21c6c251872d071104c604c819f00fa21c496540f98f9a4e8c30340e389fe350cb6e8a0a807301a4003811b0ba61a3c01982c507b61f24437815f179a13fc01c86cb10021d0417280f8807301a4003811b0d1e00cc3e4886f09fe0f6c2e98bcd02be16ec2a0819f070a0b143fd94dd280a1f1c16e82e50fb20f8c3ac8d9a806701a4003811b013a0a3c01985b9038e) (ReplayFast.packedGroup 6 0x3a2c1d1813505ce3f9207ac0690f5218ac236885f0a163bac86490ab209a03a41ae804f004a225c07a88690642071207fc251044613e2077cf3504a24322074d0d504a23d1204dc14d045902562628461082214042d183f508fd0216a6e81e480a308e430382372be2026c51a402d8f7e009e0318802803f00d499440038006007c87b4003804e397c0288fa300064674016901d07d6083408d4003800600b68c780dd1e39000e78e800301b643da00fc0db1e39000e04a8003041a3c742888041005a066c6d48dab02be0b9c8cf80c31f46327c02995fd0ae2114421f801f027607cc2a484cf26f60c12016c02d1f4601460618f1c805b075c0168e5f00a2078c87b4051805a397c028888309c1014641e802d9e3a00b406e918e805b075c0018da91b5600b447581cb2a0900b600181d700a60104042845110924652001d02700a2000c0eb802d1cbe149c13d402d83ee07bc0ee802c8007000c13d40e7a53202ea001c003012b397c013c0d51e39000e35b84f700061cd48ca40038d6e13dc8d191a1058e409c3088051229e1adc27b80530006069c423886910ce0b24103906d090e089c85a917d141619d40b880272b263f7a013c09900a636a46d5803f004e03a4077912905ea5a14167919f066631542e5880b0ede1d9c13b400380a2409c8a7800303da07d40ed802da1ee4654441906c8007057c8a780510c3a397c02990270d6e00fc2959195034a211c001809509ee084c04280e7089600b2001c61d1cbe00fc028805319f6009c83680e901de44a417a80ff21ee0a1c42a80031856177207fc053007e009c10980ff0101069629591950c3a397c01f805100a621a40e18cfb004e41b401f914f00a20694172912901fe3394afe821321ed070e936886900a21adc85a809509ee220c109906d01ce070a0d2c0531ace0692295c6df231d000e8138003006a3c720d2c027023500be0178487108e069227bc0070a22468410991a3232901467d18f1d09ee09ec02882130a4d014613d9027232a01440eb81f70a4e397a028cf1d09ee09ec02882070a4f0b24288c0070b5e133a028d027232a184478e803500a113de0608e5e89eb107c28b44e1a0da079c8a7405180a241b20fec0631015078e0f181fd20da2ff48ca44dd84460aa484685f721ed0936126947e84af018c1f3424d849a095c12e8eb4849740cc8c9824b2199135619c832b0eb6094c82044cd9a2a0634a6e8adc8993284468644c791e6280c57284c70f1a1e2c21992ff02161324073827a898f0b1c26688f315ca1cfc3e285bb002209ec26488f3099a0474572873f0f8a1c9c1a58c3d0d1e131a266c2c7049104c625683610261132693c81b8898f23cc5018432879706241e542658f6a09941348d74894f25544678d16894b161c2c881530605127e02396d489271084240d0d904d23baa210c25104a63d2a0f4c1e908410f5e37983d68843528c2108d991bf910860fb87f487bb10a486a43bd892659221d1ce8b238a476c7a59089065200920ffc1ff23b50e8623680f486e343ac47b90f0823b04744794215936e1bdc10a42b7856e477c8ed86db22250d462e185c107710d3e43096cc865b1a3c26442ed87be4c4215bc9c922321b54376911a850743cc6a090f884ef127c05c425f8c4e217a0eac1d505f5095636e86e90fb5051612f8144847718fc41c826904a63b8210ec20f0eed085e37486d704a9080e75e80d51c0d047608e8ae4835b3a6406d8f8482631fdc943411d8f9e479c88f40638262001c13d81ad00d2018c33c85eb04ee08eca6e949080c708747f581ad043a080c00383dd04ee04c4034811d0ba61814031813902f305e42668ea704d2131a0bcc4f5094d018e0348277023a08dc04d8165043a4c9443789a3026221b430285d329ba08b4031841d07c6463a08ec277000e0f7410e81ad00820d2c1768101074601a404e85f502620dc4437886d023a16ec01492cb00ee016426084f7042d04760d6821d008209dc00383dd29ba0d3c0d9946f1222166c034886d10de0d2c17680f3264a04c41d083a506a20e8c10185f506e60dc43e7823517d2018c61e851b073a152c2b7864d0d6e071c261811d050652d446b88dd11162404b40953102f20aa40c18b5885070cb415b85010506351c6608b97191a1cec49782a916ba108488242b79752356415b8c9a865b2e2c6458d33056f490415482b6850712041fa857b04ba441208ec0632a2604746988d451aae0aa41fa9104823b04742da942b11b21cec9088cbd19865054665421d800e04c413d41ad8262001c13d8007019e01a413b809d035a001c1ee813106e202642dc860507460e949ce96a10176282c2df841b184a1e942e588010ed61dcc25241ad835a001c1ee821d04ee001c03485ef0746033c04c939d047617ac0dc41ad84ee01a4437827700d221b4003827707ba0a0c0d6832d10c6147c05f432d800e09dc1ee828300d202740d68d42850701a430283a10b3909de0038249026301a43d493ff0b22162c2d981530b2e1914003815f02a2044c1738b23029a583409887ff00164b8429287752b0a047c13b80bb04ce1e4c964871b0eb232448744267865a3ddc1288f828263001c3d493ff02a601a40a8811307ba34ac07d88271052053409882670ff60ef43a192b284cf001c0af87a927fe054c03481510226))))) (q (q (q (ReplayFast.packedGroup 6 0x384c0368d0700d22dfc2568d170f3a1f3c28e84c902be001c38b80f3020e32b456d8cf71b1e573c056406d800e00c43f587f700da5bac5c1406d8fee1fac0b5801280d35bac0184065800e019457287cf02be001c39f82e70a2e09ec2b793bf0591019692e803080c743c41d8832d033100c600380310986018c15a88f315ca280c3e780390312019426f96388073001c57288f30e7e1f3c3bc40318312001c4798391000e1fac3e78ae511e6018c72b873f14061df418080311232103c91f874d007246d436b91b680cb1cac39483df1232164c25a4063800e23cc2b782b5095a0f4c2b983bf0aca01943e7840900c601a48da869d094d01a6003874d25f22712032c00715ca23cc39f87cf2db24df2031c0072d8a23ca01cc0070f9e2b944798a0309f613fc01c840f123100e60038ae511e61cfc50187cf007100c600387cf15ca23cc35b873f14061474264803100731b1436383d90ef100c600387eb19060acc3e78ae511e6395c256879b0e7e0ad427d8d0722121b241648cf7064620fa012c0070ec1004e0039510801748ac08d400780c606d401280390016004cb76800700d204e4157834f02fe5374220400b80720094032806905ae002c9cc856b0ad215b407487b3006201ac2d68707049d019603493990b5a051c0da4039804a01a401c806504be17dc1758353118501963d480690d42002c8ff802500ca1a0c0ea95692bc5019635086410d96075201cc1b50272001c3d4802500d2489443782fa800f001c07e8012800f095c032806900e202740cf806d0382001c009847b004a5bb40a985b3055e35dc1328163093a04f41d385fd041608d43c880390866481428b4071804a046a036c065000e0094034807100da1992038c065000e004c23d802500d20abc08d822b00e219bc12a8d9a80e3405c27f828e80db15bcb629017051d019603482c504ad0096031802500d20b141f340398f2600e43ea86bc806301b43eb4025836a04e40318257004a057c01882e7043a4892018c025036206cc12b820d00c6003493a801328de026c488822100e100960da8257040208341078c250272018c0eb80690b7a50b40d8836d00ca16ac95e91ff2ad2038c3d286cf004a182c01887b301d201ac07783951cc103a607487e5073103be07786dd1aa61e6474140ef9c5609446e740e9911e34d2018c1b504ae0194ab4806900c650b40eb820f041a080409c836d184a16f42d587a5036247fc07186cf004a182c95e846d0a1603a4038803101de094407f82e10ea6026c0d38cdc81d345548f982d9026e2ab2032c25700c650b41b68201041a083c0eb80690f5201944368025832a070c10b884b0eb60092032c7a904ae06d409c820f00c601a403281c701d1019612b81b50272018c0d88201041a066c93593990b9201942db413980160e94009413584a24262092cf4b1f9a030474540258dd21b7474391c11e8e009484240e9838608ec37786f51095038e2d5948109de118c2b08b3280e301a403882c481370c5ca3740318402075c003806900e2088412884210a1603bc0748ed31e263aac3d4804f026a0e82009c0130062095c00392e3001a4a44612857f0c561ea42d9809b00d1014636989c70d0a1a1c58f8c250b3100c6018868b00261ea4034860d0ae900c600987a90b6601a401885190ae900c6003803105f601a2018c0070062004c03484ad0afe1ea42d994dd00a22534612809b8136178a028d4dd00d212b49128909045900c600987a900620144a6e85b310a609aa028d4dd000e2424256822d00d100c62568069037e00c41b28311095a001c0348d0b038a537419e831d01c500c6a6e84ad000e0f84034833d19d606fc1168069177a04e46678223063a1f9a009c1b50062537400981d1006212b4a6e8069075608b2018c06900a201a4003857f03860abc1108c25024a06cc106820f036200340188302824b070c2e986050ace0abc2bc841d027e049479e413f87c60a2a018c9110061014603181448027095c0348051039604fc009800700d2057c2f782e70439004e034813f00a2072c03485d3000e06d4157886f0382004c34983110ce20d943ed86bf1ac504fe08d806900a2072c12b800703a60034948833d027e0b9c17082df0eed072e6af85130d3e000a0bcc215056d01463a8817902360e1c003857f00d208e42fd82af00a2489435493e682f31d4403481e3036206cc0e585d30c0a05e4003857f184a083c006805106061d4c48883e304d21074194916282f301a40e586050ba61d440318145042a460410281788397095c0f1875100d2001c107800d03da59840e582e303de1ba4ad4827483df459c12990a483db078c106929100d2001c006820f03de07b419c41ef83c601a4003800d041e1d6c3ac81ef0656094c86d41ef83c608349488007001a07b61738069027e0cf20f1c069058a01a42f7824883971354b3041c5999e0d9465840518ace01420e1c49317f1069e21480e8834b119caeb417188c659e209dc37306ae0dd207ac2d106d100c6034803110261202018c06905f200c45f1826903fe3a2a018c03100d101c603481d7041e080407a82f9006304ec0b882691d1647148ed9089074600c4214804f05ce01c47f2881f26060b8c8a041719e6a3d2c7a28dd31da618542148031009e208209dc069027609a409b8dd28277) (ReplayFast.packedGroup 6 0x3ec04288272dd6006a042c62b02be0b9c2a1813b010a041c044853f297a1a14577822724de47c4012413b82be041c04496df0049006ea6e854302760f240af8c25019e017400d82e1256a06b613d881b0d15006e04280890062033c02e801b02be15fc08782e10d160d540d6822703b20e320d6c68b011200c4067805b00be017439f8aef223e152492f87730ade171c80b82648277033c02e8bcd035902264618591047a054c2d685bd0b2e09cc46181530b22537494c85bd01f6057c69582e10752022409d8543019e203c02f805b0692152419681ad8c960c3419e4089a9ba06b42b48088835b16b42e888c30b2216f407d8d2b07521134029805702be054c17094dd25320224278832d07920c341ab833d035904ee0af8d2b118603ec1d4815305c21644a6e92990b7a150c067805f00b601741a4813b0a910d262b5834903c904ee196813b0c9508f60a9815102be044c695881d037208f412443918e7e089a111c3c104450dee12b869d04a50c5e1c88317031629f2132c0e305de0c5c132832506f63ba49a0413b85c20c3409d41e382fe078a1f0c42901c50f4e92a80e2877f09ecb02868a80ef01dc07143bba40e308a1dcc23f02350ed62848494875b104c07141678d3e059a1d5c56901c50e9e94280e2874b4a646b680ba806f170401b8dad0ab607f41e081950a910e8e39f86c50d8e0e861ec84b8873305fc0f94007800e13321a8c00706a104ee003813a810b001c0424395800e11da189c00706250e4600383e4871b001c6c9418f800e063a1c4c00717ad0e1e003838c870b001c1c44383800e1f720f2c00703c90e0600387148223001c088437d800e0e0a198c0070661045e003811686f7001c4944375800e11aa1b6c0070c850d7600386b086b7001c34a4193800e064a14cc00705310a9e00382a6850b001c1424357800e4d1a0e6c00703990d4e00387e0869f001c1be4343800e31ea1a0c00721cd0cf600383748673001c4f6432d800e270a195c007154d0ca600389c0864f001c4024323800e546a190c007298d0c7600389f6862f001c5f94311800e2822182c007140d0c0600389b485f7001c4fe42c9800e0b22163c007058d0be6003894e85e3001c65c42ef800e2fba174c00716f10b8e0038d0085bf001c4f942d9800e33fa16bc00718fd0b460038ad6859f001c5bd42b7800e341a15ac0071a250abe0038ad8851f001c686428b800e3422143c0071a2d09de0038d1084eb001c68d426b800e340a134c007163909960038bf084bf001c5fb4257800e2b5212ac00715b9094e0038ade84a3001c56d424f800e2ad211dc00715c108e60038a72846b001c563422b800e335a113c007100d088e0038808843b001c68f4217800e0ee210ac007190d082e0038c80840b001c6414201800e31aa0ffc007154107ce0038b8083df001c5bf41ed800e2df20f1c00716d107560038b4883a7001c5c141d1800e2e120e5c00714b1071e00383ba838b001c1da41c1800e34720dfc0071a2906d60038c888367001c68c41b1800e32d20d3cf91018e44320cac56f1f89062600384a682e3001c99b416b86c600320b3c3670005055e22c80e2828b001c40582fd028a271c594407f80fe038a0a3d15b033104fe97080e2827b05641d682d506b504e62318131a686038a08ece5b1cce0cd472240ff895a462a078c4e91a9d03be124853f0d15038e07780f12532038a07ec69d000503be077818501fd03c60c880ef800e03bc071818d29ba2b4a077c00725322ddca6e817f15a503a608380f081c7001c67b813901c6336c07680e319b603a435a8cba81d3001c6998cf7070234c40038d3301d203bc69780fd19ed03a600380ef1a5e038c66d8cf71a6204f45c596e102124c5c65d83411a5a0dcc07440ef800e33dc08e8b8b01de498c57340ef800e04fa071c00719ee04e400380ef1a66038ca6e82f081c7001c698833319ee04c4084926301c634ba09fc18b19ed04f6003811d19ed03be003813101de34bc67b9263027103be003813119ee03bc09cc185171503be0038cf706f61eac199810901de34c2098c00719ee062c573411da9ba58ea07fd4dd113503f65738327029a15449928d2c81df34b46998cdb06c64192074c2e91a65038e66d8cbb0fd234b2056d6971c6901c6003838480db001ca6e8a6f03162f7a034c17108be5992032d4dd155d00e6032862f00722172032c68b04be09ea01cc00705ce18bc2bf82e3036200e403282490c02149440588070f1a1d9c3b6876f15de01a400388070b66001c12486a1184a03ec2f1806d076a4acc0b0406d87664c8c0ab84d3005101a6612831705fd01962bf82e702cd00e6317803105fa217c0a24031800e23cc00387cf00720194018872b0c3e131a018c00700ca00e45728a03006212b43e78343098e1ca4038813100d20d9403640718b6617040a9878f078e3094241406d800e1bfa034c0312dd6004a032c00700722b9439f80310f9e0194395834324ba057c9c0851680cb1f3c3bb4039800e01a40328ae50f9e00e497f856f0eee246417781af24cd01a600380650f9e2b943bb80390ade159424f811d140600c42d993ff2dd651bc92e85970ab615641e3839d000e1d1c1da4065800e2b9401887cf133206240038ae5006201942ad8a0300d21b1c1ec4069800e00c4032855b0d9a)) (q (ReplayFast.packedGroup 6 0x214ad2433f824e5bac3458249166e0582093d1f1024e1cdca5740ef823a03bc130833700790a4624b840505210cd6141918d0dc2464217cc2f90322256a18dc5530f0e4b920f4cc230eda07a216bc2d50435021604281fc85230b5406d41dda192400c717904d03ba22da114c1a1033e58f40f1833f04520cdc19a90a0845306840cf963d03c638cc19f4211a2e245ac36a9174840f0ed401441fb875615841ff41439f763edc36a8fb881bf0c6c1d780da81b312cc20240d18d6a078a066c5cf075601ac3d340c780fe050a019c2bf05660b5a017c0d1098600bc06384e3019a3a8406f8f8f05920b1c10681d704263d847e186eb0c223f24340826d0065033601780c70dce1b6436f80cd1f823e34069c2130591033636f86e7098613a401780c709c6033416480dd1d2903360eb80cd1f160df410883871f0e1a2c7aa885f116d03360eb82c7040e0834136821300663d7474e82291edd00be26180d9019a039404382c9058e1b6436f81d71d3e3a741368271041200f4747802f1d21031e22286d90dbe07ec06380d31b9a372c16482c704da09c410481d7088236ec2ec8dbc83f71b7c36c81fb09c6376c6db8de91bce0b24163826d04e208240eb84411baa375c114c291045111166e780c71bd5110e16b8363192d11066df80c71bb110fe0f180ef1c8a35ac19d859922423892032c08700d609941b18aff0d820192132c2d10d8207fa130c26504c110f60f28339052510ee1ff84378636038a1f4c3e903c510ce7e581e286070c8422680e284cf16b41d585d084571d0c8fc839e83d7362c6c4830304cd078e0f5818b045607ac94c81e2845707ac0c6822a874f0a9c1d3442b86924992213c3ab054e1742212c74b0b8216a2207c463081d10862d2938683d753740f54235934631bc48741eb83d608d494c822a846b064411a441f875a0faa115c22b29ba233220ec31905aa48ba20bc1af061e0efa20ac2d508270c64208c3ad01c5103e1d684ba812b153c04a41218b160482206cfb102ad07860f082508817042c41341f783ee208a204ccf91e45101e112871c81c3161407042ed833e0bb20d2c5b303490f461e8806c86630cc403d43898b1612921b8c22506e10e0615f838886a30d441c04405883e13f2200c41f080d0ffe20f840c87fb107c33b40e388ba038a1f5c45501c50f9e22b80e287cb13b407143e3888a038a1f0c44701c50f7e1fe80e287b7100407143d78892038a1eac43b01c50f2621b80e280fb01f407143af8cce038a1d0c3ff01c50e3620280e2870f19b4071437f88a6038a1bec44b01c50d9e22880e286af110c0714355889e038a03ac07501c50d262b180e28643105c071431b882a038a18cc56f01c50c5e3cc8318853b1f7c2054083833a020a13fc0311a6d07ae13f823480f3044c03c41df83d60a740fb81de85eb4bd407142e78ca21aec37e4175802e05d216ac66f01c50b2e0d7827a801730fc00542a789e6038a149cf2f2cd63eba132c2651b8e031c6f04265819a036474c42619f523c9c0608e6684bb17043a48548848b1dfc0af424184820a4c12e82451dc103d622c80e304c2099407a8e3a84cb10942158e3884c3116407191071c7a109c881418f831e0c8423842598eda086a039c0730529091e8e68429237105f629e817c847b034406e8ea284733cc46e48f3708b20f820e7c3af0bc21d2c112958f05aa31240fe868f039e45741d087ca83f313c407141e5870e01ea0f0cb0d06c62b2a0e6c013030a0f6a0dbc1cd036d07662b880e2839b0d841b38cea836f0a1c1b2822a822f264c7df410387ae040c80586e51c0501ee03d837d022d01ee3b2807b022d062652580e28113170404441739bda3ed42148fc682c306bc00d413b8e8a058209bc881092d03d68808429220d01b6163806c81df11f472d40e18b1e16242cb85e281b7116c07140ad867a07140a040898f1e054c37d406d80da038421e406d9c6a37140368259048e000c6ff89c71c3d01b671a82611b89009609d827a8037057c00d803f020e57f40af8107011201b4012409b87be1302036c15f020e006c01f80fb2922121200dc5430112057c08380250036076413d401b80da026c067815f01f6006c39b82a70462041c8f3813d03ca05349ff8c2501120b9c0db846f05960992036c06d029a4ffc06780ad02bd006e0af80cf069205349ff801b015b017447587370be603ba00dc08902be041c00d831701aa2c8200dc3490112057c083801b23ce02b471a8e0b01360d2c09e83cd1c62073417a818d049d01b603680ac8137057c34582e1013502b60af8107019e05cc35282e105ce022406d8e351c16390471883cd05ea1c2407a833b1c3209bc71f80ad0311036e0af813703c2036c6de4137820e0c5a036c15f026e041c03681f907aa08e20f3c1c5065a126a0b9c60504922074345406d80ce033c036823d0c0a4ffc59b824880db057c03380cf0d4a0b841a4815f00ce041c09b810b0202006c1b980cf014a022407d96eb02e6005c03683cd047207fc12b82d103ce343a036c03121fa414418d90dd06260bd4036434982be041c044802484cb13fc0af810b021e220450e90170a3e4c7a0ecc01b019e1a2c40d834b2c3a0bac09dc627077d021657782268037006c12480850d15006e0af810b019e03ec04c873706fe006a042c15f0216) (q (ReplayFast.packedGroup 6 0xfc02b80ad05c2079c18641cd871e0de40ff4165880205920e3c15304e503362d98249013a0e2424e89cd019905f6021815d83f617420a1d0eb03c504fe31d8c3e81e301bc7ea863b099630fc0784135826a0a3207bc24d138e0902078c4350235033699283fe815308bc0f1409987b6055a048ca7b0c761edc3e08229076d021e018831903b2501473a8473031d01ee0188e750636063a019c13f25325374236804f09d201ec05296650ee200cc03580871c7638046e482c9006a023c0eb96010145021e09f94dd00863954027929900f60294b328087037616cc04886292c55024600e804302fa0ffa043c03329ba1dc427485b32d524b2407e80cd01e2034c886407b827e13a494c94dd009e10d4043809100f6249c50783ff0176010c02380f71f3d024600e819d004600540cf80b51caa3dec74d8f5b1f763db47ff8de4810f18a431183a5028501ee09f84e9253216f402781bb00be02a487081fa80bf16ccb32932f08c614e402f8419016a0e7404c8151034a0574389878b0122078c03d8086837716cc2ad81ba81534a6405d804f027e13a47cf94dd0152010c02380f79bca588c03281e281534a6405d84e91f3e3634a6e85bd07fe0ed40498de500ca4e2c0f14093889a3952019c2b300660afc05440918b320fc43dc8216810f44b48bc833b217900f6043803d038e03dc04980911d35071e7b680c11d9506a6b1181e282fb0ed439e41659e5e46cc737907b205e3ffc86240a981520752086c07b042e111a07ec7930fca1f4c964891d0d79013e08680610b5a013c1ab8c64809f018494c80fd009e043403085ad29ba07e4153843502ca02ec096817902fe184c1bd82651f9105e60ea82e913120b3a07ec10d00c20a9c0d4404f821a018415381a9009d03561b180fc809f043403094dd03f20a9c1f183e1086a4a6406a8179009e062c3b8404f81760afc0c5818514be294cad886c1117a3f0c6f58f611f4a21940fb83c3009e0a8a0bcc5ad02cb0a0408d40d583160f3a04dc6110d010186b06810d02f201841f2845280c313ec24680610b160592030c17909f61234086845101aa018421a809b02360f8c1f0835702ca00c42cb8153131e05f4201417982f251bc0bc843508a217ac144811a82f304341d084fb086a114413d82c90236018406a83e307920f841ab85830b0a07342608a3d02f2198c0e38331067a48bc0fe41c78586046c0cf8031074607f40e34179886a114408d806101aa00c408683e307920f841ab8179069607c20e6c10d01aa0f8c1f08435013202d402e821a838f040c0e6409b80620f8c1f0835708960f940be80bb0889018604d8c2500c1026e0af843508a2046c118825901aa1a4434781e5021a0f843bf83e50176198a030c43508a218b408d809b00c208fc008815127fe243a030c70f0e161c3421a845104f60b2406a810d07920f841ab8837038e170412280610a91026e21a84510c5a046c0cf827b0592035408683e307920f841ce825d013608cc01896bd00f6089c149409b833e0f0415591212d7a08fc04d815127fe13ea155d3a305da086a12ec43508a209ec164811b01aa04341e483e106ae071c12c824504ba0d2c0304259838e035421a845104f60b24122832b0b8204341f183c907c20d5c0e28c250a920c2410d4245886a114408d819f0c5a00c408683e307920f841ab82332242101c008809912221114212423382a64ffc12241c7886a1144316811b033e09ec16480d5021a0f8c1ab8217038e08bc1a5822725ae1cbc385864925661d12030c11b045e067c0fe825900c21d1432441f1886a0baa0bec1fd0466089a0bcc32d0f7e40642228df10bb5035606a96eb09f5035608683e501aa114a0bacf631c0e030475e410383e21024060831e81ab053408685f1071a035429e850902e903560be810d071a18b430483e1001a1144081803107c60f241ab843502f226841558a3d21d6080c06a82f3031606440f040d583e2035420442ab886a04341ab83e107920f8c228817d071a05e42f8814d23760aaa0bcc5f10966005c0588179092a0b24187821b06160c1c0939322861f17c424a85ed0bd617a44a6874f21e20ee20bec10d07ca11441e48357086a114c2f8838d03fa05f4187839109290c3e8dd827b07160b24093830e82fb17c4284858d002e05f41c584c088a750bc0af4451891e06a60d4815e889f1a0cb60410383ae04341f183e1086a0b24081444b8a0650bc61444018b2e054c0a68338821b043431e848f091a587420044459b0e35cc0608d90880310d408d815f008e100408783fe880317ac144d0c1047d04362228629091e0a24086840088933d147e380c11d09111622284f502bd111e7368f2d01823eb21adcd530fda0d6a222c4351ce2046c2d690c128de438411f85eb07fd101e0cf86d1080e08fc0e285eb09410cd621a827a85070cd414186f90dce465a096c12d067d0b4e1d482d2884b17040e288f5073e10949bb83b72471110611386cf02f10ec61d881e2887b1dec1c88776886b06bc1648160886310c42908434880702ec21e422388de088a1dac46f0782009a19fc25302fe074a0d4c10f2b7d04a601f8120824f049c8f8810b0252483c201819b023617fc2f888ca82534a64018833f024e5bac8f88129035213ec16482c723ce49340f181af02365704af98c3f2926) (ReplayFast.packedGroup 6 0x2d6a025c04b0592006a025c1d7009600aca6e929909de0a9c2de85b30022013c26180bb011246f44b58a8b023609ec2c68221054a315419980ab01fa022c4438c51017237547ab8f591ebe01ac3cd84230dae0cfc5578aff078a0a8205cc6f12c8637a2045c08b00060dbc3f6836881171ba436b80b91f4a022c7d040b98f360dba055c0110096022401584ef253202ac05d81d729ba0a9c2368175024a590c427882b01721dc40358dd3006a032a05cc011009e02240af802b09de4a6402580ab01760b0c13d85b3151625ac08d85bd237a163462a833303ae05d40929643109a1c7c1b7810305ca0a9c7518173006a082405c4089802200ac2779299009602ac05d81d729ba013c236808902ea035c161826d2c3a078c0538ea31f6a027e0cb8f808113004401584ef2532012c05580bb03ae013c23680fd019a09b4067969102160224367835b1ec23dfc75081971f650226008826d0ab6156401584ef020a022438c8377013d033ea6e80cf123a0142067c6cf06b60432066c02b09de4a6405d80ce815700ac94c84ef0b7a16cc008804f0b9a4ffc92e90c10b2215642ad80ab016e12a400e83b4815716cc015946f03c60044027925d0d2e1f3c0eb804b29ba4a6427782a7098611b406782c3054a09b405380ab019a03640358de31bb237540cb8db681b32bfc1b182d0819b1b04ada84d0815711b422180ab0aba01ac4528dd91baa01746db40ab83fe0d8c55740a78ee21e4c1b180a702fe0752053c0ab014e0b3a05cc02b09de4a6405d804b29ba0a9c008846d02ea049430b8847109e21a4433882b01721dc40358dd30197023c05140b99f363a8c7ba8f950012028a02bd49f078e01c2025c011009e012a015c011009e00ac025d25d04e20582015c011010a046c2ad85590096057c02b802b07ca00c4b7593ff017602e41aa803f02420ed417b40b980560f9402580850d1600442d990c1023612240af80570062013c10181fd06321d141908291059102162d98011009e032a025c5b30022013c92e946f218254d40d1868b009616cca3781e30022013c92e855b0ab2479c9ff815f00ae00ac1f2846d0592075c45b80b903fa088c0428319001604a406f404badd616cc860946f034600ac1f282c9012e0714025832100ee0e7a065d25d28de4304a9a40b98062469c07f83372191025eb7580ba8097004402b802b0b66013c3a2813b00fa012a02bd4dd00560f94008804f08da00740d085f9033a008c00a819b033e046cb06805706aa0d9c04081d7187e02e40658227020a078c0668097116e03643608a2b03220c7206cd0c722660cec8c44097812e0a5c809833b200103361808191137d032e00e83e5004602e440c803104521df496b854706521cfc0b840578336067c0ce81a129ba00ac0188011009e11b402b80cb001a07740ef961d03c6319c19d88b72269032e0cd819d03fa0b5c0f4894480af015c0fe876d1845015e015819b033e046c0ce83e500620044027846d001a0774065810503c604fc02b40cb806200342ff92bb00ae01d6b0e81e280af06740d08c67067641647238f031ffe450a01cc0750aaa0a52015d4dd0056327400885b3009e1014231849d0ab6156434b803109865bac9ff946f02be43040a4803f1caa007420d805300ae130435b80cb044e07f411187bf0d8e0c54090833d0ee61dbc0d7821f05d60a94166870111f6241443e88df008a078c3c380390689032e01584050b6651bc00893ff0b22479c64e85bf019606bc13940cb8056057c01f8e5500a61014231841b09821adc2d9946f00225bac027849d0d2e00c426182a50e02241446f8045007229b202ec6570d0100e60f1803106c6139c066402b8b660044027840508c6127434b80312dd651bc0af81e30072003402e80cf019609c4136804502ea0d8c015864f021e063c2d284e5019b07bc0bf81e080bb00e42d9946f00224ffc86091e72dd6013c2028463093a00c425980cd01b209c41368331016a01740b240d9a3ce07946d940cd8966479ca378338807300449ff85910b6643048f3946f2dd6013c2028463093a16fc0fe803901b212c404280cd003606bc0d640cd84e2071416480b5039208ac3b9821a807316cc20281fd28de057c8f396eb019e00e43318085095e0b2419e839f0776102a01cc5b30022013c2028463093a033c13681fd044e51bc9ff814f2dd61efcaee8c3121c20b4c2a28fd9038900ae23684490056195c32e8681007102b61b2804480a3014419f87f3280501463f687e507320e12024c83b00e10116a6e812c80230b1c00840399ba610a479a402ba1920f747174011828a00440cd80ac80230514089806d00560124022801104920f440f582490c5612440bb846d00620bf411380e103fa014429280390ea22bbc59181bd0c320fec44e88ef0e421c9438483650a1a0d340f14011828a00440668236828b044c345827b065e033a056c0ad138e0b7406682370c0e15fc2d99238819b271c16e809d0b66054c24e81630c620b8406682ff054e0f8c0f340ad849218ac0dc848f022601b41e8849100a207ac0188039028a37cc0a9803105fa078c1b28361029a05441d48277015a0a6c0e483ef062507ae248805105720a9c277806b2532054ca6e80bb0ee207aa0f3c3e500a21102089c0fb0b664ffca37815f105e21bc0a681510226)))) (q (q (ReplayFast.packedGroup 6 0x44e402091ac801700040168031001a13a427580dd1e8a3c8c37c8f01059201dc78983cd05f620ba000c00b0002057a005c01508690006016800d0022000402181fd0632104c21b800a80870044006800102ae011c1ef83a101e600b47fd85b300861b3c757800b086e14bc0258127029a018c3e083bd0172046a025c031002202ec11e8fda808716cc008800d02ae0f7c96783ad0d2e5bac071808701f9000608780110002010cb7587bd08c602ea021c011008500062748ffb00220004021c04707fe18a43e1806e800316cc000402d9ff600442d5805100de016c021802d009613a40ae8000809700b4021800d0022055c1ef8056805b010c00680110132010c02d80510b563fec00a84e9000210d4023800b002a010c21a800d0be6191c025802d054a08641c0402d89d2010c02d8011005a039471d404b9b62046a016c4e900b60044021847500a21b3c48e801504da537494c81a901de029c067802d1f7d000600a800d0022126467e8497081a08e42ca80c50182058407a800104da012a021c01100ca010c0364065802201942d5813680cb014403785ab0022057202dc05101cd015e028806f002a10d4005800d002207ec21d40518b56005400884631ada125c2ac817d002216ac02886c70681014600a8d6d0ab63fec365891d00a209b402d80570865016e008802d2d4d015e94c94dd1ff600546b6855b0d96014416481d704da016c274801100ae0474035805d839a04fa02dc00d00220eac2084057802a004421a800d04c2015c25b83ab01c5015e006801108da13a48d48f27217a01748164051802a16ac21a8d6d0ab203ec23c83b70a0e071c8fd404d8f7e089a01ec00d002201fc1e94015858e0052014c17f03dd00860c3818d039500760c68252802b0ae40068011013e03dc00a868b023e149436f813505050056008809f0b661a2404e8638801f00cc09b400d802200840068323009a06ec0078213003a00a41be803904c6126433f861f007e00540404029842616cc64e83fd0eda311ca5d80bd27fd00761bf83271939003e00880b300420b24026800d004216cc03a8011005213a401e92cf04da003cb3280690f7e03ba007c5b300220134967861f08c6125c27481bb001a0c8cb7593ff0b22054405a800f003a016c20d83b500be18ec21c403d812e004402681bb00ea0084006802901e20144335876d053e0eec1f6816309d2082419185b30a3a157c17583ff0e2600f4081849880a313a400881fd29ba4a6405380bb00ca3792014c2d5001a07f41d5802700220c8c2d9802908c604e420784970f761edc1ef83db184a35f440c8078805300340fe83ab009a16cc00880f100664d4405e867f07ce55bcb36810106422064014404d858e0082006c07500ae0134275805102a60032028c04d09ae13ac02b8075001a014415b83631aa101460108163002206ec03a805100ae013427480310592037c08d813b05aa0e1c1d785b308c604e424b80910d960f7c1ed83d7103214141e0867300f347e41d4406d807e19fa028c04d09d2135c275805700ea004420782b702d63542026c057006200840b1807500224594819804d1f7e0b1c02881d705910146008846d1e7a00d404494d6809b00440b1903308da220c83f81db009a06ec79e803529ae213c4158359014643340468050809b032c1254021809a008402bc0112d4d0086010804d002200c407d805700da29e4029882e80db0afc15984eb0409015e0188011221a03747804021809a01d4008802100ae00c465081a700221f8a02bc011066a187c2d983a72d5213a4a4f863b006633f402b811680430044b5382b9002200c4010910d09d6054a026c06d02ca01e42d9804d015a13a421340ad90b60ae400880ac809b059403c885b00da0ae4008804d015b090c7c485f5019202fa026c06d00f201d400884eb02a60132036c323184a059430f807901c21ab42d98075002212ac0d2814d00da04e427480f680db02dc02980ad00d901e603c84350d1501e60b2807504de16cc860807882cb0cd404fc0750022092404f8c1682c7083c1628434817b004405e403d80220b2406980f103ae00f400040db85aa0c8406d40cf8666033a0b0c333087d05660e781e282a70ccc0db414f866654d20a4c333045903a607481e2827b04f40f1406380c6078a0a3c33309b905161b881e2827f0ccc1ca40ed81da078a09dc33306a104a619985d282230ccc0884105820a078a03cc33300f1049619986a48243051c0f1411386660dd2086c33306d9042e199835c82070ccc45f40ffa1e2078a07ed46f03c5037e19996bc81b306640f140d7adc2078a066d31b03c5032e199860481730ccc4c740ab844a078a04fc3330acd023e19986d0810b05640f14051866608fa025c35f03c501061a581e280570ccc0e240198b82558200ac01d076a1132008c011009e00ac15394dd0096005402080190ab611948de40418022013c2ac925c802b007400a8e54803300ac15384ef25325374025808f193a075c2d98011009e02ac00c820d017215aca37808503c6014423680411d463ed404f8f628083029c50f401980960104025802b054e537472a8019193a16cc008946f035e01e205cc02b0156559a020c03f008236c434540ab809600ac2e683b527fe04a40af408f80a64c1c72a408b87060d4c3f74089811e) (q (ReplayFast.packedGroup 6 0xe420983eb0126138c8e8804700fe01e201cc00b05aa193c3d58031044e00e426f804785920e048864039801600c40138251040a0a1c14286bf0f063b9447d888b10861ec446381ee804f009c94c800b004e00e402380d102de0634102404780721eac01d818d0083002c0d8820505662f9a01cc18d050d009e00587ab007600e43a880270082010e00380128083002c2d6817f285a4b340e981ed273e0eaa01dc7cf009200c201cc039007600f40bf82ce807b2ce4005403b825e04b201cc17f03e6002c0e98023006601ac26d856b0b5a14740f683f501460c9438b88a3126a10bc21885290c9e4ce4917811301f900de005800704e900d60bf81ec806707e41334023831a00a2005c023001600f2011c00b0046064402a4023a532002c01981810016537401b401784f601ec032861f043d002e005818b0046537402b9299002d008e0c8800a802f002c0c280348017002ca6e80392532027a005c041002e008c00540178082002c9d380410b4200c4275804715022364908855700a21c6c28783f3020e237448088db03fa005c01d897d0cb20234b2e8169048d00ee08382f4802f00c402084eb266a237448088db25b2235446c92110a9a16840218059057a005c01c8023008e484c38d865b183e143c32f85d70eba19f401d869b0e65008e931804a802f0634020400b831a00e2003c00703fa1a7400b800b037e138c011917123a24c9c046828f001e094414c813325e2562c0d94023801606fc17d81fd00464c9c14780610e36475404390e102460dcc1c981b30356537414c402380ee002c0a685c303fa459402780230b6201b404e4023837e07f414780610e3645da00bc0070d3a02140fe802d0796029c136815f21c25374b0681010316057c07981fd00ea256c581839b0046557400b8b0f0f0e0482053d171079a000a042c007031604aa003c18703fa029c00380ad016e02142d384df15022364418869d0f421e0446b888b0aae236c46a93c3016a0afcb0882790d6e04f407f8c72816b06d407f81210286051405583b101b21b1c472907f0a620802042c0ad016e021400380a70e36064405a40b7815a169c26f80071502236441880a70d3a1e1ca9987a10e36053405ad325041502b6053819103a9029e05380078322001a053c69d09be169c54088dd120202b417388d903fa02d4159887513de09f44bc86b70d72193c32a80b701fe064441885a70d3a0c4418280a70e2e1a8c3d0878511ce221c1b48576814f0c141888831115a169c34e80a70d46056c3d0911d23ca1e1413885e72362096a053c42b014d02de32785a709be2a0446c88310d3a1e1ca1f87a10e2e1c6c3ac821121da4594138804f04b60fe48af40b58d3a137c2d38a8111ba240405688d9106207f4159887504fa25e435b819104d2074405a87870f421c5c215834e816b033429a85470042041c06340ad855a1452053c1c10e360ad2025c1870095028e2a7869d07ea10843c380fc813f05fc025409da8e655d4046834880db189c030850300d902460468090813720ec018405b8c4e016a04cc5ad01f9025e3f682bf0d7e21d495682da812718a4245805f02610246043804f075a0622047c3ad010d00060008178811b000431e4089800208d2043c00109f502060008416804b0004012407b80020efa03cc00106f501de0008b3680eb000413f40738002064a037c001068501b600085e480d3000495740678002537a032c0012b81018e00095f280c30004aef405f800252f202dc0010d55016600082ee80af0004578405580023512028c0010945012e00082e8808f0004171404380020b7a020c00105b100f6000826a8073000412b403780022bd201ac00114b900ce0008b9a805f019c0358414805b000459b8166804703cc44f812680331d140af4015a326037c61d4011863201dc19080db00c2038a007c1d924a5003615d81d2801707bc004c00100620b6415d81be800b0f643bd40018022000400284e9005e04e404b4005802200141c082c91dee00240618f88801300141648011001a0e04883800122161b74b5b8da3002a0cd42ad855901f6025cb75805e800b000400880150b66003c00081d7000a025c017803100165bac004400b802a0034008846d0582055479e91cd086a09b4819809b219900262d98011026e089c0fe873f0646001404b800907b60e841ef800b00723c5c01e400b8632004400a81bb0b6600340af80f311024ffc03a90c10202305c2c8814f0a361a5c181871705a601ec17c400983fa004400a81bb001a057c27a80471102305c2ac81950a3500160088015037616cc0eb80010b7e118cb328139265e4b3c24b96eb09d2106c2ac8033016a00c4011805f09d20054006801108da0b040aa8f3d239a10d4136865720661a048664001802a3fec0168001000a07f4113804d0f76002421a82c9111a005400885b30016057c01f812724be22049ff90c10236125c2c883150ab2065404993c707aa0062005c55500e5002600a8011066a156407d802d000a089c000815f007e20bc9ff805500b2164401b4005800200b401880110016001407d910d05660afc1c082052dd601cc0104005802200b4018800b001a473479e8001002a11b421a82c9111a40cc0eb907f22ca00d4308801f0d02211c42790cd10d2219c41580a3011a0014004808f02da) (ReplayFast.packedGroup 5 0x2c006802b0b3e006c0c1825303fe0d1c165800101f6018c0d7802500f617ac05783f6801f002c34e84df0b3e236446e883112021e8418b875e801b003400d800d0002003c48e801502b206bc00b400d801a0004007891d006a019c06c81ef02fe537412840358592002c00a800d0002003c48e82870d3a000c1b4888718a204140eb81af09c6046c0548035011a0b540088018806b3ce4a6b903080130024005401580160034000800f123a0a1c34e82050552028403b82c71df5002603b8008801f0034009809903650036009815f001a041c01a400d82be00341d88126801b057c083802080130b1c8b940018016537400680010012171415d817f0709002600081870011003600094dd007100060068031006e002c00680010062001c0e94001801600c4003801303fa08741f4800b0062001c143855709c6167c54088db11aa00040fe8013043a005417892d304be003c01d89a1020e194c0658077038500ee0058031000e007600e8286802b002c27180ab258e0ecc0bd86c509660052007c00b0e2e138c2cf8a8111b6235439c91f506d6003c1294035831a08ea006d299001607cca6e81cb0002074cb068035273e00ca000c03b29ba000400681f3007305fc12a400d801600e41d58561007600340e9939f03d9003600580390b8a00ec00683ab0ac2537415d88ab070a09dc08a842d0dae0252006c00b051622ac1674001807a00ec0068001007600e42e294dd02fe01ca006c00b007600e42e2800d04e900f69d9803880774a6401cc00b0062001c143800b09c600c4003859f007600e40c6825304ea268454080a5042a235c45995b08077002c01880070515009e046808e8027002c00980270f5600ec27194dd2c1a0abc01e8251266a235c44593d503fd00f694c800b0b5a1714a6e80272c1a0abc3d5803b00261e2408680730ad6094c01e80a3064a1c5c451893502161ebc91785290c9e20b201ec02704a600cc01e82d08027002c00984db004e1eaca6e825303fe022c03c87830d7e0acc380804b11f61cec445824f108603440e54039801600c4021401380161eac01c807109c6011c01980490082001c06b8012807300e4023c00b004e1eaca6e825303fe022c4c482d0807300cc01c84c3009203a4020c0490062011c0208286808f002c2cf8047042a0bc40c3873b072e074c14e81090a9a09da023c00b0b3e1a743c180470402013c49a893b1062237c3d093350e2e311c105404f8e76215c99c88c703a9012e0058875255a5b5a023c04700150126005802704a607fc12880478d7e0acc13e827911f6148c44596d68073002c3d58033044e00c41d68319004e))) (q (ReplayFast.packedGroup 4 0x262415b8017000a009c046801506320b54008807d003646ec10340058016005c0188205050e262415b80030592000434e825105f600bc01180d3003600149938053016243843a28e5501120c6420f40238016138c001800d1cf2391472d80670676389200dc00b00060b240008287001a1e1c2d3869d00620b1c27182a50d6e1c0447e88310f421c5c3298777009a049a002c00b0062262415b8001002606cc39f82fb097a12fc23485330832001200bc02304a1002648e817f0475000e00080030f9e026a001c00b003600340008013000608743c380090366089c26f851d056a15340a593351ee61c5c46c83650ca61ddc90880f3282a0b52004c01b001206bc012801b035e00042b5801704f601ec91785eb00d1000e005801b001a000448e8003040a0a1c34e8035035e000448e800300361cfc01b857304a200ac014403780020094a55807a806b054c0a340038036000c00481af0057002400d800d002e04940bd4003a9ba000a00ac08d05aa0242001c001123a0054006807700de052400140158056003400a818300b9005600a80010e7e003401a8141025203e201ac02b0306002c00d80010a3a06bc04082af002e009407984d9083900ae00584df003600040e981cb02322364908851d035e02040f68017004a03cca0a841c802b) (q (ReplayFast.packedGroup 3 0x400587ed2532001c00284e3057e00b4076836301aa54cc53880651256193c48088750012009c0468087012246ec18c843d00b617fc227805300310026005800125e2138c15f90f3229609b413890b102be02cc78c9023007e07d400f88470106121c8344005a532002c00087ed057e1adc43a88fd106254cc0768007044e002c00087ed0d3a029cb6c805e80070644000d4dd00260004001891d000a4a640e84005802600040048003801a00040188005004200740c6811100064c9c1574003801600343c384e300060a94000933511b2003c1928318800b002c018800305920b1c000801303660bec14382050e7e) (ReplayFast.packedGroup 2 0x1929929ba0002001c0030089000600080030322233a001c00b000200142d694dd0fda001c4c4809709c60ac400180fd030a29c40c58a6914be2474019865901d5001e00094dd0006062c0c28a52800b00040018191030a062c31a4003801600043f6800303164a64003800524c62c3c04b8aaa800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36402 : (runProg 6 (evenMask 217) (s36402,get4 s36402 0) p36402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h78 h87 h90 h92 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3311 u120 120) u126 126),Z7420,(R u1 Z3 1)⟩,⟨Z1016,Z4580,Z1016,Z1016⟩,⟨Z1770,Z5392,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6787,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3596,Z7557,(R Z188 u72 72)⟩,⟨Z1151,(R Z4950 u126 126),Z1151,Z1151⟩,⟨Z1966,(R Z5545 u87 87),Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6874,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3829,Z7667,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1398,Z5041,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5765,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2864 56),(R Z6981 u70 70),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4232,(R Z7775 u94 94),(R u16 Z783 16)⟩,⟨Z1579,Z5274,Z1579,Z1579⟩,⟨(R u109 Z2314 109),(R (R Z6068 u70 70) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7106,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R Z7453 u94 94),(R u65 Z28 65)⟩,⟨Z1042,Z4632,Z1042,Z1042⟩,⟨Z1840,(R Z5428 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6810,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3641,Z7587,(R u8 Z263 8)⟩,⟨Z1172,(R Z4969 u87 87),Z1172,Z1172⟩,⟨Z1996,(R Z5576 u87 87),Z1996,Z1996⟩,⟨(R u56 Z2750 56),(R Z6898 u70 70),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z548 107),Z3868,(R Z7693 u92 92),(R u107 Z548 107)⟩,⟨Z1423,Z5201,Z1423,Z1423⟩,⟨(R u43 Z2212 43),Z5789,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2970 u26 26),(R (R Z7007 u70 70) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4330,(R Z7793 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,Z5293,Z1599,Z1599⟩,⟨(R u45 Z2332 45),(R Z6460 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3179,(R Z7140 u94 94),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7487,(R u65 Z64 65)⟩,⟨Z1095,(R Z4702 u126 126),Z1095,Z1095⟩,⟨Z1873,Z5468,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6827,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,Z7608,(R u8 Z354 8)⟩,⟨Z1238,Z4999,Z1238,Z1238⟩,⟨Z2048,Z5682,Z2048,Z2048⟩,⟨(R u56 Z2797 56),(R Z6947 u70 70),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4054,Z7729,(R (R Z614 u80 80) u92 92)⟩,⟨Z1480,(R Z5220 u126 126),Z1480,Z1480⟩,⟨(R u107 Z2236 107),(R Z5826 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),(R Z7028 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z958,(R Z4404 u87 87),Z7827,Z958⟩,⟨Z1626,Z5316,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6719 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3252,Z7163,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R Z7526 u92 92),(R u65 Z128 65)⟩,⟨Z1111,Z4931,Z1111,Z1111⟩,⟨(R u45 Z1892 45),Z5502,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,(R Z6853 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3763,(R Z7644 u92 92),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1341 90),Z5020,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2064 8),Z5726,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2847 56),(R Z6965 u70 70),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4116 u126 126),(R Z7754 u92 92),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1521,Z5253,Z1521,Z1521⟩,⟨(R u107 Z2269 107),Z5867,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3075,Z7079,Z3075,Z3075⟩⟩,⟨⟨Z994,Z4520,Z7848,Z994⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5354,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2496 49),Z6740,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u56 Z3273 56),(R Z7264 u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3315 u120 120),Z7428,(R u1 Z12 1)⟩,⟨Z1022,Z4587,Z1022,Z1022⟩,⟨Z1779,(R Z5410 u126 126),Z1779,Z1779⟩,⟨Z2522,Z6793,Z2522,Z2522⟩⟩,⟨⟨(R Z192 u72 72),Z3602,Z7563,(R Z192 u72 72)⟩,⟨Z1157,Z4955,Z1157,Z1157⟩,⟨Z1972,(R Z5550 u87 87),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6879,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3843,Z7674,(R u78 Z498 78)⟩,⟨Z1403,Z5046,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5772 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z6994 u70 70) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z787 16),Z4244,(R Z7779 u94 94),(R u16 Z787 16)⟩,⟨Z1583,Z5279,Z1583,Z1583⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3121 45),Z7112,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R Z7458 u94 94),(R u65 Z34 65)⟩,⟨Z1065,Z4652,Z1065,Z1065⟩,⟨Z1853,Z5444,Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6814,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3658,(R Z7595 u92 92),(R u8 Z309 8)⟩,⟨(R u56 Z1205 56),(R Z4973 u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2018,(R (R Z5584 u87 87) u126 126),Z2018,Z2018⟩,⟨Z2779,(R (R Z6908 u70 70) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z557 107),Z3876,(R Z7701 u94 94),(R u107 Z557 107)⟩,⟨Z1433,(R Z5206 u126 126),Z1433,Z1433⟩,⟨(R u43 Z2222 43),(R Z5794 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2976 90),(R Z7011 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z906,Z4350,Z7803,Z906⟩,⟨Z1605,Z5298,Z1605,Z1605⟩,⟨(R u109 Z2356 109),(R Z6586 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3184,Z7146,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7496,(R u65 Z71 65)⟩,⟨Z1099,(R Z4724 u126 126),Z1099,Z1099⟩,⟨Z1877,Z5481,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3716,Z7617,(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z5006,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u56 Z2052 56),Z5693,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R Z6952 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z618,(R Z4068 u87 87),(R (R Z7734 u92 92) u94 94),Z618⟩,⟨Z1492,(R Z5225 u87 87),Z1492,Z1492⟩,⟨(R u107 Z2241 107),Z5836,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),(R Z7032 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z970,Z4472,Z7833,Z970⟩,⟨(R u16 Z1631 16),Z5320,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2472,(R Z6725 u70 70),Z2472,Z2472⟩,⟨Z3261,Z7167,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3555,(R Z7533 u94 94),(R u8 Z158 8)⟩,⟨Z1115,Z4936,Z1115,Z1115⟩,⟨(R u109 Z1930 109),(R Z5521 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,Z6858,Z2668,Z2668⟩⟩,⟨⟨Z406,Z3773,(R Z7649 u92 92),Z406⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5026,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u56 (R u8 Z2068 8) 56),Z5744,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2851 56),(R Z6969 u70 70),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4120,(R Z7761 u92 92),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5258,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z6005,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3080,(R Z7085 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z998,Z4536,Z998,Z998⟩,⟨Z1678,Z5367,Z1678,Z1678⟩,⟨(R u113 Z2506 113),Z6744,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3277,Z7399,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z7433,(R u65 Z20 65)⟩,⟨Z1031,Z4604,Z1031,Z1031⟩,⟨(R u43 Z1789 43),(R Z5419 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6800,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,Z7571,(R u1 Z200 1)⟩,⟨Z1161,Z4959,Z1161,Z1161⟩,⟨Z1983,(R Z5566 u87 87),Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R Z6887 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3854,Z7679,(R u90 Z505 90)⟩,⟨(R Z1409 u92 92),(R Z5054 u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2177,(R Z5777 u126 126),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z6999 u70 70) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4272,(R Z7784 u94 94),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1587,Z5284,Z1587,Z1587⟩,⟨(R u109 Z2324 109),Z6166,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3150 109),Z7117,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z7475,(R u1 Z39 1)⟩,⟨Z1077,(R Z4668 u126 126),Z1077,Z1077⟩,⟨Z1860,Z5454,Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z6818,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3677,(R Z7599 u94 94),Z341⟩,⟨(R u56 Z1210 56),(R Z4978 u87 87),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2029,Z5658,Z2029,Z2029⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6936 u70 70) u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z3880,Z7711,(R u16 Z576 16)⟩,⟨(R Z1439 u26 26),Z5211,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2227 107),(R Z5809 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z7016 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z923 90),(R Z4364 u126 126),Z7813,(R u90 Z923 90)⟩,⟨Z1614,Z5304,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6598 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3235,Z7152,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R Z7503 u94 94),(R u1 Z100 1)⟩,⟨Z1103,Z4922,Z1103,Z1103⟩,⟨Z1882,Z5487,Z1882,Z1882⟩,⟨(R u56 Z2633 56),(R Z6844 u92 92),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3735,Z7624,(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1276 u26 26),Z5011,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2056 8),Z5701,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6956 u70 70),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4084,(R (R Z7738 u92 92) u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1507,(R Z5229 u87 87),Z1507,Z1507⟩,⟨(R u43 Z2245 43),(R Z5845 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,Z7068,Z3052,Z3052⟩⟩,⟨⟨(R Z985 u87 87),Z4488,Z7839,(R Z985 u87 87)⟩,⟨(R u16 Z1639 16),(R Z5325 u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2483 u80 80),(R Z6729 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3265,Z7172,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z165,Z3578,(R Z7538 u94 94),Z165⟩,⟨Z1134,Z4941,Z1134,Z1134⟩,⟨Z1949,(R (R Z5530 u87 87) u126 126),Z1949,Z1949⟩,⟨(R Z2675 u120 120),Z6863,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z455,Z3800,(R Z7653 u94 94),Z455⟩,⟨Z1360,Z5031,Z1360,Z1360⟩,⟨Z2080,Z5751,Z2080,Z2080⟩,⟨(R u56 Z2855 56),(R (R Z6973 u70 70) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z764,Z4206,(R Z7765 u92 92),Z764⟩,⟨(R (R Z1545 u14 14) u26 26),Z5265,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2277 107),Z6010,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3092,Z7091,Z3092,Z3092⟩⟩,⟨⟨Z1002,Z4556,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5376,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6755 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u56 Z3281 56),Z7406,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R Z7448 u92 92),(R u65 Z24 65)⟩,⟨Z1038,Z4624,Z1038,Z1038⟩,⟨(R u107 Z1827 107),(R Z5423 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6806,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7575,(R u65 Z232 65)⟩,⟨Z1165,(R Z4964 u126 126),Z1165,Z1165⟩,⟨(R Z1992 u70 70),(R Z5571 u87 87),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2736 56),(R Z6893 u70 70),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3861,Z7684,(R u43 Z531 43)⟩,⟨Z1419,(R Z5194 u87 87),Z1419,Z1419⟩,⟨Z2202,Z5782,Z2202,Z2202⟩,⟨Z2952,(R (R Z7003 u70 70) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4296,(R Z7789 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,Z5289,Z1591,Z1591⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3171,(R Z7134 u92 92),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7482,(R u1 Z43 1)⟩,⟨(R Z1090 u87 87),(R Z4686 u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1866,Z5461,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3684,(R Z7603 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4994,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2043,(R Z5670 u126 126),Z2043,Z2043⟩,⟨(R u56 Z2791 56),(R Z6942 u70 70),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z589,Z3884,Z7722,Z589⟩,⟨Z1469,Z5215,Z1469,Z1469⟩,⟨(R u107 Z2232 107),(R Z5816 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z7023 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z932,(R Z4388 u87 87),Z7822,Z932⟩,⟨(R Z1622 u87 87),Z5311,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6714 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3241,Z7159,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,Z7521,(R u65 Z118 65)⟩,⟨Z1107,Z4927,Z1107,Z1107⟩,⟨Z1886,Z5496,Z1886,Z1886⟩,⟨(R u56 Z2645 56),(R Z6848 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u8 Z366 8),Z3759,Z7629,(R u8 Z366 8)⟩,⟨(R u90 Z1284 90),Z5015,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2060,Z5716,Z2060,Z2060⟩,⟨(R u56 Z2843 56),(R (R Z6961 u70 70) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 Z660 109),Z4100,(R Z7744 u92 92),(R u109 Z660 109)⟩,⟨(R Z1514 u94 94),(R Z5234 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),Z5856,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3067,Z7075,Z3067,Z3067⟩⟩,⟨⟨Z990,(R Z4506 u126 126),Z7844,Z990⟩,⟨Z1647,(R Z5331 u87 87),Z1647,Z1647⟩,⟨(R u49 Z2490 49),Z6735,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3269 56),(R Z7229 u94 94),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z181,Z3585,Z7544,Z181⟩,⟨(R (R Z1146 u70 70) u94 94),Z4945,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1959,(R Z5537 u87 87),Z1959,Z1959⟩,⟨(R Z2680 u120 120),Z6870,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3823,(R Z7657 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1371,Z5036,Z1371,Z1371⟩,⟨(R (R Z2098 u72 72) u120 120),Z5758,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2859 56),(R Z6977 u70 70),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z774 u80 80),Z4216,(R Z7770 u94 94),(R Z774 u80 80)⟩,⟨Z1575,Z5269,Z1575,Z1575⟩,⟨(R u45 Z2306 45),(R Z6052 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3101 u92 92),(R Z7098 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z1006,Z4564,Z1006,Z1006⟩,⟨Z1755,Z5381,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6780,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3296,(R Z7414 u94 94),Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3312 u120 120) u126 126),Z7422,(R u1 Z4 1)⟩,⟨Z1018,(R Z4582 u126 126),Z1018,Z1018⟩,⟨Z1772,Z5394,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z6788,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3598,Z7560,(R Z189 u72 72)⟩,⟨Z1152,Z4951,Z1152,Z1152⟩,⟨Z1967,(R Z5546 u87 87),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6876,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3830,Z7668,(R u78 Z492 78)⟩,⟨Z1399,Z5042,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5766 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u56 Z2865 56),(R Z6991 u70 70),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z784 16),Z4234,(R Z7776 u94 94),(R u16 Z784 16)⟩,⟨Z1580,(R Z5275 u126 126),Z1580,Z1580⟩,⟨(R u109 Z2315 109),(R Z6086 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7109 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7455 u94 94),(R u65 Z29 65)⟩,⟨Z1044,Z4640,Z1044,Z1044⟩,⟨Z1841,(R (R Z5429 u87 87) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2551 113),Z6811,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3653,(R (R Z7588 u92 92) u94 94),(R Z272 u14 14)⟩,⟨Z1173,(R Z4970 u87 87),Z1173,Z1173⟩,⟨Z2006,(R Z5578 u87 87),Z2006,Z2006⟩,⟨Z2754,(R Z6900 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z551 107),Z3873,(R Z7695 u92 92),(R u107 Z551 107)⟩,⟨Z1430,Z5202,Z1430,Z1430⟩,⟨(R u43 Z2213 43),Z5790,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2971 u26 26),(R (R Z7008 u70 70) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,Z4332,(R Z7795 u94 94),Z883⟩,⟨Z1601,Z5295,Z1601,Z1601⟩,⟨(R u45 Z2334 45),Z6472,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,(R Z7141 u94 94),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7488,(R u65 Z65 65)⟩,⟨Z1096,(R Z4704 u126 126),Z1096,Z1096⟩,⟨Z1874,Z5470,Z1874,Z1874⟩,⟨(R u113 Z2612 113),Z6828,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3710,Z7609,(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5000 u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2049,(R Z5685 u126 126),Z2049,Z2049⟩,⟨Z2807,(R (R Z6949 u70 70) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z615 u92 92),Z4056,Z7731,(R Z615 u92 92)⟩,⟨Z1481,Z5221,Z1481,Z1481⟩,⟨(R u107 Z2238 107),Z5827,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),(R Z7029 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z959,(R Z4412 u87 87),Z7828,Z959⟩,⟨(R u16 Z1628 16),Z5317,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6721 u70 70) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3255,Z7164,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R Z7527 u92 92),(R u65 Z130 65)⟩,⟨Z1112,Z4932,Z1112,Z1112⟩,⟨(R u109 Z1918 109),(R Z5506 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,(R Z6854 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3765,(R Z7646 u92 92),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1342 90),Z5021,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u56 (R u8 Z2065 8) 56),Z5727,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2848 56),(R Z6966 u70 70),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4117,(R Z7755 u92 92),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1523,Z5255,Z1523,Z1523⟩,⟨(R u107 Z2270 107),(R Z5868 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3077,Z7081,Z3077,Z3077⟩⟩,⟨⟨Z995,Z4524,Z7850,Z995⟩,⟨(R (R Z1675 u80 80) u94 94),Z5358,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2499 49),Z6741,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3274,Z7286,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3316 u120 120) u126 126),Z7429,(R u1 Z14 1)⟩,⟨Z1025,Z4588,Z1025,Z1025⟩,⟨Z1780,Z5411,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6794,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3606,Z7567,(R Z193 u72 72)⟩,⟨Z1158,Z4956,Z1158,Z1158⟩,⟨Z1975,(R Z5554 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6880,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3845,Z7675,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1404,Z5048,Z1404,Z1404⟩,⟨Z2155,Z5773,Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R (R Z6995 u70 70) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4246 u126 126),(R Z7781 u94 94),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1584,Z5280,Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),Z7113,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z35,Z3378,(R Z7460 u94 94),Z35⟩,⟨Z1067,Z4654,Z1067,Z1067⟩,⟨Z1856,Z5446,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6815,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3671,(R Z7596 u92 92),(R u8 Z310 8)⟩,⟨(R u8 Z1207 8),(R Z4974 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2020,(R Z5585 u87 87),Z2020,Z2020⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6916 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z3877,(R Z7704 u94 94),(R u107 Z558 107)⟩,⟨(R Z1434 u26 26),Z5207,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2223 43),Z5797,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),(R Z7012 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z907 u26 26),Z4352,Z7804,(R Z907 u26 26)⟩,⟨Z1608,Z5300,Z1608,Z1608⟩,⟨(R u109 Z2357 109),(R Z6588 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7147,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3491,Z7497,(R Z87 u70 70)⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z6840 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3719,Z7619,(R u8 Z359 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5007,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u8 Z2053 8),(R Z5696 u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6953 u70 70),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4076,(R (R Z7735 u92 92) u94 94),(R u45 Z634 45)⟩,⟨Z1503,(R Z5226 u87 87),Z1503,Z1503⟩,⟨Z2242,(R Z5837 u126 126),Z2242,Z2242⟩,⟨(R u107 Z3044 107),(R Z7033 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z971,Z4476,Z7834,Z971⟩,⟨(R u16 Z1633 16),Z5321,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2475,(R Z6726 u70 70),Z2475,Z2475⟩,⟨Z3262,Z7168,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3557,(R Z7534 u94 94),(R u8 Z159 8)⟩,⟨Z1122,Z4937,Z1122,Z1122⟩,⟨(R u109 Z1931 109),(R Z5522 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2669,Z6859,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R Z7650 u92 92),(R u1 Z414 1)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5027 u126 126),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z5745 u126 126),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2852 56),(R Z6970 u70 70),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z724,Z4192,(R Z7762 u92 92),Z724⟩,⟨(R Z1541 u26 26),Z5261,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2274 107),Z6006,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3083,(R Z7086 u94 94),Z3083,Z3083⟩⟩,⟨⟨Z999,Z4544,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5368,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6745,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u56 Z3278 56),(R Z7401 u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z7441,(R u65 Z21 65)⟩,⟨Z1034,Z4612,Z1034,Z1034⟩,⟨(R u107 Z1815 107),(R Z5420 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6801,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,Z7572,(R u1 Z206 1)⟩,⟨Z1162,Z4960,Z1162,Z1162⟩,⟨Z1986,(R Z5567 u87 87),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z6888 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z3858,Z7681,Z512⟩,⟨(R Z1410 u92 92),Z5055,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2178,Z5778,Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R (R Z7000 u70 70) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4276,(R Z7786 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,Z5285,Z1588,Z1588⟩,⟨(R u109 Z2325 109),(R Z6316 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3151 109),Z7125,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z7478,(R u1 Z40 1)⟩,⟨Z1078,Z4672,Z1078,Z1078⟩,⟨Z1862,Z5456,Z1862,Z1862⟩,⟨Z2575,(R Z6819 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z344,Z3680,(R Z7600 u94 94),Z344⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4991,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2032,(R Z5661 u126 126),Z2032,Z2032⟩,⟨(R Z2785 u126 126),(R (R Z6937 u70 70) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3881,Z7715,(R u16 Z577 16)⟩,⟨Z1466,Z5212,Z1466,Z1466⟩,⟨(R u107 Z2228 107),Z5810,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R Z7018 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4380 u87 87),Z7816,(R u90 Z924 90)⟩,⟨Z1617,(R Z5305 u126 126),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6600 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3236,Z7155,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7507,(R u65 Z115 65)⟩,⟨Z1104,(R Z4923 u87 87),Z1104,Z1104⟩,⟨Z1883,Z5488,Z1883,Z1883⟩,⟨(R u56 Z2634 56),(R Z6845 u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u8 Z363 8),Z3737,Z7625,(R u8 Z363 8)⟩,⟨(R Z1278 u26 26),Z5012,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2057 56),(R Z5707 u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2839 u87 87),(R Z6958 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4088,(R (R Z7739 u92 92) u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1509,(R Z5230 u87 87),Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z5852 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3057,Z7069,Z3057,Z3057⟩⟩,⟨⟨Z986,Z4492,Z7841,Z986⟩,⟨(R u16 Z1641 16),Z5326,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2484 u80 80),(R Z6730 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u56 Z3266 56),Z7215,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z175,Z3579,Z7540,Z175⟩,⟨(R (R Z1142 u70 70) u94 94),Z4942,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1950,(R Z5531 u87 87),Z1950,Z1950⟩,⟨(R Z2676 u120 120),Z6864,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z459,Z3811,(R Z7654 u94 94),Z459⟩,⟨Z1361,Z5033,Z1361,Z1361⟩,⟨Z2086,(R Z5752 u126 126),Z2086,Z2086⟩,⟨(R u56 Z2856 56),(R Z6974 u70 70),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z767,Z4208,(R Z7766 u92 92),Z767⟩,⟨Z1572,(R Z5266 u126 126),Z1572,Z1572⟩,⟨(R u107 Z2278 107),Z6026,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3095,Z7092,Z3095,Z3095⟩⟩,⟨⟨Z1003,Z4557,Z1003,Z1003⟩,⟨Z1731,Z5377,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z6758,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u56 Z3282 56),Z7410,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R Z7449 u92 92),(R u65 Z25 65)⟩,⟨(R Z1039 u92 92),Z4626,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1828 107),(R Z5424 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6807,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,Z7576,(R u65 Z237 65)⟩,⟨Z1166,Z4965,Z1166,Z1166⟩,⟨(R Z1993 u70 70),(R Z5572 u87 87),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2745 56),(R Z6895 u70 70),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3862,Z7686,(R u107 Z542 107)⟩,⟨Z1420,Z5196,Z1420,Z1420⟩,⟨Z2203,(R Z5786 u126 126),Z2203,Z2203⟩,⟨Z2958,(R (R Z7004 u70 70) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4304,(R Z7790 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1592,(R Z5290 u126 126),Z1592,Z1592⟩,⟨Z2329,(R Z6416 u94 94),Z2329,Z2329⟩,⟨Z3173,(R Z7136 u92 92),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7483,(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R Z4688 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1867,Z5464,Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3686,(R Z7604 u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨(R u56 Z1219 56),Z4995,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2044,Z5675,Z2044,Z2044⟩,⟨(R u56 Z2794 56),(R Z6943 u70 70),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z593,Z3885,Z7725,Z593⟩,⟨Z1471,Z5216,Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z5818,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R Z7024 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z936,(R Z4392 u87 87),Z7823,Z936⟩,⟨(R Z1623 u87 87),(R Z5312 u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6716 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3242,Z7160,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R (R Z7522 u92 92) u94 94),(R u65 Z125 65)⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨Z1887,Z5498,Z1887,Z1887⟩,⟨(R u56 Z2646 56),(R Z6850 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3760,Z7632,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u90 Z1286 90),Z5016,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u56 Z2061 56),Z5720,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2844 56),(R (R Z6962 u70 70) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4102,(R Z7749 u92 92),(R u109 Z663 109)⟩,⟨(R Z1515 u94 94),Z5247,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),(R Z5860 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3070,Z7076,Z3070,Z3070⟩⟩,⟨⟨Z991,(R Z4508 u126 126),Z7845,Z991⟩,⟨Z1660,(R Z5335 u87 87),Z1660,Z1660⟩,⟨(R u49 Z2491 49),Z6736,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3270,(R (R Z7248 u92 92) u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z182,Z3586,Z7545,Z182⟩,⟨(R (R Z1147 u70 70) u94 94),Z4946,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1960,(R (R Z5540 u87 87) u126 126),Z1960,Z1960⟩,⟨Z2681,Z6871,Z2681,Z2681⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3826,(R Z7658 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1383,Z5037,Z1383,Z1383⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z5759 u126 126),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u56 Z2860 56),(R Z6978 u70 70),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z775 u80 80),Z4220,(R Z7771 u94 94),(R Z775 u80 80)⟩,⟨Z1576,Z5270,Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R Z6054 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3102 u92 92),Z7101,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1007,Z4568,Z1007,Z1007⟩,⟨Z1756,Z5382,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6781,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3297,Z7417,Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3313 u126 126),(R Z7424 u92 92),(R u1 Z8 1)⟩,⟨Z1019,(R Z4584 u126 126),Z1019,Z1019⟩,⟨Z1773,Z5403,Z1773,Z1773⟩,⟨(R u113 Z2520 113),Z6789,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3599,Z7561,(R Z190 u72 72)⟩,⟨Z1154,(R Z4952 u87 87),Z1154,Z1154⟩,⟨Z1969,(R Z5548 u87 87),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6877,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3831,Z7669,(R u78 Z496 78)⟩,⟨Z1400,Z5044,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5767,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u56 Z2866 56),(R (R (R Z6992 u70 70) u92 92) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4236,(R Z7777 u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1581,Z5276,Z1581,Z1581⟩,⟨(R u109 Z2316 109),(R Z6088 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3111 45),Z7110,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7456 u94 94),(R u65 Z30 65)⟩,⟨Z1063,(R Z4644 u126 126),Z1063,Z1063⟩,⟨Z1849,(R Z5430 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3654,(R Z7592 u92 92),Z300⟩,⟨Z1201,(R Z4971 u87 87),Z1201,Z1201⟩,⟨Z2012,(R (R Z5579 u87 87) u126 126),Z2012,Z2012⟩,⟨Z2759,(R Z6904 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z554 107),Z3874,(R Z7696 u92 92),(R u107 Z554 107)⟩,⟨Z1431,Z5203,Z1431,Z1431⟩,⟨(R u43 Z2214 43),Z5791,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2972 u26 26),(R Z7009 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z904 u26 26),Z4338,(R Z7796 u94 94),(R Z904 u26 26)⟩,⟨Z1602,(R Z5296 u126 126),Z1602,Z1602⟩,⟨(R u45 Z2335 45),Z6478,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,(R Z7142 u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R Z7491 u92 92),(R u65 Z69 65)⟩,⟨Z1097,Z4706,Z1097,Z1097⟩,⟨Z1875,(R Z5471 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3712,Z7611,(R u8 Z356 8)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z5001,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨Z2050,Z5686,Z2050,Z2050⟩,⟨Z2827,(R (R Z6950 u70 70) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4058,Z7732,(R (R Z616 u80 80) u92 92)⟩,⟨Z1489,(R Z5223 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2239 107),(R Z5830 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R Z7030 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z960,(R (R Z4416 u87 87) u126 126),Z7829,Z960⟩,⟨Z1629,Z5318,Z1629,Z1629⟩,⟨Z2435,(R (R Z6722 u70 70) u94 94),Z2435,Z2435⟩,⟨Z3258,Z7165,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z139,Z3543,(R Z7530 u92 92),Z139⟩,⟨Z1113,Z4934,Z1113,Z1113⟩,⟨(R u109 Z1924 109),Z5507,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,(R Z6855 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z372 8),Z3767,(R Z7647 u92 92),(R u8 Z372 8)⟩,⟨(R u90 Z1343 90),Z5023,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2066 56),Z5731,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2849 56),(R Z6967 u70 70),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4118,(R Z7758 u92 92),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1528,(R Z5256 u126 126),Z1528,Z1528⟩,⟨(R u107 Z2271 107),(R Z5872 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3078,Z7082,Z3078,Z3078⟩⟩,⟨⟨Z996,Z4528,Z7851,Z996⟩,⟨(R (R Z1676 u80 80) u92 92),Z5360,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2502 49),Z6742,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u56 Z3275 56),Z7289,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7430,(R u1 Z18 1)⟩,⟨Z1027,Z4592,Z1027,Z1027⟩,⟨Z1781,(R Z5415 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z6796 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3608,(R Z7569 u94 94),Z194⟩,⟨Z1159,Z4957,Z1159,Z1159⟩,⟨Z1980,(R Z5561 u87 87),Z1980,Z1980⟩,⟨(R u113 Z2719 113),Z6883,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3847,Z7677,(R u78 Z503 78)⟩,⟨(R Z1407 u92 92),(R Z5049 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2175,Z5774,Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R (R Z6996 u70 70) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4248 u126 126),(R Z7782 u94 94),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1585,Z5282,Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z6146,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),Z7114,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7462,(R u1 Z36 1)⟩,⟨Z1068,Z4656,Z1068,Z1068⟩,⟨Z1858,Z5449,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6816,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3672,(R Z7597 u94 94),Z320⟩,⟨(R u56 Z1208 56),(R Z4976 u87 87),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2021,(R (R Z5586 u87 87) u126 126),Z2021,Z2021⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6933 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z559,Z3878,Z7706,Z559⟩,⟨(R Z1435 u26 26),(R Z5208 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2225 43),Z5802,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2988 90),(R Z7013 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z908 u26 26),Z4360,Z7807,(R Z908 u26 26)⟩,⟨Z1610,(R Z5301 u126 126),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6592 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3232,Z7149,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7500,Z88⟩,⟨Z1101,(R Z4732 u126 126),Z1101,Z1101⟩,⟨Z1880,Z5483,Z1880,Z1880⟩,⟨Z2626,(R Z6842 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z360 8),Z3722,Z7622,(R u8 Z360 8)⟩,⟨Z1254,Z5009,Z1254,Z1254⟩,⟨Z2054,Z5699,Z2054,Z2054⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6954 u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4080,(R (R Z7736 u92 92) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1504,(R Z5227 u87 87),Z1504,Z1504⟩,⟨(R u43 Z2243 43),(R Z5841 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R Z7036 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4480,Z7836,(R Z983 u87 87)⟩,⟨(R u16 Z1637 16),Z5322,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2478,(R Z6727 u70 70),Z2478,Z2478⟩,⟨Z3263,Z7169,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3572,(R Z7535 u94 94),(R u8 Z160 8)⟩,⟨Z1125,(R Z4938 u87 87),Z1125,Z1125⟩,⟨Z1943,(R Z5527 u87 87),Z1943,Z1943⟩,⟨Z2670,Z6860,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R Z7651 u92 92),(R u65 Z434 65)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5028,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2076,Z5746,Z2076,Z2076⟩,⟨(R u56 Z2853 56),(R Z6971 u70 70),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4196,(R Z7763 u92 92),(R u16 Z732 16)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5262,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z6007,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3089,Z7089,Z3089,Z3089⟩⟩,⟨⟨Z1000,(R Z4548 u126 126),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5372,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6747,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u56 Z3279 56),(R Z7402 u94 94),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,Z7443,(R u65 Z22 65)⟩,⟨(R Z1036 u92 92),(R Z4616 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1818 107),(R Z5421 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6802,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,Z7573,(R u1 Z213 1)⟩,⟨Z1163,Z4961,Z1163,Z1163⟩,⟨Z1990,(R Z5569 u87 87),Z1990,Z1990⟩,⟨Z2731,(R Z6889 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z3859,Z7682,(R u43 Z519 43)⟩,⟨(R Z1411 u92 92),(R Z5056 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2195,Z5780,Z2195,Z2195⟩,⟨Z2942,(R (R Z7001 u70 70) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4280,(R Z7787 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1589,Z5286,Z1589,Z1589⟩,⟨(R u109 Z2326 109),Z6334,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3153 u126 126),Z7127,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7479,(R u1 Z41 1)⟩,⟨Z1088,Z4676,Z1088,Z1088⟩,⟨Z1863,Z5457,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z6820 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3682,(R Z7601 u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨(R u8 Z1213 8),Z4992,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2038,Z5667,Z2038,Z2038⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6940 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z579,Z3882,Z7717,Z579⟩,⟨Z1467,Z5213,Z1467,Z1467⟩,⟨(R u107 Z2229 107),(R Z5814 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R Z7021 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4382 u87 87),Z7819,(R u90 Z926 90)⟩,⟨(R Z1619 u87 87),Z5306,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6628,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3237,Z7157,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z7508,(R u65 Z116 65)⟩,⟨Z1105,Z4925,Z1105,Z1105⟩,⟨Z1884,Z5489,Z1884,Z1884⟩,⟨(R u56 Z2639 56),(R Z6846 u92 92),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3756,Z7626,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u90 Z1281 90),Z5013,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2058 8),Z5709,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2841 56),(R Z6959 u70 70),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4092,(R (R Z7740 u92 92) u94 94),(R u109 Z657 109)⟩,⟨Z1510,(R Z5232 u87 87),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z5854,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3063,Z7070,Z3063,Z3063⟩⟩,⟨⟨(R Z988 u87 87),Z4496,Z7842,(R Z988 u87 87)⟩,⟨(R u16 Z1642 16),(R Z5328 u87 87),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2485 u80 80),Z6733,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3267,(R Z7217 u92 92),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z176,Z3581,Z7541,Z176⟩,⟨(R Z1143 u94 94),Z4943,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1955,(R Z5532 u87 87),Z1955,Z1955⟩,⟨(R Z2677 u120 120),Z6866,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3813,(R Z7655 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1362,(R Z5034 u126 126),Z1362,Z1362⟩,⟨(R Z2096 u120 120),Z5755,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2857 56),(R Z6975 u70 70),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z772 u80 80),Z4212,(R Z7767 u92 92),(R Z772 u80 80)⟩,⟨Z1573,Z5267,Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R Z6042 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3099,Z7094,Z3099,Z3099⟩⟩,⟨⟨Z1004,Z4560,Z1004,Z1004⟩,⟨Z1742,Z5379,Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z6760,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3283,Z7411,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R Z7451 u92 92),(R u65 Z26 65)⟩,⟨(R Z1040 u92 92),Z4628,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,(R Z5425 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6808 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,Z7577,(R u65 Z239 65)⟩,⟨Z1167,(R Z4967 u87 87),Z1167,Z1167⟩,⟨(R Z1994 u70 70),(R Z5574 u87 87),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2748 56),(R Z6896 u70 70),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3863,Z7687,(R u107 Z545 107)⟩,⟨Z1421,Z5198,Z1421,Z1421⟩,⟨Z2204,Z5787,Z2204,Z2204⟩,⟨Z2963,(R (R Z7005 u70 70) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4314 u87 87),(R Z7791 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1593,Z5291,Z1593,Z1593⟩,⟨(R u45 Z2330 45),(R Z6454 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3174,(R Z7137 u94 94),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,Z7484,(R u1 Z45 1)⟩,⟨Z1093,Z4692,Z1093,Z1093⟩,⟨Z1869,Z5465,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3688,Z7606,(R (R Z351 u72 72) u87 87)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4996,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2046,(R Z5678 u126 126),Z2046,Z2046⟩,⟨(R u56 Z2795 56),(R Z6945 u70 70),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z606,Z3886,Z7726,Z606⟩,⟨Z1472,Z5217,Z1472,Z1472⟩,⟨(R u107 Z2234 107),Z5823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R Z7026 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z941,(R Z4400 u87 87),Z7825,Z941⟩,⟨(R Z1624 u87 87),(R Z5313 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6717 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3244,Z7161,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R Z7523 u92 92),(R u65 Z126 65)⟩,⟨Z1109,Z4929,Z1109,Z1109⟩,⟨Z1888,Z5500,Z1888,Z1888⟩,⟨(R u56 Z2647 56),(R Z6851 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3761,(R Z7634 u94 94),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u90 Z1287 90),Z5018,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2062 8),Z5722,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2845 56),(R Z6963 u70 70),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4104,(R Z7750 u92 92),(R u109 Z664 109)⟩,⟨(R Z1516 u94 94),Z5248,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),(R Z5862 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3073,Z7077,Z3073,Z3073⟩⟩,⟨⟨Z992,Z4512,Z7846,Z992⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5339 u87 87),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2492 49),(R Z6738 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3271,(R Z7253 u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z183,Z3589,Z7553,Z183⟩,⟨Z1149,Z4947,Z1149,Z1149⟩,⟨Z1962,(R Z5541 u87 87),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6872,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3827,(R Z7659 u94 94),(R u78 Z486 78)⟩,⟨Z1385,Z5039,Z1385,Z1385⟩,⟨(R (R Z2100 u72 72) u120 120),Z5762,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u56 Z2861 56),(R Z6979 u70 70),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z776,Z4224,(R Z7772 u94 94),Z776⟩,⟨Z1577,Z5271,Z1577,Z1577⟩,⟨(R u45 Z2312 45),(R Z6056 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3103 u92 92),Z7102,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z1008,Z4570,Z1008,Z1008⟩,⟨Z1768,Z5384,Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z6783 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3300,Z7418,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3314 u120 120) u126 126),(R Z7425 u94 94),(R u1 Z9 1)⟩,⟨Z1021,Z4585,Z1021,Z1021⟩,⟨Z1778,Z5409,Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6792,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,Z3601,Z7562,Z191⟩,⟨Z1155,Z4954,Z1155,Z1155⟩,⟨Z1970,(R (R Z5549 u87 87) u126 126),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z6878,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3842,Z7673,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1401,(R Z5045 u126 126),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5769,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,(R (R Z6993 u70 70) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4242,(R Z7778 u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1582,Z5277,Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R Z6098 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3115 45),Z7111,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R Z7457 u94 94),(R u65 Z32 65)⟩,⟨Z1064,Z4648,Z1064,Z1064⟩,⟨Z1850,Z5443,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3656,(R Z7593 u92 92),(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),(R Z4972 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2017,(R Z5580 u87 87),Z2017,Z2017⟩,⟨Z2770,(R Z6905 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z556 107),Z3875,(R Z7700 u94 94),(R u107 Z556 107)⟩,⟨Z1432,Z5205,Z1432,Z1432⟩,⟨(R u43 Z2216 43),Z5793,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2975,(R Z7010 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R Z905 u26 26),Z4340,Z7802,(R Z905 u26 26)⟩,⟨Z1604,Z5297,Z1604,Z1604⟩,⟨(R u45 Z2337 45),(R Z6553 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3182,(R Z7144 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7492 u94 94),(R u65 Z70 65)⟩,⟨Z1098,Z4708,Z1098,Z1098⟩,⟨Z1876,Z5472,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6838,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3713,Z7615,(R u8 Z357 8)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),Z5002,(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨Z2051,(R Z5691 u126 126),Z2051,Z2051⟩,⟨Z2830,(R Z6951 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4060,(R (R Z7733 u92 92) u94 94),(R (R Z617 u80 80) u92 92)⟩,⟨Z1490,(R Z5224 u87 87),Z1490,Z1490⟩,⟨(R u107 Z2240 107),Z5831,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),(R Z7031 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z962,(R Z4420 u87 87),Z7832,Z962⟩,⟨Z1630,Z5319,Z1630,Z1630⟩,⟨Z2456,(R Z6723 u70 70),Z2456,Z2456⟩,⟨Z3260,Z7166,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3553,(R Z7531 u94 94),Z141⟩,⟨Z1114,(R Z4935 u126 126),Z1114,Z1114⟩,⟨(R u109 Z1925 109),(R Z5508 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,Z6857,Z2664,Z2664⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3769,(R Z7648 u92 92),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1353 90),Z5024,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2067 8),Z5738,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u56 Z2850 56),(R Z6968 u70 70),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4119,(R Z7759 u92 92),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1534,Z5257,Z1534,Z1534⟩,⟨(R u107 Z2272 107),(R Z5990 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3079,Z7084,Z3079,Z3079⟩⟩,⟨⟨Z997,Z4532,Z7852,Z997⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5362,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),Z6743,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3276,Z7398,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z7431,(R u65 Z19 65)⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨Z1782,(R Z5417 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6797 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,Z7570,(R u1 Z195 1)⟩,⟨Z1160,Z4958,Z1160,Z1160⟩,⟨Z1981,(R (R Z5564 u87 87) u126 126),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z6886 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3848,Z7678,(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1408 u92 92),Z5050,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2176,Z5776,Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R Z6997 u70 70) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4252,(R Z7783 u94 94),(R u16 Z796 16)⟩,⟨Z1586,(R Z5283 u126 126),Z1586,Z1586⟩,⟨(R u109 Z2323 109),Z6160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3147 109),Z7115,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7467,(R u1 Z38 1)⟩,⟨Z1076,Z4664,Z1076,Z1076⟩,⟨Z1859,Z5453,Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6817,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z326,Z3675,(R Z7598 u94 94),Z326⟩,⟨(R u8 Z1209 8),(R (R Z4977 u87 87) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2028,Z5653,Z2028,Z2028⟩,⟨(R Z2783 u120 120),(R Z6934 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z565,Z3879,Z7708,Z565⟩,⟨(R Z1437 u26 26),Z5210,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2226 107),Z5808,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u126 126),(R Z7015 u70 70),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4362 u126 126),Z7808,(R u90 Z920 90)⟩,⟨Z1611,Z5302,Z1611,Z1611⟩,⟨(R u109 Z2360 109),(R Z6597 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3234,Z7151,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7502 u92 92),(R u1 Z91 1)⟩,⟨Z1102,Z4921,Z1102,Z1102⟩,⟨Z1881,Z5485,Z1881,Z1881⟩,⟨Z2628,(R Z6843 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3733,Z7623,(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1275 u26 26),(R Z5010 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u56 Z2055 56),(R Z5700 u126 126),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6955 u70 70),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4082,(R (R Z7737 u92 92) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1506,(R Z5228 u87 87),Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z5842,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3047,Z7050,Z3047,Z3047⟩⟩,⟨⟨(R Z984 u87 87),Z4484,Z7837,(R Z984 u87 87)⟩,⟨Z1638,Z5324,Z1638,Z1638⟩,⟨Z2482,(R Z6728 u70 70),Z2482,Z2482⟩,⟨Z3264,Z7170,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3575,(R Z7536 u94 94),Z161⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨Z1944,(R Z5529 u87 87),Z1944,Z1944⟩,⟨Z2674,Z6862,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z440 65),Z3797,(R Z7652 u94 94),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5030,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2077,(R Z5750 u126 126),Z2077,Z2077⟩,⟨(R u56 Z2854 56),(R (R Z6972 u70 70) u92 92),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z750,(R Z4200 u87 87),(R Z7764 u92 92),Z750⟩,⟨(R (R Z1544 u14 14) u26 26),Z5263,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z6008,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3090,Z7090,Z3090,Z3090⟩⟩,⟨⟨Z1001,Z4552,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5374,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z6751,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3280,Z7403,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R (R Z7444 u92 92) u94 94),(R u65 Z23 65)⟩,⟨(R Z1037 u92 92),Z4620,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1819 107),(R Z5422 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6805,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,Z7574,(R u65 Z231 65)⟩,⟨Z1164,Z4963,Z1164,Z1164⟩,⟨(R Z1991 u70 70),(R (R Z5570 u87 87) u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,(R (R Z6892 u70 70) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),Z3860,Z7683,(R u43 Z522 43)⟩,⟨Z1418,Z5193,Z1418,Z1418⟩,⟨Z2201,(R Z5781 u126 126),Z2201,Z2201⟩,⟨Z2946,(R (R Z7002 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4294,(R Z7788 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1590,Z5287,Z1590,Z1590⟩,⟨(R u109 Z2327 109),Z6336,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3169,(R (R Z7128 u92 92) u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z7481,(R u1 Z42 1)⟩,⟨(R Z1089 u87 87),Z4684,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1864,Z5459,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3683,(R Z7602 u94 94),(R Z348 u72 72)⟩,⟨(R u56 Z1216 56),Z4993,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2041,Z5669,Z2041,Z2041⟩,⟨Z2787,(R Z6941 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z582 16),Z3883,Z7719,(R u16 Z582 16)⟩,⟨Z1468,Z5214,Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z5815,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),(R Z7022 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4384 u87 87),Z7820,(R u90 Z927 90)⟩,⟨(R Z1620 u87 87),(R Z5310 u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6713 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3239,Z7158,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z7511,(R u65 Z117 65)⟩,⟨Z1106,Z4926,Z1106,Z1106⟩,⟨Z1885,Z5494,Z1885,Z1885⟩,⟨(R u56 Z2640 56),(R Z6847 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u8 Z365 8),Z3758,Z7628,(R u8 Z365 8)⟩,⟨(R u90 Z1283 90),Z5014,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 (R u8 Z2059 8) 56),Z5712,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2842 56),(R Z6960 u70 70),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4096,(R Z7743 u92 92),(R u109 Z659 109)⟩,⟨(R Z1513 u94 94),(R (R Z5233 u87 87) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),(R Z5855 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3065,(R Z7073 u94 94),Z3065,Z3065⟩⟩,⟨⟨Z989,Z4504,Z7843,Z989⟩,⟨(R u16 Z1644 16),(R Z5330 u87 87),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2486 u80 80),Z6734,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3268,(R Z7218 u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z177,Z3582,Z7542,Z177⟩,⟨(R (R Z1145 u70 70) u94 94),Z4944,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1956,(R Z5536 u87 87),Z1956,Z1956⟩,⟨(R Z2679 u120 120),Z6869,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3816,(R Z7656 u94 94),(R Z483 u26 26)⟩,⟨Z1365,Z5035,Z1365,Z1365⟩,⟨(R Z2097 u72 72),Z5756,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u56 Z2858 56),(R Z6976 u70 70),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4214,(R Z7768 u92 92),(R Z773 u80 80)⟩,⟨Z1574,Z5268,Z1574,Z1574⟩,⟨(R u45 Z2300 45),(R Z6044 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3100 u92 92),Z7095,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1005,Z4562,Z1005,Z1005⟩,⟨Z1754,(R Z5380 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6779,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u56 Z3284 56),(R Z7413 u92 92),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7452 u92 92),(R u65 Z27 65)⟩,⟨(R Z1041 u92 92),Z4630,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,(R Z5426 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z6809 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3639,Z7584,(R Z244 u70 70)⟩,⟨Z1168,(R Z4968 u87 87),Z1168,Z1168⟩,⟨(R Z1995 u70 70),(R (R Z5575 u87 87) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2749 56),(R Z6897 u70 70),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u107 Z547 107),Z3866,(R Z7692 u92 92),(R u107 Z547 107)⟩,⟨Z1422,Z5199,Z1422,Z1422⟩,⟨Z2206,(R Z5788 u126 126),Z2206,Z2206⟩,⟨(R Z2968 u26 26),(R (R Z7006 u70 70) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4316 u87 87),(R Z7792 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1597,Z5292,Z1597,Z1597⟩,⟨(R u45 Z2331 45),(R Z6458 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3176,(R Z7139 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7485,(R u65 Z63 65)⟩,⟨(R Z1094 u87 87),Z4700,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1870,Z5467,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3707,Z7607,(R Z352 u87 87)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4997,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2047,Z5681,Z2047,Z2047⟩,⟨(R u56 Z2796 56),(R Z6946 u70 70),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3962,Z7728,(R (R Z612 u80 80) u92 92)⟩,⟨Z1477,Z5219,Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z5825,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),(R Z7027 u70 70),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z957,(R Z4402 u87 87),Z7826,Z957⟩,⟨Z1625,Z5315,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6718 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3246,Z7162,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R Z7525 u92 92),(R u65 Z127 65)⟩,⟨Z1110,Z4930,Z1110,Z1110⟩,⟨Z1889,(R Z5501 u126 126),Z1889,Z1889⟩,⟨Z2648,(R Z6852 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z369 8),Z3762,(R (R Z7643 u92 92) u94 94),(R u8 Z369 8)⟩,⟨Z1306,(R Z5019 u126 126),Z1306,Z1306⟩,⟨(R u56 Z2063 56),Z5724,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2846 56),(R Z6964 u70 70),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4112,(R Z7753 u92 92),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1517 u94 94),Z5252,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2252 43),(R Z5866 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3074,Z7078,Z3074,Z3074⟩⟩,⟨⟨Z993,Z4516,Z7847,Z993⟩,⟨(R (R Z1673 u92 92) u94 94),Z5353,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2495 49),(R Z6739 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u56 Z3272 56),(R Z7261 u94 94),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z187,Z3591,Z7556,Z187⟩,⟨Z1150,Z4949,Z1150,Z1150⟩,⟨Z1964,(R Z5544 u87 87),Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6873,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3828,Z7666,(R u90 Z488 90)⟩,⟨Z1397,(R Z5040 u126 126),Z1397,Z1397⟩,⟨(R (R Z2101 u72 72) u120 120),Z5763,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u56 Z2862 56),(R Z6980 u70 70),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4228,(R Z7773 u94 94),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1578,Z5272,Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R (R Z6066 u70 70) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3104 u92 92),Z7104,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z1009,Z4572,Z1009,Z1009⟩,⟨Z1769,Z5387,Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R Z6784 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3309,Z7419,Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36402 ok36402)
