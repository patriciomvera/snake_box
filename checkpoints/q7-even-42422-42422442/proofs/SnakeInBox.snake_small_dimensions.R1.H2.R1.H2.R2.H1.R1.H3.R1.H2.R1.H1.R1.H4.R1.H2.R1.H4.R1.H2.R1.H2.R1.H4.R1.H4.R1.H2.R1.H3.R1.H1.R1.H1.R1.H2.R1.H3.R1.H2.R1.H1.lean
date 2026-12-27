import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s34212 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551833759) (lf 1098994321514725456) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 107762877825092) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 109960827043856) (lf 1006739467) (lf 1006739467)) (node (lf 3020251173) (lf 936823495659749384) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147913) (lf 765686710691774472) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 7231916403891613597738) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 109962706092076) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557072917) (lf 1004407180440879124) (lf 3557072917) (lf 3557072917)) (node (lf 44535523155985) (lf 8560054939110678544396) (lf 44535523155985) (lf 44535523155985)) (lf 1040503)) (node (node (lf 10671546515) (lf 94568603549726) (lf 10671546515) (lf 10671546515)) (node (lf 101717107974297) (lf 950356289807319082) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728663) (lf 9002812830075578630164) (lf 1728663) (lf 1728663)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 9298077847537477845046) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575601) (lf 7674476113383164837896) (lf 12953575601) (lf 12953575601)) (node (lf 942181) (lf 6494019616045590200356) (lf 942181) (lf 942181))) (node (node (lf 9887652990688889487364) (lf 7084387473004291375120) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 950356287794053132) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 8781478916191355863048) (lf 5302231115) (lf 5302231115)) (node (lf 17114718443) (lf 7674674293757002055728) (lf 17114718443) (lf 17114718443))) (node (node (lf 114910844559501) (lf 2080894) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098979476296319124) (lf 116010826072120) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085573265) (lf 7674728317161321299980) (lf 123709085573265) (lf 123709085573265)) (lf 2056315)) (node (node (lf 88520954912905) (lf 9298023791147809767454) (lf 88520954912905) (lf 88520954912905)) (node (lf 8254873643) (lf 1004400585250062384) (lf 8254873643) (lf 8254873643)) (node (lf 5973286937) (lf 765703206855852070) (lf 5973286937) (lf 5973286937)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 3825524745) (lf 9371864829330008408128) (lf 3825524745) (lf 3825524745)) (node (lf 125908377215173) (lf 801728703729385480) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 7010591500505180471332) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 138548666662936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 116009215311886) (lf 11879686289) (lf 11879686289)) (node (lf 59929625468941) (lf 720654015100207116) (lf 59929625468941) (lf 59929625468941)) (node (lf 130857454665904) (lf 9002866893062316474424) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1004396186398179364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1044923084010487822) (lf 1744981) (lf 1744981)) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 8265042159511796252716) (lf 1269787) (lf 1269787)) (node (lf 4362559533) (lf 950367285460631602) (lf 4362559533) (lf 4362559533)) (node (lf 104576584825608356753915930) (lf 936842191719497770) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342130966965354539) (lf 1004392885984198664) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13893165191) (lf 8781388844198808289288) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 6789194543922755797030) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764486) (lf 94568603549726) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213598867) (lf 1044957718626762766) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523139599) (lf 87970326347788) (lf 44535523139599) (lf 44535523139599)) (node (lf 112434676543674628493180980) (lf 1071984262045859944) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108257235077) (lf 116561655005256) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 950352991003951142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 828750302298963988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114833121)) (node (node (lf 88521357615247) (lf 123157785346106) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956091) (lf 1099000916973879352) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1044932980823097394) (lf 1810525) (lf 1810525)) (lf 3178813)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 7527136372163099492404) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1144019871287689374) (lf 1071984269629177960) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2089183) (lf 1098992669026058320) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 116007604420616) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 7231916385199915925512) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 9002803834970951778346) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 123156845821996) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740197) (lf 1071972719723921428) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 7231916387398939181068) (lf 53331750395977) (lf 53331750395977)) (lf 16577880247)) (node (node (lf 12282159239) (lf 105563719991326) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897460) (lf 950363986388828202) (lf 105565532897460) (lf 105565532897460)) (node (lf 2023623) (lf 747687708834709540) (lf 2023623) (lf 2023623)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 12215181446) (lf 9371810782835944980538) (lf 12215181446) (lf 12215181446)) (node (lf 12953526433) (lf 720654014831771656) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 6789194542823244169252) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270329483268) (lf 7527172381168909221904) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 792728653582860428) (lf 1004403881369075724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772278987) (lf 8560145008904202862600) (lf 15772278987) (lf 15772278987)) (node (lf 17114718415) (lf 855780693471903792) (lf 17114718415) (lf 17114718415))) (node (node (lf 114910844690577) (lf 109963242962996) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638441930803) (lf 116011631378500) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912724066449) (lf 936825695555420172) (lf 114912724066449) (lf 114912724066449)) (lf 16980599027)) (node (node (lf 119307280490633) (lf 98967589650476) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610995) (lf 1004407182319927344) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 855775199403425830) (lf 14564368537) (lf 14564368537)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 3288637449) (lf 9298113881832055013440) (lf 3288637449) (lf 3288637449)) (node (lf 125907840311429) (lf 1044923083607834632) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 9002839860469435924516) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593089371192508422) (lf 100065759117336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289668611578937106450) (lf 950350790370050062) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 112713566560397) (lf 8559928838321111941132) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 8560226100085774745656) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 112162668904506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1004400584444756004) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 6493992582353198022670) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2089087)) (node (node (lf 10671579283) (lf 9298113870836938735660) (lf 10671579283) (lf 10671579283)) (node (lf 8389091373) (lf 116010422992946) (lf 8389091373) (lf 8389091373)) (node (lf 2056413) (lf 801737501433020464) (lf 2056413) (lf 2056413)) (lf 3162411))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 1004396184519131144) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 6789149491433807593480) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 8560090982201348735014) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 102265185058846) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376486105234) (lf 1098994317085540366) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 100949364644900102929465358) (lf 6493992581253686394892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664461525)) (node (node (lf 954846693886673028) (lf 116561923440716) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543159) (lf 1004403883113906214) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 6567779561946705330196) (lf 729111) (lf 729111)) (lf 2072769)) (node (node (lf 105014032031887) (lf 112163071557696) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 1044951124778221630) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 936849888300892216) (lf 6241820749) (lf 6241820749)) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9298077846437966217268) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 5239505895649074839560) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457348696) (lf 134151156957292) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10403045515) (lf 98965710602256) (lf 10403045515) (lf 10403045515)) (node (lf 7315267629) (lf 1004380791624548364) (lf 7315267629) (lf 7315267629)) (node (lf 128107132035209) (lf 9002803816279254106120) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 882798992701292586) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 1523770) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 116009618112550) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396576851988690042896) (lf 9002803818478277361676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1144050111280365750)) (node (node (lf 10330573028832560988180) (lf 7822230222052832739358) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532881048) (lf 1004417077522071594) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 828752502127525924) (lf 6510288981) (lf 6510288981)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375686) (lf 9298113878533520130106) (lf 126456052375686) (lf 126456052375686)) (node (lf 46734412161093) (lf 720657313366704136) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 8560081973902582349860) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 98966247473176) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 950373879980359692) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 8560226073697495678984) (lf 1679437) (lf 1679437)) (node (lf 16040927409) (lf 8560226095687728234544) (lf 16040927409) (lf 16040927409))) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 127558315409512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 9003056020057410568204) (lf 15101206729) (lf 15101206729)) (lf 17114816747)) (node (node (lf 119309428072601) (lf 109962706092076) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001260109995) (lf 116010288775216) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008925627771322520) (lf 91270203408422) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 7046733833) (lf 950336496316022792) (lf 7046733833) (lf 7046733833)) (node (lf 1026937276696404100) (lf 6272631650169745866760) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547845) (lf 8560172045895129923620) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 138548666662936) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357227327506) (lf 950357387439915022) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 121509793800333) (lf 666609717912698892) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 9003056044246666379320) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836929063844724740) (lf 139650460008506) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 1004407181514620964) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 7674674275065304383502) (lf 119311307415701) (lf 119311307415701)) (lf 14093884494345342271550)) (node (node (lf 12550627467) (lf 102266795671606) (lf 12550627467) (lf 12550627467)) (node (lf 8389042221) (lf 950373882933149752) (lf 8389042221) (lf 8389042221)) (node (lf 1826971) (lf 936845490254381104) (lf 1826971) (lf 1826971)) (lf 3178801))) (node (node (node (lf 110511187370117) (lf 83572547584016) (lf 110511187370117) (lf 110511187370117)) (node (lf 128655344107691) (lf 1004400582565707784) (lf 128655344107691) (lf 128655344107691)) (node (lf 99135754527527676485877828) (lf 747672312182259720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 8560145025396877279270) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398543) (lf 116558836432926) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187621) (lf 950350790772703252) (lf 3557187621) (lf 3557187621)) (node (lf 8781650092566125297862) (lf 738667311950757900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135041812513980628)) (node (node (lf 954862087250813060) (lf 116562057658446) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 1044951123167608870) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038938879508502) (lf 9002749779680795328532) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 113263388508236) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405495) (lf 1099000917376532542) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 1098979474886524984) (lf 15101305037) (lf 15101305037)) (lf 3506497)))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 98967590576260) (lf 7527109351664846848054) (lf 98967590576260) (lf 98967590576260)) (node (lf 106115691389105) (lf 6272523563778688778248) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272225) (lf 7674593222366639472676) (lf 15101272225) (lf 15101272225))) (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 950349690724188172) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 7010591485112017682440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824868412175078228012) (lf 1098971775352274986) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 97316510998665) (lf 1687630) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 116010289201200) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573321) (lf 8560117989505461846028) (lf 123709085573321) (lf 123709085573321)) (lf 1693418338862825528)) (node (node (lf 101715094462613) (lf 7084387480700872769566) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840811) (lf 122606955888682) (lf 3959840811) (lf 3959840811)) (node (lf 6510288969) (lf 1044925284241702948) (lf 6510288969) (lf 6510288969)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 8265042170506912530496) (lf 7046750245) (lf 7046750245)) (node (lf 11953940565911115702276) (lf 738678308946083848) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315726437) (lf 6789203550022498926628) (lf 7315726437) (lf 7315726437))) (node (node (lf 774698310208405636) (lf 109961363914776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477585) (lf 122604942622732) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 1044909887589253128) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908945) (lf 1098975073887158320) (lf 1908945) (lf 1908945))) (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 134154579869812) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 792721504877281294) (lf 696403) (lf 696403)) (lf 9372081034555501134010)) (node (node (lf 7969822190145161576596) (lf 139649520484396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 1099000916437008432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 680011) (lf 801734202898137130) (lf 680011) (lf 680011)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 7046897673) (lf 950340894362599432) (lf 7046897673) (lf 7046897673)) (node (lf 13893181639) (lf 7231862342004387381256) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 9002947946860493013028) (lf 1892455) (lf 1892455))) (node (node (lf 711647915559436422) (lf 7379535382582227583000) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816485367955) (lf 1004407180038225934) (lf 102816485367955) (lf 102816485367955)) (node (lf 990906280989769868) (lf 792721504743063564) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389566549) (lf 8560226103384309628990) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 116009483468836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 747685509006147604) (lf 134704470204565) (lf 134704470204565)) (lf 17114783935)) (node (node (lf 10551960982613777399830) (lf 139650191573046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423205656265392172) (lf 116010825646136) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 2056395) (lf 1098975076840013872) (lf 2056395) (lf 2056395)) (lf 3309875))) (node (node (node (lf 900803497552822404) (lf 98965710602256) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 1004407179635572744) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 6789167505832317108232) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 1044926380263669798) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 1409068) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639461) (lf 1004399483859370004) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092016033906830) (lf 8560036924712169029644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298262528114529304756)) (node (node (lf 10268893331) (lf 138552693194836) (lf 10268893331) (lf 10268893331)) (node (lf 532537) (lf 1071972720931880998) (lf 532537) (lf 532537)) (node (lf 2023641) (lf 792714905525813268) (lf 2023641) (lf 2023641)) (lf 3285391)) (node (node (lf 106113677910169) (lf 139651667968076) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 1071972722945146948) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 1071961175657136190) (lf 16980353229) (lf 16980353229)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 139653010145376) (lf 123705863905425) (lf 123705863905425)) (node (lf 864796144299327646) (lf 127557509677160) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 1044949473497514064) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 112159850332176) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 1004417075240370184) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 9002776794681489833992) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 7674638261661448142890) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605734408) (lf 112161729380396) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852171301) (lf 950367283447365652) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 765688909715030028) (lf 53331750412361) (lf 53331750412361)) (lf 974903)) (node (node (lf 12282159251) (lf 98966650126366) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 950357389318963242) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 7674674278363839266836) (lf 1827015) (lf 1827015)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7379562422871689527354) (lf 1368103) (lf 1368103)) (node (lf 12953575585) (lf 8559919828922833928200) (lf 12953575585) (lf 12953575585)) (node (lf 876647) (lf 7674611236765148987428) (lf 876647) (lf 876647))) (node (node (lf 81000834017446539126980612) (lf 7527109330774125920272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1004399483322499084) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 9002839845076273135624) (lf 13893214411) (lf 13893214411)) (node (lf 16040943823) (lf 8560118009296671146032) (lf 16040943823) (lf 16040943823))) (node (node (lf 97317584773257) (lf 100067638165556) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098977826827436180) (lf 122607895838776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027448465) (lf 8560172032700990390284) (lf 14027448465) (lf 14027448465)) (lf 8523849851)) (node (node (lf 101715631349909) (lf 9371810767442782191646) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576115755) (lf 950360688256548912) (lf 34638576115755) (lf 34638576115755)) (node (lf 729113) (lf 792724804620124198) (lf 729113) (lf 729113)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 7046897703) (lf 7822347334334842257472) (lf 7046897703) (lf 7046897703)) (node (lf 117111478853765) (lf 828750301493657608) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 7674674287159932289060) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648401540) (lf 139648178307096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460881) (lf 122606285078542) (lf 12953460881) (lf 12953460881)) (node (lf 100344237589254090412032012) (lf 6493893502061884063756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 7674728341350577111096) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 950356289404665892) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327672045589) (lf 87970460565518) (lf 64327672045589) (lf 64327672045589)) (lf 16980599029)) (node (node (lf 2080595987) (lf 7600977387255553949740) (lf 2080595987) (lf 2080595987)) (node (lf 8389140539) (lf 950373882530496562) (lf 8389140539) (lf 8389140539)) (node (lf 1827037) (lf 1044928582776586282) (lf 1827037) (lf 1827037)) (lf 3162407))) (node (node (node (lf 4899086345) (lf 3359103) (lf 4899086345) (lf 4899086345)) (node (lf 1342130966025822218) (lf 950350789967396872) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 15503777927) (lf 9002749773083725561864) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 7010555472807673069606) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 1294366) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 837769598330101906) (lf 116008007073806) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 61028331806735) (lf 1071944681640542220) (lf 61028331806735) (lf 61028331806735)) (lf 139104664576213)) (node (node (lf 117110136316053) (lf 138551887888456) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 1004399485067329574) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 936836693356052500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089185)) (node (node (lf 105014166282395) (lf 138550948364346) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356211743) (lf 1004410481794383934) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 1098976176351641650) (lf 6510321749) (lf 6510321749)) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 7822284277342989189172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 1099005866588143720) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826975) (lf 127554087125096) (lf 1826975) (lf 1826975))) (node (node (lf 10403029131) (lf 139647641436176) (lf 10403029131) (lf 10403029131)) (node (lf 3288703013) (lf 122604674187272) (lf 3288703013) (lf 3288703013)) (node (lf 119310502109321) (lf 7674638242969750470664) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 828755797172748330) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 139649520484396) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 1098994317488193556) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 7674638245168773726220) (lf 44535388905489) (lf 44535388905489)) (lf 17114783975)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 1004407181917274154) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1630359) (lf 765702107344224292) (lf 1630359) (lf 1630359)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 15436529831) (lf 7527172404258653405242) (lf 15436529831) (lf 15436529831)) (node (lf 12953460897) (lf 6493893499862860808200) (lf 12953460897) (lf 12953460897)) (node (lf 1925349) (lf 7010555471708161441828) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 86871619387416) (lf 95117487743115) (lf 95117487743115)) (node (lf 96768634470540) (lf 950363984375562252) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893197963) (lf 7674728314962298044424) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712696983758) (lf 7674728336952530599984) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6493974569610265067656) (lf 112162266251316) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 116012436684880) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206733) (lf 9002947933666353479692) (lf 15101206733) (lf 15101206733)) (lf 16980599019)) (node (node (lf 119309428007061) (lf 100067101294636) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911211163) (lf 950367285326413872) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 882796797167697958) (lf 15101272265) (lf 15101272265)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 7046832165) (lf 9298077857433082495048) (lf 7046832165) (lf 7046832165)) (node (lf 125908377182341) (lf 87970057912328) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 8560145024297365651492) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 105563317338136) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357227335731) (lf 1004393985898496014) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 121510062301381) (lf 6493920523659648335884) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846332147) (lf 936849884811231288) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 950360687451242532) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 8560027918612425900046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544902529118)) (node (node (lf 10671579275) (lf 112162266251316) (lf 10671579275) (lf 10671579275)) (node (lf 4362510381) (lf 1098994319501459506) (lf 4362510381) (lf 4362510381)) (node (lf 1810587) (lf 828759099197292592) (lf 1810587) (lf 1810587)) (lf 3244331))) (node (node (node (lf 110511187370119) (lf 3473791) (lf 110511187370119) (lf 110511187370119)) (node (lf 129204227498123) (lf 950356287525617672) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 7010510420318724866056) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7010591501604692099110) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 109961766567966) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089973376620322962) (lf 116009215361044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131405532717255) (lf 6789140486433576091660) (lf 131405532717255) (lf 131405532717255)) (lf 139104664461493)) (node (node (lf 954862087250813074) (lf 123158993305676) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655833) (lf 950363986120392742) (lf 3825655833) (lf 3825655833)) (node (lf 974919) (lf 6789140490831622602772) (lf 974919) (lf 974919)) (lf 1843393)) (node (node (lf 105014031999119) (lf 113262583201856) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 1044957721847988286) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 1044936279357980728) (lf 8389369941) (lf 8389369941)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608644) (lf 9298113875234985246772) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592305) (lf 720652915320127496) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457348688) (lf 6494001601647080685604) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 950340894631034892) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 6789203534629336137736) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788191944845590572) (lf 8560226092389193351210) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 97317584773263) (lf 1572928) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322573461) (lf 122606687879206) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 8560090967907697573900) (lf 114912858317001) (lf 114912858317001)) (lf 7986815033)) (node (node (lf 10330573028832560988168) (lf 9297969747952281223198) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 1044951123436044330) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 855774099891798052) (lf 5973385289) (lf 5973385289)) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 7527172407557188288576) (lf 3288653861) (lf 3288653861)) (node (lf 46734143692805) (lf 6789068426640514777096) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 792723701618835492) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 100065759117336) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477613) (lf 1044951121422778380) (lf 4362477613) (lf 4362477613)) (node (lf 42336231399437) (lf 936823496532164616) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958097) (lf 936845486764720176) (lf 1958097) (lf 1958097))) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104703966975552176150) (lf 14161281132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 1098955282677858316) (lf 123709085524113) (lf 123709085524113)) (lf 17114816699)) (node (node (lf 119309428007049) (lf 113261241024556) (lf 119309428007049) (lf 119309428007049)) (node (lf 855786745484361882) (lf 122607358541872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761931) (lf 1071947981517602854) (lf 761931) (lf 761931)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 3825606665) (lf 1004379691844468744) (lf 3825606665) (lf 3825606665)) (node (lf 1026937276964839556) (lf 6493992579054663139336) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547813) (lf 882795694166409252) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 139648178307096) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619602099) (lf 950360685974847502) (lf 102816619602099) (lf 102816619602099)) (node (lf 990906280989769924) (lf 738678309214519308) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846315699) (lf 1098979471933669432) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 109964048269376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 950367284521107492) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 8560117990604973473806) (lf 134704738771093) (lf 134704738771093)) (lf 17114816751)) (node (node (lf 837756402512576650) (lf 105565330604086) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1423172670513905708) (lf 1004417078461595704) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1728715) (lf 1044931881311469616) (lf 1728715) (lf 1728715)) (lf 3211569))) (node (node (node (lf 110511187435657) (lf 86871082516496) (lf 110511187435657) (lf 110511187435657)) (node (lf 128654404575370) (lf 950360685572194312) (lf 128654404575370) (lf 128654404575370)) (node (lf 99135754527523827993837576) (lf 8781397851398063046664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 8560172046994641551398) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 123155906297886) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187605) (lf 1004393986301149204) (lf 3557187605) (lf 3557187605)) (node (lf 8191291231262545068174) (lf 9002749775282748817420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135041812513980596)) (node (node (lf 2080579607) (lf 123159127523406) (lf 2080579607) (lf 2080579607)) (node (lf 466997) (lf 1044957720237375526) (lf 466997) (lf 466997)) (node (lf 1777875) (lf 6789149498030877360148) (lf 1777875) (lf 1777875)) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 116561923440716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405471) (lf 950373883738456132) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980386013) (lf 936853186835775550) (lf 16980386013) (lf 16980386013)) (lf 3522881)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 125356406571173) (lf 9297996782744185028662) (lf 125356406571173) (lf 125356406571173)) (node (lf 106115691389089) (lf 6493884492663606050824) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101206689) (lf 8560036937906308562980) (lf 15101206689) (lf 15101206689))) (node (node (lf 7453250302387237781643) (lf 116557896908816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 1004392886252634124) (lf 7315234829) (lf 7315234829)) (node (lf 8560262138234951729288) (lf 7674674271766769500168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944442740780) (lf 6789203556619568693296) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 114908697043081) (lf 1736788) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 122607358967856) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448521) (lf 828739304498331660) (lf 14027448521) (lf 14027448521)) (lf 1693418338862694456)) (node (node (lf 88520954929289) (lf 7379562407478526738462) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840795) (lf 1071972721200316458) (lf 3959840795) (lf 3959840795)) (node (lf 794713) (lf 90170691780644) (lf 794713) (lf 794713)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 3825606695) (lf 9298059838636526469184) (lf 3825606695) (lf 3825606695)) (node (lf 117111747322053) (lf 747685508200841224) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 7010564478907416199204) (lf 7047258181) (lf 7047258181))) (node (node (lf 918813498284261508) (lf 112160387203096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369129474381414416) (lf 1071972719187050508) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 59928820162573) (lf 8781695088973470040072) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908913) (lf 9002839868166017318962) (lf 1908913) (lf 1908913))) (node (node (lf 1812111379) (lf 112162400469046) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 950350791846445092) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 828750301896310798) (lf 1745107) (lf 1745107)) (lf 2072701)) (node (node (lf 7969822186296669536392) (lf 9297969755648862617644) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126002723126591642) (lf 950360688390766642) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 679963) (lf 828755800662409258) (lf 679963) (lf 679963)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786848186376) (lf 116009215262728) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15503794375) (lf 7674584199774221926408) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 1044925280752042020) (lf 7449944167) (lf 7449944167))) (node (node (lf 7600770206283894702214) (lf 7527109335172172431384) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213615283) (lf 950367283044712462) (lf 133603213615283) (lf 133603213615283)) (node (lf 990904631520952460) (lf 828750301762093068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566517) (lf 936856481880997956) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 122606553235492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 765699907515662356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114718399)) (node (node (lf 10551960982613777399822) (lf 105565599039546) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 122607895412792) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 828760198708920370) (lf 1663131) (lf 1663131)) (lf 3359031))) (node (node (node (lf 900803498022609030) (lf 100065222246416) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288703019) (lf 950367282642059272) (lf 3288703019) (lf 3288703019)) (node (lf 128106595147973) (lf 7231889363602151653384) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 8781695105466144456742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035244958226898321416) (lf 98967589650476) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825639445) (lf 950357387842568212) (lf 3825639445) (lf 3825639445)) (node (lf 1712209) (lf 6494019602851450667020) (lf 1712209) (lf 1712209)) (lf 1135041811574325428)) (node (node (lf 10671562903) (lf 139652204838996) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1071979318001647654) (lf 4362543129) (lf 4362543129)) (node (lf 1777815) (lf 6789203541226405904404) (lf 1777815) (lf 1777815)) (lf 3318163)) (node (node (lf 123705863954585) (lf 139651802185806) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 1098994320709419076) (lf 105015911309471) (lf 105015911309471)) (node (lf 1135030266232471756) (lf 1098982773421408318) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293509))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 139654889193596) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1144019871287689398) (lf 127558314983528) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843423) (lf 114359947591760) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 3020251149) (lf 1044951121154342920) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035269) (lf 6789194527430081380360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 8560081977201117233194) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 113261241024556) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171285) (lf 1044951121959649300) (lf 7852171285) (lf 7852171285)) (node (lf 44535523123217) (lf 6567833600744187363340) (lf 44535523123217) (lf 44535523123217)) (lf 8523800631)) (node (node (lf 10671546503) (lf 100066161770526) (lf 10671546503) (lf 10671546503)) (node (lf 106115288703129) (lf 950360687853895722) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023647) (lf 8560117993903508357140) (lf 2023647) (lf 2023647)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 1324114369164140550) (lf 7600923351756606799930) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 106115288670369) (lf 630578721870413832) (lf 106115288670369) (lf 106115288670369)) (node (lf 942187) (lf 8560054952304818077732) (lf 942187) (lf 942187))) (node (node (lf 9887797121270329483274) (lf 7527136352371890192400) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 792728653582860428) (lf 950357387305697292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772262603) (lf 7231979435594699227144) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 828759095707631664) (lf 17114718439) (lf 17114718439))) (node (node (lf 114909770817673) (lf 102266661453876) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098979476296204436) (lf 116011228725310) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085556937) (lf 882782500026875916) (lf 123709085556937) (lf 123709085556937)) (lf 8523833403)) (node (node (lf 119307817394325) (lf 9371846796239801221150) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 1004403883784994864) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 801732003874881574) (lf 15101272277) (lf 15101272277)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3228021) (lf 2617368583) (lf 2617368583)) (node (lf 7046750217) (lf 8265069192104676802624) (lf 7046750217) (lf 7046750217)) (node (lf 125908377247941) (lf 855771899257929736) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 8560118002699601379364) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 7084261376612771282968) (lf 1171471) (lf 1171471)) (node (lf 105564995944592) (lf 950349690858405902) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724082885) (lf 6789041407241773760524) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255348851) (lf 8560172056890246201400) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 1004399484933111844) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1071944681774759950) (lf 64327135043605) (lf 64327135043605)) (lf 16980549853)) (node (node (lf 2080595979) (lf 8265060173910305767468) (lf 2080595979) (lf 2080595979)) (node (lf 3959857197) (lf 1044951123972915250) (lf 3959857197) (lf 3959857197)) (node (lf 1810643) (lf 93469226663978) (lf 1810643) (lf 1810643)) (lf 3326247))) (node (node (node (lf 4899151881) (lf 3383707) (lf 4899151881) (lf 4899151881)) (node (lf 10994736881380184383498) (lf 1004393985495842824) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1035941177416278150) (lf 6494001586253917896712) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257831) (lf 7674638259462424887334) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 98966650126366) (lf 1187857) (lf 1187857)) (node (lf 1089973376620331187) (lf 122605076840462) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 100949364644900102929465414) (lf 6125057699778824273932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664576181)) (node (node (lf 117110136283269) (lf 139651399532616) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 950357389050527782) (lf 3825655861) (lf 3825655861)) (node (lf 729159) (lf 1044923084413141012) (lf 729159) (lf 729159)) (lf 2089153)) (node (node (lf 88521357582479) (lf 139650460008506) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956087) (lf 936853181668393022) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 855785095008075832) (lf 6510321741) (lf 6510321741)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 9298023803242437673012) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1144019321196298398) (lf 1099005867393450088) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 1071984265401319528) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1071972718918615048) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8560081958509419560968) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 7674728333653995716650) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 1474612) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702591025331) (lf 116009483894820) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395921) (lf 8560081960708442816524) (lf 53331750395921) (lf 53331750395921)) (lf 17114783927)) (node (node (lf 31337759285257) (lf 138549069316126) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040857240) (lf 950367284923760682) (lf 101717040857240) (lf 101717040857240)) (node (lf 2023575) (lf 792723705108496420) (lf 2023575) (lf 2023575)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 15436406918) (lf 9298059835337991585850) (lf 15436406918) (lf 15436406918)) (node (lf 869299194036617376) (lf 7674485120582419595272) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990885) (lf 7231916400593078714404) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 94568200896536) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119165653132) (lf 1004407179904008204) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772246155) (lf 8560172030501967134728) (lf 15772246155) (lf 15772246155)) (node (lf 1958121) (lf 8560172052492199690288) (lf 1958121) (lf 1958121))) (node (node (lf 7674566190327676371080) (lf 116560312827956) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638441930791) (lf 122609506451536) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 1044912086612508684) (lf 123709085556881) (lf 123709085556881)) (lf 16980598971)) (node (node (lf 101715631349897) (lf 102266124582956) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528610987) (lf 1044951123838697520) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272217) (lf 936839992696242214) (lf 15101272217) (lf 15101272217)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 3825508361) (lf 9298113888429124780108) (lf 3825508361) (lf 3825508361)) (node (lf 954875284611965060) (lf 1098966279136378888) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241477) (lf 855774096402137124) (lf 15638241477) (lf 15638241477))) (node (node (lf 113809185431691) (lf 109961363914776) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158069854226) (lf 950352989393338382) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 114912724033677) (lf 7674512144379207122956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 9002947957855609290808) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801122323) (lf 123157785346106) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841239) (lf 1004403882979688484) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007239381) (lf 6789194530728616263694) (lf 134705007239381) (lf 134705007239381)) (lf 14093884496544902398014)) (node (node (lf 12550660251) (lf 116560312827956) (lf 12550660251) (lf 12550660251)) (node (lf 8389140533) (lf 1004407182856798264) (lf 8389140533) (lf 8389140533)) (node (lf 1827019) (lf 855780696961564720) (lf 1827019) (lf 1827019)) (lf 3260715))) (node (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167022219) (lf 1004399483054063624) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 7674593206973476683784) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7674674288259443916838) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 112160789856286) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 122606285127700) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 7674584201973245181964) (lf 113813078204559) (lf 113813078204559)) (lf 139104664330421)) (node (node (lf 7822230218758660702340) (lf 138552156323916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466999) (lf 1004407181648838694) (lf 466999) (lf 466999)) (node (lf 581655) (lf 7010501419716539875348) (lf 581655) (lf 581655)) (lf 139654889996480)) (node (node (lf 8191075032088930599054) (lf 138551351017536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705567) (lf 122608298065982) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 101165808058424) (lf 8389369933) (lf 8389369933)) (lf 3375425)))) (node (node (node (node (lf 80273610948740) (lf 3359067) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517413499013) (lf 9371900851529957670964) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 6051162634893771505672) (lf 4362543153) (lf 4362543153)) (node (lf 1585320401457315920) (lf 6789149506826970382372) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 116009215295500) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769540) (lf 7674647250169005228040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429720636300764741676) (lf 936842188229836842) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 1638472) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973625493) (lf 116009886548010) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 7231952416195958210572) (lf 123709085573325) (lf 123709085573325)) (lf 7852597305)) (node (node (lf 10330573028832560971784) (lf 6863008537417445982238) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228341811) (lf 1044957720505810986) (lf 4228341811) (lf 4228341811)) (node (lf 729173) (lf 882795697656070180) (lf 729173) (lf 729173)) (lf 3440913))) (node (node (node (lf 11074117765) (lf 3260781) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 7600959383852160712768) (lf 3825524773) (lf 3825524773)) (node (lf 11953940561512800755716) (lf 7674512142180183867400) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 133056612319460) (lf 8781442902787499622436) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 1044957718492545036) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710733) (lf 8781587002582412951560) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958065) (lf 1044931877821808688) (lf 1958065) (lf 1958065))) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 14966587500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027399313) (lf 738678309348737038) (lf 14027399313) (lf 14027399313)) (lf 16846315707)) (node (node (lf 6789122479188201341064) (lf 123156845821996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078634) (lf 1071979318672736304) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007709) (lf 1098969579281874982) (lf 1007709) (lf 1007709)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 7046897713) (lf 950337595827666952) (lf 7046897713) (lf 7046897713)) (node (lf 1630279) (lf 6789140484234552836104) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8560226089090658467876) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 7084360455804573614104) (lf 113810124955787) (lf 113810124955787)) (node (lf 100617462112403) (lf 1004403881503293454) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117504253868195217548) (lf 747685508469276684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056519836713138) (lf 7674728344649111994430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 112163071557696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 1044951123033391140) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1044913186124136462) (lf 134705007206597) (lf 134705007206597)) (lf 17114816703)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 11658900736126495391788) (lf 1044951124375568440) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 2056403) (lf 96767761547312) (lf 2056403) (lf 2056403)) (lf 3162419))) (node (node (node (lf 684626317392527492) (lf 94567664025616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944578930204810) (lf 1004403881100640264) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 99135754527527676485877768) (lf 9002758780282980319240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860233) (lf 8560226090190170095654) (lf 860233) (lf 860233))) (node (node (lf 44531361882121) (lf 138549069316126) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852171315) (lf 950352989795991572) (lf 7852171315) (lf 7852171315)) (node (lf 8781650092566125297806) (lf 6494001588452941152268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135041812513849524)) (node (node (lf 3691192343) (lf 138552290541646) (lf 3691192343) (lf 3691192343)) (node (lf 3825639449) (lf 116009617686566) (lf 3825639449) (lf 3825639449)) (node (lf 1827033) (lf 6567833605142233874452) (lf 1827033) (lf 1827033)) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 123158993305676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 1044951125180874820) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1044939577892864062) (lf 14832804045) (lf 14832804045)) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642884) (lf 9371810780636921724982) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575609) (lf 6789032397843495747592) (lf 12953575609) (lf 12953575609)) (node (lf 8302034753247350751392) (lf 747687705345048612) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 950350790235832332) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 8560117987306438590472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 8560090987698906873904) (lf 1957999) (lf 1957999))) (node (node (lf 97317584773261) (lf 1835104) (lf 97317584773261) (lf 97317584773261)) (node (lf 828761849185206420) (lf 116010423418930) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858284177) (lf 9002839847275296391180) (lf 114912858284177) (lf 114912858284177)) (lf 1693418338057388088)) (node (node (lf 101715631349911) (lf 7527136360068471586846) (lf 101715631349911) (lf 101715631349911)) (node (lf 8254873651) (lf 1098994318964588586) (lf 8254873651) (lf 8254873651)) (node (lf 6510288921) (lf 1071946882005975076) (lf 6510288921) (lf 6510288921)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 3288653833) (lf 7600977398250670227520) (lf 3288653833) (lf 3288653833)) (node (lf 125907840344261) (lf 765699906710355976) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 7674647265562168016932) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 113259898847256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1098994316951322636) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132458639373) (lf 9003056017858387312648) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638077617) (lf 8560145035292481929272) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 1004393987374891044) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 855771899660582926) (lf 1990867) (lf 1990867)) (lf 8389615725)) (node (node (lf 7969822190145161576584) (lf 7527172396562072010796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227823600260169882) (lf 1004403883919212594) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 855777398426681386) (lf 614427) (lf 614427)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 122606285029384) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 8560027915313891016712) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 8781695104366632828964) (lf 7449927719) (lf 7449927719))) (node (node (lf 927820697673220230) (lf 7822257240352062128152) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 1004417075643023374) (lf 102816619585683) (lf 102816619585683)) (node (lf 990906280989720716) (lf 936836692819181580) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7852433461) (lf 1044942872938086468) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 138551351017536) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 1071979317867429924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 792721505279934484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777367054) (lf 113262180548666) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 1071979319209607224) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 855781796473192498) (lf 2056347) (lf 2056347)) (lf 3424567))) (node (node (node (lf 900803498022609028) (lf 102264245534736) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131661) (lf 936823494854443016) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 7674611221371986198536) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1098969576329019430) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 100067101294636) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852204085) (lf 950360686377500692) (lf 7852204085) (lf 7852204085)) (node (lf 44535523156041) (lf 6789167508031340363788) (lf 44535523156041) (lf 44535523156041)) (lf 2023543)) (node (node (lf 10268893319) (lf 138553498501216) (lf 10268893319) (lf 10268893319)) (node (lf 466969) (lf 1098994318696153126) (lf 466969) (lf 466969)) (node (lf 1728711) (lf 7010564470111323176980) (lf 1728711) (lf 1728711)) (lf 3350935)) (node (node (lf 106113677910161) (lf 123159530176596) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866551) (lf 116012436258896) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 936856485370658884) (lf 794719) (lf 794719)) (lf 3408201))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3440975) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1008894837821472912) (lf 7379562419573154644020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9371810785588751548574) (lf 1071984268823871592) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1827023) (lf 1071971071261786192) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 123154966773776) (lf 5033517067) (lf 5033517067)) (node (lf 7315234859) (lf 1044957718224109576) (lf 7315234859) (lf 7315234859)) (node (lf 114912455598217) (lf 7010555456314998652936) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 792727000153718826) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992845) (lf 116559775957036) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987297813) (lf 116008409726996) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 6789194529629104635916) (lf 53331750412305) (lf 53331750412305)) (lf 17114783987)) (node (node (lf 12282224791) (lf 102265185058846) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495992472) (lf 1004403883382341674) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826967) (lf 9002839851673342902292) (lf 1826967) (lf 1826967)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 9298023806540972556346) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526449) (lf 9002641686692668473352) (lf 12953526449) (lf 12953526449)) (node (lf 1594336947366314084) (lf 765702103854563364) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9887797121270128132100) (lf 9298023783451228373008) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 96768634470564) (lf 950360685840629772) (lf 96768634470564) (lf 96768634470564)) (node (lf 13758980235) (lf 7674701293364533772296) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 7674701315354766327856) (lf 16040911055) (lf 16040911055))) (node (node (lf 114910844559497) (lf 105565196386356) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 122608298491966) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 8560226075896518934540) (lf 14027432137) (lf 14027432137)) (lf 17114833147)) (node (node (lf 101715094446217) (lf 9298113863140357341214) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 950363986791481392) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 828753601639153702) (lf 14564368585) (lf 14564368585)) (lf 3473689))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 3825606693) (lf 8265096213702441074752) (lf 3825606693) (lf 3825606693)) (node (lf 117111747289221) (lf 936836692550746120) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 828752498637864996) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 98966247473176) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 1004392886386851854) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 7674485122781442850828) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679219) (lf 882806689282687032) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 109963645616186) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 950357388916310052) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 1098966279539032078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139105000128732)) (node (node (lf 3959676955) (lf 8265069181109560524844) (lf 3959676955) (lf 3959676955)) (node (lf 8389091381) (lf 1044957721042681906) (lf 8389091381) (lf 8389091381)) (node (lf 1810635) (lf 1098971778305130538) (lf 1810635) (lf 1810635)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 950352988990685192) (lf 102815948431499) (lf 102815948431499)) (node (lf 1646665) (lf 6567788562548890320904) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560081975002093977638) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 100066161770526) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177462849682) (lf 1071979316391034894) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 100948774286038799349235726) (lf 6272631652368769122316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134706483601589)) (node (node (lf 810731505810817156) (lf 113263388508236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 950360687585460262) (lf 4362543159) (lf 4362543159)) (node (lf 974937) (lf 1098966279941685268) (lf 974937) (lf 974937)) (lf 2072801)) (node (node (lf 105014166282383) (lf 109964048269376) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 1004417078864248894) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 882806692772347960) (lf 8389402717) (lf 8389402717)) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 7527172400960118521908) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1581121) (lf 134154579509356) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1099005863165591656) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 94567664025616) (lf 13624254603) (lf 13624254603)) (node (lf 3288702989) (lf 1098994316682887176) (lf 3288702989) (lf 3288702989)) (node (lf 119311039013001) (lf 792708308456046600) (lf 119311039013001) (lf 119311039013001)) (node (lf 1126030764498567338) (lf 8560172049193664806954) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 97316511015049) (lf 1490998) (lf 97316511015049) (lf 97316511015049)) (node (lf 99517816152213) (lf 122606553661476) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 792710507479302156) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943)) (node (node (lf 10330428896601853558792) (lf 139648580960286) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565532897432) (lf 950373881993625642) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798002143725928598) (lf 801730904363253796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375686) (lf 9298077849736501100602) (lf 126456052375686) (lf 126456052375686)) (node (lf 1613893) (lf 8559928836122088685576) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 7674638258362913259556) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 1245208) (lf 112711552835723) (lf 112711552835723)) (node (lf 96768634421388) (lf 950367282910494732) (lf 96768634421388) (lf 96768634421388)) (node (lf 1053955576194228362) (lf 882780301003620360) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040927441) (lf 882802291236175920) (lf 16040927441) (lf 16040927441))) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638307680295) (lf 127557510103144) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 8781695091172493295628) (lf 14027432081) (lf 14027432081)) (lf 17114816755)) (node (node (lf 119307817394313) (lf 105564659515436) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816351084699) (lf 1044957720908464176) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 1044926383753330726) (lf 14564270233) (lf 14564270233)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 7046897701) (lf 8265096221399022469198) (lf 7046897701) (lf 7046897701)) (node (lf 1026932878649892996) (lf 6125057697579801018376) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241445) (lf 7674728330355460833316) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 123155503644696) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357093109778) (lf 1004399483456716814) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510062301325) (lf 8559955859918876213260) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846348531) (lf 1044936275868319800) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322675) (lf 950363985986175012) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771141) (lf 7674638246268285353998) (lf 134704738771141) (lf 134704738771141)) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 138550545711156) (lf 12550627475) (lf 12550627475)) (node (lf 8389140525) (lf 950367285863284792) (lf 8389140525) (lf 8389140525)) (node (lf 2056415) (lf 882802294725836848) (lf 2056415) (lf 2056415)) (lf 3326251))) (node (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (node (lf 102266125508746) (lf 950357387037261832) (lf 102266125508746) (lf 102266125508746)) (node (lf 57729796874249) (lf 8560036922513145774088) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 8560118003799113007142) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 113260301500446) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639475) (lf 950349691261059092) (lf 3825639475) (lf 3825639475)) (node (lf 131405532717199) (lf 8560027917512914272268) (lf 131405532717199) (lf 131405532717199)) (lf 134705544077493)) (node (node (lf 954862087049461892) (lf 139651667968076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 950367284655325222) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 7674584206371291693076) (lf 974871) (lf 974871)) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 139650862661696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 1071979319612260414) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 1071957877122252856) (lf 15101305045) (lf 15101305045)) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 7084387493895012302902) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 6124949611188743929864) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101304993) (lf 7010510435711887654948) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476885643) (lf 112159850332176) (lf 11476885643) (lf 11476885643)) (node (lf 7315234853) (lf 122606285062156) (lf 7315234853) (lf 7315234853)) (node (lf 7969930299079227113608) (lf 8560090965708674318344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845393964) (lf 1044928579286925354) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 88520417976457) (lf 1671244) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025317) (lf 96767761342512) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 7674674273965792755724) (lf 14027448525) (lf 14027448525)) (lf 1693418338862825560)) (node (node (lf 84122774184073) (lf 7084369466302363254814) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341803) (lf 116009886122026) (lf 4228341803) (lf 4228341803)) (node (lf 5973385241) (lf 936838893184614436) (lf 5973385241) (lf 5973385241)) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 7822320312737077985344) (lf 2617548809) (lf 2617548809)) (node (lf 11953940565910847266820) (lf 8559955857719852957704) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1876069) (lf 9002803831672416895012) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 116007872856076) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 9002947931467330224136) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040730801) (lf 9003056039848619868208) (lf 16040730801) (lf 16040730801))) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 130856850292846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206673) (lf 747685508603494414) (lf 15101206673) (lf 15101206673)) (lf 16846250171)) (node (node (lf 7969714099905612644488) (lf 138550008840236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078618) (lf 1098994319367241776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761883) (lf 792727003643379754) (lf 761883) (lf 761883)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 7046832137) (lf 1004380791356112904) (lf 7046832137) (lf 7046832137)) (node (lf 5302198343) (lf 7010501413119470108680) (lf 5302198343) (lf 5302198343)) (node (lf 1099005867796758692) (lf 936838889694953508) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 113810124955783) (lf 7084369463003828371480) (lf 113810124955783) (lf 113810124955783)) (node (lf 133602945179827) (lf 950363984509779982) (lf 133602945179827) (lf 133602945179827)) (node (lf 936861435992506508) (lf 765699906978791436) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 8560172060188781084734) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645284720644) (lf 113262583201856) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7010591510958326464662) (lf 1044957720103157796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 738678309751390228) (lf 121510330671253) (lf 121510330671253)) (lf 17114783983)) (node (node (lf 10551960965571011592206) (lf 138550679928886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423205655862738988) (lf 1044957721445335096) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1728667) (lf 1071953479075741744) (lf 1728667) (lf 1728667)) (lf 3227955))) (node (node (node (lf 900799099506311300) (lf 1179664) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128655344099466) (lf 950363984107126792) (lf 128655344099466) (lf 128655344099466)) (node (lf 99135754527527676485861384) (lf 6494019600652427411464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 936839989206581286) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398541) (lf 139648580960286) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412501) (lf 950356288330924052) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125265038) (lf 7674593209172499939340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1103514964915290292)) (node (node (lf 3691241495) (lf 139651802185806) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 122606687453222) (lf 4362543129) (lf 4362543129)) (node (lf 1777863) (lf 6789194534027151147028) (lf 1777863) (lf 1777863)) (lf 3260675)) (node (node (lf 88521357598865) (lf 138552156323916) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200686117047) (lf 116011630952516) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353237) (lf 104464342941758) (lf 16980353237) (lf 16980353237)) (lf 3227973)))) (node (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 125356406513796) (lf 9298059833138968330294) (lf 125356406513796) (lf 125356406513796)) (node (lf 106115691323553) (lf 7231754255613330292744) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 8781397866791225835556) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 7084360451406527102992) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 950352989259120652) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 828737105475076104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648378493627318350) (lf 7010591507102250238000) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114909770817677) (lf 2064508) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098979476296319140) (lf 122607493185586) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101206735) (lf 8560145011103226118156) (lf 15101206735) (lf 15101206735)) (lf 1693417238545760312)) (node (node (lf 101715094462601) (lf 7822284265248361283614) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959775259) (lf 950357389721616432) (lf 3959775259) (lf 3959775259)) (node (lf 729161) (lf 1098968479770247204) (lf 729161) (lf 729161)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832167) (lf 9298077853035035983936) (lf 7046832167) (lf 7046832167)) (node (lf 112713432342661) (lf 792721504474628104) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 9002812838871671652388) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401546) (lf 116558433779736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 950340894765252622) (lf 12953460909) (lf 12953460909)) (node (lf 59928551661581) (lf 1098953083654602760) (lf 59928551661581) (lf 59928551661581)) (node (lf 1712305) (lf 855785091518414904) (lf 1712305) (lf 1712305))) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 950352990869733412) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 936836692953399310) (lf 1728659) (lf 1728659)) (lf 8389566573)) (node (node (lf 7969822190145161560200) (lf 7600959372857044434988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362559541) (lf 1004407182454145074) (lf 4362559541) (lf 4362559541)) (node (lf 1007643) (lf 882798996190953514) (lf 1007643) (lf 1007643)) (lf 3309861))) (node (node (node (lf 1677860873) (lf 3391869) (lf 1677860873) (lf 1677860873)) (node (lf 1342104577746755594) (lf 950349690455752712) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 15503843527) (lf 738665112927502344) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1098968476817391652) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764490) (lf 8265096191712208519192) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213631667) (lf 1044951121556996110) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 1044923083876270092) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 1044949470007853136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 139650862661696) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 1098994318561935396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 801728704534691860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089213)) (node (node (lf 88521357615255) (lf 116560715481146) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244511) (lf 1098994319904112696) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 936846589766008882) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506487))) (node (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 950373879711924232) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 8560054936911655288840) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 6789194546121779052586) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 102266124582956) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 950363984912433172) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 7674611223571009454092) (lf 53331750412365) (lf 53331750412365)) (lf 974963)) (node (node (lf 12282175639) (lf 139654889193596) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 1099000915765919782) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023635) (lf 7674647256766074994708) (lf 2023635) (lf 2023635)) (lf 3416479)) (node (node (lf 123705863954577) (lf 138552693194836) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866527) (lf 122609506025552) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 1044942876427747396) (lf 778319) (lf 778319)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p34212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a047c98693105e20cc3b887750f921e6c1318001000a0df40a94831810a217461647d38fa620c23c3c4b50f0e322a3e8c4b5191608743c3c64f04aa32c2310c68110710dae31087d1054230843c388911f2612d4645831b062e0c4461a8c9b192a007c20a813d07a61f843f187710eea1f543cd8f7b06d605423c3c393096a18843e882a119161e1c04982770c5e21746368891062e08ec64d4891984232cc7c98f9b1956135c25f89ca90bb014c116478798423e4c25a8c8b185a04bc074808111220c6c18b8c351936007c20a80a105761e1c3e9c85d0fa53e76114822b001e18bc13b4f9984563db63328cb08fa318843298f93096a322c10d821d06360c5c188800b186a326c64a84150fa20f4c3f087711efe1f546368f5f86563dea3e8c39304dd18863298f93096a322c63e86210436087418b8311006a326c64a8c21082a0e647b6462198fa194c7c984b5191632cc34082ab1ebe00d47c1821f0f921f2c18d831706221dc43ba8c35193632543e8882f0fae04f420a82bb1ef60b3c07283270656188412a8c6d0d2a32c425886650176003c1174f5f98fa194c25a83990556325401a8311043d20e604184bf0d2a20bc3b88f5e8efb1df441c4f9790b61f0a7c9c2ed096a322c7cb82791f2608627cbcf971f3232da7cdc03d0caa087a7ccc2ed096a322c17e82f5060a326c64a8c350072087c316864f1dca32c419d823f18d93e5e65982ed096a322c329821f001a005c01a803d007230846558c351f2e19f433f8cb505f60bcc64d8c950d9a0b9c31a833b0cbe31b411f8cb09f2f32cc32084bf0ca61a5441987750fee10e42a082f31e823252416c6270efa20b27cac29119653e4e01a828f18413e460d18c469f1f1a041304f8384f23e0a7c6c635002a089c31a80150e1e06241af4f8b88c600527c4c01304ce0ba27c3c6530d9a088400682e69f0b1b343794f8384c21a046594f819efe08747aec6290c563d727bfc009001608b47bec62f04e53dee09e82c89ef3194c7bb4f6d81060a141e9825f1eaf3dbc3f044b59eae32dc32984b51ed93dde01a821c9eaf12d47ab8cb10c9e3db67aa821d006a3db27bacf6f0f093dce39f8cb29eaf12d47ab871519353dc601e8655089d1e7e01e865508a11dee3bd879e9edb30847b68caa9edf216c3e44f6d9966135c25f829b12053d8635d8cb09ebb08b426ec00f04e5135e26e85c709ad12d6151829d1966308463e8f5d1ec232ac32a84b5043d3dae25384d89ecf16bc24e44b59ec232ac32a8cb30546308414e8c7d1eba020c340827905da3d9c61a8f69192a0c241888cb70c7e32dc39f8c9b186a007c041868104f22a0453e8a7f1ed61dc43e4826507420e7c25a8699014e1e3641b84c190361e3225ac4b1098212d422784530b82169c40a855f0f0617dc2f7881d0c2625f27b5c01f0f0a1e643f080a707b212c4229854106f6055a7b4c01f01060e6409e82650f921dc43c28799014e0554258854108a53d9e1768681062a0c3c18d8c9b192a32dc1cc873f0d8e09943e487cb0ee21dd43f087d707aa0da41654f618546308414e8c7d010632cc34082790c8212fc0118f611ece32541cc82650f921dc43c280a69ecf008c1878311186a32dc2a280a708723d963c48f6390961fda7b0c2a31842008c65984bf0c820a7463e8f5d01061a0413c821f0c5a194c65b873f0d3220bc41987710eea1f243fb826508720e4c1cc8545192a3d2c61a4f5f8f92098a7aec0830d0209e40068017007a085401c8cab186a190425f80a70f0a1e243b887750f921fdc132843907260e642a28c95196e3d6e36682e89eaf3d546558f570016005c01c8c351eb6086c1768309062e325465b813d0d8e15140aa87990ee21f541678393073209bc63e4f5b807230d401a8c21002e002c31586370ca632cc65b84bf0a8a10e43fb87750f1209cc63e8f5981060a240534f579eaa32ac10c821d05da0c5418483170c5618dc61a8c95196e32cc09e85450d8e1cfc37088430ee21f541678393073209c463e4f55807a195410e4f5390663d4642587ba9e9f190c7a6c02504253d2e0a182e89e931a241394f478d2a3d163e4885b105d3d0e2f785a50c39038643287ac81bf037c00780e09e831b3479fc3110ded3cf6186833907153cee62d83011869235e1b6837d11ad292e52586db141d3ce66568cb9097e308a79bc0990bbd3cd604a85de9e67105c42888530fdd3cc642a8f2f90822002796c6050b5614cc30e4f2b80123ca632884509e4f181429d85a50b1d3c9611f823318b93c2e3038f0a9e47023414f80b88913122423d858e95572aac556858e9e431a2c1394f1f8c12102c5a84f1d87763c6e39b87350c693c6677b81f5093f072c00a4499893e15dc24c4f178ab2194422946878d0e1a142ef4f158b5e06ea789c5af03793c4640f8f0f90c2203a261c4a109853c3630285191e17116427b4f0988b2181428c84f29e0f1cb43a34f058946134a781cc65190a090c6464f018d1209da77fc70d08113bf63a687b5104e21b21dac70f0c6906fe34685de836b06fc2bd81b487670ed42ee83b29df71a043494ef98cb61a0c34f4ef7830207240fa4ef5839a07ba779c5a306de1c6a778c3e31dd53bbe1c481b89ddb17f42c885e30c213bae0bb81d89dd3022c04785de9dcf0e5c1304ee582860b9a771c0330175) (ReplayFast.packedGroup 6 0x326c17c82130f7a20f442382e91eb618cc3618cb70e7e1b842a0816d0f27002c13b4623810e316c32180210006326c17c82130f76212c3f18393074a329c20883d2870f024c13940039f06109c4dd833b18da0e1c16f833f067a0b4c0438c5b00063eb40438f3b0726188c3dd884b0fc61e4c65b8fb919651e4e0438c5b14fe2a0c4248f9e8c47021c62d8c35004a3cec53f8a8304261e4c3238cb1109232da001c08718b626ec1938cb3052e3d843dc885b0f920cec6368339194e1f0c7d48c7d070e0ec416982dd1f22308401087bf10361fec3dd884b0f1220cc3218fbd1f7e32ac26b84bf13d2272c05383cd00061a6431182249f7f00ec0b74fbd810e316c0108cb30c8615047db8cab0ab2155c65b87470606273e39f89ce9ec3021c62d89bb070e0b741698f6100423e446104f61810e316c14b8f830f263d827dbc4bf08713e460198f9102cd212632588489377021c62d8cb3052e021c62d89bb184200846598fb71f8632dc323838707263efc39f821315031eec42587e307ad26ee659808718b63edc7e18cb70c8e0e1c1c98f8313760a7c63e8fbf1f7a32cc7c189bb053e31f43408fb71f8632dc39f8fbf010e316c1c38393000200941328c350f920c2c42d87e107aa103c1c449bb99663edc7e18cb7010e316c5408017005200946558c3506163b9431686d31f7e1cfc4dd87471f8b17e42fb845295033edc7df808718b63edc7e18cb70c8e2a047c14fbd8d023ef41094fc3861a3f0636682e69f7f021c62d82ed06061b141734fbd8f72216c3e482608f27021c62d863d04261e4c7da4fb79f5e3edc6594fbb88b612727dcc73f07ad3ede0a180871e7630d41c382d9026e3edc0c5838c9f6f021c62d8f4f0f7a20f43ce802502a10e1e7c184271f6e0e1a424c3910de61bdc2fb88489f6f3e0c7b0808718b60cec7dac23918d93ece0a18fb18066059a424c5a9109215727cfc23919610e1e7d78f9f010e316c17282e30d9a04dc0a18cb7186a191c012830704261ef441e879d02a2062c1c34faf810e3eb462d4f9f810e316c7cf8fad852e32ca7d5c08d04dd3ea61cb826104be188c00182249f4f13442ef4fa58d021a627d1c6610c693e8614f82749f3f3e0c176830b186a0c3465b808718b6191c0128a8184261eec42588330d6a2a027ccc45d00293e5639f8a7c9f27151421b4f839916021c62d823318da0cec1258f989ee718bc319823100220baa773c6831dcd3c5e0078013046218c41754a819ee632cc65a8a7d8cfe1a4a448c08101d20282424c4890b1e198c33d48458b4e163a41cc03b0ab205ba40cc08718b6084c3218cb28fab190c349422f80b208ba3d5c03b1e2d1e4e176808718b63cec1788303192a32dc19d86cd1dc91e0e0e881cf00291dd639f86988edf1dbc0034771839e0eda362c6cd196d12f642587e2896b1a2c2ef44b3909620ca1b5c6450a8a10e209cc5a70abd021e04384b51f2a322a043c36b196e021c3b8800d002e00d401e8039184232ac61a8f730271055e42d87d482770ce41c441398a8a191464d8f93096a322c5408a7d02720f641eb84130726329c09d882b027a3254184833905c504ee36186c7192a0c2419c82e68273151432287e30eea1e6c3fb884502aa055c21b84390dc204e409d85a1097a12cc36285c110321e060c987810f551dc61b58cb719661cfc31f8793186a021c64d87710c4a1b1c64a83091f36087c655864f0a8a009c658869310661dd43fb8675086d1dc61b58cb719661cfc31f8793186a021c64d8f930ee232541848f9b043232ac2a2802707421b8425f884518421dd415088331df631f23b8c83906d632dc659873f0c7e1e4c61a808719363e4c09e87830ee21f5416782cd07260e541938ca7083a21243278cb10cb632d43ad840490933e4c3c98c35027a1e0c3b887d5059e0e6463e836b196e32cc39f863f043a0a84610801f105615042a28cab08a617e43a388438bb21362415c6e102aa1dee3bd88488f070dac65b8cb30e7e18fc3c98c351f2620bc42186e10a821514655865508a612c43c1478789621e1a32dc67f0cb6189e3498627105e216c4154839907232ca446c3d501fb03f43ea483986d632dc3e8c73f123d1ebe3ea87710fc20f5a3c9c08719360dac65b8f93062a32cc39f89cf010e326c18a87691f220e423c3c5410a8a1dfe2298caa8ef301642c740878efe3e6c01e84b5191610541b58cb719661cfc3c3863f010e30847c987790962114c2a08793061e325436386e1108a1dd43f183d88f27150465b873f186a007c1ec87e30eea1e6c1be81568ef312d4645841506d632dc659873f1f261e0c41a87790fca0f623c1c36b196e32cc39f863f0d351dfe65580871842008c65984bf06d632dc31f84b519161e1c3bf843508ce1c54658867b0cca08ec636477f86d632dc659873f0c7e150e3fb877510661a6a1d0c4390dc21fe41cfc83d108d021e25a8c8b082a0dac65b8f93006a1f441508c7d19661cfc3c3821f010e30d41878c9507323e0c7ab83d481fb216c3f04087806a1f441b58cb719661cfc3c3863f054231f4340809d150229f441c85410a8a150c6558453096202d434c882f0ee21f247c18263072e0e7c1d08087010a329c2e08c2d188e205440b81e70f061dfc3c987af01fa076c4464839806a1f441b58cb719661cfc31f82a118fa)) (q (ReplayFast.packedGroup 6 0x17dc3a350398946177a81bc71b060a064281ac59b1dda1b747d7500d8bfa179c391900c8f5b1eb443181d90b7e1d32819c19113761c6a1acc861109d0d5e1ab858d06b13bf677e81d8a06305fc817c5a9037140b62e485cb076d40ae29c86d90a953f363058fcc9f3f07647cf8416a05316a47f4502780e63c4a812cf0f109d408e03680670029408636e871aa03f14e421885468fb721943ed501d909e1c6a80dcfd51099204643288110ae14066383870b0c69405e2df8fce8abf16a42af501585e236423f9c7f50fe520264208808a02714bc26c501180c2064a807c6db0e3540363a68fd70c21402e30583ff1de940260b1855ea00f0b4c19050058a7a177a801cee90029400629184f69fff193c10d4ffb8c163fea7fec5990a1e183a7fdc3f31de911ee29d847a8f6f3f2c0b9882903b21fd43db4ff98be214b430e47dd90a61f727fbc8211feb214c3d24ff38fda1fc443288270f5a20940ec85b70c213e567ca88629fe31aa427847318e621cbc31a4fef8066059c00980c09fdb14f439786d49fd7182439983ff0eb93fa629d85f50abd3f9e29d855e9fcb10ec2ad4fe39bca10546e64fe18a76156a03ec827104901ee03d800900f93f7e16983b29fbb0b4c1db4fdb8d421a9431a4fbd8c023ef27ecc60b07ea061c0f74fbd8c22207443287ad10c63ef27dfc1cb019607b2433c5970a723efa407c867101d3f5e40e8fd590ca218a7e9c2d306b53f46300870507ca1d327e7c6010e0a0fbc3a64fcd87f6061c77a4fcb8b3a18427e4c45909391ff6430885e88ef11dc40788610ff93f1e29c85910a963f0e7888eec90cf21844334fbf8a9606443d1c80f10c21e8a7dec1d90ade1d327dcc17f03711ed641387b49f5f1c6c7d6c825104e215a7cfc7ad1f2b21943f64f9182fe1c341ad4f8382f63bd2256c4ad0bbd3d0e3028f429edb072c0f74f618bea10ec2ae4f3b86f6168c0c94f0989563c2265bc08d1e9132ae337866d0b1d08be337822e98db0e241a48c358b1e19bc79d4c2d8c66051c1744a838c5e29fe026822c939700cc06049bb90ae209c3d44849811a02e2423c1570f711f2632885590df51ef632684890cf51eee08480b88eff19ac115401780a608a2001c0031936021c62d8017048e322a061c0970bbd005e00b80031936021c62d8235049e31b43bf8cb0802f3ebc00b40bf817e002c06144bd897a1eea00bc7bd194e005c0018c9b082226ba26ec66b0d12137411847bd8856311a3bfc34b04d719941154017810e316c3bf8c7d1966190c35a8cb504f2000c64d82f9053e308401082130f76212c41980171f2a32da00bc6cd010e316c13c800319360be43bf8c7d1966190c14f8c210042084c3de883d0f3a005c0c588470f92104465383a504d5211e366808718b609e40018c9b05f21dfc63e8cb30c860a7c610802104261ef441e879d002e062c1c9826b8f0e30d41358151026e0baa3e4c00319361dfc63e808718b609e417c8cb30c860a7c610802104261eec42587e307a51dfe001877f139631b23bfc0031936021c62d82f904f2093c65886650d8a20646168ca7010a10441cb825f0f961f24425885b0f761f843bf83d50052009439d8cab186a32cc326873f196e1b3418986f286a71a0c33e401794fe31b400b805306a51b16332885c86a7000c64d808718b6093c7b6822c802f30b41a98c7d010a000c64d808718b60be453f8c6d002e0d4c63e8279049e32c43328819194e10441cb825f0f961f24425885b0f761f843bf83d5005232ac659864d0e7e1b1431a4831812a13b406c881b80a2163a3f2c83d0fc91e1e0a183131eb5005e0018c9b010e316c00b88488cfb021413140178006326c0438c5b05f232cc321867d0c5e0d4c63e82790f0e084c7a78017000230d40a18819194e10441cb82650f92216c3f083d50e7e32dc189816690330d2c11547878cfa09e43dc885b0f92206413283930f0d206631788308f0f19f41328397194e0d2c7b9477f84f22062311c1e7080511ee2f7855e86a709e40018c9b010e316c14f8cb318420be4321802104261eec3de884b107a20cc3ce862308f630d41a9826b05d60b94009800d026e0c9413b81550c5619f42a0877f0d321cec378477f896212fc3bf4353810e316c32180210006326c17c82130f7a20f442387bb10961e2431686330d861b3413b8cb7001601fc39f86e10f0e029a135c29f1842021c62d82791966190c010800319360be410987bb10961e241a9800b00fe09ac7c480a7064a12c425f8cab0ca2114c22786350a9e116c24e866510910d4e14f8c2104f232cc54182771e0218ac317867d0d16206c39d873f196e26ec53f8c6d06a20d4c3ae8c470de210ac3b68f271e7701641164a7f8006272e64d8087046a316a4ddc08718b6000c64d834b109308d4636481b810e316c32180210006326c17c87fb84261f0e3dd884b10661a4a23dc0031936021c62d82791966190c14f8c2100420be410986230f76212c41987c3062632dc39f88490e7e050c0438c5b0c8600840018c9b05f2084c3df881b0ff61ef441e88470f76212c4198a7f150605a42a08fb70dc232ac38a86c30c4a154465882eb0d321934258844f08f608d4636835106a6163a424c08718b6190c005803b195612fc34c867d04ed1f0e0a1827919660a7c6108623010e316c32180210006) (ReplayFast.packedGroup 6 0x145c782510985be1b52883c5770b1606ea882c65508a5440e7018dad0472365a880c809104543fe1ba871a8a9317643a34477886217a423b85488a97410c2a550fd806e113a87dcff5100d43e604480bca1ef3c3c2a550f58a36431a23ac457018e201c3ff84748dbf17ac0a786df0a9543ce2ec84daa1e3186c10750ef8e1a10043ae50a1838e4282876c01102cd43ae40487b2a1d341ec2ef50558dae4152873c375032243962b7871aa1c700c401584d6a1c300cc05c47a38f46063a86fc4a50c69437625284d2a1b71c2416b86d4a1b316fc300501781c23f54775d0171dd5435e31a90d589521a8c27850d3839a0b4c81f83b707661cdc1c350d18e461c043a550cf8762177a866c1cd03e9432e31886f0a14b060c85248d781263d22403c7b1100e235a864c7010c0141fe36b907e89df1a1c27784aea0d30dbc83450c788b213ca862c4312169430e25384d4a18305d485fc36f032542f6380900ca177115c27350b980621132639c4a50bbd06260c48c72a16f1c8c3a050b58bc61b647768f119e22151a859cfd70c2142c62a48f0f103e183a857c181002942b638090ab8e461802854c1f3214f07b40e68404a14b0b540a450a38ca2113a80ed0250a8d1bee25184f08deb1bec31686f490cf165c36c85eb0a96219c787856f2039428639283e91df9427e25084e68b7b16f4273509d8bc61b643078f110a95426e0c081488b83158c7b88324873b0e742e050998c9a113a846c76f0f31418636c8ef29ffb3ff40c95001807a19541104ffd9fea208430a44e5894213927f9c2d306ad3f1e01d844e9f6f1dcc3c44f6988b21252792c02d0062157278fc1891e33013c2c74c738306005253ec2f31ed1235e2ff908c900316a440048658a0a4182430c5fd1fe50e8632283a090b7182c78c48538bc63f1a310c2890c4121463058f1e9097146c63948418c0e400241fc5fd1ff920f631c8a7c907719047db481786f2235a3a6c23d1e49076e30181da8c2b17f430a44e78bfe139a2a5c5390a95151e29c85468c2717f430946018c021d320ebc60303ad077630181dc8e9f18043a7474b8c021d2a272c5ff09c913a62ff84e88ee7212c3b9479b90961e6a3e3c8410f8d15c64298570902b214c428477790c21dda401c8611005170643285c08fd71fac41f479d907a1e723b7c85b0edd204e42d883a8b8320542e04777902e17022b8c8130ae1001e3bb80068ee71dcc00350458e4a071c82250978b3a183e2fe860e9fcb169c2fa8fe4a12b05ec0f747518c021d42779c7031de53bc63018ef0888317dc2204ff98c0a3fe283bc5af20ed3db63058f6c86d7009c1b54f418ca63d027c3c3111f0d1b5629e86d4829314fc0a4461d8c0a18722b1c53b0ac5157629d855c8ac314ec2b044f38c0e13ca27ac60709e913c630384f089ef181c27b44f98c0e13e23aec6090eb9316e0438c5a992b000c64a41f38c1607ca0f6c60b03d93bd63058ef483df182c0f741f18c1607c23d3c5ab0f4d40fe1fd903e9fdb1c1c7f64f81853a3e0277bc60b1ded424e0bc81b6a12300c403a41f58c1607d2847c45b0b1d42360eb85bd09cd422e25184d88f031e044144fcba0361c6a7dfc02b00e926ee2948496888314ec37484408ab719d42ad48278cc219ea412c60708b2163a400c1b9037a056c81147f78c163efa3d4c545176d1e9e30285f10a4a1872259c4b30fed1e962fe8fcb104a2084413885310ae1e94832455b8a7601942d1837d137615bc2b581930f4e1ea442088271002215c239871f085e1b5c2ad50898196033c00a50658b460df4032867520c918462fe8610937714ec2d1837d0cea26ec38e856d10aa215c420882710021ea4239818f085e052c2ae49bb8b460df40328675032626ec38e508783f606e2842c1fb1f993e0e30281fb1f05420e1c0816320610766301817303b1420628190529f2b3e5420b507f82963f9a83ec14b037141ee39587290c6941e62e585dd0e8d1ffe42987fea0cb41940c9507782f607dc03981b6938b13f44e250758e3a2134431c8650c02218c3a647d790961f5a839cfad0e393ef67de85690ace3bf2838c53f0b1d41be0e4849ea0db047c269506180c64182835c36d20d31c0c38e50098b524022833c0b30029152629c85489f3f180c7cf50658ade1c72831c1ad1919418682781010ffe214c3ca505388ae11d2825c31f20a60c823d6c3e70e020de430181730b46412c3d64f9187fa3e423dbc6030f6d40263769008a0bf05cc0c8505d8466372a2afc53b0bee157a82dc1d1094e177a82cc0730a6a04ca82bc05f03253bae30183ef1dd5415629c814b0a95414e01c821c9fe306d40db817f071131ce22c8ff08feb16bc03981350266022406080370066125c2c581b68f2f1fd43cb4c619976318411c8c72900b219440250518e5a3f720cac02b0171063e0ca8569031d3f9629d8fe49ec314ec7b0504f8cea167c03184570a0a11d27c8c2d31f21413611b8c84888311042ad4449889200fa09cc53b0bee1bb409c4e63990e398c11b8e2aa01314ec2fb90089e07399c12c8f02a09721943f6884d0f42105c38e82570325412628d8f0aa08f17e43a34f9187023e4242fc53b20110d661ac885ea08b0fb477ec6011df940ce2d19032a087409438d504182ca057400a503f8c16061c0e681f4a07b162c2c4835aa077))) (q (q (ReplayFast.packedGroup 6 0x92c1248b1324bb08ac1148665009a2a1a92dc04d0451496602686650459484615392112426495e92b9259167a092c5b95259847e08cc5ab5257968a2ebc11c8b62a4ab024c15550a18e0a4282929c0e5040d494620984111749493e304860b074a1022926c4111645492e160839ca4930b04923439da48e2c9a1cdc81d07360e724cac60b24920f9c1f283e113294926304860b131e0f8c4ec517da2fa02823dcc7b902ae0b2a923c6050c16082a922c6090c16102a921cb1b082a2c8a920c6050b0e182c2ba82090416019c0dd523f8ba2173c2c286090b0e182c1db835d081548f62e785c30e8e482a91dc0152473089c1ae523787de0fac4cc52358c12182c919c9db246326241f689ee94530fa4514522f8c5609da916c04d245719ac11652298c0e182c08780dea44f18243058408a44b4854205521d8c0e182c90e522381ca037a910c6070c160124071521f81ca02ea8bac6090c1645d4205521d820a037a90dc04d002948662118b1aa42f0fa44f2521587020822903c381037945d69038408913b181c304860b131e27ec063889c93bb182c8ba48938c0e182c4c389dd018e224a909c6070c1248163449204a423181c30486890cbe1aaa907c37f06bd48360498f00a4171824302876ca41306ec10452078ba2173c90351498b224522903c2d30775481633586aaa4070c5c900c7470ed947fe335885ca3fb181c30591fb8126014c07151f9a3f22f5c5d2824b16990cde0bb83ef1dd60cda8fcd1f9175e093c5a251f9848e09545ab51f78496094464251f5863e156418e51f380b2014c27951f19ea61a528f7c4871ee135ee8f78d7b060238e28f7c2f305e235aa7fcc5ad04063fe28f6c02b020a46d28f5c6a708be13c2874c5f921d147a6246864d006211428f3c141012200523d9c5990f6547962cc86148cb718e432d51e38a460b0436051e180a640ca8efc5a900da05840db51dd84e209dc04682aea3b700c4326848d089d476615080350181406e380901aa3af475c7228e1b048231728ebd1d7046a093463751d7993a08dc7374865818e21928e0c1a702cd3196632824b047e095c6274c65a382094411c8c64a383470462951d58ca60c5c37b51d39a263b946674e69989236bc11b8d9898cf39a4128823918cd39a67348237192d4746192814305d5473e8e78285052a389a8e7cd03050233c28e6c00b002605a28e5c009002205a2754c1a100e93936754828b05223932754ce2b052e3aa231ec63d04260094010824b199547263cb8828a38f194c10d51c5806a08627d6cfad0e39470e3448270a383091470951bf9dd2467405c51bd806605ba8ddc59b0c2146e62f2860e81ab035c06a8014a36f00dc8dac089017546ce04680baa2c700e42b1508d807200f42ae503384621c2c335875ca02f05dc381859b07de458c80b861082ab006c0ec81dd038a070c021908d02a93bce40a8ff51de53d862d38fe51ec21b5c0a590328f67179c30745b98f6620243d88603018e115c2b885b909cd41fe2d181909de7168c779907f032140ce3819032a36316942f791ad9fc246b47f351af839a081a8d6c03b02cd46ae2e485cb077146a6391901b8e36406c3a55129a0f644a28d3ccab046146962558014a34713dc27a858b0bb607d28d0c7110cc212728cfc5a71ec1467601980370ab942268c49089093f46240f981f1030a127a8cdc08901b946662ce8610a31f18b4172447188ae11c43ff918ea32f37241cc8db6a32b17642695193839a07c28c8c46101a213ca8c7c8212291463631986f6a30346341799180a31b357c1808d8ea06f184441088151fea40da8c5c705201946260e4818103dd461e29a8134a137072484d5185805602ea274c4ff094213a2857c185215d35f61788d7ca3071c0c3808942a0871b648218546a3030bc46ab4d4781da351a8bfc70322bd45f67a88788a2f718c437b5179807245de3298220a2eb45d44c283ed13a145d61f583ef130d237e2cd88dea2e716d430848df8b2a168c46f51678cc619842c75165a2ce0bd48b251718c1618242065167a2ce378a8b7c6db1f971c8c7e58600a2db1c6c7d6cfad0c1d45ae1db8f21076545a6005827284bf021412f516785e2367a8b2c3031b1d458e2db85b51df945861348634a2bf165436c85eb0a9540ce0ba9032a2bb330461480f31a7126ae1f882d32059063e1f789aa82e30df402f818e82d705c4006816aa2b71b6438d51598a5e04ba8abc035017145560498014a2a70fd4869505786fa415a8a8c08d04e5405e80b881ca29f145c27a514d809a3efa87fc6db21fd452e32986f0a0c341847d68eec8203018c08051498bc6183a8a3c6a909e1451632f864b0c69450e346809904e53f4e2bd857907e23f4a775c7df0fba1ed44348eeaa0a307348284fbd838e0fb43928fbca28300d4110513f8e021c6a89ec2d322771ccc1db51399eca10d289bc0c703ad44d610e8009045944ce0048230a263072c06a81eca25f11942c750a182ee4282812c547204a1c5a896c6310de544ae42b807d0c2144a636586f2a24f05f403b5125811202e2891c3650e354486399875ca23f162424e511d82fe06f288dc45909e144662bc858d036d445e01b844ca22b176c26c5113806e3ca2888c45709c942c62f185910a1210c4858510f8e2a37b2886c67520d543ce8798746a217) (ReplayFast.packedGroup 6 0x2144587489d8f720ac4930841b07020dfc3fd928d056218143058b1310a3083408b82ae88371ee415887fb24c20cb413c86090c162144119841b08162db4209889c88371ee43fd885104660ac4930832d04f2103c20d889d85da17442e78b6d13ba0e4c1db83d5061a0c2c3f18b7f15e63d443238f4c90a31ee4158926110a210a492f48518c12182c205921910a1106e158841b24c11fee3fd822b04521994026889d16ae29c612b8a60913b092c124925c8ff70ac4930837f068249c49488b510496092490847b9865a09e417685850b0e2ee444e8af9181245d4927835d24261ee45d28bdd053a0a7c5a68bdb1552190c33f80210ff51ee65dc8c0922ea2be42c38585113a493c1ae92130c161824204826904ce0e4c196827905da1ee410a8217053a2e845da8bb314e208b431a8be10636490458d4a71864e19941138015175e04dc41e82c9108f1f5c41947b98f722ee4604917515f2161c2c2889d249e0d74909860b0c121024134826707260c9c196827905da0c7418f8b4916ba2d6c4238a710cca089c9378b57005a20f400a882f026e055c1644a71845a18d4026864b24dd211e30486050dca1db23dccaf90b0e161444e8bb9181245d4927835d0c161824204826904ce0e4c193827905da0844127824d24c20c7418f829f108e49bc5458a7114a619943258643004218d410986c30f71211e026802d045a199400a8c05156a2f1c09b864300420b24423821298132be444e8bb90b0a161c9388c0906be4a445e68b51049e0934908cbeb24b229e257cc89d17721824305840b15f23024908898f082249245915211979a2d4411a824f049a49ea604caf9177217442e7829d07724a449254af9913a2ee419685d10b9e170c9308ba51752104494883b706221d1c4ae489d97722274196827905da173c30486050b861db43a38bb3062e0c649088b4515f22ed43218f4f0cfe1f0a5bdc77d0d25227635a889c95cf4a44593489d8c0e182c16080df25062b9c5bd8bef252249c4944889c96f74a0c35d8c090c12182c205917506820a745bd823916b94a0e30586070582037c19682790b9e160c2c286090c0a170c35d9283250a102c204834104d21db433892958e8e4a4e37586e50c694a162e185d1248e173c5939291076e49c4186874724414a0e2e885cf22ea0ee49488bed17162fac56c863924ab3bec7a28352a44318243058a05131a0fbc4eb520f862e2d123f3c4c10fcd482e0ac90a497730cb43b4891e96ef108c589823b1645224e2c28587241d0cb6449832d0ba2173c905929317722ddc565823b04662b54563837f0612107456c83b713b92dde5dc832d1126482c94985d10b9e2ddc92b922125020dfc184841d22e30edc4ee929497c3173c2c286090c16436c36a82db08192dde449922117720cb4449920b2526495435c917117c22ddc39f823d151545c6946860b0c0e037c44985850b0e0c441ae9171054204d42119284a2e3182c30380df0ba2173c15583bb020e45c42164be197c208ec5bf5255865a224c905929317724a3418485d10b9e10749414bb9865a224c905929316c64954536823704822d145d2831717721cfc5d9525591260cb45679221a43a495491052938c0e182c9498acf01be014c42e82290cca0dfc5d78ba504b229b40868b1aa5274a4c94b8ae10cca08ac116837f009a2b541298a56a52f095412b8ad514ae0dfc92d52938c0e182c06f805310ba08a4332837f25020434598825516454a069499281150d4a5653c825717d54a4e12b825317ad4a4693c898ea51f4a345b18a6d046e2d12946d28d046608f4530528d94ca092459e52198826263e304860b13de48d4938928891270cb430586070582037c15f924715850cb690c832d131e224c93ec42b164d224e90c898f065a17442e7927d07720b04303860b11260f0c945c98913d6031c44a527d84f20bb42c185850b0e15d414e829f16a22fb455586430042084c35f86b50f822f9c5f7877d0976276633f8694931f0cb490c86090c1649f493882bf2512263c4ec83e313dd4a26943898907ca2612943c3e707de274a93ed279057e48d293cc6090c1649e44f283e7130d49e6304860b07be0f844c7432da4320cb42e885cf077249e290bc3ed11c52776304860b13ba263c90b89d89df32fc439f8bec981b138c77c432da4320cb49389278865b486493e9261181a49fc19692858ba2173c9438bdb0e7e4a145f052878ba2173c11d8b77250b0c44941c3b724f10cb65d28b63065a243a606d2610ba2173c7ce822b04520edc332804d062230349408ba504b229b2940c25504ae29d293fcba9179a08ec129825524f549f690c873b0ba2173c30486050eda10a493c83b70612497a93dd25d16d949e630486050c16247493bc5e724eb238c4908fbd122149ce302860b041149c62e885cf1fb9486690c920aa4df49bc12c824d16ad49be543824f14c149b60168076a4d7093c1269262a4171cec90552698d8204940dd5219883a48642118b22a4cf2f8439f8bdaa433486412a82530476108c9318b1296ef2ddc39f8b7ea4cb199431a4c0d980a1cfc606526394ba4964598521988424862930d1f924ca498c5d28235049a4982932d1f9168a2d3411d8253167a496453052638466091c1248b6924b229d2930d1f916c64964536441b8836497e58d8b0f0466)) (q (ReplayFast.packedGroup 6 0x295e2e785c317661d1c14b920e936304741054995a4a22e82470c64f1eed227608b820a90a30e7408e8b26873b103c1ce47b989a6030231ec7b90c7a214444e8ac3164e103c2c286090b0e182c913840b05a60d748fe9174913b21443dc863d081e23844ca8a8b177a2e842e885cf0c12182c4d8830f244e0eec8fe889d081526c65458b76932b2b5420a8ace91c3103c92388510f7218f4089812315b22b5452b89b1049a2b1a428c7b90c7a103c470925110a2491a470c7b924992146089841115a91ee631e87b911c2214456c8ac715222b0c4ca8295065a182c5d74995881e1814305921490a3103c3dc88e110a20e044ca927124f12656302860b164e2d445e98ae70419214647087b9065a17442e7860b132a0ee48fe8851152e2c3c5938295175d2146207832d0c16491c0898b6d08262a8c4288bae96db2d445b682331751265647087b9081e26545938b5117a6491c573ca79022609245d448e18f72103c19685d10b9e0c241db88e1081e1ee42e785d106120edc302860b0702082457347b98f722f1e18b8acb881e48f23dcc63d081e181c30587b915962c3c5638af98226037a565c40f0c7a1ee4304860b15f22b0c5e38a57046e2b2c5b1c34108152be6207863d0f72181c304860b2452102c06f834102262c4c11b8a5c95571a0c13047b997b61ee458d8acf17a629b450b8237179a2d8a3dccaab0f712b8636382ce8f73092c124823315c2295c3dc8aca95570f6c1248aab15f22dfc52e4aab8c12182c5554bdb8c12182c5878ac7168a2aae555840a97a7181430581ad021a0832555c6050c160d041c0820d021a4a3231ec40f0c12181431e876c91ff102c1db4851852a0a3c5a2463d90a218f42078bd3065a17442e786050c16170c104838111c20edc186874691c3160c2c285870aea265455588e105362fb2470c6090c1623fc470890b214223f25e9c6090c0a182c9124bcd8cca0d041154bc78c0a182c0d6812304191ee61a087b8936317442e7924702462ef4187922707763e0491f48ad8c9e2efa428c63d10a226c406288ac977b18142c3860b0aea4822456c40f24c2491c19688ad178e491c2c286090c0a161c3058575247a0c4418d835d080e08245de9268915b491c19686050b0e182c2ba924506962f1c5e686c1024a22b491e4bcd8c12182c5de8408978f1ae4327812f177f00bc10e4bbd8b9e17441dd9213247d21464d8840f0ba2173c923812310a2489c1dd923f1f021aec53a4875852a21d25dcc2d3081529d69378a75169926c64d88aad08222aa24d8c9b124a226c45d0cba9082a2f324d8c40f1362491a53aca7504a22f5a4d8cba10252048c5dc82110d7626c49378bcc9363160c2ba849d065a10445e98a7517ae11bc4d84bb9881e048c91e86bb177249bc5a64bb98c0a161c305857511592e86091840f0c0a161c3058575052a48f443a88ad8636482243ac29b16b518f631e8ba1152d18f631e8875081e0cb430588ad248a2c9c5d7c8e107c623f2456c32d0c12182c1c088ad11c21eb44854875881e18243058b2308222c9c8ba924f081248fc7c0926b161d20f62a289788c7b031443a8131081e182430292430eda2a5c58d828f05da173c2e1873b0d661ae459a8747166e2cc418b8319107a2c3c7a9863c90eb2a5c43a8ba185362cd243aca9710ea0cb420782c490eb0cb458d80e910e929c65388a8704922d5a538c24b14e12dfe587823304962c4c3dc8b3096ef2ddc5bf8b45049a29b25bfc253048e29825bbcba5169a092453a4b5d892201da5a4c87310f6222c80b8886943b28745d28b6304862eba57ccaf906822c9a57ccb1304662c3a579d17d04252a2e086924694530c3c1ae4a1d943a2da411f8bd6943b08ec12a8b72942f2d145368251175d268e33282309337267c218899a932b18243058995142e48dc51489a2942f2654304860b132e28743fdc3ed142d1f8e3f18ba5168a08d45b147e38fc62cf41238b688fc708ec1198b4c8c43190431047b98cca106e026823084c71a0413143d5a4f248d2196c3d51516182c304840b065a1ee420d87fb0fc62dda545c32d0f72106c1ea87fb056217442e785c324fe277491083b706221d1a3fdc7e305da17442e785c30aea0c2418b83151fce1fec1db89dd16da2fc45808bbf047a08fc363813d14f22fac8f48be3004e1514322882a8ff7182430587fa8fc71824305822b04521994026928106121f8c3fdc41d08151f8e2e885cf22e10f5620d832d0b9e16142c385c307aa0dfc3f1842306b60c443a3891e8fc71ee41ea837f0fc62c8c12a825324c51f8e3dc83d506fe2ddc44943d58836085c3dc85d10c12161c30585750ff60f543f1838115e610542049175249e2c8c1338269248e2a2c0a4902303752a2e1c085cf0636068486d926525011f8e3dc83d50c0a182c545841504122c8a1eac3d507022a2a1eac7fb064e106c10b82150f720cb413c82ed0c12182c579840922ea493c1c9826704d20f543f187d715f2089c31a8be10dca27b257cc22d0cca005409b82c9177a09545e34af38b0a161c938835b25220b5c5e6825504a62fac53c8a8324c92a2e3fd841b0ba2173c1848341076e49cc57347fb8ff622762c2858706be0d74428d24f22e91fee20d85cf0c1218142e1920288371ee415886050c1649843fd928d08360dfc1c0889d0466) (q (ReplayFast.packedGroup 6 0x1b6434890b6a0d3166c3088821102a3fd4873505788b226ca828c7032245411602680769e2314242188f110c1d408632986f28b833f9c2d385c0a03b18ac8c64ffb8ca61d1a7fbd05f1fee46627f1cf25036d3f4e0b990449fa3002400580d89f4316ac28c8fc89f3f03847ea8fa090c71c3c22f8f268b7f1c041f384171f3e1fb42df88629f430f9c7cad0c90b7e07627bcc3e11f2a2d127b4c61b1d4129260708fd503b616fc86447419bca0e5c6dd43598e2e0d643a04a0d9c660a047434a0b941a1b6c36c8a0a941b283436e8a489d333a2c38a8e989e9b02ac05880149df316a40ad90929ddf13f4284897297bb16545ee4ea98d723ad273dc2d918cd38b668885451995387e315862f0cf5319e0bc814898c338b414b8eae981315cc2c081b897ff117402d4bf1893a125c326845297df0124015807697db16bc7774be38b2a408256acad515a6163a5f0c5310c391c7e0bf92068e331c642b3871e97bb407438f4bdb864a0c7436682ea97af05f403581b697a714748634bc78b56146430e41f183e607c42bd85cb0c392ef61f083dd12852ed6290861d0aee15ec27985db03d92986530928e97671c048d44baf8b46415a5d0c599218913be2e384ee88ef164c23b4b9987ca48da5cac02d1d512e4612791f69717164485a4b8787fa44f25bfc5a320d12dde2d190c0912719444494b738e463f425b6c08d23b12da6017821896b7024c1374b5786fe3f4a36fc3fb20a1165e2cb86de90971824425483b804620ea59ac17b166926362d2898c969b0c6c8bc44418b4e11025a2c72507c243225a0c2db1fd92cf627b84f508c2469259ac1f91ff5211629d884489df02542774b01864a0c7436686f095cf0734305872d0bf2177a55cc1cd03d910467f184110826372a55ace9504f63aca554c38508592a8e2d285ef1fc128165028c61048a094470f4a9b9d923ac411d8e74940b32ec73d82371cb91d366328a050e9a386c1248c6e952f0bc46334a9184220a5c8e74a718756177a534d1dd054d277638689dc94bb16bc24b4a0598ca323471882371ccd27760bf858e9393061c1af49b9811a3e824dac37b20fd26ce06684ab09e5263e28d8f68931b17bc2ae48938ab211423eac60513691ee62cd909c8c7b181430582068b0b16d42df87b6831f063c2c2832d16ee10a45878aa316351616196858506fe063c2148a708b0b063c930441988320a2c3ea44198f722d12196c18f065a18f44d784190b0a2d143eac29717651616196863d135e10642c287b985222d6a2c2c32d0c7a0a2c4d7441988320cb431e89af031e1f5220cc32d0c7a26bc0c789c9043a00d401c802f177a2c6c1478a96831f10643dc83db031e1614447c88f15ce2d02447c281050e2d6a2c2c4190ba2173c3dc83db07720cb494889dd06fe224c2c2858706b6063c2e18981062226e410e8629045a1d1c007804d131a223c93382c30172263c12c89b2937300d4017888f131e26cc12c8285155126ce1428a52931f0a1455a488f94d22e5412c8b868833223c3dc8419131e45d420f8ac3164648a452e825904822cc43628b12931f181c305898e8833223c303860b0832263e56c80df02262c9a20cc7b9083245d2447c88f0f721ad44c789b309c61afc5ff8287172126ce31e860713d6108493e498f8f722fbc8ba841f166d2606332864f2269223e196863d135e181c30589b31302031c161888e931b18243059221131a281493883ed13c51ee64c7842b0f720cb45938b35031e2a2c14d8a97011a00d44d6ca9104e5063e19686090c1626044dc818f07da49c44d64a79861e0eda4c7c7b914f218f44c78b2694f30cb431e89af0f7217442e782c5023a048c43a8a65076e0c241878bbc94cb09bc138800b15211ee630486050c161ee420f84090816493c5329215247d29963dc841f065a18f44d78f81248e047443a47b98c7a0cb43dc8f8108422a2c4d7487590ea2a6c14b8ab88f7318f419686090c1610844d78409249e48fc91e8317151518f631e840f065a48f47bc840f0f7229e4921832d0c7a1aec5328a7495172cd414b8b0e94f3103c923832d0c7a045c54587b9081e2ddc4708a78866f1c1419b4a8b8c7a04745454ae785020a5c5cc4a878d1e18d2428c11b0d811ee63dc863d081e0cb44288a6582320b12428c8510f722f1c530c6bb14ca2cf45ab824514c129965738a6504722a1a573c23704a22dca567c11922992b2e02680749547092452e47b98f722146428840f14ae0c345654a7196fe2c6a50bca71142d295e2e885cf0c12182c5b183b68f7318f43dc802b006a4a3a3dcc7b9081e1f5630486050eda2a8c52b829105162d6a3dcc32d10a20e4c31e840f05da17442e785cd0c1218142e1876d0e762a8c92b86b907ae1d1c3f4830d0dda1df41dd87d5011a4a348f487b895470c5c55147d5a4ae2d143568bb5176619fc3ea4851881e1824305840910a12a8e2e785c30e8d2a2e207924694f347e401a821d1393194c91e4995932a27245ab823516e52726121824f167926565b48bd704722d32428c40f13924a444ca88510c79272631e840f065a2a2c5518b2724e606b40d18a79160227245a8824904a22ea435d8bea93930cb42e785c30aea3d5418b8fe117c62fc42a287471df22722551cbed050e0a5c5c58b51011a09d401a8a918c560872545c40f2521) (ReplayFast.packedGroup 6 0x184436b85b50bca3f94864896ea30f0ac415991871b533d3447c4c45964e36a462252c787ce2482962c0730b5e1c7c82f9009121e166c0bb83e3202e21840e09298a5831bf42c752bd8b5e058401f4da99b2631b411b8da8a5733bb448d52b18fda1fc4296cfd500fa14b2957c3710e0240d2467c3bf12191eb61f189d08b0b417c2c285f31e5a24522c2c585119e161494b87ad140516162c288ae8f6b0dc42cd83e3255e0bd43da529f9266053c4bd45858b0a4a5c49052999dda25ea94bc75f20bd4a4629492b09e5f1bb481d48239e5e208a939c2c1055d3cce33a8f32a2e71c04799515b806605a21acc7230e020d62886c535093940ae38683fd2055417e0038912a0573f6c8904b17962e215a7fbc869102a1c5a7dcc373257939ee856880f20552c5e03e92be946314a421d84d49037015440d4a2d8dce436a3dbc5e70f6d26b62f38ff6917b012400a48858b2a456a408c535092d1dde2cf910c8e7b16b495d460392f2258c218896c8a7328b45188a2e8a5b45cc86444e7839e39ea270c52d1e85076601a808d054226b2003c007123d075e0338f4d0261055629784d6800f139c00381548383208440a881d0fb64a620aac15506d2243a0aac59b254e20a43f98821102a20743ed890f0e064a5a003c155000e4a4420792ab1f221db20aac007123a22bc0e0929105da166c9538821103a0384487859b02e63fd41bd819320be0f8c8308154838322bc95584e70b4605cc953881d01c2207c2f39291000e103c301876d24e61ccc1fe870d0eba1aa435a8b87038207640eb841312322c5c6e88dd509c21cf43bb44e7800e24720c8c52f0261001e94881910b5a001c380926310d2205495d92c509ce3d0c48d44e78a72139c4b445398a6216b4380926310d220542f78163131a3f9c79d920f0d7e3dc436b8f25036a0d8c38d82af079e167c48044e78a6e147c44284e712e1001e00383c30ec62542003c19103164a4417688bd000e243c7c88920800f1b642f585950a72180c381836907c605dc5dc904322be213401380e110223bc400381dc97c30e047dc48bd923606442d692911e8617bc84184fb0ec6011c5f089651286222c28f929f12ed0646960929105da064496092c7117a4ae445f48bda5824b1c96488bf1e86147c45d887109ce22f2964d2c1258e011c45f52c7a4c621a440a8701258b165436c83790e354b0e3248212a5831d8c49052ab87862442888c3e3121d110e8ce80ba807f110c792919d211a00fa7cfc4fd222116162cd83e70e0205cc7cf8585103a4aac77e52bf8b364a9a95dc5f1257540ae2f5902aa57b19d438c52bb8a56187295cc52b1e854ade2cf90c0a56b15f42ef52b38876169c7cc8069092d131626285dea56302d409a48c786f6231a299c5331e854ab62d6861c8f6b1c0c0bb83310fbe01f43da92aca55f2ee4426885701c201f4956cef1255716dc30852a98876134a953c5e70c214a962f3916d8b3645b2951c8150e314a8636e8718a53f031c2cf870307c605dc2dc81dca1cb053c43345698ad2439294ec3c312494a6e1e683bf129d4a663818369252f0f8c0bb83350e3a08fc20b5291921a0f3448f528d857221da944c3cd12594a161bc82b9082d427e27f909ea5071aa493747fb87de1fea940c43124fd16fe1f385bea4ff16542f48546a4fb05f48fe527b97a22e8c0788ad28b7f1c042df85691011423e387908e817b0a8405e52799e4a06ea939c76d0d6649be38683fd224149ae36c8bdca4d3448465b83b8a4cf0b048c3502588b214745f84f338b2a4092435c2fd0e2d2026799871a89cf031c25083e724c621ac43688090f6a139c2b681dca4cb1a34257526387ce42b292fc04917e1139e28084e6867b0cf42c7447b8b4a11ea28cc5ab08b2146424b50d9842e0a9a50ac6db14293e56380900e9e7716948ce920e946310c451841c586f6168c38083e721b1070e2909190808f14dc7a14007808e070c0e280070f3a05425dcc70306d21c6a3d0c37b102a3fd43ee8b7f1e76091419a460187762ee41dc419186f605cc2d1870107ce1c8c3008f9510da21343d087b50e363cec0c886d902a9497623186709f2b03847ea8f94a4a31ba43a3524d9eb60d82925c035218d44b6314912ca4930c0472452458bae163a50ac6d91429152e2ca854aa48313e435984f2a47f16bc03b523d8092036291bc35f06ae1c24174518780e6461a91ac0631959441601e910491bb10c446e5229862a489601c821ea1b31c6c42680e11faa43640ec51d1a3a20c7a910c62b0c5a1ce290ccf7115454856114822b00ae32aa908ceb90516397a907c5a508f6428c4c65209845a015c1ad5207890e3c942275203813209da8fec45d108947e616e8f8ca3ef0bcc74d5099890a42628ecc14306160b9a815c595205546e62bc857b06b546a63658738a34b18ac31986f2a31b031c273517d8c6609da8bcc04900e945d631586330de145c632982a31eed3b3e7678e4704a2327a07ec0fd07a50d361a7834d0b1d45be2ba85dea29b1b34810513d89fe46e289ac3652181448e0688132817b023405e50e784ce0ee2863c653043d431650183ed13c14306380916ea16b118427c4fd38e023f4a850c60708b221125eec6750bd210c45ee4faf8db63eba84ec59b0bca1b747884faf8e023eba849c215055d3a6674c8e96a0ff))))) (q (q (q (ReplayFast.packedGroup 6 0x8c402b858ea6573d4c1095329891a4b5244cc0f109c62262853d0a7081528e651c8505148938fe007800b00ed360671f830106060bc46c04e3fa6520bcc1828e3ea65335a417a8d70a64f03ac66c51cf801e002c03a4ce7a39e0a6c1438ce6a64b1b243688322859b1b1c1665323a36e47b424b5319830e4b9c2ee81f4a5ab193433d50118b424042952c5af1f3200540358496a523034c2919318a4cf01248cd5207839207b25dac37f05a63fcc1ad866d10b91e8e0a787a30b2d14862908bb4a18701cc2d785f50876467c29492bd092e056c7cc80ad2185449e0dc9127036941660da92071e851dee1418fa482a704f42a286c702a61dec370443982a64b5421c4151827a0542812c3131dc92046008801301b914ce100853302fa05e47a692668bc7178c2f289688a67080403982bd0b5e06dc29980b100720aba299c201204e0e1403982bd252216bc0db853302de004c008902520b210748c480e28a6708040398ef9057a4a442d79323016202ac7a68f9917ae058c99085330bee20443d59123854e1d1c783872b04ed14ce0398201057a3be49918f4d02fa409c1c1836317ae058c05880ab1f3214cc9489123123a4a9448785e500e616bc3818535093a19cc7d6c59b1f594a964b6892b12761b6c38192a4a24701cc10082bd1df24c8c7a691230a664a4448e891909fe245a891c51d22454c8e1009266a6433e6c10f864f09354bee36d92a4902301cc2d7881081ff472407f52f9a5f24bea8f3c1bd0372012401691e6a63f00bc98ec64f043d4c6e29f853b02dd3f8e2d481611fc54c660bd87f703da04cc0e49022a44b0c6c9125317835a01d298ac09304ed4c4e820847a99e3002c06e4ce999e233a2988c0630a16021a819d03323c206140fa485f8b52217a01fc5a7007d3aee34582749c93392471f82f91d75392617782f11c914c3e5958b2d0bbd4c3630a8fd7168918562cd8614a6171b640e2530991ae1a243358f490d5612ac920530789e213d423080d8a60b3d24981c00f04594c0618b90c6a5ff013403c52fd9c52391411f8e14a5f736346c882551b3133c61458297052a343a674ccf105220a6c6744cf19c660a3c67852f9a5f2092c1238deaa5f3374c1278dcaa25f32ac89743358e0a0cd297bc68b04e14bd62f2850d0c254bc60a08166a5cf1c343ae4bb581a62ed40ff85c70b9613cc2c581eca4130e0c81347a190421c040ba83e50f41480e0bd81fb03e546fe006800905ce18c4118518d850e3e3a6c3cd87060635aa8a5d14b064126a61e689a88b7b0d5c31887092411040615c810083b7141c2de881d03b52ed60ff8bb489df176c27747dd839e1f723d6c5910f594426384910897df04145f74bd78b5e2f5a7b9c68d24053c5e1a583a51e2e3dcc13b4ef386de3bca875c53b237d29f61428a7c9ec30dbc7b045b98a0a16e277ec4a50d1d324639f8c908df30c4436686f893f7031c4fd45b389461cb428b92e722161d1c32892c88acb05dc77e41db818e141c97886150b6e16cc2b281db21d64632979c50f23c94bc628386130b7a2072977c6b909ad4bb62e6858ea5d7149c26c52e988b612528fcc0390441353e16f91f8998f331c0798d4ea16b128c85a50bf80be42fa77ec7051df926b62ce89aca5cf1cdc35192b48b7b201407080c703ba076c2b685bca56b181c2518517256a1bea972ce1f0d814b8e3338710a0af147482b52df8cf24b7a05ec03501794b862bd8360a06f05cc81b52df8cee18d296ec4a701354b6e26c84d7094a480c7cd82aca5b31aa48a7514ba2960c7251ac50714693bc629384d290c314f437b47dd85ba319a3d8c06b1e290f8e25184f48383166c1b483e302ee218420b8703038218442db8ef10f6220543ee871d047e0cd296bc4d709b215642a449b582e626d296ac79d0ff11eb62f1854687bf0f7c3d6500f86e2403a969c4a30a2e1362968c5270d8140de1ba87010b36179c81b514f8946453a81cc60720714b3e223855c9ffb143c0308ffca59b162402d52cb872e3a0a289c4a30a26446a964c60723d64012963c517094647ac303845921aa401421e910aa00b18d478d9004a58b128c28b9146a563145c37d484188be2102829c82320a54a6616e8148a02717e480952979962395411b8e74a00716040be9002a3fb117c2c7486b8cea21aa8efcfed1fb521ae435871ca30f3ba4060512b9fce158c2d38f70a0eb178c0a786dd20d123561be837311a915be2b78912a0bf050c81ac03902dd224e01d8892988b1fc403e91e4924710c449d484d8bf23c1a296c71b109a14b442b48358fca20d247ec55d21463f9a2b7d05f252e15bc3b3891d258e0de433a859f1242237638088db0e3a16d489548db8e0241d2463c03904311ed646e88da8b0b0dc4463456f8ade1d9c82f456f8ade2472273c15909cd15be48a8585252e166c03992c50ade31143da901721ee248c1b8841705620f2c47e929112761794308881d1492031482c47b592661ed44a14c4587c60f9c4a1456fa58a16bc039817f204e06dc1b1814b0ade31143809034a1ef166c9585035921a40d448d4c458b364a64499897b103e178c36e90f68adf05fc8138363258a4b1c2b78417258e417c220817f23be087c0398ef90a7605fc81385af188a461c1a0834514c247f22b7c59b0fda1fbc3f888611faa205403e856f0e36) (ReplayFast.packedGroup 6 0x90c1208c8c9c27384c87d92fd0476090c7184e139c264e2c123824f1ccd384e70a8e1304aa386a87dc233047243ea9dcce05097e37f29dbc5af00e206da91bc187246d267e4d086d9133d4ed6805858d1fd54ece05a852f274e1b048f4812ea76301f497953af858610b25d9c6d9176541f61b1907ca75b3f8418d855ca6df0c3c18885628c1f4dbc8c9456b85a60dfc8a54567873e3752272c4ff0bca159c2b5860f220213929d5c255049e314a673c5991f3e2014673502783ee05ec81353a98dda059a9d3c52f016a135a9d2c67500c632c29d1c5a90bee15729d0c53703fe3d0a9cfc98d169a2a8a98cc40126313c462c88f109c934ccc6ee4ce7903a44f2548ca9119cd38e67248e3905fa39229c1c5a90ab916ee2d485baa7034e049c1539d8baa173c2c745c38b8617148b350818b324202037c06f02694e6e2fb8fe080c305cc0305399823e02fa3f5c7eb0f9d032633f80c88df3194c37c5363853a2efa4fec59b0b2a27f21fcc76b07f13f2e0748c1299e3245448b84311235278661e8399188123460048cf0919b017c03188cc87f3108c1f983f907b623444f289e10ed242f44f148d191a224740bd83f507f24d8c1c283db0ed224848178fcb06db0db44874fcb923e3f2c48d502f82c640ba469c72511a54d8e3b4918b923e275e1e3890c91a743247eb91ba91a30fd41fc8769123a0f6c4eb88d3217a23424ebc59d07b624844eb918b123d275e85e89d6a01b1c1480688ae905b1974416518fa31e087a89bc02f00f144be24e8499087e3e6287dc2351d453bae3729362936b052c4da4be38bb6134a2ddc1630ac10cd61c1911c82ef05dc77583348b730dc45f145718b7215c42dd9136a023031c282845702e643ec8084475a11a45da030c5a100c211d21dec779225d06fe0df83bc812b025491e5397895613d29cac5f9221540963669024a72717243474e659b5e093c6c44e199c323a8473682331c8538667328e2f04763862732c235048e39929c8cc8518d208cc62a5015a02a376a9c7c6310e1e0ba41ad538d81123b8a9c5ce6f049639829c2cd89049636ba8b1c2491b1142fe1a0877e835705d485f4199835606642c749c58a36446a4e0c6310cf526f68e39163043107a60f48503138907a64e084ff137902460f48091234f4c1c06f4dc7899a42623c8c4f30d5510e62c78349234d032632e84e301921a7c3f5879082a71514320813d02a61a4421c4dbf87260baa6adc5a91fc11b861228da6873f0a1c9c082791b161b8423393851b7e371c6dd8cd7006a0a446db839f04320c546ad4dc7a702362c9c58dc704f2335c47087151b850e7e4708dc3004e0e7a9c5c2790ca6087401a8cd6a70b4e046c58f9384f23d52370d3811b1609e43708dc311c2335a370d385187a4e046c582790dc200e410c831504b236ea370d385187a4e046c582791eaa36fc236801d2716356c66b839f9eaa36fc320803522e208646e382ed0a8a3e4c3fc839f0e7e1b8438a86c71b760c246dc5385a70a4e2e1488db6a70b4e046c58279005e335c08c9384a713012c0cf8074a70f003c05c53859c7e02e29bec3291ef52b8609e8ae08f7702243dd4cd7a6fa335c1438ce0a707362c1438d9aa7030a5c1408dc4a6ff069c1c8510f81ea22a204fc969013e226a708ce11221e382a9bec29b050a37129bdc279017d4de62a28027105704f436382f710550e862a280270d8e0bdc1d04f4584ca190c7a2877aa6ef080c2b7537583fe3f329b9c16308f53bce0ba8ef2a6e3169c03d5163807a458a9b7c20f041605ec866536da15e163a831cea320c6374a9b5c3830e1a0d7a8e4c7250e9d04068e481009f97166c7e54c45988a105a9b4c5951f971b643808fcaa6cf2ec49b2c73f176d4d8e39490daa5e308242b752b3857a07f421650cf875e433a861c165007d28c600780ba8f6f05ec0fb8ab8838f071c3db44d589aa176c2e58529233e28c4861814125e202b49599040a6c3162424b44d58bb6172c294843f01661352879c5f921e54d7e26691b6a6bb194c1d983111f0942ce0bd90b2a44b194c912535b839a1ccc1ff83b89d1b3a3470c8245252d3a361088251252d31f6746846d18f94d661bc86750e023eb2727c46d1c9d4aa62fa92a88a971b741ba854aa6af3e0421649a7811602ea4c8c9a713214d5629e82e8a4db013493653539e62413a4c9c17b03d926464c88992a6a3025406e49a78db61b744d3534f99b2039c61f4af38c660baa1efc3df130a0f744c349dd9eca029a4c8c6d91321274e30489dc85330a643218af293a311fc027846487d3276c4c483e913a50e8e1d1832f865e27429a6c17f02f6100a801c17920052f8e3808be2a697047408481eca493072c0f64d879b0e0c149244e39860638e29a4c2f51c914d1e0a18ee507e20ba29a2c06b00e24d0e00a90e78f06439a57cc1e715f14d060d8819d0b1d31b66369214a40705ec0fd8ab8a01b167480651e78af2479a85ec59b217931ce6398634a16707ec2d6920323ce07ba5a2c59b21662d12789c17d00d63c4a99fcf2511f94cf62f78f25241d4cee05780b700294ce6973870d23fe0d82543c53d0ba6175454353378d0219f27c7c4b708d610d2593cf6f1f1d14462718510964b2c9c592858e98db0d1c6365335852e3d3a999c395073236f2998c083265f1a04132532d845e)) (q (ReplayFast.packedGroup 6 0x22f45c281ad00f6109415485d70afa16042b98a1500621254298925b041a0d040fa42a5941e2c5445e8b85115206b41088721054a01241548573239e01ec4c780dc941f22f45c288a9009200c4507888385522e4c1258b80854b043c08282a48553220c1548af4910722a4016875485530aa445488bd170a220c5c78491135201ea441c72104220a9c3908279115214ec8f48b8d0052192418082130f821df45c68279172e12dc4ec86b117350aa6154888311510aa6454872104220aa40918b149153174c2be85c50ae6299c57c8b5d171e309c56680ef18c6292c3268b9709a62e3424b84b708d622a2525caf914ce08dc5b0866514962e04679c6b1150d318e3908a4b05822e02613ca6715f21b1411b8b6096bb2be452586bd17012be65c9825114cd292e1248a6694931754519c5c50e8d285629f804d002a175c2e98acf00ea043c04d4a0fa5fa2c52504c34124b51c8639088f8940f14f429d8d86935306b458a48bd917a091c5c049a581ca03a407680f1153e299c5c7802b009a2d7245ec6bb049e2e4a44fc0332635220e08b8b1490c71cfc4db483b81ce03cc5668b1501222e023aac755162920c68f48a6690132e4c8f48b8c8fdf00ac29f87ed811222f23aac53b0a7e06840b44721852e0a045cb45e98ae645ba1d4c0ef0751164e075935e8a2317d426c43a9896e144217fc2ff05360a1c67d42ff9a1e0a1474340918226107c04881dd84f20b12070cf71244a3f82048c1e7083e1d542058113040a05fc57c820b08120384431853b0d76186c7e486170b5a3f4415883db0d6a1d9c0ee86d705fe422c851920f0346058c8d2809110621bf436490210342164c2f4837910120ea42cf8a0e8bd30f344b683710751164e2c98a3306e60ea22c9ca09140e227c1d4850b0b250ea652083a91d8612fc765409185fe181c04883ad2592194c15689b7135226ba17fcfd101124c1c25180ba83bb107c08981e704161d9c35a8755081608140bf8af901c2218c35d861b1f92185c23d8aa310be06840d181dd011246dc251930683bb422c7e8844f1ee218dc17f81dd183a33ac1288d1883bb07742f48e4318aa39141d4846f149507766518ed11d9a0774237910e8bd317a464f8c9b193a12ec33a8a4a8bd317a41d480f5110517a61288ec885ff17a439087ed0b260bfc01082130f821df438a824d197212ec4ec8cba8fdb1c541268c228e431c842c987ed0976093465f47219106164c39087ed849a309a390c0f5049e32f22f4c5e90e2a318c6798e591cbe03d423784bb115117a66778e5518ba396c07a84bb1105164e42e8e8d252e093c62d43a989763b3a0eecd1d1da612ec76640e183ce107c3aa840b0812044c57c86bb040a082c30d8fc90c2e16b415883db018a17a43b386b507520d8c1a2838110624c1c77f80890e42136441d82b10b26105c3f687ef01c23f5440a90c903ba28544bf41dd8e3215a433a81dd1349164e505859312bd20ee4fc90c910de1fcc20b8a3314110ea635a817f058a20ec41891eb1dfe21741d4835c90771ad441d817f26923f442c4870f069e435427884ab247a06ec0b78635101b085c18f45e983ce107c089820b0ece079c0898fd115f21aec20f82050416186c7e48f290dae1d5420583db018a3c1437a83810b26222c4af896512f6142c21883791d85164e48d8a490b263f5485645938bd220342c94a498962180c47a927f149220322c9c59312291d5620f811303ce082c30d8617040a16b457c875910621d52782caf903ce044c7e8841f0416185c30d86bb040a3f247948f05122d3f262d786b51f9120c630385d310612fce25f8bf29dff13c404884ec8eab044c3ad809115f21d54276875b0226079c30d84f10ba63bfa80fc4bb17ed164e2c9901ea0cb0d0c1a2939c9f93446c7e484ab247913b6303857d09da177a68ac8151fea4192520cd171a2a346a09dc2ed1b0204ec6b84a33948228fc5198373256d345625b8d14a693004400980d89dff3bfc25580d89c734d2471c4eff80a2015430c8efe9b0f192c37b4d719b0e0bec17c82fd1ae13bfe30387590b1d29c63be869888073bfc20143ad875a29c29afc04526bd202e4059143058a13d44e2804901262d6c03d8b3501b1202e46b8f49228643d471f45119f1e11ac7b1880b0a214d7e04080c89f471c247d1533d828605a2716ce2d1a1144ee0e6913a9faf3f5c8684ffd8db24a021f4c46d19650f7e1ef83e88533008414c45b38bf216ca46ec59b11b916862d08ffca08717ac82153358c8a4de298bc17f26d54bfe2d2933c9f1f19047c752fd82464c5a3bdc6430ef53c462f28f1084ff09fc99b4ae185ee2b82085c10b26bd4b5e1809334a59f00bc97f40078e76001a277c5d309dd4a560179300a4d30a8c470526581324992884c85d0c5e0e1a87fc73324d143ee2fc9294a0ff17dc96b45ed8bda41fa821c595208521ae2cf886a9e77168c87f4ef1816a49ca46ac5f91de116162c288d4907f17bc79d47fb87ce1fea080c101107d20ee39a91088c77020c4ee45438c7612fc2a1883a9ea300e418a821887f310141fc840c84c720bc4198f6f1ea2098c00082129e0739141228e149cdf08f411d93909ccf17d49674e1b9c36399c781825504a631ba733ce1b18d2398412b8e6e9c37386c733823d047e3272733ce1b190a09147514e1b8476) (q (ReplayFast.packedGroup 6 0x542194c61b0ed90b3e11f8b54854b1f2c3eb8ae0841b14ec48d416d83160b32053c0a71702083459f85d70baa14ec29f85810b8a15cc41d816d006a0a9418d830f062a2e741dd8b85082a0b3c5cb87470e7e0f643b78329084606f40b4432982da083459f82a5006a1d52167c20d167e20ec152831b10110a9641d80a71702083459f82cf054a10545c2831708490a96167873b054a083459f883b014e2e0429e853b172e0a4439f89af173a085c37842cf854a20ec0538b81041a2cfc5cb829106522e1420a89af042e0b3c47d87898d5a1994543476f814e2e0429f82550476094c5c98b6114ce01343f78f4d159a26944534329814e2e0457a820d167e05b401a883b0a760c2418b8b83173a0ca458a9335035a045c5c6807523d201345c9823f16c10ca657a8b97014e2e04148883b041a2cfc1848b830baa0c5c5ce85c50e8e26dc0b68a6706522e4c1068b3f006a029c5c0853b266a2e348828dc7016a2e3c07c88888c47104c1ca8a268653299c053825717010a9657a820d167e20ec1948311173a0a945c284250c462e342a285d50a7617143a389fe8c47029c5c0853b04aa094c4188b92884b2e7439f8b9681fb03f47bd432995ea0a9441d853d0a760ca439d914a86532c541068b3f15ea0a9441d83210ca62e0c5c2840f02da00d4176821d04f2108c5c48329072a22347bd43d997062e142bf858117120d6c194839514350a96207883b041a2cfc184831717062e740538b81041a2cfc5cb82910e7e18fc41d82ed0a764cd41ec8b8d0fd244143be84b10d3505b641d820d167e175c2ea85d30a76171415286230ede05b4184831715ea2e0c1dd8b9d084a14ec2a2894b072a10745c4476f8c46029c5c08b8512c208ec92c8b608c47299c05382a510760aac0538b81041a2cfc12b823d04a62e4c5b08b850c9e19941bf913304390a960538b81153e0a3c41d820d167e0a940048215005e26bc5338257047a10542098b9316c22e145c4834113450a9629d853f110605a415242cf970a029c5c0823b16c10b360869178854b220c0538b810bae174c29f8af5054a2e1420a88b7031a299c58a823b16c2013400a8075021a026a152caf50bae171441d820d167e17542e9853b06120c5c5c183bb173a26045c691050f3e0a9429d820d167e2bd42eb8a9f10760c245c185d507760c5c5ce8981171a441425886c7027a007c0538b81051e0bb453380f301521e243c287d7059e0b341ca832717121dbc3118b148edf2a7c5338acd008602043b749818a8a4cd44a583c312b1220e0538b81153e0a3c41d82ed041a2cfc2eb85d50b0215cc0c5898115ea007c4418309062e0e045c183bb173a04f40a886c70f321e740ab878b059e22441ca8acd171226a431181b691072a7c0538b81051e220a4c0c0a717022a7c147883b041a2cfc18a8883970a105415589ae9077083459f853b0a7e40d429f853d0baa175c41d83bb05ce0ee419c83f1014e2e045c2841515ea0bec493483b8a7a14fc1748b8310762a7c4418a67041a2cfc01a80a717024c7412b8b92917b14ec2be85730936127426691049107083459f931f110622f44b0cb85014e2e0447dc255172522f65cb820d167e175429d85c5252a05b47cd8b9d0e8e2bd45c6873f11531514509483b8a7a14fc1748b831106029c5c0828f013a0aac47d47218a7614fc81a40a7841a2cfc2eb85d50a7a14fc39080a706120ba417382a986720ee2053c721041a2cfc1548b9705462a7c0538a670bae17542e9853b0b8a2e0c1dd88a9062a0c5c57a8b9d0e8e1cfc4a79335072a2e345c491050f3e20ec26c8529111122a61068b3f05522e0c4418b9705462a7c7cd8b8d097e17142e98f9b09b624aa441c20d167e0bcc17a8af5244a2e72390c20d167e2e140538a67048209645b08b930cca193c67942a9814e299c1068b3f0e42471c18b82a917091c865ce87211013083459f8039173a3d4410e8b850c9e2022390c20d167e175c2ea853b15ea1c845c28f55171a15144418b931ffe0c245c183bb266a252c1e4890691072bd41068b3f1eaa2e342a280a714ce15f42b9867308da126c29d89608e43029c533820d167e0aa6120825916c226045c940a7814e1c84024820d167e00bc0878075055230240488b89170a175c2ea857f0b020ee444190c706222e0c1ad8329072a24d2441cb970baa17145ce87470fa10aa60538049021e2e5458a40a78e422e141068b3f014e48945ce82a9115a202638a8b928553083459f80a7244a2e743908b85005e175c2ea85d30a7614fc2e282a301361d1c5cb801505fa1cfc02682a916c22e5c54f8b85041a2cfc2e9857f0b0217145c684db097e2844187835d17060cac51040a7959a1c845c2820d167e00bc2eb85d30a7614fc57a888304f20a8c54f809b172e020400f8015008201345b08809218e0c445c1813d0ee6090c3c48b93014e47a425f8b8c90132e5c2ea853b0b8a2e743a3873f12f2090c2a2880891071c845c2820d167e2efc456865317261c545ce4721841a2cfc0179301173a05b457a872116d23d541848b8d172e2e0c39f93348e43083459f816d15ea00bc9808b9d0baa174c29d85c505462e5c3a3873f12f21514212cb8d055344143cf82a5890e13620b6c02f0a7614fc18a81a702d9083658a82a505522e4c441820d04722d82106c8a90246) (ReplayFast.packedGroup 6 0x37250aca11010e34fc0768dd09423284407880f91851284661f80ef1a71283e6e88c4701e633724f1c6b50eb926de2fc84d8934b04248cd49818686163a4b4c78303124a624b0d3b919b925663778fe6920f35c47a58e38914f4494004919a91230024876488d816a1362444d02124310ef60bf83bd06c1220e6558360907720ec71c48638caa1e7c84786348f831f04418483d8b361b6c58b90508f8324341e387c09077068c6c048318e6624423f3c14f12b11f66008800d037248fc0da47c18e4e247a3dfc64d0c963f823d7c00d00ed1e6e100817f24111d560468ce88cb300e498e46498a7e4d52313c2fd05f6214a311c83117e62ff2167c64326561a5214cc64323e23d3a146c381037509f619c82ea842718bc42e40fd81fa300a0b6cb07181e15145fb40fd981e1c545ec4043851e010c11e8233056202742e9853b0b8a03f41678a5f16b247a426d8b53097e0abc48140fd808608fc11d809d0ba6171407e8bd917aa196c26d878b179d03f61478043047e0a64184831701fa301c5e28c0b0cba1b1c31140fd813a17142e9865b09b617543a3853b01fa2c1c6078bf70a8a25a441886b917f903f607e878b17f503f639f863f12da12fc5fc8bc10cba19fc363862680870a3c07e8043013a174c29d85c502da44143cf865b09b22dc4243825714c505b60218b7501fa2bc400f829916f2027417685d30b8a2dbc26d8641097e028c41988371ec61e6c260836b16fa0c4444880a912062d9456480f3042a0544531816d162103f60218af1003e0a645bc82ed0a762cec146824b04922dc453191e916de192410987c10efa2dd4051c67f097e1a52021c04301460bb4147827d0cca0cbc92d83270cb22d5412a8b4b06760d045a380fd169d1966193824704962f5419d8341178a2fa407ec395082603f2197c32f04960924542432f94be095c5aa427d808609f40538a7f0456196419783411e2e0c7232cc4130cb2297c129891306fe2d2a32cc247049229cc1bf8912865f2d3c1248a76808709f4053832f01460a6404e85d30b8a010c3aa8317260619645448a7304aa2a1432d84db14f61e2e25f89168eab17542e287472606196454487d1151d196629f802f2435020639f8c0a8087175429e85c501e6094c12b80430e8e020431a864f0cb2302a021c28f003e0c4418b8bbb17aa04f4362804315a50206147801f01022f7c60583090d8a2f2c574813d008502062e285d50e8e03cc04e85d30a761964362865b09b602045e78bd90fce1cfc25f8a4c810314ec184808117922f0439f883c810303cc02e828f003e0ac404e853b027a02042a2889b120e04ac1348429130102061478adb008702040218fb71121196e2e9853b0b8a44143cf848509b11966158853b17aa300c184873f178a4cd44448bf50d8214bc882432f85321964332832f04a6095c5ea8c0706120c5c5e28c0b0d8e0a3c311cc0b180619fc39f863f0c4d0cbe3328299065e2a34542825514e60a3c184831714de2a3c36384dd15110cbe3328629053209f405382b10a7e00bc026821d002a024c1338f9d065e2b8c60180e904aa21dc5ec86c1070214d4967432f84fa029c314802f043a14fc026801504ce3e7404986650baa17141978adf04aa2b4c184831706820dfc568874715d22b5c39f8622865f09f40538629005e087429f804d002a099c7ce866505320ac42b980e910ee1b04092853517c24b3a051c29905da2c240518211065e1994582825515fa220c18b8afb16161b1c1478b0709bb1cfc32d432f85da09f405380a30422175429e85c514fe2964129825715fa220c582831715f6193c5858635051e2c1c3a3873f136e09a45e689e3072a2bfa051c53b10762bbc146824b04922c1452c86c523d22afc581808101d2192410987bf0982229c051429984fa029c197829911ae0ac404e82ae859f08cc1674299865e137414c8ac5159209243358a7f14a90a66197827d014e0ac404e82ed010203a415783d316760a645ba44dd865e09f4053868904660a3c158809d059e17542e2888d055e1d1c5ac886316bd0f4e3359304865f137413e80a7065e0c5c34489a507a617542e28747047e1f4460143d3847e302a197c28f09ba0cbc85f827d014e0c5c18482ed16fa2bc45b283d3241a0e4c5ba8ae10e7e1eba1e9c28f07a60e4c00f8b7d16ca2b24570889109821f621e9c5d50b8a283c5be87470fa22dd2197c4dd061209f40538689134a0bb42eb85d50afe16041db920d141e0d84147832f16d62bc45b28ac90826007c1ca875511210cbe2ea85d7076e0f4c197896087a708fc5f4432f87a62b441ca832e87a7104c00f828f11221e2c3f283d3072a08fc5e24a0f8d1214f43358635042e470a26ec27d014e1a244d284dd17aa14f414788f9042e18d433589a9847e2d9a4d2c53d0cbe23ee327863489bb13741b1827d014e1a2429e88fb0cd618d410b86530efe401c8e148fb89ba09f405386890a7a269431a864f11f5269632f88fa92c308fc58248fb847609545b844dd8562027415784dc914f2c1c25f8b0289bb0d8c13e80a70d120ac418e832523860b4c26e8e13111b14f48a2488395de0c2457e483b8042007c57748318972407a404cbfd0e7e30023f3cbdf0a8a2f3a323c647042509f604e825d04fa0ac43b7c2ab11f11d563f383d2884b079c10443d98f36)))) (q (q (ReplayFast.packedGroup 6 0x45e249ad31d177a25441f28934a63b25144af83eb126d0f76489891107ba243a98bc91307c324441f089208d171a2c98a530791864da4460530590ee031c48c530392de10c44b252fd915e0dbc48749a18db2246a25acf73096926762b789a09337266c4ce50878b5a421a82cc98d0b4a17bc82c508782f6421a967c2791e0e1d1c75d8a0c9523298c54852b796d2086401c81b4a4c3498461a52a983fa3f3223ac5a9200211d46ad529d828646f2880ce672201064616080b5032115961f78564a34714ec8d1529b8e1e0d828fbcf1b23ed4a1e1f992b2a4ff3bcc43450a1a6a63ee2441c51b1106428291fc189214148f638183690e394436039910ca47317e49ca851325a6444c3a3509f818a427a91bc1cb03e9054e0138152a1d702fc2fa90eaa433068457a4a03a4de47fc81f4a0194061d7c500482d9fd23dc23e2c82d0f89075e0eb81328e7b07ec39e5209a20e125a8fed07b1e5d47de8b083b884c70a0c13141018a1e04020bbc3ef02ed1a7e32e869ea27702b489d4d77a53635da8f8c63913b10ea600e83a8a3cb041c892406d870a01b2566c30f1599293625f8a4ca29b0c448a64f8f803a3e3a733c5a91ccd13be2e684ee8193011406450038b0e400a2a1c2930a85457616093b29d1b0174746454b829e152a030c50500c13f2e8ae934f01da3f2a8e1c5ef0b4a0abc15391b7811a110a8d9c70f110546967cc849ca3473ba422141bf839a17bc2d286050a760b4c0c383fb037e435e39a8a2c9107162438490d6837f06fc3878882851b05fc146516fa0024e7a8a2c2d92135011e1018046a283056c3ee51018a4e4404954513b8a5e3daa254c6a304d212a2899c6070e1e47f2880c4a7233e10ec293815b254942ee25090ba837f3c6c0df8634911b14bc44650bb89fa42ea733c1611ccd31ce4088ef68c273c6c63944e989fe13a48808612a0ab00f424c5007a00e1872715d3a70f4e38aa7e4c5f11f912c5682a831e86af0b4c7ef835723722c541348cab0c6944c613482670c6a00543879238901b1bac406510f82be085418e50ed8b8a13624c2c40f07ca4a1c4c245498b8e152228acc3506b9117e28a84a323e608b422f866b0df5415682a831ca1b3299c19248c987ca2322824c6a92091432e01482ce9c43100471050c58be2145484543fd8e1a1ccc1fe89e29c43061c710903ea17f3bdc17349c98e1a10044e450b59fd60ffc2c690cca127368c833cdd3048a30fa828c02b1c7e02ea5b3cf01241a2d9a263c4c7099e177a155c2a71b0e0aaa7a9c2a724960aaa3bdcf530ef5407e655885ca02b175c0f650078b9607b27f3d13101ae00527e4c52b09b13ede354852301a6468a7a7c61b0d81277e1e189de9e0b033c02d4eff87fe183a254c4a90d1d3b4e12b906a9da30fc4169856b1d9f1c241ad4ecd84863352761d1b3054d01b60af806c946300245184bb5830e40fc1f98bb49d4717642ed83b69d0f0fd41bf842c9ccb012485a49ff816e424a4e6c9cd079a27fa4eac3e513a9396629786c09c93145c8f54e45a74e3e6c7784e2b8f3e3bc2713d0d90c6938861698733267137c605690669bc7133415740e19b720382677cde3052e0a6c6774de39a5a0a5472d4dc7847231a26e2cfab19d136e67b893ac958b3f3456240e1a11a0384863912a89db01542be85df09da4d42420c6a71081361e01a931c9aef4a744984d75952223e26afcce911f11f9e3f388b69a0714248f24cfba322128c6034cf58b960eea631c7031f59309e2d481a7267d305e3648710938318b44e04c078012003c0604bf98aee15e43384bf39996306c0c68d06979b1cb41dd4a0d941a2f3413d82911c4d2f3671982871c412836145829714192e765ce8d070522346a5cec29b051e3a923b8c2d90ee12e6e34486aa972f1cb497b4b85811a2e125cac08d04e9271e46b914309e5270e8b4821c937f1cb416d86e5264a1b523dac7b511b107a60f489c7138614244df498ba18a262a5c9cb93047e08f46114b93982e095c67c4b8f983633d41228d0c971b2e3c5c68d76971f47dc5c6c2fb05de35d25c4c5d923d641ea17fc2ff04f60a441478d02970b00ac0604b83802200240b74b81873e37b25afc5a916bd2de61cf8dc496d709bc5ad8b67812e07b25b0c4a323d52d7e2fb900108ea4e6a2b1c5f70ac52d760bf81bb0af20d6a5aac4751fc12d4e0a381d2969f459c33d4b4b84a6391a5a3c013001a02e201fc5f7007d2cfe1268e2a9677194c8a04b158b0215fc1ad4b09856203e40768cc695ff382c70084691c092bee31490ca95f30c5c8e343f787ee4c5a57acaf51cca369a57acaf51bd608d46cc4af58472090c6c84af1987208e461d4aef995629fa570caef05de2b8417c82fd1b1e48946f14aef9bb6405417982f51ac248946f84ae19bb60bec6af4ad795ae36441808d6095af0be417d8d5695a72b4c18182fd1b212b4e6f882f91b3d2b3601c8f4b0c5a087a564ce4926660e5c6dc4ac5a312061c0f99237271e2172036c20100da06d23d8c17d0f612a7e54f824d04a638c254fcea304923912546c3f1070608049d74511a74e02d42978ef105561e7c7b9851093070f344c14a858ebe102253bc1bb036a05ec1054a6782d64cf418f4a6384e6450c13881d10bbd297e75184131d7929661ff913a94ab0c448634a4d8c82008c21a4a4b8126) (ReplayFast.packedGroup 6 0x23ac47789c500de2e6419f8ea2818f179c4b488c30f4a259429a80c692d322bc81b890c818f179c4618933135a46643c086db018e052c410805d0b4e205409981350e3225a43398055093916d62b28765070a14cc72285b48b6f166c86045b5923a0e0c1c283630b6e239447a88eb11da460c2da45b7923e16dc391890f1f9e21a440a8777122916de4a1893312ca25bc38185b58a124bea2b2c91d0eca15942db837f06c6247c47185e70b6a2c5e80b890e8b6f24741b185b711ee22ac47288f50f471c0458b45b7923e166c2f392bf104220542da93d3227d16d646192051115031e95f8821102a166c48d86f5018e1b646ec8257227e24cc3d188c28acb0d8c1c28383123a243447191830b36159441088150e361b6c48f45658b36184495f85b70b6a25042b2897ea7b708fc61d50e7801e002c87353d9a47e092c1248c48818f246c7768821102a031c38c520580be1e0259bc5e7123d2c5e58b8f3a91332b0c58d8899166d16f616f85bca3e71acc90291f324554f5e1738e38a76f0e140b185a905a626ac146831d12b22efa9b7c4e702c616a442f83250642172410a882d0f624d0a9abcc4d0e7e312a3c0c59d02e61e048cc51e780b60052416c30f105a1582840c3f106fe409e7ef826904ce0b4c86b8357063a0c7c0b2815d0dde3e321abcfdf04ce49c410a821703120d5a78fc37f07e20b4c75189ab0a5e22342698f5523e90fde0b185a9051a05fc29d86090e1a0fdc78f8cab04593d3678086c08f5f00443d74969816202ac4b48f4c9fb30b4c1f8837f1fe63f7c9ab8b149e0b0c4c18687b08893438c22447b38a121eca0afc073204e41dc2d7817b03ee1fdc0af815907023db47824ec39d860aba782c0151f323c127b6c60b002e405490a4ac583f20fd41c18ac503f23f642ed817b07ea3db40f983831d0e1afc84091e723d621727a3c6811e8e0992948c38f06414436086820ea1a70fec8694ecf85ae3b3a872c62b042e29a282bcf5526dd3b4e5bb805d16fe19cc7698e1b0852424a769ced316ed0dd69da905726b50bde1ba90e482a70bdc0a940e18bde0382254c737095139be2d7910c99f733ec34d4e2b856239ba131c64304c5112e374844a977b04145de4b5fa0122d7a288c2c10a2118ee144863a972707dc94844e98bca13a2270c4e11c5513b62c184ec971f2e4c5c74e6f844639ba95cc0170452061486648bf8b22167445f45a38b5e168a225c44b0ac51fc63f8807d25714bc605a852f222901be16080b100dd28f62838a3ca12f1aac360508181ba014c8f348238a0642044119096a46f2d6c91b826e80df14d403751e7a3ce0d7a841c2012105486e0bd902e9af335e475785451d7145ee2a28dcea17f455442d50118b4e30d27f3c17b21364edc7f348078eb61b023a8c95b000e23ca392c1d525e11c4e12a823b1b5d17fe314917a8b470e040bf815f00e206ea2b8d03f217d115e3918725129d031e36c86dd1261018622b85050bfe168c0b980c72022018440387130ae11d3e90d93048e0b1d3c3a887230e4a1c1450d53d582b2319a9e9c6db12194bfe302898d25fe11f442250598b5a17bc0b1895920b1239e6f884d6918b15bc4624449816e11221b2c8e506ca239a91fcc3f1ba609446c649979886336c0738d3a8ff71fec4cb505791ae464a5ccd057247d265e5cc899693030d144c05135894e02bc7e443ef87de44d29e8cc3f1b9e11b46e953cf800e238a9e6c767123d304607880f71821330e07a8cc28dc3310c3708deaa7970f9c471538ba71613da9e4c95710fe14044aa538b89ea15dc2e3861c85073b7472882831d1d279e33a89e6898312ec260538788ce19ea23fc34708fd04e60ae8138948b14042868a44a4cf0414933414f921a053c457534f893e429c9c5840485c705141715207805e087a3e9c181240d0aee00682e2852716040dd40a38c820a4c07480a30fa60aea810c6c920414b361508faa981b4c0401e8317244a4d3a3f5c7eb18191a6e00493868d2f09e4139461f8d2e187c34d458d8b1a4b329e3c11723094f1604682a122ad4f0e15191569e33012c78c53c1805e431a9dfc27901712f8e2e58be2a2d33e6c37691048437086c10c862b22d1210e2e48842a22b172c88a53bd82f607d27d3c4c91f4d4eee1059380a7730464015904485cb474417253b3823a4e029d7c41f2701269602989a4a6c308ac1148629001208727bec57926c127d6114822b001e3df244bc9f1112e141c4fa40e18b4a038298ec4bf26394e8e36787108f27431c3c98f52a72306bc0cd858e8dab0c2436a538f801e002c03c528da51a244a9c5c267215d4e262fa87bea6f326844ae536d84f209c29b5c60b26d94d7e85781f4a6ab199c35553538c521aaa9a8c65f0c9e19ea3c8d20d0d123dcc3c84acb805e2b2a982c18906b902a698288e2814b029400080a8a69f47549d18390a69303cc7b24439809a00ac08d8438a67f119c227533d81ca036299cc02b02324e22999c689106d454601b87ba9eeb01244d2851317dd20de14f9150898318e48f88f75106e000426080a4a6570a8465b5325835a083a23fc3490b1d10e69c4807708fe123c21c5139804603dc25c913901514c7601189dd08693d960118293097e29347b280a89eeb02a43c689d881433dd405044fd922e246427e8914a60f4c1c45f4bbd8056)) (q (ReplayFast.packedGroup 6 0xd8c7f186050c1605842af86d70bee16a4846919d257a399c10584f910ea07a227cc5f7058220f20f4c6070c1218140f48903121624242f2870122d912be3179133095d107620e8297052a338220eccd30536366a1fbc56704f62de21f6c24119a90dfe5b482191ffe00d41bf43c7884e10a41c6c38d05160a5c6ea438d9b1a0a446cd437f85fe04ac8849093051e2e3a02fc76900bd0af63138b9c838f0e7c57f405f80be247a0b8c5a90579017e0ea817100be07f495482c31d0e107202fc76524ee071c0b8805f12360f1c36c80c707e20dfc7f98fdf00be246c2c885e71dda207c787910905a62c540b882c30e76214c0a5856b0c5a3ddc5df812f22b213ec29a85b7071a0a6c1488bf2878f246c36c83c70e46246c36c82c30b223bb440e881f10421c041e88fd50ffa20543a587170bda1a743398e5912550f1e461929f10a5071e0b8805f07061e6c0e38201058610b41ed891b124216441e489470cea3eba0e3ca8d02e307541e38171158a017c48d80c722a616d20b8c0c711f21d9439d860d0bce071c103805f123616440b88eed103e3c3c7ec8a02838f1d940bf805f12361b6402f891b02e21cec429814b0b820dfc768405f83aa165c02f80c722a60f1a02fc59700be1d9427c9083038e0afe1f6892080bf0fdc2cb84f90bce1d9415f88ab00be0df43c083c911d10fde2cb84f907ee17061e485c111d113e61f889ab05a649c47ef837f1fe6031c9db8b570a76115c884831d02ca13e41618f1f0dba1d5479046dda30e33a227cc3f106fe0b4c81e8ea31fbe1d947f980c7261213e43068207085a02a47918d35052a33022cbc17103a915a66e58257188510761e8841c8acb33a44248a0c8a970c4441645339b8a283222bcf55275910761e4892487df40045aa43c7879224421b2c67f059d0d5e936835c857b058493c41d5818e23e20b8c3d11219031e1b281d502e20af4063835703fa1d947438b37174d0e3645c8f1111750d5e3b4891f06ae15941f690bc86af179c0ea876b02e20e3454690811236237c776881f1e1e0d5a1c6c76508390d963b5891c83ab1dac48e83650eca07543b4891f121a4afc4108ff5102a207c787859b0bce05c415e80c7174a0dcc36d8597118615a48348fb90e361c6448d81930296259437e867300ba095c2d38e1b171a0d441c643658ed21d940ea854b123d07561e381d502e2080415e80c7085a0f6c3b2876907de246c1b2817b0fee20021b2c8f511ca0d9447b43ef82e2080415e80c7085a0f6c3b28e450a661da41f743c782e2080415e80c7085a0fc41ed87651c8a14cc3b483c708ae4324436807d0dba24c449487b312551b7622b859b06e6405c46d867512c50f1e1e3897e87df0fbc4988929174224aa1f7c3ef0b22405c36e89631e2225b21f7c965213a25ba0eac1d50eca1da41f74ba787f24aca1f6c3ed242e23a259bc171018e4a1a0e8c1d104ce2f32534c5f51ab5280e59b9274915722d44558fbd1185165e46185971265071e85e89511186071c47b48eb9af60be417d82ef1ad1220e64982f118a921ce2d48f9b211a431c6ad483da11a467415741718ed205c23d2ce6d1d92091464d44b5896a09da3d1c79f09a51e4e75184d285c33c6c3c18015076e0b848fb45eb82b605222dbc5eb2292207c78787fd0f5a42dc981454b8a96243495f883d104223ac45943c7878e25421b2c3650b6d1c761928143063d170680689108b6b3bb440f8f0f121a165c457459d8f2629a22b6ca0313910fd60ac82d5229505c63b58170857f21f4439888a83570df44574171923a247c80d81ab174e081c2b280c707ea21dc15f81870c16179c2da88af0b3a4a9c40e8821100a3f5440a8ff51e761c041be87a521a22ebc0b890e5110a1c6c38e89150d3a15b40a5891b0dae19cc968853b0b4e245c2e0908f0b96220c0fa909f123116d61038bb50f4616d25d3c1ab0aca406c0fc88e3123e2e9c1f690bd12392e9e48e85e7257e166c40f88211e1e20541ab890d174b0dcc7ca43ed87da24422decba9174e30d21c6cba5174630d21abc0c707e216f481382d306ae2c5448d41ab8ed6243c1c6891d123e21dc95f859b10423fd40d588ae871b406c0fc8765071a238a2dac8b106e616d280dc76b018e1d9448e82bf085a0f6c7fb891ea02f0dcc860500d8bce3ef4490438d871a24727fbd0bd12413f4e1218da29f9f3c248c24faf8e021b647fb90ac91a7179446942bb8576463a063c769018d21ce4388fd310e50f1e1e38932818f1dac06343eb87d6243a063c0c71f5e0dfc79d4faf923a031c3b2890f07d63cec1c2891f201a248279dd18b12210fae48883eb12413b4e91f93d91872095c6cc4bf1862a44aa5d9cd59047e35925cccf9b2496136a063c769018d16562ca8bb2962f16ac5f849ad92624da449940c78ed6031a4b4c22b045218c41f9c01105cd031e48e891f057e1594063896906fe26b42ce92a710423fd440a83f325723b4c48749ad966a22ba4b4cb35123e0d8c2da87a38f462432475c8150e023cea2dac5e71162166c7d791ba8acb1d94490454b928620f449943ef91c6248448f890f121a166c1f740c7923a1d9448f80c706fe1076471838d962e2482063c7650aca39142da838d083a109c21483630bce031c47b88ab11ca23b42cd87010e46152c36d92fb2036246c28484ff0d3a) (q (ReplayFast.packedGroup 6 0xa9a071c7d50f521f540638723011a09cc31780e30d72195a071c0c704e61a34344820102661b045ad8e1f166a271478980e28fab031c6af47a980e6031c08d87a900261c8c139868925c91ea6811879b811a0a9a3c0c58b0af626ea3aac3d1079625723a5c297053633aa348c8f50d2223b2391c2a7018e4ebc47c46dd8b0e160402887831e6a005232bc22b1c25189e5d587a915ed17b61518f548bd7395c14a8d288b830a6c66e45bd818e3eaa2dbc39f1c090a9e1538a0d11f116d62e491948b2f1e1c7a586d30e8d1646868880f1ff9160e38a8eb88ad7283421593808acf12fc4f944af991e11b4757447b88d232a217fc2ff0edd0ab61568d74883f261c4f283e713b50f561c9840c877b1aa43b641c5a4c6071443486d71fea26d423d435fa4fe2dca1abc47d0916163a19ac5f70dd21efc2228656858b17dc92841e98d6a3bf20e8c345067e0eca02cc05908fd02fe0f4817f0b5214ec38784af03a2423c2e785d1017e450419a8357058a0d6c1338015044e16d21adc3b906722f32162c45b0c6218bc1624357866a074422d84af0c6218bc1ab82c5a5be0b121abc0bf03d212bc0e8853b0b5205fc84785cf22820cd41ad85d10e1e18c43148357069616d21adc45b0e1e05fc1af82270cca4d0c162ce6f05890cd605f853b0b5205fc0e8908f0ba2173c257862f0c5207a480480c7043e017c1f883b9106e21d43ea40bf83a20cd43cd805f0706031c29d85a902fe423c2e885cd0c12181430584af226618bc0f490090bee440413880df131602fc04d835b0aba06ec8188487083e2f9c4438ad901d62ab21adc70f0c6205fc0ad8f4b24750cd60e8845b0c6218bc96f8e6f0a7616a40bf908f22661824305840901be0f5456c839d2515074631890090ace0cd40e8835b077a0ba43d785911df10ef61de81d1201217dc43984af0e1e07a40bf85a90a761cb48a0856b06960e942da82ad0b1e3ba47c5456b8e5a1c3c9a1822708c616d42c7435b877a1c3c0f4817f0b5214ec305858f08c60d6c396914107f64d0a1adc1e902fe14ec2d4870f0c16163c231856700ee074480491330c623d2c174835b03750ef625783350ace0b121adc33918e507462b3833502fe1c3c0e883610a7616a489983bd0b06182c1ad8a5707aa164459241d1866a159c25782c50ad60d0419a84af0e1e07a40bf85a90a761d7c2da858f08c607443c1906f081107460f4817f0a7616a438784af0ad60d0419a85b50b1e118c3af85eb002a074420481e902fe14ec2d4870f0b1e118c00a84af201217dc43986290d7e16dc1568ee926761d0c2cb45b7895e18bc0f4817f0b5217dc14f93151ee626dc0f681a311f916d62c186b50d7619c22b5c3350ace12bc38786310c5207a40bf85a90a760d7465585d1244e0b142f58357a2622f3219ac567095e1c3c31881e902fe16a480483830b6a107c2b5833506ae449a2dac383201217dc43985670b5214ec0bf870f03d20d7c6558665208a29d22b5c41f268e449a2b3c769201217dc43984af0b5214ec387862f03d2159c2af88fd0ad61d0c2da85830bee14ec1608a631ae916d60bf858f0b9a404a2b5c11d02323fc21e2c3c5079625122b3c15b201217dc43984af0c5e18a40f4853b0ebe0b043b3856b089e159c6ad87430b6a21d441b888e8b6b461c5484597889e356a2b5c70f0d6a1aec89d8015044e4972281c0ad094e26da257c17f0b5214ec2578b5f0a0615ac2cb91671c25165e0bf853b0b521f8c2b5c70f24c1140e2578b5f0e1e05fc2d4853b0706140c655866506820cec2e785d1076e0f545a885bd04962faa281c4af16be16a429d817f226618c4317856b0c0a10645309257035a1ae496f8901121224142818b2c8ad712bc5af870f03d205fc2d485f70a76423c8b3858f0cd2118c3a680771cb2309a257c70f0c6218a40bf85a9201217dc29d84af1e0e157c6ad874702b63d2c2e7939d211e32ac2318fc706ba4cec91482ae895f031c31881e9201212bc2b58c0d0b2e0cec1578f53011a16a429d817f22661c3c31785b70b3a45042da45b7855e02342d4853b02fe44cc3878f01228216da2cbc2af1ea602342e885a90a7605fc899870f0b2e17ac2dbc2af0b6a1ab492b45b5802a160c33886b90b6a487494745b58b06016c81181ad11322cb22cbc0c70c5e295c2ce456b895e182430580c70e1e18c431481e902fe40242b5835b08123d4c8a091308ad712bc2e7862f0c5207a4804856b069616748738d4e8ad71c3c0bf835f095e031c804924f1ea512be0f4853b0b5205fc387858f08c618bc25782af054e023400a914123b912be80485f710e5112e22580e901e2345a225cd5101ee33120f4c53b201216a40bf85f702e242340b0844b070607a463692bd169e3c94257874d0d7e13f674692971f6a316a257c4fb0a7616a40bf800b1cce17dc8ce908d02c2112c2af86e30ad612bc95e817103d20e0c7f1800d2012165c63684fd0bee14ec5c491b30bbe07340f1924c8b2f17dc0bf817107063f8c2c885a90bee467484692730ad512be25786350d1a0ab22c8c767041515ae0b0844b0bee4af429d817f0b5205c40f48b4f070642348ce8e6720121d9c3af856719de15ac1e589e68acf26bc48489031216159c480456b925e24cc49589271252159e2f2850926b113e61228ce483d317dc0bf81710706) (ReplayFast.packedGroup 6 0x244c1bc8a5f1cd608fc74f42d78eda3f6c8ef875b05ae0c246a789128a07032c2978181058228a421d8a6503fa06440ff868d17124d7c3ad8d3283fb14bc0c080b51086032c160812f0d1a28a430585f90a0626dc85785d3094a3e6c797874714ca1e7c949866706ad06060c081fd0a5e032c34688078bf23e4c10e85b51ff507f62fc852f1f26135c2da91710e8d060629781fd1f26060446f8be3269506067c9852f030a060447341fd819614bc40381fd0fa604c40998cfb0a5e032c0f68f9317c533ee0258df0900f247c1e789128d1b00d4017812e8913244448f83c31225032e29780cb19f612247c984d702121a34470880699f7041c46fcf9302a912260658f930a5e032c06984d702122da447086290c56425a065c0cb019e28a401e8015215e345c2fa879f016a0b042fc85f10bc217242e28f9b19da057c67d82ff1a66122498a83ff0ee1122605a82c105fe34cc46f8a29085e0754297860b0d1209a436090ef0ce612243ac8d4f1236356c78793790a8d356e427881f0c2241ac49f4d4f86f20f7476087d11d7d34ce0ea876c9a2f34cc68b81d50582223451480b50bb212947cd82ff262a1dc48a283ff03ce0c6c27092009a2f34cc00680d30a5e3e4c10e84d721ba18a4327810702121b0468b90889a67032c067852f002a37c401e84d69a2f1d6c35543c999ca25141e4895c99f70c6c37c909a99db0c54184909a99cb0f3c1e0894e99a73f0c3d64cd187fe2ea2662d01d0d2d32de83d87468a5b1c042cd852c84f335cc6b582391b0902e613c80b8909309e44244af984f22be25cac27917292e5e13c8b96993709e48e249bd84f248da47cc279137914ce13c853288af09e422b483d907a23e22cec59d11f130368b088f887df09e41f7456584f21592170c2e111f1112622488f8980f4cec47c49ff93fe23e25f9ce2711f1223644688f897cf3b0c47c4bbf84f2415a5dacde311f12ebe87388f897534d0c47c4ba7a6de23e25d2c27921a501be03788f8974309e487c4b93a1ca23e21bac27906e92e2697888f8832b09e40ca4b85a26a23e21e9c27907a5086e13c821a96e709e47ae4b6b84f22e1234dc2790d352da613c8f7693eb09e44fa4b5fa69e23e25adc27922a1231e13c88c696af09e48fc447584f211d25aac27916bd2d4613c90e0969b09e487544a9895223e20c8c19111f12d1e13c916e9677443c47c41d783ae23e259bd1c311f12cd689888f8901b203447c44e189c223e24e1c27913850aae15588f8962b09e48c34aff9c8a23e2570c279180d271e13c89c695b309e49cf4ad384f22cea562c27922ad298e13c8a62956b09e45b545118a2223e2556c279168d2aa613c8faa952309e48f248a784f2229a546c2792211202e13c880a94eb09e47a84a65a2ba23e2530c279273128a69d388f88f7709e43dd4a1d84f22efa506c2792001280e13c8ffe93cf09e48e349e5a68a23e24e5c2791d7526ee13c92f6936b448c47c49b384f2450a4d7cef111f126ae13c9176931709e48b5498784f243fa497d2db11f122b613c88ac91c309e4470492b84f2299246bc27911ad24a613c8f489217478c47c490984f24492482c27916d1240e13c8b5a920309e45a647f584f21fd246dc279209522e613c8fee870f09e41c348ab84f2272a44cc279196d223e7c488f8910f09e47bf486d84f23e1a434c2791e41085610a88f8844309e411042a1854223e2151c2a311f102de05b88f8853b0a7447c429f853e23e2134c26911f102be05788f8843b09e410e421984f20862137c27904dd0b0616088f8818309e4060427584f209d2157c2af11f1085e10b88f8815702ac47c40b1816223e2133c26711f115860c3908e816b02d447c40c7818e23e42b087d481731a6c05c8783011a0ee2428d24900291e6e3cd92ce909304640ca482d8be61d1a400c28f052234b23feccd9052233823fbc0c711f22e541cf8e108e471fdc3918eb48fef09ec1488e968fab246c3dcc7b9051e0a446928d330a8a33423dccd79053638b23d4c3f5050e3a2473f87151d091e963d2824104b239d2391c2871d091a3605990888bf7031c1c688f88bd71a2431a4583923e244406383c911f110b65708ad3204a2b5a206c27b1d310fd675a85831d490e161288d9087070e0c72d82811d2d0e0e14b82871c490dfe2f58297053633b2139c27305160a5c75a42739cb60a4471842719d6a0a6c6864201850e3a02071cab5050e0a44741406d84e21d941c1817f0ed61da41618201018e0e141bf8273085a01b484180e30bf608743278a650c52488417f8c07018208b4045808f143a17a42ef8be10afe28a21c2ca8d04e10dfe29782710eca0e0c3b482c30402031c139842d00da420c071821d0c9e2994314862b0c5a0bfc1fa86c11be233ec355427185860804063837f155201b41c2876501c6087432786290c561a34206827126c22e4c17f8e1b0d562142346c20105860dfc554838501c6139c063806d043a193c9b08e1b2046019c316862b0c52194c7aa85bb0eca0f6c3b5876912361a3408d86c10d5626cc2bb858b0372052c4908e7b123d1a3648d82c30ed20bfc1d29155229604c40a584fb123a1ee448f437f8586080406388f906fe09cc06383c711f1195e72f82911c6d0fc6063853311f109ce1618201018e4adc21680e3818e1f5407183f11f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf61be88b687472e142f892c707461cd439b881110cd0e8e5c283b9076e1dc4134854a859b438c16643658eaa3f24252852b10861bcc39e814f170a079c0f080e50be20d942d583b507463a8c3b8854b85b6219a1dac6bb09da12721d1c7551f9212945c282770edd0d963aa86f30e7a053c0f38365042e3f242e9852b09ae07840f28605119a1e7c2d2854b169e3a8c1d1876f241a3d3a1d1cfc91d4614ac2d286f30ed61cf40a78217094a174c42180e50be2181414e901f09da3c9c1d18a2d07690e8e1c78817192631e463483a319310d967e484a50a5617c484586f30ed61cf40a78b8501ca0ab440882771d460b6c1698d5b10ce2334157876b0e7a053c17684b10d6a205c6508c1d18aa327c010836490cf14ac2d592df225d1d5637981e703c21d9c3b585f10a561d54072890909b23dac2ec84a507921a5c1dc47558eaa039446847c985fe2b1415347558a56128c07285f10eaa431401b84d28eab128c2f8852b12121362379c767123e1d8c49087631ad227e4856830790de1fcc942426380d6438c00a41c58ece07120a7c767029e098c498876b079e249a131c14f0ece1dac3aa414f95fe14ac3b381d50b0a0e440a784d7121a098c3e486511f0a35ea131cd711c7205ac0a191b0829f1d9c57f81d50ec60e442c2814f085e098c21d816b0dea35c4498892d14be24ca131caff135e098c183845f90e201944404307919a098e57f89af00f6053c3b3852b03aa0e442c28c9f060e16947a18445040a29cc30280b7170a42bc5a78c9d193e31543b384b1172208e414f86b518d231e4650845f134a30d490a91f10e1240fc13186f3120d0c1e0b586f5060e273c651414f980a14ac2f884d30bb6442c2da80b703aa0e4457f89af0ece219c0a7829f1af201ec4c68aa302ce22440a1912d077608b46bb84fd10fe254c2828956829f1d8c29585f109a612948858aff0ece1b040a7816b154644b435548678a5617c426985d315fe1d9c302814f02ce05ac09f85a527122d3a0a7c1d5072216144c686f51ae222c4498892d029e219a602c52b0be2134c2e98aff135e1d9c30285ab180a1aec33c8d851fca3e140ea83910b0a4a347148e9b05e224326c2c1d5072235e60b586f51aeb35c44864aff8be214ac7cd8d75170a2bfc26b84d322164f0c01a8d87094a1b0410f876326a535d67cd8c9b09ad35ce64f828718f135ae6b58b4305222d626b5c28b052e2ec2602c499092a3efc2c48f1896fb2dd439f8b7c810317542e98081180928ee01b93be946f27cc2858a36889728fc2858a3a81d7112c6838d4d01d63a826b4c76b1225357e0b190d712b230326a7c76b05ee244a678c04922a903a60748cf1198203dc69c4cf181e24c9a508ca111ba234fc0768c4694bf1c04821465f9e161ebc59e45478a8e021c32f8a5e985719fc608c4b721952e960e2891710ee3fe445742f78ec60bdc4904a5f94be30aa4a1c16302e2483a17bc7670ec60bdc4fc891f11c607148568007115e21bc10187f3128527e69e5892093bf1ad427a498f9162080c43c4943a50a21da0e2c8e31242247c0e2894292cb37446ea84b71b9d250e48f892112364c2c47142f78ece147c3b1891f05ee16b40fd817b0e7a401c30e8f430b9642541ed894313be230c1e1895092870f6c0fd85ad210a0e9448d918302f6230c4a1836922fe410c0a58fe72605230e9b4907d1cf50bde48f92ab123e1d8c17b844986f211243c9c91b1242243c1f29368889317bc2d28921115e0d7e1af890e85ef147c3b1903f0126035c17b84490b2b0f344864449a6261bbc0df42f787f6246c1bc82f70e020f342ca9043121a1a7421782d3205a3a8c3c989c519e10bde1bc86d9207e035c1fd81cd11860bdc433893302962e94169914504d240b47519155259247ac10a844910ba0c8c4fc8c110c9619445ee898f12c928a66a78eb28a8f151c5144d5b87220b4c1c74c539ab60a4414b8c529ab7323c1458c5e9a9f0a5c7174d338dce4dca312cc3b187e08cc61c42cb9a520a4468541578126262c48140059ede055c16482cb000a18941324d178112014c00a4b098f060eea32fc65f1612021a67dc9b30bbd294e5288a530bbd30166028c030bbd29b65368a6b0bbd30462bc92e0852715cc149465f961230422f5c65f0bd50dd61ff8374878b0f1449283c1124d331e16983810639330e3258b4e97d7337414a8d9697d32fa45f5858e85c7061c17146d38da61ce24b4c34b12d130ce2338078971306841074361830e0fec1b045618c161582532c2471919293e4f9889b0a1a14045274a5f81e203ac60d454781de151a514ccc701f2330a4eec33b12d10c1e62a8c33060e328a382ca9f0e0a0944714436b804627741b548e78aea161c0db48bf83460822382c257153d03a66e88cdd01d234fa2a3cb09198e039c685451192fa256c1e1894c8a0719047d242d7979a0ee41fd8fc083fb42bc0f64191a28a429420241818c5e129487440cb83fa032c2978181058202d4097819103ee07fc3468b8903aa0b5c9c7935f0eda0ffc28842d7830202d41608a291f360bfc0fe80cb0a5e04bc0c881f703fe1954217868d03aa182c21d8069091611f42468a650d3a140c133913b0b8a178491582d70dae4c0447387910ac224d448e88bf0c22207440f8fd51e1e1c142a3897a91cf07543ad89c907ba) (ReplayFast.packedGroup 6 0x1714269490796422bac17d890c91fb2a5414d8b32873f22249e2839f16650dbe4a0836f11811c7644b871d028638e448648f9a2ca2432474c33b0835239619188d19b022432461c90d1eb623aa45bc163270522d612c93aa912f0c946ba46e180d216c478c442b95ae2432213c2c30dc20fb4215842703aa1aec9c081d51e46221c57a488996660a5c5864879863e24323fbceeb1f191d2e3ae912113751b861f6842b083a0752210c74b19de093c12c8c150536317a1f6c4210856109c3b582c30d761afc3b486e107da07547c9888916d200d48b888d10c561fda1f6c1d505863e0402e83ec901711bc2358d228dc3075445a8f8110161b840ea829b03b23e04766887890173e4c0ec880b1f260a6c45b8c1d0ca62872405c4d7193e3b2c7638d1b101612e444b48b789ae0a6c5208d1d0e7e27da45ac1d5116a2e040ea8a1d0c5229fc32988b7050e230c70548d183aa02e42da937a9187090c0ea82870e2a39f245ac8b51ae6230c640829b183245c438a8c8291870a1c1428c2522e21c5465f48b796f2075245accb9050e31fa458c30f1e95222666b81d490df2ca4575854516711b866f68db110de1b8411a88ad1b3522066e082811b2d21e614d8cde90e33c6403a486f90de37b2370cded1b62090462543ed8dc20fb4437cdb10486382a1f6c39f05364f141f68c1290cf395414b8ede904b365c14b8e04902316042be853f23cd1f163e28287052e388a3e2ce950502395a3dfcc51050e317a3d2cd29050a3a523d1d3b9208a00bc1564795807208723c9c76f1a020a6c74b476f850e0a146964295956e0a545ac475593660eb4061474b8e96346c14a8e46818726cc4dd80c304dd1cf60c49071002903fe28780ff25e51bce93282a68be303ec9bd45bf87fe464a2d2c43b1fca235422086e321bd156e81f910d1f9908963e282248a5701743d241818c5606021adc72d06b5138617689068153039405444ad93f2244a244d1dd054d115e22b83ee88e32efc47c446580da4dda207c10727190f9e01492c286bf1a5c0ea430789fe19d4218859b08e109f63668634838b17bc478417183aa2d7a0b0d2cf136905765ad829e829f33a4157404782ba05840a7937302ca011c36b8f4303f605c41bc840f251a16fc7bc88e882e34f340ae816109ce053c0b28f4303f634cc2f7853b0b5a1d2407d8605038a09f44c2835f211a46748568171079e06741568b3b05ee499486741718bde16b484692bd02ca3d0c9b980470a7603ec302817106c6330c1e783070d6a2cda1afc15d02c2053c30280fb0e9216b42f78d3302ca139c0e2827d279a3d0c0b189590a7623f43c1801507ce116c33b849d06f2066c1af43e79e3612b431a437da2ce3eea1afc15d029e05840b28f4303f626140b1898d1a661d2407d92ff23b61bf497190ab060f21bc3f9841705623d3a13ec5ad02c617bc4ac853b01f618140bf838105a6331c0b889430f06423c10e8d5f1e3907160b18009001e23f47cc806b24fa0a348d0414f8ece053c48f41bf8b9233d20a7c15d02c206fc0e2814f123507163a4840f07b63e0c8598381126906fe3a489f902ba103c856886f0fe6053c4789377250a226a0b0c15d0ece1d249e6827d02c24a241e68925037e23941f38379135906fe2d681fb02f63e0c1ed88c282c306fc07293cd02ba16b43b380fb0c0a14ec2f78307000e187428f85310d7e0d7c0b0837d038a2cdc5518889204244b43658983234605ec2c789d108ca01547e5437d968e15921afc5ef131a20fc9078f7119d220f2183d3cd079a05740fd81bf279a23941f3830724c509f61e193cc838b03ec29886bf1ee22f9a0dfd3cd02ba16b40c583cd131e21e40038537008e239430e892d02f6172c46183db212905763b3891f0b2a057445741658b4a17bc07d85370a621afc6dc82a7166e46dc674415da79a4aac13e81bf274205941fd815c837f1d240e2416584fa4f342d285ef06bd05762d285ef1f9a06fc81f8fdf0c3625643df809302ca05748bc91a50ab6245213ed3cd04fa1d9c3a4837d06f24c1a1bec27d0912246a13ec3e5121e4f3448d874907c21b641ed81f10e9203ec7ef82f7079e0f6c7ef840f04ce27e41be903f1f9a4dd45ee80dd0c36186448a800908ba497a0f8c91701f71dac4898767123e0f3c07d88770ec61d9c27081ff01f612c45d2414f86f24da207dc76b12261d9c3b186f301f614ac7a192bb0af6053c77a83fb123e0de43c9414f83e203ec95d857b0f4e14ac7a187670ec61bcc39e85f119ca35dc3aa81ef2312176c88a915b180e134c06b80491e561e7c1f0832304fa0b1c466814f19291d563b380fb0a563d0c3b186f30e7a0f6c48f827d87861d520f8c0fb257615ec3d3852b1e861d9c379873d0be207c43e98ab903da176c6728d771f9202dc269915b0f46114479483230c5a09f419247559296254445a848986f64da2224c0e500f503ee3b387630de61dac39e80fb091240fc4898449123d12263b3876b09111cde053873584f60a1c5d843a39a9a32140778ea086cb1a9c8858825207210f48d993a2859b08e4635414f92ea14144b140fb8a561bcc3b5873d059a0d940a788cd013a03141d180fb0f2a245468a88ae87470394946437d86f20df20a7c6f301ca1d5429587670ed61cf416681e103ce053c1d184888a974aac48f43b5882a)) (q (ReplayFast.packedGroup 6 0xdde19480bd042e0544187831b062a242423385d70baa15fc2c085c505460a7405383bb0e8e0ddc31d835d0a622f645e48ab716ea0e641958a190c4609042488a888c77199467945318afe16041ae85310c761cfc35784b3154a191454e46af97822dbc322c3990656286a31dcbfb09662af2298caa709662f3a1bbc57d0ae61afc24a427f97f62f3c38a8bf4817b02f414d832902a20c5418d830f04fe0dae32788da84ff0ca40a88315063603f205ec32902a20c6c2ea85c50e8e09fc05e830f062a24242bf8581157a2a945538aaf156e144439f80a71f020d7454e832b144212dc55887150d7a2aca13fc0bd03b7076c55b82911541076e1478376817b24242be857303b61cdc05e85310236238424d41db921215f42b992690936125408d937a82a3076c329815116d2054413f836b15420dde14d8bb086d70ddc2b9857d06d514461438285156d0f6625f88ba86ef076c3298a1d02a309fc19481db062e0c44176890908ce07541ec80a7053a14445d18af717562e7c5d88aa1003e12fc52689550ff20ddc3ce815087b30ca40ed827f062e0c4417685d70baa09741dd83d922e22e8c57b8bab004e2e7a2f5c3990bd50f662ea85d704ba0eec176846707b2189e5528aa715262abc013c399004e17ae0ea85ea87b3175c2ea825d0776075417680830c4e2c0c5fb8bcf1782007c340839904ca25143e5837707b1189e2eb85d504ba0eec0ea82ed004612cc5838bd917920e642f5c94506ee0d9c0a880050f3112ce01184bf0c76293213fc32903b60c5c18882ed0a7e0ac413f84b3014e17ac3f787351306189c2488329014e0ac439a81d5062e0c44484864507322f045e48ad117862eec25b80f1082a2292322c329014e0ac439a81d50baa175c18883bb062e24244ed8415179e2f4493d8bd9096e228a313c2b10e6a189c582825515f9189e3f7862704be2f1411f8b6484bf15f42bf85810ae6097c56f825515a9097e1cc825f0f961f5c7bd864504aa26a2322cbd506562dc2313c7ef1596062c3228bf5178a2b7c01383990c4d19163228255177519162be857f0b0215cc1cc8255179e2b54013862784be0f643e545eb89660ac417f44b384fe0ca402181db062e194c2888aa715262adc557802708ce14f42be8573052219043138495156217ac25b8abb086a12cc4ec462789220954559427f8652010c0ed83170bae17542e985c504fe1444553825314a509fe0ed85730afa125c24d86530d5d076e390862703b609fc298811f167109fe31381db0e4214440538bb7065209ec10b857d0ae6254c31381db17f61c8428880a7176e09ec60786411616009c23387ef15d209fc3e58f63086e10d425b8c010922302c4998acb04aa2f7c0d6886e8c4f1c84484857d0ae649a4151849b02324dea0edc1db0c4e175429d85c50e8e24c45d841db8e42144405383290afa15cc0ed827b042e2fdc31f873f1df620bc7b7827f15b61fbc24b857d0ae61fbc357849a8a6314fc2be8573092e1254456898283b719143908511014e0ca413d821703b605b42a2873f0d0225643f78abf04fe2dec3e7451192122db20edc721006a0ca42e9853f0542085c4ac87ef130643d44c284910a6226b4026922b1596013429d889b0baa17143a381d50a7a14fc2bf876d0eba0f6c0ed832118120d2c1058cd105d5076e2eb85d50a7616040d6830903da0eec478851103b625c24d6c57d0afe1acc4c7c671150d26162ea85d30a7a15f42b9849525be1ab4347498380d236a24acc57d0ae6254e24d86af092d24c639f89788e430ca448485d50b8a1d1c29d872113e625e44968ab70086188c35f8bb0925b227c25f88a98e7e2fea44fc73f15791c86194820d08ce05b444f87210baa17141948747121205b4233820d113e1cfc4b680430c461afc313489f97f62af40118a4d097e010c31d8627053a029a106c20d02da227c14d8abc913f05b414d8721952615145574329925a00bc10c892d27820ca4390893103aa24b444f80732519227e0ea857d0ae624b498f8495113e0494878489f8e4224b498f88a9113e0ca44988a9516662ca44378b390e7e150a496c95303aa24b24a9c5730afa280c24d494392862c2c17d8bde92870bf41828afc925b15cc2be849b140e1c84194889f08ce175429d85c505fe1d1c498892d128635dc5054943951e2fec55e9349181d24b629e864f0cee3032357c6af0d6f19dc54343298a7614fc81a857d0ae60ca41b5c49b0d7a125a194c89f08ce15f42b9802f263e241424a81d5053a087c09380a70c6e0ca41b58a9516662ca4041931c86d714c41074329805e17542e293c10e8e227c2eb8905053a07542be8573263e12542e9853f0afe01ac00a809b0d6e0dac048875d06510dae482889f27820a740538a9516662ca425f836a913f15f42b9889f125a49a41518905093524b601a857d0ae624b4990493397f6303c3208932925b15f42b9931f092a046c484803526f602f405387ef2496087c314893114fe492c01a821f0c6e24cc4868305160e24b455f49318baa17143a3853b15ee2ec49b28627126122a62ea85c50e8e175c29d8b0518162fd40408305115124ce607892d15d124c65db8305142524b634085d70b8a09fc3e7877d0d262df411f808086d72a545948b3915d6020c1b549098a4e2422493cbb117b2094c54449098ba6) (ReplayFast.packedGroup 6 0xeec35f862317fa28ac23486bb1805009e2e985c50a7600143cf80fd09b6097c2eb85d5004e3e0405383bb0a2202049128747017a020c0c6868117822f3c454839905de099413fcf5707ad06369128f8104fe029a05ec53b000a1e7c1f640819f02029c28885d50bae0eec2e985c50a7600143cf84db04be0204313853b000a1e7c1b3802383aa1a043208023097e3d644aa89490f1e0f0c5384081817a194c29d853d05da1bda013c081004e174c2e2853b000a1e7c07e84db0bae17540c6829d014e0eec1ec874705520fb65578aa5113e0e6429c43d9807214ec29f831b02dd0aa62ea85d7053a0eec053857f0b02097c1ae85c50a7600143cf8747055209fc3578bce84ff008c25f827e85530a7429d80050f3e029c4968735003209fc454418d804e15fc2c0825f06ba174c2e2853b000a1e7c07e84db0baa0aa4208852512020cac3a3829b0a7600143cf8aaf113e28842188a1e8103009c12f85d30b8a14ec002879f01fa136c2ea92250e8e06344568525053602020c6c25f031a489429d80050f3e175c2ea829d014e0eec2988433086209fc552889f073228ba13fc0831eb21e143c78f6f0efa4cbc28183990e7e2f2a0c6d22500ba052c2bf858106ba14ec002879f155e2f045fd8b6f179e09fc39f832b0ce625b450f84bb08ed009e2e985c50a7600143cf80fd09b6097c2eb85d5031a02f432993c1143a4d8c17680a70776009c557836796062f045e7801f0bd5009e0ea8027097e15fc2c0835d05260fb45dd429392aa0d9c49d4027954e2a4c0138aa4831b174c2e2853b000a1e7c07e84db04be175c2ea82930bda0a7405383bb07b22abc5538a93154a294c1cc818d0f690f6607e85d30b8a14ec002879f09b617b412f857f0b020d741ec863b160629ec0c68bce8c770a7405381d504be12fc2598955127601941b38a7287b3171414985d30a7600143cf84db07b229ec5b78241179d17b612f82930afe16041ae85d70baa174c2e282a90822149419588b305362a4c0c68a528a4b0a6c553441185362a92154c29b153903f607e82a3006a175c2ea853f0afa16041dd82a91f0202343158015143a1eec02d40fd85461044053852512020a1c12f926901f9149620880a724d2097c29d80050f3e149414985ed17ee2f645838bc918062a24236818d073223622f6c28705451496151917106422412208c2a3006a3e0404689b9120618ac50e881084bf097c151917114ea14ec002879f082205b448d441184be0a8c01a821d0c56326c18482a9172a0a1c05342a98bae175441b83ba84bf097c29d853f082240d415444118a7a14ec32986f6855314ec002879f04be175c2ea853d0a7e02f4106864905ce0a74154425f862a0c2418b80bd8b8a175c29d80050f3e17542e984db0e8e083414e80a7077602f412f892d0e7e2f2c1f6c3991291097e29d8bc902da0e644a540bd8a7600143cf8603129e0e645e0400584be00147c983ed08220c5c1848005017a14ec88285d70baa174c2e2852725d622349b382a1014e0eec292873f18022f2c1cc887d01f203c439a87ef15d114965e48bfd073221f407c80f115121fbc57144119f3600121f6c25f000a3e4c0ea853b220a149405a83ed23d217b4208820f14b62c641298b208823001429d83ed23d23e4c29282a104be02f432a8293244a249c9b287350f1210422f6c0050a7603ec8824411847a2df21f6c0051f26149429d91050a7e301c05a825f03aa22f4026806b06520dde07d820e86532c4458c823b1641097e002853b220a174c2e285ed25d505462be857f131d02f60a880bd000a195419486ad0d6d05460a8863b000a00f429d91050ba614fc2be857f0ae60fb424e8411017a07541bb89b70fde0a8460380af014e0134035924b244a2954176874f102e2bf45dd825f174510460028f9302a2001432a853d0a761be42be857307da127431d803d220a175c2ea853f0afe16040ea83770a4a1fbc4c193c5180e02bc1dd806b0e9e03ec9688fdb041e10144bf81ed08221fec5924525800a14ec88285d30b8a4baa1f6c1510a76001488285250a52121c31d85810c8a0c6c78a83ed03aa083c5908a5b04b22cba1f6c0050a76441426685250a52076c1f6820f11f91916002863b0a7e20e40028a0d03aa14ec88285250a52121c2c08f15041e241a31dc53b0a7a47521bbc53b220a174c2e282a309b10ca6150865a82a314ec00291050baa411c48f40bd9f260012040cabd0e2a2aca002c4670bae1754484832905da054418a831b061e02f40ea83770c8a18ec390808117562e7c9b2896d097e2a8415080a707760e6451383d706ce00143f0408188ce242419482ed02a20c5418d830f017a0ddc322863b0e42175c2e286bd04aa094c11d808116fa199453f87358e7e2a3a35ec46712120ca41768151062a0c6c18780bd06ee191431d872103aa1cd415080a703aa09541298415147e1af45e08bc514de12dc2488bc28e6b105451f825504a61cd45578bf514f612443114735896e12fc5588ab309222942390c1d517462f3c5ef8bbb0e7e1af405382a1154e12fc51f82b91ec91af61cc83d7164e1f82322c5d50652054418d8a328c770ddc1948151061e0c542bf85810c760d745d88bd904aa094c6019259151118ee1bb832902a20c545d88bd90c7608ec5ba463b8afa15cc135925b0935))) (q (q (ReplayFast.packedGroup 6 0x2bc05a81d50bf212c439d80d90c1600b407f80dd18e61f4c20288a5041e069428a871d02b2056c1aa87090dee192c14240ff8bf2075415680b50e7612c40578011028605045e680d9054e14fc01682b1013a128c81c85170e861ad427a856b0a26031445280ff02b223e207fc45f13c203fa016c13f028214fc0088b890f5e00b43e9852723360d9428940ff929a21f407f894681b3075410580d908122b2420f8dbd1b2637dc69e8681010a3d124acd3a902d112f61eb84bd25ad225627390228e6b1dac3b187351129254e83d87310ed906a62d49370805b00b40d48074929f1764877494ba4ce012452582ac929309dc80c8fea9287109c44d82a2927726cc88d4939884e0772499c467112524c618489dc925b238415049278c9609f2453cf71220a15e442248798c561a5a20dc02f083618a410e460f823e0e32260c0f50981133e08c92691f2612621cfc17d1e3206ea1b3c36704ea0774153427590f202345a888e5155a225c13a937b01f60d9c55489b310d20ebc49384cf0a2e229c307820b073e2a2c2ef492790f24dec0468869208e1a5c3158b5111ca2aa41d78899155a225c13a93bf006e065407d836703ba1b043b684db130d248e104838c8a4b353c07d8525279124260ee814e920f0e94579936c90f3053c0ee836786ce109c0a74295852a0a5c14d8a988ad738e443c43678ad602341b348fda34e128c06f48d987a225f21b3c367085310a41af427586720e94175863304e9233678e83b3039a102a45ec6bb05fd22a62d4919d200522960d1820e9147127c0f6834308091e765238a4309fe27ca154c2491c563852142c28505511c16382879c870b390473582391d790aa68eb82a91b8e3152154c2511e0502866f583851885020e1548d908033020c00c80a1266122868578ab8913f059c534816e8fdb00ac3f6489b823207723f5c7eb06a51e1604b8784911b0824065820e911739cc25f8e7890ff18c4316907b208d15e62bc911e90df2b9c102486592fe011c4f64861802626cc0618869039e177a3d2c7a505360a1c67f4849993a11ac762452b8a56021a41bce4f18b5201e23d8ca71daa11b476c447b88f632942378ed688f711ac23d47fd85b200523fdcdb10522368a3fcc6e30dd218d23f7c7ef04922d2a3f7cea5049a38ca3d4c28f18491e9e148829b18351af615382ff16d22384329840c8caf09ec640440d8f520a44206435f884e07541c686bd0cae0754046835f0c562da235ec42707ee075232bc42703aa17ee2fd8dd5051e33822fdc29b0ff916f6187905e878f44143d3879e8763109c0a784270bf6109c0ea842907624dec08b8c53078e1af413943c7876207549bd81070ed62984356891703aa109c32282a7136613d448e84ff12310ec61e386cd084e075415384191ad602342de83b1075e1a5c25286568b7b109c2de82a68caf18ac2ef81810bea1bc21f8c65724210f1e0ea83c707e1195e14b865687e3109c15383f1075e0ec40a7808d03aa35ac20c889700662d44455806d14ce17d467d43f1884e0fc23f0cd571ab208e46b247bf8976020c7a347bb98f60a2460f4285a3ae093c14247b5820e02ac058935e8f3b32745c88c54814b029430f44eb89d61aaa3ccc9e9211627aa2d2c5270b4e169421d867725d11e3e29d88608f1b190425f8695014b1e340524789801e00448be82e88f0b30b413b475d828246f23a7c42707111cd6023888a8e434b9c81946f98df235fc1808e3c8df30bcc1788d6e8d7b22d438246b795a60bfa357c0150cb7025c79b46498dd21b8c05f8634869b118c1a643df87b64b9c1ef459789c627c21f6cf070b2d0b3616683ec8c8b28a4148828b1cad18ee017905488bf233422f46279332228451188651449188e01a8ba08c0723ac18e890c8bdb1b2c2c091288bd72ffc02d866325a9160605f86f68ae31cb44e545398e861ce2140c7bf052e0a046404531948a25aa292c76301f6011c4bb888b0a0225ba18fc381063d14461c4871d27ae2432281c90d1f8223aa26dc5790b12125c4134293852621fa166c2cd1ce208dc65442cd84a20b3223bc251047231c21f6c3ed1c9510ce2a289f2882309146c443ed9c2e091462b43d98b8e4e4a1b3cb51112d0bbe33a894685c700d440342a9987209646cc42939472143c51a42858486096462742659c3a396c1228c5e84bf07d42b882e284bb097414d828719f9097674582851a35083604680c0831b4744270890c82db47348a540fd91d6243205ece29209a3982053c48901031a2415340278a76246c29d853f004e020405e802704be14ec002879f0baa174c2e280fd06221d1c0b684db041a0a74053818d04ba1cfc3018aaf12da1afc311425d957a008c5fd418d83aa14ec002879f06220bb41c982d3031a2af45ef8bfb097e0a4a0c6c6810a7600143cf873f0c7e0f5c4b187e10fd23dbc3be932f0d32020c2188aae82db02f401a82a3050e029c7c0808d02da28744088109278905b60468f81054600d431583871092204207ec53b04be03f4329886081fb250c48640bd804e14ec002879f0a7a02f40b686531e7d02f629d853f010300e4187816e804f009c5e4825f17b214ec002879f17ee174c2e280fd09b615fc2c08081014e3e041ae8b750656248c49c408197922adc29d80050f3e2fdc2e985c509b6175c2ea825d0732) (ReplayFast.packedGroup 6 0x36607f8743054e1ad477e86bb0d7e03ec05f8083005a0ab405b80af016a07542fc84b10e76082c47e80d9200607443ec830d121a2774881820505ca0f84918420583aa107c3f083011b25074636681d081b3075410580d915922f5c20f82ef1be903fe3a182a70d6a3bf435d80fb017e0ab405b80b503aa083c11380ff159e01d457a820500960e3c16e929b2525089e07d82ad016a07541078743054e1ad477e80bf010602dc0579189044e2b2448842278d9a0b741758f5b0dd61fda07fc0fb055a02d40ea820f0e860a9c35a8efd0d761afc05f8083005a02dc05784b111fa089c36682dd01fe161440b86eb05aa3e3216ec30d0721089e0ea820f0e76180c06c8ac907220e3c20f86eb0dca18d411382cc85af0b5c6b682f31c750b5e1808d7c84c718a43188580840b0e441028af483a30bac7ad86eb061a1fda0a8c3410696180a09dc91d10ee141c48c40bf87b6020c01682a70562075407d875f017e243409d86d702a225341df895a82a30dcc0a8852d12bd054620b83bf21ee254205fc1d50ebe020c1538405244e2a1435d86b5005a0ab40a8831d11ca426c1a283410e861bac05f8c0682a307543af8083054e101491386bb0d6a00b415682d506720d2c1a78c07112e1d0c37580bf9dfa43ec0a88bf900ad020e01682a705620ab405a81d5109a020c05f81d107b603ec3af820b041e07340c88bcd180e3c1448e8877122a244c2878379188907a641a83d683a32134376872d016e02d40ea877107662ea41dc85d70bb60734437830b1e0a3ca45f140bf8106213401681d5017e0c345e683b3039a0744663875f0815074639681d5054e020c42680bf061a0ecc35a8efd179a0734375802d137e07443af86bb16c62fe431a41d1909a020c05f830d055a07540c7872d016e0a9c77e838f03a21aec5e685d70e5a2c2402b9292817f213404186ed072600b415680b709621cec18e82d905a6301c05f8263063a0bb40f482d71b1636746c9827f1dcd0b5e17681d515020f9c11a8817036a3c140268f291b55098e35a82a683d335846f68d911b761dec96b40bf805a020c17683930e7602fc5758b0d097a2cca05fc2a70bf20ab405a802d109a020c0c789bf0dd60c7416c8c07017e0e9c169872d098e177c30984c903d21aec0ea8463092a01ec22f88171885015e231858f00ae19c20f4c2ad0106063c39685f9005a0c741d385df099226fc42686eb0c26131c15382d9180e02fc16986ed016e075407e81e90d6a2fe20f4c57b159e345c24c90a70ec216c207ec6bb054d02fe1d3817d181206e40da8613009a1ad435d8bf881071cb401682ad016e020c0088b0905ba02fc21581d5071102fe041872d055a02dc0088b0905ba0a9c3a782ad0106073c39681d5054e0ee405b801116120b740f480bf0bf200b41568083039e1cb429f80b503aa491c2ef84c927060ee484381d5121a0f6c15382b106e6247448987f1082d02fe3968083039e0ee415680b700222c24426802d016a075479e83770855020e426802d055a02d40ea8083017e081421581d5072102fe05f884d01060ab4603802d016e02bc05a82a703aa098c16b8f29062616b410580fd06b610aa189c17d06260d6c0dc80fb13610c4e0be85d70ba22f8c18581b9036e074478c430b8c3626c216bc17d0f622f5c2d78f9906b60744923924484c702fc42682ad180e00b415381d51f822f3413183890f61098e42680b71e5203f635f8be2817f213401681d5017e3f041c480fc83d3102c3b089b0817f0ab4426802d01061cb415380bf03d2192206bc30105f6390a05fc0b503aa0814486839115ad020e39681cd05ad00b615680b7005a020c30580d702de3ec498d80bf109a07340c08bcd0c92409205fc1d50106035c15682a7005a03ec48680b702de3ec42d48335015e42bc98d860b0ebe16945a780bf06e60d9430583dd242a0e242028384817f16a419a81d5208e21fc28880bf12a5035e07d8083005a0a9c1568263208e1afc2da9079109a1d7c05b80af016a07548578c0701ae2294451830b03de0154202831f20ca15440b440d7980e035c05780b7215e411c35f85b50e521cac2ea86bb20f2213430580b503aa15ac8e88313088a15448fe834d1f190c4e8ad8355132607d45c4834b0509098e04182ad005a301c06b80b712b205ec1898319054e02bc05a81d50d7e1ad435d87431dfa4a4c1aa85151712098c0f6889317c514562318083055a02dc016895902f61d7c0ea82851ece089c4498be3179a10140fa4355934a499c14240d78946118406b9240834b1f941eb4083855a00b460381d5016a03ec10580b70bf206941aa808312b20c647898892810717e401682ad016a075407d820b034a0d5426684c9054e1d7c0579047109a21fc35a86bb0e5610248d380831592107c216cdf305cb34f46fa8dbd0fd637e2041c2ad099a02d426480af234e02dc153830b05ca03fc7c6843d15ea1e8c041824d049e31221aac90d10720fb48b241a5854e075415680b501f6082c01680b7015e06940b78fb1121a227c2d4833506aa0d9632485ed03d10d561c4842c834b4e5406f875f03aa082c15886bf0b6a2f8c82386010d6a1aec54289590f0e0c6456492a501fe0de4313415b9dfa18d2016c0fb0ebe00b207fcdef1bd637a46dd87eb1a7500b60a08143179a04fc29f8011055a)) (q (ReplayFast.packedGroup 6 0x21841d7856f039a23dc47987010b3607d41b1871b109e3c3c3d688f11e5e153c2ac8ff1072107d6142860313ea25648dc911c831f077406f415d831e037c0ae81dd8d7e44520aec033031e077408e8f93270200dc0c780df0bba17442eb85cb26663c8c061875503ea057408c878313c627d42c6418f80661d7c06f85d10bae172c07d8f93029e0a9c266808b031e18ac35086c11c3e10ec8ba80c303aa07341d788db11ca22fc1c6418f8bba17442eb85cb14c5037e01980df1f26063c2978908831f3e4c06f818f029e00cc0ee80fb0d760ab467789b320261db433a8915085a10842bc842313c60d044fa442d806610a40ee442b910e108a214c1230839108e6778423052e11da211ccef04ca0a6c27c8c14831f210c06fc4d101be063c89d8f93084604744349380884f48540c48c3487070a043e2846f0705108e43482a6883f00cc3a1876c831f3e4c01b8565006e3c8c0c7843b006600b407d93bb02021db20c7c03701be3c8c01683670d96194437840df8066037c0028d6b03ba037c0c780058a7600143cf418f9ad6047444440df8066132426890390bbe0cb45068419031e00cc1968a0d121a182c06f83cb25162b9414b8ac6880b10146cf83051aad101618183011acd0fce01990a887df01cc48a43e78066077414e43e1893224521e8d04902010ec60e683fb1fb90e9e251911b12290e16019856e86ef0e4c1b7c54b018d0d9670f89c10cca23ea1afd23d121d04063af8101123d0d560198956820304041a7c76312390d3610a814e82030404063433594c20e32080c915066a4aac1ff91210e16040219ac3c3122a1a944888101879a24341e7935b14b20b6c606821707fe388439987710bce183419a80c5069a4afc410881502021ddc43d434d8582033c6d4814e866b00cc1ff81cd1dfe464c16087b5029d0c7e8c88782841f00cc1074313806629646ad856c861737648bd8d5c85df386c9808c910e7e31d411f8cbc85cb00ac017814e85bb00cc399872d0ed90b56019876c859700cc44e42c395da0c04587423186760fcc11842bd806614c42868a3c85273dcc17f425f80662552103c033040e077417f420780661492102c03308961b6451b41f58e1a1d2a0eac6970c6640740ea8367125209bc434890d029e35ac0fa85cb071a041c102929d107605aa102c03307e224346c083a51c9a097c0fc875f24de282c888899083f300cc25641f5936621842ef91bd075e36020eac36710ea10640c7c11d151505b60be877881b305e40ac81ba818f00cc489408380660f22036ccf7053639da019c08300660b0c0fa84290ed603640c780c7040a0ecc816876903aa01b410e8a1d11b6270c44391751c36430c70f406d80660b0c3b580d903ea10a40c780c7040a0ecc816876900da0754315862d0c9e2dcc34b8e1b02da4e3c2d3845683eb063c0ec842703aa10a435e418f884e020c1af8033029e047c0ea8d6b054e07d404680d9031e00cc03681d508520ec48168ea3063a22ac26991f510c2456a0fac08301b224341af803300da075421483b1205a3a8c71c88eb029e05ac2ac906d1171017e74f8b3f190d00ce02f83b103aa10a4213803282af05ec55a40338c06053c019856481733e4c53a8af90f71017e06c81d50ed2020c05c8653229a0874005805f039a262a02fc1d50172194c10e80090ed603640418769229a40b450e8901084e017c214835f1f26081c45b8b5d220e2bec1188e1b0cf61ae452e40b98ed6109c02f8083085203640ea829302ae172481680b90409055e3b5842700be020c06c835f03aa3e4c0fc84710b763f841d991af040e15ec0ab81f480bf075464d805e83f3246c3b280830852109c3b581d51f260a4c10e864f05aa07e416587b883f30d7c0fc864f01b2075418781a107664f1415e8b731fe50af60ea8b9d16920ad415e827085ab0754149821d0c5a18ac3b482d5040a0bfc0b6869685ab193c0ea82cba78a1032149c03500720c84102c2050526031c213830901b207545ce82d325f90af612c81d08527031c0ea83111f2616ea102c1d5018e109c1878f930409031e213805f8ed2243402f88d903a9017e486805f1236075421482bc80bf0b2c0ea8429173a1da450682dd05aa017c43680c7121a16a414942dd83aa2d5c3168ee500be0b5646c890c859707542148b9d01061da406c902d08ea0fbc8dc890d05270f441b7420583aa246c7a087b883df07bc32b8c8e83df0a1c1488c7683a31e9c647413b82760a6c165413b9d660a3c69440d98ed2160a05fc1871379020e211835e805b020c01682ad27660a9a041c083054e1ad401683670e863bf405f80fb02761f1205fc4a323d61fe491c40838d7e0a9a016c75f01b2411c2e785d520f202fc041802d054e0ab405b80af016a075435f80fb0d6a1aec44b81d11362083c0ce81b1264a4d7c80f9317059907460e890af03dd07460ea80ff11fa10b207fc3e1246503663a180bf010600b415382ad016e02bc05a81d501f61afc35a86bb1dfa03fc06c860b02f6081416a8ef703ea453c0e885d717c6180c99281b105ba31b4897829285bb1bb4897911285ab03ec2fc81e109da4ad49338c73134a3d9c0e8860305260e0449a82cc8527243437c829307c20b32113d0090c920e22102c17b212a07cc5f1820517de3ca42d481b6840b16bc2899267036d) (q (ReplayFast.packedGroup 6 0x3ec28f80270b8e17cc3b18915011247b427a869d012a148408b838511da23dc47a85910389025607d90510113245401380fb0be617843b180890a420254083838511da23dc47a81c508621c0436c8f32812b022401385c70a3e13d435a851f004e185c099408981f600d49bd80bb0546022428f80270e6a185c508402781f6009c06184630186009c16c80d103f603847d0809513890386013851f01a2030c39a81fb1fa21d8c26f80fb122a03840c781f5262215ba0fdc51f08be07ec956445f8186009c16c851f08be3e8431d917888bf147c06187350ec603ec48a80e100f60d960fa931104bd03466a786b505fd030e061802705b2147c3b180fb0c0a034448582c10ece1a7435186a709de112c086810704063e8417f82f7241a0d9410b82150f064012225c5211e862f1c1c2891511da23dc47a859111e1033640790d08187009c07d844b019a117c225802705b2147c061810f02263e4c7d0861d122a15dc07f90d5070d112e01382d90a3e03ec3118939018503fe3d2879308d211bc3dd8cae81871b0446b82fe804f030c16c851f004e1b0407d80ff0b5a4cac22589150cea1c8a2d6c6a30a3e0bfc0978131138e1a5c1018459271d03fe06182d90a3e009c36086a30e6a03fc17f8547138e1a5c22c8e3e81ff17c4061c2d90a3e009c36080c301f603fc2909203207e1cd410c92fd0efe03ac70d844b20a100ce01988cc8b4b00cc3ce42278066089a2c9c0331135161601988a48b0700cc4d845818066254a2bcc033111915be01987988adb00cc53b43df80660f7a288c0330a21156e019855a876b00cc1da45598066356a2a5c03317110f1601983c4832300cc0c8453180664de21dec0330779149601992468a2b00cc3a8451380661c9227cc03311891096019842489db00cc4ce43dd80660f7225ec033262d12b6019899a895700cc4cf44038066100a23dc03326fd11de019934c88eb00cc8534471806623fa22bc0330c0111160198bec865b00cc19644118066295a1c4c0330711082e019820a841300cc104438b80660e2a205c03312891026019895a880f00cc49b439180660e421e4c03308110e3e01988ca84b700cc4c4421980660e3a108c0330815081e0198406838700cc4f740ff80660b6428f80270d821a9c35180c30ec603ec07f84590b5643d424a91050caa3e6c31a90d705b6102c75140ff85b2147c01386c1018603fc0e182032559070e01987670ec6245407d80e103ea081c35386a30a3e18141b29137042e070c78d86350ba6176c16d84451d464cac20581312366186478c42078066147c34686a70d461d8c09781332656080c1b282171e3618d430084110bb6070a0fac767008e07c41bc897f24d625ea07fc915004e0b640fa86750e6a245428f80fb01fd07d607d802f1c7e02ec22b40ff8066018c6469311057227a2013c03301860b6428f82110ec603ec1588471122a03fc3b3802705820a7439a80e10cea018c0fa82070c02176c4ef42078066480c81f807b071e205c64e41f5922a1cd40318675121a0dcc12d87c710aa00cc38c92a1139a282a013c51f004e07d435a84f5040e26cc3d2402783ea147c3b180c301fe11c448a802705b218142908219001619d43c98929063f26cc27a42198066087410c862b14c618042ed831e83eb147c07f802701f6181401a8b15054503fe2ec89de818700cc0fa80c305461d9c1e440c381f607d42388f71004e0b6423a86b50a3e181406187a508e224543b1938b040e00cc2908123081203fc23d447583ea11c448a802705b2147c30282c10e6a19d403186b509ee15dc2c58589186a11d4017865e88eb32ec6588cb9185e308c2c98c6e88e31ad478641f588ae00cc16c876301f6112c48a8f710cea07d48288521022e102407f8df483eb00cc28f876308e2148420481f488e300cc39a8063251a3232225c0351f422f1c784811701750b6628f844b05b2193c33d93510cc613da16ccd4f117a0b6407d8463806a46d216cc0330a420b64083856f11c5117e01a80c085b3147c35d87670a42112c3b182ff05ee0b6498f813504060d96019895f0e02243407d80e10b0a219448d87e722bd0b6601980cd01a20d9432788270cf6387c4e191eb262a08542ec85db22aa003416c930511fd112e356851f08b213c435d80fb178e13dc255844b08af353c17f444b806a041c05d444580660eec1dc82df081500360199229001a087c9808309214a319c948442d8cea48d2208c2db161107d607f88068363041408b938a831f01dc024865e82bb00cc4ae40df9cd20944208408b8066063c0ae80df0bba03ec0459115029e149c5068655007a1144797876c8117063c06f85d10bae172c07d8f93054e022c21681418066248a045c18f1f2605040c78f9301be07d42e585dd006e400c15381b101162a441c641b1839a07dc55a414191320a9a045c033031e3e4c06f815d099a176c0fa85cb0bba00dc8018645011603ec27a81b10282408c6298133117e1fbc14b82911a9238d471484e306f227aa0d8c6c1054e17442eb8445039e1e0c1d790230c06239409985eb0362199402c8c172659111615385d10bae172c061442d839a030a0fac0df011628ea0c7cf9301be063c0458037277e00cc35d80df031e00dc0ae85dd0ba2175c2e580fb085e046408e82d5208e00b436b80c30eaa) (ReplayFast.packedGroup 6 0x2120d2c33f0645053608287d30056182c0558da9215e405478c413d84023aba08cc535122902163e9885080830c0c323401d9e860f1a00dc0011f260a6c76e4001800224e47c9801b0242046408e8499122a0074020846b1bfd010600089390036048408e8e02803b000449c801b02320474624401b800224e400d8c230246337a00dc01b1a02000410d801b1a023e0467c82f71a5a006c6808f8119f200047c98d231272344c16c8315062e333c698873f074212dc020401b8ede0006151829d1a0234b4340801b1f36348c0008cc9003a0214611802f024e087c6938629096e29fc67c82810cf9021615180011992007414e8d0100363e6c6918d2d0d0219f43e58f631f1e0106693812919bd007614e82a31a02000466480851a5a006c7cd8d230c821a0443b82fb19f20a34022867d0f963d8c0208c230592007401c8773199e0534031843680830a8c17d8cf9051a006c9e08d3105fa0c1468c847b199d000615180010d7e349a000c2a300363e6c0208d2d1a46190414e8d010d0212dc34a882f10663dbc7b18f8f184600bc024828300ee4cbc23380010869010608a810f1a4e1264611880b1229006e151826119f20bec00d8cc90226337a00dc2a304c233e4176829d1a0234b404281a51a260e6499787cb0f9a1f5c3f283d70e7e34c49128ccf027a3dec193925b0452308c020801b0ee50696151826119f208541768d2d053a340452a8d310e7e069468f839704fe0caa0d2c819069618c433582291a5e00441a982eb0f9a0e4c0d2428d921a098610a829d05463404696868105060a34130428385460a746808d2d0d020e646898a551a621cfc31f8efb105e3dbc33e828319910bee49c82a307ce340469683311a3e0e5c19587cd0fca0c6c68982fb063e0f5c10a873b0e7e24949ae8d3085f7344c17682fb1a620bf41828d19199e0cec914862d23a50bee176922514aa333c8df82fb0676346218dcd2d1a02347c1cb82c706360ecc49282f505e634c49128cce866324e415183e71a0234b41998d1307320cc43e5918c866724e44b482ed042a0c7a198c7d70d02064c6989225199e0bcc09e8f7b064e496c00b822918463324020801b010a1dca18dc39905da0cac3e587cd0fae1f941eb873f1a620c5c18d8d1926fa333a195caab266e34bc8ff8cc8863f24e415183e71a0234b452a8d310e7e18fc18f8d1f072e0f5c3f4877d1df50c7e49c8819069619ac00b8d2f24aa332217bc30905b3090468c42c992720a8c1f38d011a5a087c863862d0c6e34c439f890d1df60bf418282f5105e34648e98d131f2e3dbc19d8327067233e47d48d1e851b1f343f287cb0fae0bb41eb873f1a620c4418b831b1a2634647af8cce85070e5c68f809119bd0a06340802f0f9e1df414093c1043e34c431b877485031f2c3eb82ed05021cfc6988311062e0c6c6898d19199e04f41cc832b05910a0617687cd0fca1f3c3be86810d320f5c31f83991a620c4468942058baa12d20fdc9b309a507d6236891483d3116448a41c58a7600ac0d4887083270bd431f873f03d21a4a0aec163051901be080806f07fe1d7c1b7406f869e3edc29a819306aa101c03781f7071e4bf438181750ebe057495f9061103a208448d87db102a3fd42d38b7f16ee3bcc1228333038a0b1c81641c5871e101c97e840b07ba05d4381859b257e418440e891b0fb63d8419881c504bd064e0c981b18ebe247a0c9c1b100de07dc52c82c725fa166c4878193115d06c603781f725fa166c7db853512221d7c1ee83c3036225d40e2896d01960f044d741c58bfa179427f84a1227a2f941cd41b18b360f0c4ba894111821c0c0ba83310fbe01f4776913d12f23d844b6419382ea1c0c95f881d10421f6c40a8ff5066648f4122819280df422403783750ebe020a0c7c245066503461a28218819b00bc53f8aef0c520cb410f4089934a128c724885c804f03ec28f8763004e0224068873501c20bdc0c782c1029e04140d881170d3a1d9c06684f30b8e112a066cf430a42116448a84ed070a23b447b88f109560334940418f8a3e034439a80270112038407d8b6b1366053c08789de81c30a9c08c82ac81a3038448a80e50112009c28f80fb01a216ac22c93231f9d038623380e50112009c07d905101a3353c15640c388ce112205dc393091102266a78088812b0b04089831e8113009c28f80fb054e0ab40448f43023a1aec35a8fa1107e103c9cb8ee28113009c156851f01f6022488b803708b22c5a044c027054e147c28c89150ece1aec35a80890dea2bec1c182ed0a32245401382a7055a147c07d82c10e6a0254518822d0cea10b427e8a0518ba30ac65c4089804e0a9c35d87670a3224543b1851f01f602241608735012a07d433a8cbd040a32c204ac73500c62452044c519122a009c1408027055a0a9c28f83670f8a042408e846f08d64e2c3588282804f02ec04a89150112009c2f985e10ec6147c07d86170b3e030c2908135070a0b0447b88f5038a1a4436c867506b1030e39a8095122a009c05d80fb0bde1d8c28f83648177022401385c70a3e02ec06884f481770124013802f012a24542f785f30bc21d8c07d807900ee19d40fa84650a4212ac25688f722e6071204ac0fb004e17bc88285c70a3e11642d589c50d5a1252044c0fb004e17bc88285c7011243d48f685188113))))) (q (q (q (ReplayFast.packedGroup 6 0x46c153808d278e02c46d480790fa63c2c47688f311de25942cd84ff227a365c4108247254504262898673016a47b408d93c701620cb40848da900f214fc3e9871d09023c2c24988ed11e623bc1b182190bca13fc7d6818925810426289805d002201a459e8915017e41e40fe88ed11e623bc2f2875f11ee3bbc411935909f102fe48a859f05aa040447688f311de23d43d98eef20a502f60a7806f016a47b408d82a7011a4f1c05886c1017a42bc4508b66817b053c08d807f0a261b0403780b523da0a9c04693c7017a365c701824b1ba102f6479806f029e02d44768081054e023428484ff122a23bc42090f5077a171c949816080ff053c03780b5054e023444a8073017a01fc87e862b091102f6153814f011a01bc05a93c723da046c0eb81590a7e02c4033820102f201cc44a832d16a60c7419181b319863d3203fc14f00de02d48f682a7011a4f1c08d81d7241622547a6814f016a47b4153808d278e02c40338201134601cc48a82a7029e023408d93c7070a23b4479850912ca36b41198d9680df053c153806f18a6023403f819480df0a9c0a7808d00de00dc2b28365018101be05f836700de02fc03680bd01060a9c0a7808d01f614dc455864506460c9423589150ab2080c3fa406f817e0a9c13a80bd05aa0a9c0a7808d10f202fc05e808316820fc4815806f028216ec29883cf12fa23d40e08940817f017403680bd010635ac153814f011a0cb436b80bf0dde1b9c064810f1156263408485cb0a9a044c48a82d5205614d490a806f1efa125c6328141130e162c0dd83db06c61c6442c87f3018e0acc20b4113829e11ac3078644821302fc153814f011a043c455898d018202f445b90c30211043e05f80c90dce1bbc02e806d017a020c6b5832d0bea22dc08785530226245426a87810a520df4309411388d614bc322410f931a467c084c14102020b52064c2a7029e02349bd8b510bea0c7a05fc0bd054e053c04691750d2d02f615380bd011601b405f89151366235205fc46d08d609cc35c8644817b053c19a814f054e0234060803700da22ac9bd87670c8a11ac48a88870ebe02f483b85a3042207e472640bd8a6601740a086df04324bf404ac2a9017901fe08b838c80db31841488c610516394a00dc46d027a09ec1488e9080030b0435d86bf02120454000838b0246335a000c0bf1f020b0408a81090d7e1aec000806d0036048c2e08e048037126448a80950536047476f4001817e3e04160811502121afc35d86b501ca000448a863b09320874091810f0c561a5c03f801b0192338425c8e0081930a6c064401b822a1afc35d84990246042408a815500360e1447640c999aa33040648ce2800302fc16089b3021204540aa86bf0d761ad433a800105363b8476e81130972043c27a85971aa902fe1608109022a1afc35d842919de0dfc24c891508de11a405f411585823e4c084829510ea0ab404586bb022a049c211842113ea0d14199412782120b047c98428822b3e4c15680310855042635f86bb0d6a0b0408481150116049c01b820c824f0b0435a86bb0d7e042408a8f93276504562c9809d09322454093811503b203fc00041278b26126448a809d024e07640008c7d050e0472093c499122a219c08e8297106d04761f48eda822b0454237846918b20a5c657411582260a5c7288e5d18ba0ea46a54113997211ac76e40ff88de11a4657828718f5032e40383e0817f307c14d8cae812b000404a8245184102564058469183d006e05f80cb05823e4c00d81ff023a04a409186b50d7612641c589151f02025407f852b1dde245a07fc0bf05823e4c00d8129023a048c35d838b1256044c81f81f7043102fe00d811d0246044c16082ad0d76108c21089f5068240fc05f401b80360b0420e82c101fe049c35d801b0b2604245548285022a40fc10c4127951a27d481f8187156904563db815681ff006c9c082c080370b047c980cb003604849348b6d099e071c48a401b85823e4c00d89050436280c35f838a80370b047c98127022a043c07f816912060e1c7e6821902be245470f86750036000414d8edf08d632e20b4c2c1021e045435d838a81ff1aec093810f02d206d4067811505823e4c1cd84990c5e245411680ff0a56240c7e692fd0cea2122093c2c104ba0c5c1b58127005e06140428201070644da12ec2c104ba18ac50e836b8d7e04b212ec2c104ba194c4e18cd684bb05a4160832106d6061412e436b8582002c34b8cd684bb1f4c84480850402061c48392fd04b906161608009030905a61608f93118e0c3c18a8039120208741b5862b073605a40c2c00f030a22840f69079010505a63e9890100723e4c04282010af6061c0b4806f15b24e6c16a439b822a043c1c3838b893203fc48a43838b1615ec7c988ad09290d9604589ae86b312bc75a43539d5611b4758434b922a3c2c48c434596e60d241a39011089d0cce4438b7308a50cc624d891486570e2c281431f931a4e0c107838c8637235c49d43038bf215c43a342fd8a4e245217dc7270e8d0bde10785fa85d70c5c5f842d99b9a0ce41a08dc91b460bcc17882f51aba36346ec8659252a419a164cc41187a27846268c4b051b1a040c940e9826203a443b412b82563f2c43b41a5834a0c92141c75905a90a0648b8509123909fe80c82d484c312dc4f8420182f6) (ReplayFast.packedGroup 6 0x23e23e848b065a00fc8ed853b08823cbc376872d0e52023c8fa91d120f6423c38783511c261ad4338408f9e5e04e4220853b09160cb401f801b011e01a46d480bf8002053a047c03110e20864387907a807f3dc488286550062006c05f803f011e01a410f81391b51023e05f803f1ee200c432a8fc5220a032404787430c7a169c8d1408f9ee20324882929510ee02fc01f847d0b4e00c432a8fc523de00748c291ed134e023c279874323464c3c92182bc819302fc01f80310caa3f148f7910523b61d1c2e7907b038a199c36040bf9ee244142d380310caa3f140029169043e1d1c83c8f0722560cb4175872720f600048e7917910e21c3c97e80bf0ece152a05fc1fd07d6081c6f2403f9ee244142d380310caa3f148f7800523b60bfc01f9169043e1d1c78382eb02721c9c83d8cf1026206ac3b386c1041248b42b083eb07f23a7c75e823f1cd500fe7b880310caa3f148f79105000a45a42d387470b9e41ec903887705d645e443880eb0e1e4bf200dc01b02ae00fc0a782e5043a055c01f814f0ca6055c07f803f817e023400d803f032902fe00d815705ca00fc153937b277e3e4c25388d51c7d02ce61f8a0f01ea336201cc5d3000a134a00dc13b007e055c01c801b0f3601bc15384190e8602340ea80c90a9e2d3200dc13b02ae00e40a980b30036173c19680bf0e8d006e09d815302ae07bc0ab8737007e00e49bd87c91dd2055c47087230bb23e4c46a801b122902ce01a803f0d3602ca0a9c13b007e4f1209dc1570072076c0a782ff13662e5c3a387670ca604ec005809704420cb42ef413b82ae053c01c82ff172e1d1c48089b3007e1a5c137863305ee2d548ea81b50ada082c0e685e8824f31f4234846f18f5038e7498e8f08d631fa036c499122a01b407183531915038e234846f191101b624c806d122902b60ef81c680db3ac4646846b1d5900fe0ab803f029e049c32980e300da14d40eb406d8ece049c0ab803f029e279c0ab803f029e22b4093803901c61d0c480806d05fe076c056832d062e1bb4882813b025e0c6c93285df03c208242d79208827714d4071c157007e053c03680ad122a3dc40a980e303a222b40c286b90275049e0ab803f01ff049c17f40e388d211b409d812502d101b601f815711be053a01fc0ad02ae047c01f806d05c60a9a036c03f015a047c171803f06ca00e401f80ad023e07ea01fc0ad022e047c0ab803901c603fc046857116da0304455874700de314c01b806d08d6245401f8cc481ff00e40ab82a7006a1cdc056811715c202cc1e2832d162a047c071874311c203fc20682eb220902b60ab80ad07ed02ce0ab82a700721cb4783818b161102b60fa80ad02ae0552056c52f0166055c056806f007226cc7c984d28167055c1fb40ad83ea055c05980ad041a080c181420d82ae00e415386b71e0e0f12101c9ab071907d60ab85fa83af18ec10e41c783c2078c42d418b862226aa093c039172e1d1a05cc6310a7a43a204fc25f0a1a102201cc0b9000217dc2fc8127220a027c01c818b038e24540e8846902a507464008270838f17e404f81270bee441401c80ff0172171c0c585fb021a13ec50e86290c562f4c3af9096831717e404f81270bee441401c80ff01722db408b83f681ff13ec24c8915030a2db407f8722807317e404f85f300720a0448a418582a611ac0b4c1d10f4e1ea20a9c153051e0a6c7574039824e22b432780b90bee17e4882809f09f617cc470821d05fe04bc01c874506361ee40b485a513e6054c15984b71a1d02e62fb85f9024e441404f84fb0be621dc9bd815f122a24e417b87450b5e02e4456864f092e116452787950f7102e643b815f122a4dec27d910512720bdc2d7849508b20af452780b906f22e720afc50f0a1625aa093c74506ce17dc000814f00de0a9c04681d4813f049c04e815f013e05ce35f814e813f057c35f809e82d302743ea409f824e02742f987450bee17e4882815f0d7205a4147829b07ea0d6448a8535013e1ee42c28dd482d344140b485350536245414786751d5105a604e809f0f72152c2fd415f824e027409d8157800224e20aacb6d0719038e3228b6d01c5049e09380c682a734241488d24824f17cc2fb85f9024e21dc9bd82b702aa342c1e58745121a053c68782f71a2244140c58d090d72343438a8d0706120c546828153199505560938938829b12640fa4127824e00042fc814d16da01bc1e5890c829b00040718001023e0fda093c15f029a337400085f70bf214d448a8917123642c4788814b0dae049a0a6c15f0bf205340aa814b02ae2454858891682bf17cc48e4157800214d41598d0a829b05340aac5f7123505363a28127025234ac666854506fe3e4c69041278bee17e40a791050f71040609381008283080c43b413d903a3f548e441278d52253c425411d8d4a10040c38b931fb61cc476790db062e029a08acd0d1d6a12fc756406182e6062c28988770b4201841bd835482270f7c15f410f9a7228546db8dd50d661cfc31f92551bad04266268d471bb102fe5548ad3054d02f62d7891480ff1c1445a8a9f14ca317203cc0bd0d5a01fc0a7811b0a2601bc05a80bd23b619cc8f682a7011a4f1c02e80b1065a042436b864b00f200440348b3d104e02fc3a18f2f0b621b840a68b2916662cac25b88ec80f3144c0a780b523da)) (q (ReplayFast.packedGroup 6 0x96461f81530221095612a87131bd608fc6d342559ba63f4c6e5415381464be4017804d00ea01dc05e8b19019b496c0bf80cc8223028c6e98dcb04b230fc1218da3009a48ac36086750231028e97c82c501460a4412a823f0ad2369c026811124561b046f7811b04e219fc66d91ef0f1a379a088d2f9014609542b4802f047e369c0268b21164601d403b80bd05c6028c12a823f1b4e29fc2b440a3858a4be46f5841504a608ec6248daf009a08b4017866b0d8238340a98111023609c46a08cdf23de028c6ff41538cd61b040268b2f166201d403b815305c732ac0bf925a858b37b412a8e0a849710e4360424995920ecc48842138492084c98a42499222372412482c51bc2092c6ee82551412376a162d25904933724620812b04924b346c7424b87b62b241c98083072a092c14e8d8f049e376c162825118810b1658f8b1d009a29fc92d8a830cde09dc005800108fe06cc03a424b872a372412a824b1bb50b0683c814884970f6c56483931f3a0e546e48b1f163a0f6c564839306920d1c61a8257049631046c7804d150606cc01781d9262a30cc03a815302610afe6fa8d930496373215bc411163e0e5448842b3816a0004138820902690abe17e86c083c307a40f09146855307a496242978e1a182439e40e58946039206bc0d710a50a5678c858f00ee06a208ec70d08024b9c4f1811c838b07a40e284f6851f04641f0427b8b5209ea0aec5a902b90a2e05a81348513194410042878272163a13dc16301b22f6a13cc12f03dd01ee097807a81cb07a4279407781ca01da03ac0e500e9036e07280da81bb039406e420b81ca082a107c0e5041d09d60728938826b04d443b412d825a21da098c13110ed04ce0998876838f071c43b41c5838a21da08cc11910ed01a6034887684e70fbc43b40b5816a21da138c52f10ed09be2918876823f047c43b4129825221da083c10710ed0486090887684c714dc43b4111822221da092c12510ed046e08d887683ff07fc43b4105820a21da067c0cf10ed034e0698876815702ac43b40b1816221da08bc11710ed019e033887683ef07dc43b410d821a21da000c00110ed037e02e80de80330a2400c425d85121efa0c8c1c90321089e02382d48443098c896421d8cd213aa10dc6cb0a7100e62e28038841b0ebc3c2420780360aba102c64f2451020e00d808280ef119c03b420388ce16c2100c46708a107ee233844c83eb127448a41ef892a24520f0c51b1229077e242891483b7121c48a41d7887624520e8c43f1229071e2948914838b147448a41a988fa24520d2c4791229065e33b8914832b10f448a418b8cf224520c2c481122905be249891482d3123448a4157892224520aac4831229054e2478914827f122c48a406980d22452035c06b122901c603889148277169c48a413988ba2452097c45b1229048e0028862821f006c16a41099dd60b4c00d880d166903fe0c1929881db472c58040d78dae1b6448f80798bf20bea02bc03d0caa44147e2805705d63e6a02bd169007a19547e287471ee2015c395872925bd015e8b48655007a3f1406b801300ae1d1c83d866d1c35015e882803d0caa3f147b880d700f20014009805681c3151c047c12f10ed015e89585a700361d1c78385cf0e5241ec458845b1f76211409f805705421d9c29a8877271a083c084810f059203b412b82531aa5015e22d88450b4e3eec02b861b0256014404740578b4e3eec29a86b300ae083c04740d7a20a3dc42d3803d0caa3f1400991690e8e41ec33b86bf1f7501e6882803d0caa01e2064c911017f0efc063408f85fe4554095407b8c121c2c2c7403f9b920bd46ec4013806200fc0098655220a01e67e2900910e501ce06b807905f235ba009c03f23b600c400987ab0ca2428c7e28453090e122c23e874300e6402443b853b00d61d9c03d808f0372111411389d304c64354486894b14fe08048819181057a0ce407f89f90739023e29d8587115205e435782ac80f701cc804853b033606b429291a3121a0dcc577807904f20c047238ceb0976245a03cc0d71b05004e524803f002601e40cf8197064901e601f80310026402422684530c5a18a419691db06ae1d7c3888a7f070248640d24013807e00c4009807900e601ac8c28015055a14fc03d87471f8a18b491785110e3a069c3ee407ba0f217242e7872d096901e601f90b90bee309c03d855e8027006c00980ab017d004e71f8031002600fc03c816f034e17dc03dc3ed0ad501e600d8031002600fc2af84530c5a24346b88d8105d20b9c19c872d13c900fe018801b007e01e403d84530c5a19440b5808f239e05ac070888f11a1023e04780c9278e048c0a7408fa30a0ab4047820f01931014486408fa0f218142f9882d1e0e081203dc079007e476c00d807b01c2023c08b829f07224be2047c03f017e01ee2fb853b00f200fc8ed801b239e01ec0d4909108861104008804b009a224415691ad0dc60e444ca88c3181a423c1954079807e00c403c844f21720b143968031089e18ac9c7807b04ee038203cc32d007e00c4245847d011e17142fb85f31f8a1bac86c821901fe0c8c8e58075000201e2047c03f0062023c22980c9043200c401f848b08fa023c22980c90dd61d1c2ea832d01fe0c8c09c91cb212104e6000814f022e3cb403c40ff867e0cf2064c6eb21b1) (q (ReplayFast.packedGroup 6 0xc2462682311881011606d802507ee002435682a705560bfc172864f065a03dc0038bbd008a030c03a816f030a065c007804b150e163c90f81058b023bf45f990190d9221fc16a4045804a007c17f83f7001219cc05a91db122e24744b285e5008a0a0427f81c5123101162cd8611104220548358dc11b5a37f47038e051a7e08ec341865d0c8201147d686ff0449001e07b80250012007c1fb82ab0ce62474003891f0ebe4024063859b06f2248448d870120e63bb2003c91d0b361cec95382d51042205483580c7000e243c4718381139103fe937891081ef1d8c3b380c701e7089c49040db8d720022012c01f0012009401f892d01b61ae4078cc13187e04d407b8c4681b70094004801f007e24b406d8da319aa03cc35c813481b708f40128009003e00fc49686b9016702cc09a403f8c4a00a60148237047a3632014c01f22c6368a012c01f001200fc1c680db004a15dc0b780291b4e06cc061801f00121ae43568dad029e36c46d98bbd016a34dc27b91db09c609846d54029801200940b78577007e0e3407f81b3018600a411986b90d5a053c6cd8bbd016a04cc27b86f2804b00fc1c6802501fe03c4014c0091b1a041435c86ad029e37546eb867f005212c48ed8964805300241678299005235746e781a723b605a406180b4820b0bb41808391034e3572078c009007e009435c838d0466365c356814f05ca366c6ce867f025603c48ed8d950c8212dc4ec882f10261a7c26f84e31a6a041415c82bc81e302d40788d35009201dc0c292b124cd04ce6ce8d9723b647b46ca8d3509ea12dc2cb412b8d5a36746cd8d971e8603ec01391e91b2a47b425b85971a6903fe06d905d1b210236046921e804b007c00480250d7236b2012c009007e036c00f8da71b122c4c588838d029e0b946d8808d0d5a36cc33f802507220864176818922ce4ca46088daa804b2c4c58881a7033e35648b38301004a4ca416784b71b55036e00f80db1b46091c6c440db847608d46c6403f803e00fc07f832901b503fe004892d263e00bc327816f270e18bc35c80e9009233c40498c3309ce09da06dc009125a00bc98f803f0c9e0cb406d80ff008633c435c80e881ff0024619804b01fd036e01f8009263e24b4456802f02d2055c0748cf1008606ac6e58ded1bce336c6f486412271010e0ac8179037100fe004931f005e24b43278205007e010c099812b030a055c074804919e2024c6768219001a09cc27385db01b64834278412b805e04ac0cf804b186504ce0d9821882574c7c196864f01ff459c9c340439632010c54a403f80121ae4004931f07020c24102802f260224b4074804919e2024c6198183029205bc0c285cb20f20a5c30e82d4803f002400f803f0d7200d2060c02b02fe062403a80aa81470cec1a08248807f1b140044035942204ca00fd2590013028c004801f1da600d49c28a09057e054c172804d054e053c04680150a7e0adc1254035847e08cc6cc401f8182007c01f80a3006a03fc1508a09049103fe01a80a30182007c01f80fe82232a0c13b40ff85fe0134017929524b60d0407f801504ce2444109922b072a37d46fd8df71bf21b1c26e40ff809a00bc94a81110f0629fc07f8629245104461a3834105fe244410983951bf637dc17a873f121a247c18a82c0806b030400f803f0012028c01a82ff0256024c00b885d022218bc7e69314806b00d415093010592095c7058e0f1bc208c46e140c1803e002415a83f707a617ec04686c1006a09c4060401f8012061c00f82910ff608fc70541878146002401f8187252a064c10b81d91bc1085e11f8da503b30bd4486401f8146002401f8187252a064c0178315042e2ecc00f823f1b4a36c439f82311b420a8448f93351b5619d47e281d900ad08c61cc828c803f382c6f0801f0542370c1cc82a52319007e705873f0c7e00bc66f891f003e4cd44158dff0a823f1402b820103b31d1c0ed8842807f00240518931030e4a5401f81939b6a08fc707403f81460c24004803f13ba1b5c1848f9b030e00bc0c98e0b19be37fc39f84bf123e43cc0ec8d650ac610ca0ecc1432381064e11f8cd51b5636c439f85430a8215142de8bb2807f028c1848009006a087c314803f0326061e0c3825727b5064e31686290461061e6d7823d189100fe00480a3007e23a45d98305121900fe0d38fb28013028c6e980092126368c11c8d8d007e36dc1fb92951bb2375434081871b92465c0c94187807e4a546ec8dd50e7e36dc0b88309252a247c83c835b071105c6184891105760e5c19c8dcc807f4a546ec802f03b237542fd8cd90e7e247c01f817106122b347cd85630616373c879856682e324446ec8dd50e7e247c83c8b19163637241ca8dcd04aa1d1c25a87270d16003c1e48171030e021212acdd90e7e247c2fc85f7220a1e2c6e7403fa52a37646ea873f123e3c1c42685f7220a373c25f89f3061616f418a803f1219002658c8b1b0146054c6e4800906820d1c1248dcd072a244477a902d04aa3b4c026824ba456092c0a7425583b237542fd8267022204ac94a8dd9045f3c1c3e8411180a647fc8fd933d04de1b02004c1531b92028c92d82290efe005c769812b0012375c08881d9260237548cb8dd90cfe064a0a9c0a3067624c492d8ed2822308bc20d8f9327a20cc405e8218814709540518dd31b96) (ReplayFast.packedGroup 6 0xf340634033817200cc35d8142806701e405c84d7136e152401985ff0a9e111c25385cd0ba61d7c039800105fe1b0478086670cd24dac2c7812d03120844751407380f202e407d8033136e15242ff907f09ae075c5b0890d008a05241108f9b071201ca05cc07900662d842fc801b015e04ac05c80c909a6075c2ff8f9b02c10326019807916c202e409781970a9213242ff813b03dd02e603c80330256006c05b80b50c5203ec2fc875f008a02e42ff878f083e052411090030b520324360866522ce361c1c487e28193199c33480db0b1d02e600d80b7006618a403c90470b6a08047cd90470b9e1754426812b003602bc0198631121a01e401684e11e021b04331866107220664814403380f217e4019884d208e32dc39588430b6a19540958488806703ec48680790bf200cc05c84d7136e422c3288933094a09f43fc8289007a053c37c8045000102e601980fb121a01e400d80b5025602e436080d50c56129404086a30f1e011407c8ae7019103e6105801881b7182c91180a915b9035603c812b01721b0400d80b700661d7c3fc8289272a1aaa05cc64b270e00ca022c5050089025642b807d25e62472019c0fb0bf2243403c801b0066062c3c7907b028e1aec49387f90c6a0aac0a186c9054202d405780b7028a02f4801837301721674004820b0c16109c1b08389012a220a05cd329030a4bb4269403381f617e4486807900361cec25880330256000426b89b7222a24bc7cd81d703a206542e985cd094a129c1c9827d0c6a1b0c3648145017a109c0128015026e319c0bc8295050a0e2406d8a97064e363c13282d1108e187a019c5f90ebe01e400d86c1028e1fe43558607272a4b4c25180e503a2065413e8635015e02e43ae80d5016a00cc07c40d5a136035207cc1d300224cf2019c079028e1b042fc875f0d564e540ca827d01ca4b4c3fc80fb121a16cc0e781cd0eba00cc3f6820b003e03e462082f31861051e03c85f9029a4072019c0790d82054c00d82a1016e194c3af80fb121a16cc9ca84a90f0607340eb827d1706082c0fc803305b2051a0a9c75f121a00b40a7808117361fe42d9820d07561d740e681f905ad05360eb90dc828701e40a184d68257006c0954149841e007a0a3c8eb05462e3203cc0790dae24341b980fb05fa09c428b86750e32428442b93b112e50516486816b041e460207ec0bd0b52080203cc2fd121a01e407e867504e2145c35f86b9028a0ae40e183550e02413c798886a828b3adc17a8e9c81fb03f417e412d828a06247e040fd81fa17e409685db028e3d6c1d78b99005904b607e812d0e5a1cac393821a825b04b426686bf02873e6c0a7412d825a03f436b890d04e2145c35c86bf028619d48508bad05720d520a1c6b30d7e09c448680fd01f6050c7a0814f098e4a74305820b0585050e36685f900361ba42ae883d0f0e050c8128167044219246068efc825b03f436680fb025a1bdc2d482710d7e04ce1078008825b03f43a185750ae6194c016812d028e0ebc7ad412d898e05ca07ec90d109a0322038c07101f904ae14f82a300590446058834c81db086407640d581aa039202dc13900b503f60358014818309cc06040f1841609ca074c17d050d039e00080088183071c145402b89f60d2c285802a809f039c2878973229e057a015c4fb0056030403b804f09ed039e27d834a81b7068c10740cd8a0e14040f8891c8183143c4b980fb12cd02ce1e180c6808b143c4b94041825e07d2014c57b0b1607ba011c50f1239007e00c801f054e1aec0118041003e0064440800116562cb4014802b008a01345678229045a01dc05e80c11955011600c91028047008c00f801901f9008e0118008804b04e478c81f48047007c00c82ad0032000401b8023008a009403b40458032008c7018d9716562cb409f80452206093c1148aef068e37a2022c019004b013488140238032365c7018251188d006600f85b70032380c35d80088033002470282a319ba007c6e080190c4237f200cc009003200bc59580451bd2090c6d6804d000201dc03a813f0199006600482a319ba311c0128d3f003237a401182591c05008e36282411b59006662380091c0a0a8c66e801f1b8201146fe84d70966018c011839300310116004801f1b82381434082a319ba00f432a8f9b24520c246b18a7d1bbd01067018c47029a37f2012c0c501ce04b200fc01f004a03a4000804104ea0a72020c01f19ba009469f80e90002039c62380299c0a2fac66e8d970042000435d86b51c06381c33f80291c1201041679103049e0bc402682291bd20cec6ef40419c06365c258896100621eac6b183012206093c486804d045237a41c080748053190c39f87c30081009600f8cdd004a37440008e0505360a7435d8e031b2e024c881825100a6005c623933d1f9a0442012c2b10011007e004829f003e3e04412401f853e36b441292691286380c1228c468013002400f802507ee00fc02e8029008a036c059823d1b4236b407c81350162361c9808db1061236d41188da48167036c004803f0052011402e8025016603c46c389111baa0c5c1848dd9037e08ba078c0251b6e011401f8029072605c48cb4045807e007c022823d04a6369a022c03f003e368c1208dca807f00941fb801f0012036c0228c3d007e30fc61d80f10476361c6218c4b062e)))) (q (q (ReplayFast.packedGroup 6 0x58c32a803d267e04ec0db81b9132601ac67687ed22aa0bfa067c05d00ae441432a803d267e04ec00c817b123e058c06791ef03760c2416a8a5900a9033e00c81f700ba441442f85c902f6058c32a803d267e04ec02b80cf01b2162436881f5035a0c8206cc32d007a001407582950375033e16a80c99fb61b02061c309037e0baa060c3ff1221021e52c89108033017402b80870032083c063876301e500763b18027003a07c4023850112ed007612f850106a9006602e8057010e195401e933f220a001400e813305460a7409981ab123e04ec19682d50d7e1aec35a801901920304980830905d608647f6824907b226040978634818337b46f58cdb1b760f0c31c825c803b44140b2801c815b40643ab868e81371a1c33386348133082400440878caa017402b836f01ce021c07b8208810f07340ff808700f20b5416e82db1fb64d6c5d782691291021e48f83db07fe3fdc48e4085823a0b5202ec0fb0087010c2bc803f01cd016e9128311213500fe0218095007e244401e805d01320a7410781ab015a026c0438997061208641a0834313c2016c0424087818207ac96980c303ae018c02286bf010d030e06092d30d6a0cb401e8655085e080417e884309b23bf425380cf0d760374823875f0dca43ec02983f917f2048a060c42f0bea17e4067409b807e244404c829d0086025402e820f035602b401e86550136030c0609223079217d410082a8818702b44cb92dd0612086400689e106820d0c00a805b80c6016a060d2d3244502b612483090e81026e04a81dc8133010c0994095854604ca02ec0430186076c1968005027e00f403a8f1900920394007803f10864454107813303fa1ad40548113080634f2021c6550136026402e81db00d602540d0922902b2010c6038f6a812b026402e806b02d209cc0ed80fb012a0a8c6038655007a03f4196800502f20a5436086670caa00f407e832d000a16043ab8fa705aa072482382cb17c2305a04ac09900ba09cc0ed80fb0136195401e80fd065a001442184d9222a1294253807127aa05e41888295208e09fa02ec09b0caa00f4100885f0dae03f4098900901f602641968005085e247c33a8095016a030402e8043094e09c426c405d8cea167c02e939108aa11cc3ff8821015903062cf86fd0e2e215c03e80ada57e247204ac655007a19d42cf80fd065a001403b8f190dfa025438b409981f6026c32a803d01fa0cb400280e3015a08040b18131013206d406c81bb180e00540bd865b0416000417f40ad81c600f432a80fd007e0cb400282fd01d21ad435680e103ea0bfc2c58139016a3e9c06080ad041503a617e80e3007a026c32a80fd01d20a8c14e86bb09b23bf425380ee81d30bf4071803d013600fc1968655000a0abc0cb80e9222a0a8480181050f7903a619680051f4e0a4c2ef40e3807a195407e80e301ea080417e8843054603a415781970b0103a601e82fd10860a8c150865501fa00fc3a986ad0d0a03a4020821b10fe2fca07ac163026206d40dd817b041503a62ee803d0136195407e803f065a001434287530da646a439c93d510be1b3c10082fd01d2301c42140e18542483407040ef83ea01042c481390c6a005406c80eba6021b52067c91f123a2e2c48d409b8bf200fc1b7406785fe024c070405581662442021c655007a03f402180ce807f00f432a800501f2015401f80fd00ce0a8c14e80eb0b8e172c0df85f523560c2418782d30402139c196921501de026c09680710b1a0e7a077c091037205ec22b81e1244503ae033829d007e139c32a803d01fa015407c832d000a416c00a80cf02fa03ec10581cd07760c24188830f10be06ec100807080cf00fc2738067019e02bc13382fe819f195401e80fd002a05f40608071040204c481740c1836e48a40de406781f600f401f865501fa015407c832d000a082c0e68fa705fe019c26584c480cf0ec42738067035a33c41b680ea80cf019c0f380e080cf05ec0e68a79076e0c240dd403f80aa00fc025c0fb026500fe01f805501f20a8c14e80fb007a1954107804b040217d496986bf008a0522025c6b51dfa0bf488a801907761aec18882db05a6213431a891f00824d5c5fc80ef01ea005c660403f80aa03e4196803d000a030c03a81db02d204fc0258049004a00fc151829d222a0ee41dd82d301f6083c3ac8474807f015401e80750092003c02e80fb00ce494c01f4067841e228202ac06700020154086800880ab015405a803d00ce000417f826704e203ec07c81350182005421287708183015403380fb019e0aca02ac0f9016a019c07d800104e200f417f813704d244541968655000a09cc07e84e7018245540fb8055103607d480c81971f4618d43688470826f00f432a82010bea04dc07e84e702c604c467886dd037504de09b8135084a08243b881e5019e42fa09bc0491865019e138806682634c049148fe8813300f432a80fd02fa217c0b183170375019e05a80010262023c07d91150af202d407c832d007a1954002827309ce019c1008ba9002a04b42fa8099075904b658492dd0ff9049e6488c8e81f31ccc39680fb05a9038e05a82711085035606a83e081b70ae406340d5824e038a026c04d00e9032612f809f0a02009c1aa40b99086004c83d82790276247449080c70bc62d1203cc2dd076d01ce019891f121a) (ReplayFast.packedGroup 6 0x114322404980862384977403f8d7603ec012804b00c200fc150812d05a900fe07d86ad00621aec012803e808703ec012808b000a00fe153808d006500c6356802d01e2012c315864f0c9619342b585b50d7603ec012804b00d6012416a8721008a3862016c02d0d5a17242fa818b032e012c035803f0c6a00c41ec808b04ea03cc26b8b6900de075201fc18b01f60094319803385aa09fc07e402d8d5a062c0cb80fb004a00b416a403182be056a016c0f10c1603f42bf87070271009601686bb009600cc2fc802d025613642538549094a4a4c00d809b055a03bc018803d01f64454035820f0356009401b80a1061a0c6410c815100f1009603580fb009600cc2fc802d025613642538549094a4a4c00d809b055a03bc018803d041e135c0e885d3065a04fc0268075004a2bd43878218807b02f408e8071008100c601680fb009617e409584d90a92422c26b806b007a00c401cc045274900b603580db0072006c025806101f61d7c04e803313fe17e4035802d0086025426985b52216402480190dd0a924a4c36b930114aa1984332819706ba0114081402d8072006c025806101f61d7c057809d0bf200cc03581610d5a1b5c3768743247200b405d9293032e011402e8113020500b607d806b0036012c0308033007202bc2fc816102661d0c03d802d0ebe0cb431784a5011a4e1c269813b017a05a401f83810e3e082c02f81e303ce3e9c53683a3049a2d0a01fc26b016a398a01cc0fb00d6006c025806102661b040198173007e027c01c80a71c26044c3bf40398ebe03ec019832d0bf2006c025804317c600e4269910b0302087493393552722264a01fc0330036012c035806d007e01fa0b9c0fb00d6006c025806102661b043af803307021dfc0b9806d007e1d320b9c1330702027c0d681a7033e0fcc3f681912311012e035804b0d7e036c17e80630cea031c1bc86b920c5012e35f804b00d5040e06389fd230624749798821105220543cb87171772040c2368cd3127901460288910810b0e4c04240e187260382084c109122101e603c891082e30e4c13d416f862624420b6c393031905ae941891082cf0e4c3c440a78726029a0b2c55b1221058e783891081070e4c041415f981a24420acc2e11221055e5d7891082ab2e9c488415387262e4a0a6c3751221051e1c992cc828b0e4c3c8414387260f7209dc393097904e63098910826f0ff44884135a16a2442098cbcd122104be1c9920c825b4d6c4884129a19a2442091d005122104861c98f72823b139c488411b970e2442089c6df1221042e7c88910820b40fc48840fd9fd6244207cc3931f3903de1c98f0081eb1cb448840f384da2442078c1cd122103be1c9827681d30ee448840e5876e2442071c3a51221037e16f891081b30b4c48840cf9dea2442061c393079102d61c983f8815b0fec488409f8596002203dc6eb006501569ad805480a3402c2df805101b901ae138807b00d60004030409b800a135a046c269122101ee05a806b8036247c033c3cf018d018626b8005029d0176105801e80b7082c022801e80b319940204035841600d202bd3b51221012615383a5091100ee029874c802b00540ef81db000a00ec002801502aa076c0d281df0d7e01fc50b801d065e2eb45a1825114d500ee35f874c806f39a406f8af0804f06ac050401d88fe485200ac005002a007408f8129029d0056002805d000a005401b8172802b015c024803b004e001400e933f0ca22394163889703f614ec84c84fb085e0004137814f013a042c08d874d04460cec78b849f00b216a447391191df205b400a405980b224fc28a88f3066e280202cc0590c2a207c401805b03820184459405b91da23bc2f284c280b3247412d8061071d015e024800500ae00dc1564057854e0ab409084cd243d00ee01d80570093001400e80ab009100ee01d84cb0aae07ea02bc01d0076019c99f862d2132015c002800104de053c08d807f0e9a0164208833b23b10166002800100fe1d3401d82a70de607ec2a8853b1266433c02d80592429019e002805d8d7e2ed202bc057003b1afc0028bb50039015e01d800500ae1334090933f245e0a9a02dd04111f1015e00280498002053a01ec65105124cfc3768032804f1afc13180fb000a00760a782a7006e023200cc093001b012406e40059f360074006829d00ba00648828655007a4cfc09d8057000a0b5400086b5004e4c0418482eb01863fb42e385c907b202b44f1863508ee01ea013c05705aa247c88280c7004e486c9e7402784164d6c955401d80ba441400c816300ae17bc1759059210e050430d80c706f21d8c1138027003a23dc4fd92231aa1003602e9105003200342f782eb20b205040638379057200747b4400d803201748828655007a4cfc02b800d0ce605a40ae891f018e24742cd92bf104220541af400d8012016c00c805d220a195401e933f02760cb400280f102ba48541058e1b05d606742e58119001a229c09c80150156019a02dc05d220a00640b18655007a4cfc09d832d000a05ec03583170dce155402d81b9037601c40fb91db23de0a540e5809b0d8101ae02e9105003205ec0b18655007a4cfc09d8057065a001442f85cb0bc201ac0fb80cf0ce605a42e187bd03760d8c18482d50dfa247c52c8911123a0f0c04f8fac80d700640bd805d220a)) (q (ReplayFast.packedGroup 6 0x1c13980690052003c36080010032007417f400f805e18a4318800f043d007634486ab03d2051200cc0010ec61d6c42d8098800f049400b800102a6003c001863114fe18cc0178001000e1d7c48f872f20321d8c1e180eb123a097c28486751535001e09d80b3123e3bac33a836d000e02d475e400d8002049408f82ff001a005e05f890c8027002c08f8001055a081c006918a8017031c467800102a60324001800f001600040a9813b002618d436082a70d3a1a8c002828f0196030c48b891903fe339c48e4013827600040a9832d0c5e044436080bb05fe19a43358667000a041c0558e1b051e032c40883c3062e48a405a9341123e1d9c2b182031301003e0058001022e0bfa005c00102a604840068125022e005c34480f71fb618d4007800b012e04ec33486670166247c3b380190026031a00ccc330cea07dc0cd81af01862fa2009c003002602e413c85e90bc224845a2891c802f003409280010d81003600680118006006400b80110002054c0888f4f0d824cfc137811f01f2245c48e89191e720c1c032891b02ba22ba00cc675002f000408c86c0802300040a9874d028e0854002828f1c360c5c91483090cea00043a68005051e00441ac8cb9047a39e2008c00300022e3c3a680050022005c12f83c30149005e08a823d1115004665e8c97195a30dc1779334801b000407b812f01561acc047400984be070c469891c800f06b410c40038012001c02580610d6a003402580fb00d601740a4800300c6005c87180771cca004200bc0070012012c2588c5b184232d46598c95004219fc17882ce802305ec00380090096026c1569115108603ec012806b0032438c03b81ed277a00440d081ad0c06225c07181670d9a02146df4003809601ac07d800d00ba001c001814902f6182c004809b055a44541d380bd003a07d400c81ed002e4ef200ec0070096002404d84d7000616242be81a9186a13f200bc0bd000e0024025809b055a03ec001802503ea06840d6860301c60a0c09090ed27210036003804b0012026c26b80fb000601ac006820b002e488c02280a91a862b0c69a8d411a8a2b0466084c1049e08e46148d3b1a6e04fc0d4801c802f001c004804b01360ab4035914f0df6024c00b400d8096009448f80fb00d6003400f83a7078624742838354803f03ec011806a801b012c07d806b001a008c1d3400d800e0024025809b055a023426b80fb004a01ac02281950065002607d802b003e00240038027004a247c05780b700d600b4006804505aa1d6c01880711dee027a018c20f093e02a428a8d391a7a141c2098354805b009c01283bc8057000c0048007004e00ac00284c9054e1d3401686a923e500b600480070056001401382a700061d34053866b2426020426484d1003e012c05780b700d61aac022875b032a0564091805301e200d2015c01f0006012c035802307c1007e0128027003e1d6c16a401f809601ac02e81490056001c05780b7001242bc0138003005a04a406780f100620a848ff801e8063001c02580e9054e00142da402d8012012c035813b01b63a9a015c007015e02dc00490af0096009c03586a90ea600b407b80db00563a9a016c009000e02bc001806b025203c4074800d01ba0a8401d402ba59604b2013c04b0012000c360401f9c2606b43a6401788c24cf2004c0fb000e0a8c001804b00d600ac1078009177a00dc4d28b6110b90026003806b0056083c00b829f0546000c0048acf0146009a00bc00700d600ac10786b50096007c1518003004a005c1f1804500122b3c114822b07c218a403981d701d90026003806b0056083c35a804b003e0a8c0018009006d005e5de8017006d00ae012891f05aa00b4015838113ae04da015c0070d6a00ac01c802505aa182414f82a3123e000c035803102f604b40a1803d007e0104166891d0122141c0274041809601ac044822b25b2011402c403f8006009402584fd045619b461a86290c6214ec37888088073000c025806b0aee02f437d8038807b05ec0018f6d006d00c601580070546009448f8003009601ac2c1805d0a2a143c01b80bd008208aa015c02d000e009416a86b5123e02dc025806b1eea06b40d993390062017428a8507005500c6304804b00d607cc0f687590bae0a545f1402d800e009416a829f123e00b4018925b00aa001c15180030b062bd2018c02d004a0b54003829f054602bc001804b050a005c11592d90c5218c4039803f025a00c401e403f82da05c4378402d804a0b5435a80070546000c0168285007e4c6408089a4807f009416a81370d6a00b48c5815d123624742c181b50296035a016c04b00d63dd498c805d00130334015400780ce009448f4003800601ac07d86bb0265000e0168003035a1aec0034003804a247c059803f0d76002435680fb004a0b54025806b01e220c406080e50086000c031818a807f00b407d802505aa1ab435d800900920e2448f806b01b600fc078883101820394021830d0316018c0934049870210043e092e68087012c07e804309b500fe012891f078600fa016c025123e02cc016403f81f6247403580250a0e143c1aa82a905a9002607d800900d500b603580fb005a1aec004c20b001100c6025805b00d500b6356802d01f6009402586fb0b1203f416a402d807e1ab4018802d0d7603ec025806b0092) (q (ReplayFast.packedGroup 5 0xc89f8920800f2484001c0c70ebe247c2ca8763123a000c48b80090ebe247c003800d0182003c0bd8129106203c408d91e1010e031c000850d079e166c9538821102a179c487870306d2318c5dc88850ce61b5c48d81550b7606b4184801509f900263af800706ee0022007c763000e0004107800d0013000402b86a90011003605981b080130534060883102ae0142003c0c700021d8c3af891f04164f3a000c00101cd00162fb81628003031c006800503ee00240fc800f000243dc1bc841711ba08fc4718177121d0006000801312190006002817f0002003400781f7001207e485e891f0036001c08e80d907020444084813120f21b5c1bc852c802700140fb800903f2003c00690bd123e001c07a8371255e14b436b903b1235003e4908009800600140fb800d0b36001c471891703821794487861102161d7c0b580ff1042243448f89190d3a2054272900e800b000c48b8009001a18341048005000e340c40e8805001e42ec7cf80c50d3a04d4490400f801a183400482091242246406983d08013003400480050022005c681400980060014003800d0c1a082408280c501a6245c681881d100a42ec48c40058006001c006860d041203c40008119001e001400c8105015a0314083816f12de043c27480090d3a004a00cc003122e0034002800f0b36179427f913d103a20843ed8ff5001a183410492fd000e22bc490890f010e1c0c0ba8c6316ee0b1c0c74005801e00342cd8005002244f400bc8af0f42243a002c749001e137c08c8007001a183410480f1000204140b280ad020e043c004814f00260014355819707c1004e360814f0c9e065c03c80df0c69003e006860d0412001c0078919001a183410492fd0232001c06981e907a2071486a84f30d3a1a9c2e389210026247c0b186d725261fe4296890d119241d44ea40139fae4afa008c003122d003e08280d312310036063800b923a011c1a789208013023417f40078106001c339800b06ee1d7c09d8009123a248400183bf168a237448685e30bca0dec80488ba80171d9c1bb40078002001c0058117040e0dda005c007002618cc00080ba800f00340018005000e0004036828f001605043b386170c32462c48f93ad0786268448d83b517ba097a005c005000e003c005828f00021b0434e80e105fe03540588397019600443948009077e2434775877f07aa386c0fb80d101d5002600180088023247c48e83c30bce1664308813d0385002e006800a801f0014003828f00021d8c3af800f023e1acc00082ff000e004400b400f8006247c36083c3123a1a74354825f19ce0d52003c0050002049408b810d005e) (ReplayFast.packedGroup 2 0x63800b06f20004001885700fa4bd40084003801200043068003001a004497a88290fe6003c0038005121a036494283db13f203c403c400f800200442868003261a2482006c0070002004497a88290fe6243c1f29284800b1b5c2dc86db1236001448f40098b36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34212 : (runProg 6 (evenMask 217) (s34212,get4 s34212 0) p34212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h64 h78 h84 h87 h118 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u20 := (R (R (R (R (R Z5074 u14 14) u23 23) u78 78) u84 84) u87 87)
  have u60 := (R (R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87) u124 124)
  have good : Claims4 f s34212 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z820,(R (R Z5579 u23 23) u87 87),Z820,Z820⟩,⟨Z1617,Z6666,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7379 u16 16) u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4759 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1100 30),Z6007,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1873,(R Z6814 u118 118),Z1873,Z1873⟩,⟨(R u49 Z2688 49),Z7571,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z5093 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1324 30),Z6204,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2053,Z6966,Z2053,Z2053⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 Z551 107),(R (R Z5208 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1442,Z6402,Z1442,Z1442⟩,⟨(R u107 Z2234 107),Z7246,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u81 81),Z5685,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u128 Z1660 128),Z6725,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2492 49),Z7411,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4849,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1127,Z6054,Z1127,Z1127⟩,⟨(R u45 Z1892 45),Z6845,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2815 120),Z7646,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z395,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),Z395,Z395⟩,⟨(R Z1356 u94 94),(R Z6254 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2084,Z7016,Z2084,Z2084⟩,Z3105⟩,⟨⟨Z602,Z5275,Z602,Z602⟩,⟨(R u30 Z1475 30),Z6452,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2251 43),(R Z7307 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u20 Z997 20),Z5767,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1771,(R Z6768 u16 16),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7445,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4919 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1243 120),(R Z6106 u16 16),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1963,(R Z6885 u16 16),Z1963,Z1963⟩,⟨(R u120 (R Z2889 u118 118) 120),Z7746,(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5136 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1391,Z6300,Z1391,Z1391⟩,⟨Z2155,(R Z7063 u16 16),Z2155,Z2155⟩,(R Z3179 u64 64)⟩,⟨⟨Z618,Z5476,Z618,Z618⟩,⟨(R u30 Z1521 30),Z6506,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2312 45),(R Z7326 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨(R (R Z1064 u17 17) u23 23),Z5972,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R u107 Z1828 107),Z6790,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z7502,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z5058 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1299,Z6152,Z1299,Z1299⟩,⟨Z2000,(R (R Z6928 u16 16) u118 118),Z2000,Z2000⟩,⟨Z2971,(R Z7843 u118 118),Z2971,Z2971⟩⟩,⟨⟨Z500,(R (R Z5159 u14 14) u78 78),Z500,Z500⟩,⟨Z1412,Z6350,Z1412,Z1412⟩,⟨Z2205,(R Z7178 u16 16),Z2205,Z2205⟩,(R u128 Z3293 128)⟩,⟨⟨Z752,(R (R Z5537 u23 23) u87 87),Z752,Z752⟩,⟨Z1576,Z6564,Z1576,Z1576⟩,⟨Z2329,(R Z7348 u16 16),Z2329,Z2329⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),Z5609,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1622 u87 87),Z6680,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7386 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4766 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R Z6014 u118 118),Z1105,Z1105⟩,⟨Z1877,Z6822,Z1877,Z1877⟩,⟨(R u113 Z2720 113),Z7576,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,(R (R Z5097 u14 14) u78 78),Z382,Z382⟩,⟨Z1335,Z6222,Z1335,Z1335⟩,⟨Z2060,Z6975,Z2060,Z2060⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z558 107),(R (R Z5225 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6418,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2238 107),(R Z7293 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z5716,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R u128 Z1670 128),(R Z6732 u16 16),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2506 113),Z7424,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4868,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1144 u118 118),Z6064,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u109 Z1930 109),Z6858,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2821 120),(R Z7663 u118 118),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z399,(R (R Z5118 u14 14) u78 78),Z399,Z399⟩,⟨Z1361,(R Z6266 u16 16),Z1361,Z1361⟩,⟨Z2088,(R Z7023 u118 118),Z2088,Z2088⟩,(R u109 Z3137 109)⟩,⟨⟨Z606,(R (R Z5418 u23 23) u87 87),Z606,Z606⟩,⟨Z1505,Z6464,Z1505,Z1505⟩,⟨(R u107 Z2272 107),(R Z7312 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1001 20),Z5777,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1776,(R Z6774 u16 16),Z1776,Z1776⟩,⟨(R u49 Z2532 49),Z7451,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4967 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1275 u17 17),Z6114,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1976,Z6896,Z1976,Z1976⟩,⟨(R u113 Z2921 113),Z7754,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R (R Z5140 u14 14) u78 78),Z455,Z455⟩,⟨Z1395,Z6308,Z1395,Z1395⟩,⟨Z2177,Z7070,Z2177,Z2177⟩,Z3211⟩,⟨⟨(R u109 Z657 109),Z5497,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1528 30),(R Z6518 u118 118),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2316 109),(R Z7332 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,⟨Z1077,Z5980,Z1077,Z1077⟩,⟨Z1849,Z6796,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z7517,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,(R (R Z5062 u14 14) u78 78),Z356,Z356⟩,⟨(R Z1305 u81 81),Z6162,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2020,Z6934,Z2020,Z2020⟩,Z2989⟩,⟨⟨(R Z507 u78 78),(R (R Z5166 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1420 60),Z6364,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2214 43),Z7191,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z764,(R (R Z5543 u23 23) u87 87),Z764,Z764⟩,⟨Z1584,Z6610,Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R Z7356 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5630,Z883,Z883⟩,⟨(R u30 Z1626 30),Z6713,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7393 u16 16) u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4813 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1110 30),Z6032,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1882,Z6827,Z1882,Z1882⟩,⟨Z2754,(R Z7614 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z386,(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87),Z386,Z386⟩,⟨Z1342,(R Z6238 u16 16),Z1342,Z1342⟩,⟨(R Z2072 u56 56),Z6980,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z588 u16 16),Z5241,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6428,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),(R Z7297 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z5741,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1742,(R Z6748 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z7429,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,(R (R Z4908 u14 14) u78 78),Z285,Z285⟩,⟨Z1201,Z6078,Z1201,Z1201⟩,⟨Z1943,Z6869,Z1943,Z1943⟩,⟨(R u120 Z2873 120),Z7673,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z403,(R (R Z5125 u14 14) u78 78),Z403,Z403⟩,⟨Z1383,(R Z6276 u16 16),Z1383,Z1383⟩,⟨(R u120 Z2092 120),Z7029,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u109 Z3145 109)⟩,⟨⟨Z610,(R (R Z5422 u23 23) u87 87),Z610,Z610⟩,⟨Z1510,(R Z6478 u118 118),Z1510,Z1510⟩,⟨(R Z2294 u124 124),(R (R Z7316 u16 16) u118 118),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1005 20),Z5954,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1781 u97 97),Z6780,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2556 113),Z7469,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,(R (R Z4977 u23 23) u87 87),Z333,Z333⟩,⟨(R Z1280 u17 17),Z6126,(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z1987,(R Z6913 u118 118),Z1987,Z1987⟩,⟨(R u113 Z2934 113),Z7761,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z5147 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1400,Z6320,Z1400,Z1400⟩,⟨Z2196,Z7131,Z2196,Z2196⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z5521 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1537 30),Z6546,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2321 109),(R Z7337 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3545⟩⟩,⟨⟨⟨Z182,(R (R Z4733 u14 14) u78 78),Z182,Z182⟩,⟨(R (R Z1090 u81 81) u87 87),Z5988,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1858,(R Z6802 u118 118),Z1858,Z1858⟩,⟨Z2626,Z7541,Z2626,Z2626⟩⟩,⟨⟨Z363,(R (R Z5067 u14 14) u78 78),Z363,Z363⟩,⟨(R u30 Z1312 30),Z6178,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2043,(R Z6942 u118 118),Z2043,Z2043⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z511 u78 78),(R (R Z5172 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1426 60),Z6382,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2225 43),Z7200,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3318⟩,⟨⟨Z774,(R (R Z5559 u23 23) u87 87),Z774,Z774⟩,⟨Z1599,Z6624,Z1599,Z1599⟩,⟨(R u109 Z2357 109),(R Z7360 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z5655,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1656,Z6718,Z1656,Z1656⟩,⟨(R u128 Z2480 128),Z7405,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4819 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,Z6042,Z1114,Z1114⟩,⟨Z1886,Z6840,Z1886,Z1886⟩,⟨Z2759,(R Z7628 u118 118),Z2759,Z2759⟩⟩,⟨⟨Z391,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),Z391,Z391⟩,⟨Z1349,(R Z6246 u16 16),Z1349,Z1349⟩,⟨Z2080,Z6996,Z2080,Z2080⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z594,Z5258,Z594,Z594⟩,⟨(R u30 Z1471 30),(R Z6436 u118 118),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2247 43),(R Z7302 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),Z5756,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1756 u33 33),(R Z6764 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2523 49),Z7434,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4912 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1218 20),(R Z6088 u118 118),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1956,(R Z6874 u118 118),Z1956,Z1956⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7683 u118 118),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5129 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1387,(R Z6286 u16 16),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3153⟩,⟨⟨Z614,(R (R Z5430 u23 23) u87 87),Z614,Z614⟩,⟨(R Z1516 u94 94),Z6488,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2306 45),(R Z7321 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1009 20),Z5962,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u107 Z1815 107),Z6786,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z7477,Z2575,Z2575⟩⟩,⟨⟨(R Z347 u87 87),Z5003,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1286,Z6140,Z1286,Z1286⟩,⟨(R Z1993 u118 118),(R Z6920 u16 16),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u60 Z2958 60),Z7803,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z488,(R (R Z5151 u14 14) u78 78),Z488,Z488⟩,⟨Z1408,(R Z6334 u118 118),Z1408,Z1408⟩,⟨Z2201,(R Z7174 u16 16),Z2201,Z2201⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5531 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R Z6554 u118 118),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u109 Z2325 109),(R Z7341 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3560⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4755 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,Z6000,Z1095,Z1095⟩,⟨Z1864,Z6808,Z1864,Z1864⟩,⟨(R u120 Z2666 120),(R Z7557 u118 118),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z372,(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),Z372,Z372⟩,⟨(R u30 Z1318 30),Z6188,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2048,Z6954,Z2048,Z2048⟩,Z2997⟩,⟨⟨(R u107 Z542 107),(R (R Z5181 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6390,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u107 Z2229 107),(R Z7234 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3324⟩,⟨⟨Z809,(R (R Z5565 u23 23) u87 87),Z809,Z809⟩,⟨Z1608,Z6642,Z1608,Z1608⟩,⟨(R u109 Z2363 109),(R Z7374 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R (R Z5580 u23 23) u87 87),Z821,Z821⟩,⟨(R Z1619 u87 87),(R Z6674 u118 118),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4760 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z6008,Z1102,Z1102⟩,⟨Z1874,Z6816,Z1874,Z1874⟩,⟨(R u49 Z2694 49),Z7572,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z5094 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1325 30),Z6206,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,(R Z6967 u118 118),Z2054,Z2054⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u107 Z554 107),(R (R Z5222 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1445,Z6406,Z1445,Z1445⟩,⟨(R u107 Z2235 107),Z7251,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5708,Z936,Z936⟩,⟨(R u128 Z1661 128),Z6726,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2495 49),Z7417,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z270,Z4851,Z270,Z270⟩,⟨Z1133,Z6056,Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z6846,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2816 120),Z7647,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z396,(R (R Z5115 u14 14) u78 78),Z396,Z396⟩,⟨(R Z1358 u94 94),(R Z6256 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u120 Z2085 120),Z7017,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u45 Z3108 45)⟩,⟨⟨Z603,Z5276,Z603,Z603⟩,⟨Z1477,Z6454,Z1477,Z1477⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7308 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z998 20),Z5768,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1772,(R Z6769 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7447,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4920 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u120 Z1247 120),(R Z6108 u16 16),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1965,Z6889,Z1965,Z1965⟩,⟨Z2893,Z7748,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5137 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z6302,Z1392,Z1392⟩,⟨Z2174,(R (R Z7064 u16 16) u118 118),Z2174,Z2174⟩,(R u128 Z3185 128)⟩,⟨⟨(R u45 Z631 45),Z5481,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1523 30),Z6510,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2313 109),(R Z7327 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3880,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5974,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R u107 Z1830 107),Z6791,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z7504,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1301 u81 81),(R Z6154 u118 118),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2006,(R Z6929 u16 16),Z2006,Z2006⟩,Z2978⟩,⟨⟨Z501,(R (R Z5163 u14 14) u78 78),Z501,Z501⟩,⟨Z1413,Z6356,Z1413,Z1413⟩,⟨Z2206,(R Z7182 u16 16),Z2206,Z2206⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z753,(R (R Z5540 u23 23) u87 87),Z753,Z753⟩,⟨Z1578,Z6604,Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R Z7351 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),Z5611,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1623 u87 87),Z6682,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7388 u16 16) u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4767 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1106 30),(R Z6016 u118 118),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1878,Z6823,Z1878,Z1878⟩,⟨(R u113 Z2725 113),(R Z7593 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,(R (R Z5101 u14 14) u78 78),Z383,Z383⟩,⟨Z1336,Z6226,Z1336,Z1336⟩,⟨Z2062,Z6976,Z2062,Z2062⟩,(R u107 Z3042 107)⟩,⟨⟨Z565,(R (R Z5230 u23 23) u87 87),Z565,Z565⟩,⟨(R Z1462 u124 124),Z6420,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2239 107),(R Z7294 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z5717,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R u128 Z1671 128),Z6736,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2507 113),Z7426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,(R (R Z4904 u14 14) u78 78),Z276,Z276⟩,⟨(R (R Z1145 u94 94) u118 118),Z6070,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u109 Z1931 109),Z6863,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2839 u87 87),Z7667,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z400,(R (R Z5119 u14 14) u78 78),Z400,Z400⟩,⟨Z1362,(R Z6270 u16 16),Z1362,Z1362⟩,⟨(R u120 Z2089 120),Z7025,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u109 Z3139 109)⟩,⟨⟨Z607,(R (R Z5419 u23 23) u87 87),Z607,Z607⟩,⟨Z1506,Z6466,Z1506,Z1506⟩,⟨(R u107 Z2273 107),(R Z7313 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1002 20),Z5794,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1777,(R (R Z6775 u16 16) u118 118),Z1777,Z1777⟩,⟨(R u113 Z2550 113),Z7463,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,(R (R Z4969 u23 23) u87 87),Z328,Z328⟩,⟨(R Z1276 u17 17),Z6116,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1980,Z6905,Z1980,Z1980⟩,⟨(R u113 Z2924 113),(R Z7755 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z459,(R (R Z5142 u14 14) u78 78),Z459,Z459⟩,⟨Z1397,Z6310,Z1397,Z1397⟩,⟨Z2178,Z7077,Z2178,Z2178⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5513 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1530 30),Z6526,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2317 109),(R Z7333 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3521⟩⟩,⟨⟨⟨Z176,Z3884,Z176,Z176⟩,⟨Z1078,Z5982,Z1078,Z1078⟩,⟨Z1850,Z6798,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z7523,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,(R (R Z5064 u14 14) u78 78),Z357,Z357⟩,⟨(R Z1306 u81 81),(R Z6170 u16 16),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2034,Z6936,Z2034,Z2034⟩,Z2990⟩,⟨⟨(R Z508 u78 78),(R (R Z5167 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u20 Z1421 20),Z6370,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u43 Z2222 43),Z7192,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z767,(R (R Z5544 u23 23) u87 87),Z767,Z767⟩,⟨Z1585,Z6612,Z1585,Z1585⟩,⟨(R u45 Z2335 45),(R Z7357 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z908 u17 17),Z5641,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u30 Z1627 30),(R Z6715 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7399,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4815 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,Z6034,Z1111,Z1111⟩,⟨Z1883,Z6829,Z1883,Z1883⟩,⟨(R Z2756 u56 56),Z7618,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z387,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),Z387,Z387⟩,⟨Z1343,(R Z6240 u16 16),Z1343,Z1343⟩,⟨Z2076,Z6987,Z2076,Z2076⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z590 u16 16),Z5245,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,Z6430,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z7299 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z5753,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1746,Z6754,Z1746,Z1746⟩,⟨(R u113 Z2515 113),(R Z7430 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,(R (R Z4909 u14 14) u78 78),Z286,Z286⟩,⟨(R u20 Z1212 20),Z6082,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1950,(R Z6870 u118 118),Z1950,Z1950⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7674 u118 118),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z404,(R (R Z5126 u14 14) u78 78),Z404,Z404⟩,⟨Z1384,(R (R Z6278 u16 16) u118 118),Z1384,Z1384⟩,⟨Z2093,(R Z7032 u118 118),Z2093,Z2093⟩,(R u109 Z3147 109)⟩,⟨⟨Z611,(R (R Z5424 u23 23) u87 87),Z611,Z611⟩,⟨(R Z1513 u94 94),(R Z6480 u118 118),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2299 45),(R Z7317 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1006 20),Z5956,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1782 u97 97),Z6781,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2557 113),(R Z7470 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,(R (R Z4978 u23 23) u87 87),Z335,Z335⟩,⟨Z1281,Z6130,Z1281,Z1281⟩,⟨(R Z1990 u118 118),(R Z6917 u16 16),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u113 Z2937 113),(R Z7764 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z483,(R (R Z5148 u14 14) u78 78),Z483,Z483⟩,⟨Z1401,Z6322,Z1401,Z1401⟩,⟨Z2197,Z7132,Z2197,Z2197⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z665 u78 78),(R (R Z5522 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R Z1540 u14 14) 30),Z6548,(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u109 Z2322 109),(R Z7338 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩⟩,⟨⟨⟨Z185,(R (R Z4751 u14 14) u78 78),Z185,Z185⟩,⟨(R (R Z1091 u81 81) u87 87),Z5990,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1861,Z6803,Z1861,Z1861⟩,⟨Z2628,Z7547,Z2628,Z2628⟩⟩,⟨⟨Z365,(R (R Z5068 u14 14) u78 78),Z365,Z365⟩,⟨(R u30 Z1313 30),Z6180,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2044,Z6944,Z2044,Z2044⟩,(R Z2994 u124 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z5173 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6384,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2226 107),Z7205,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3321⟩,⟨⟨Z775,(R (R Z5560 u23 23) u87 87),Z775,Z775⟩,⟨Z1601,Z6630,Z1601,Z1601⟩,⟨(R u109 Z2358 109),(R Z7371 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5661,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1657,Z6719,Z1657,Z1657⟩,⟨(R u128 Z2481 128),Z7406,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z244,(R (R Z4820 u23 23) u87 87),Z244,Z244⟩,⟨(R u30 Z1115 30),Z6044,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1887,Z6842,Z1887,Z1887⟩,⟨(R Z2760 u56 56),Z7633,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z392,(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),Z392,Z392⟩,⟨Z1353,(R Z6248 u16 16),Z1353,Z1353⟩,⟨(R u120 Z2081 120),(R Z6997 u118 118),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z596,Z5268,Z596,Z596⟩,⟨(R u30 Z1472 30),Z6438,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7303 u16 16) u118 118),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z5759,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1768,(R Z6765 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z7436,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4913 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),Z6090,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1959,Z6875,Z1959,Z1959⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7695,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5130 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,Z6294,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3158⟩,⟨⟨Z615,Z5441,Z615,Z615⟩,⟨(R Z1517 u94 94),Z6494,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2308 45),(R Z7322 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u20 Z1015 20),(R Z5966 u16 16),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u107 Z1818 107),Z6787,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z7479 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z348,Z5004,Z348,Z348⟩,⟨Z1287,Z6142,Z1287,Z1287⟩,⟨(R Z1994 u118 118),(R Z6922 u16 16),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u60 Z2959 60),(R Z7819 u118 118),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z489,(R (R Z5152 u14 14) u78 78),Z489,Z489⟩,⟨Z1409,(R Z6336 u118 118),Z1409,Z1409⟩,⟨Z2202,(R Z7175 u16 16),Z2202,Z2202⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5532 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,(R Z6556 u118 118),Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z7343 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4756 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1097 30),Z6002,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1866,Z6811,Z1866,Z1866⟩,⟨(R (R Z2678 u84 84) u124 124),Z7558,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z5089 u14 14) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u30 Z1319 30),Z6190,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2049,Z6959,Z2049,Z2049⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z5182 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1432 60),Z6392,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2230 107),Z7238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3326⟩,⟨⟨Z810,(R (R Z5571 u23 23) u87 87),Z810,Z810⟩,⟨Z1610,Z6646,Z1610,Z1610⟩,⟨(R Z2381 u78 78),(R Z7375 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),(R (R Z5586 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1620 u87 87),(R Z6676 u118 118),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7384 u16 16) u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4762 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1103 30),Z6010,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1875,Z6819,Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z7573,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,(R (R Z5095 u14 14) u78 78),Z380,Z380⟩,⟨(R u30 Z1326 30),Z6214,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2056,Z6971,Z2056,Z2056⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z556 107),(R (R Z5223 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1451,Z6410,Z1451,Z1451⟩,⟨(R u107 Z2236 107),Z7252,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z962 u17 17) u23 23),Z5710,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1668,(R Z6727 u118 118),Z1668,Z1668⟩,⟨(R u49 Z2499 49),Z7418,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z271 u14 14),Z4860,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1142 u94 94),Z6058,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1924 109),Z6856,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2818 120),(R Z7648 u118 118),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z397,(R (R Z5116 u14 14) u78 78),Z397,Z397⟩,⟨(R Z1359 u94 94),(R Z6262 u16 16),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2086,(R Z7018 u118 118),Z2086,Z2086⟩,(R u45 Z3121 45)⟩,⟨⟨Z604,Z5284,Z604,Z604⟩,⟨Z1503,Z6456,Z1503,Z1503⟩,⟨(R u107 Z2269 107),(R Z7309 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3845,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z999 20),Z5769,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1774,(R Z6771 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7448,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z4927,Z300,Z300⟩,⟨(R (R Z1248 u84 84) u87 87),Z6110,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1970,Z6891,Z1970,Z1970⟩,⟨(R u49 Z2898 49),Z7749,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5138 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z6304,Z1393,Z1393⟩,⟨Z2175,(R Z7065 u16 16),Z2175,Z2175⟩,(R u128 Z3196 128)⟩,⟨⟨(R u45 Z633 45),Z5483,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1524 30),Z6514,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2314 109),(R (R Z7328 u16 16) u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3881,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1067 u17 17),Z5976,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R Z1833 u97 97),Z6794,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2605 113),Z7506,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,(R (R Z5060 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1302 u81 81),(R Z6156 u118 118),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2017,Z6932,Z2017,Z2017⟩,Z2979⟩,⟨⟨Z505,(R (R Z5164 u14 14) u78 78),Z505,Z505⟩,⟨(R u60 Z1417 60),Z6358,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2212 43),(R Z7183 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z755,(R (R Z5541 u23 23) u87 87),Z755,Z755⟩,⟨Z1579,Z6605,Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R Z7354 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,Z5615,Z828,Z828⟩,⟨(R Z1624 u87 87),Z6684,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2435,(R Z7389 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4770 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z6018,Z1107,Z1107⟩,⟨Z1879,Z6824,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7612,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,(R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87),Z384,Z384⟩,⟨Z1337,(R Z6234 u16 16),Z1337,Z1337⟩,⟨Z2064,Z6977,Z2064,Z2064⟩,(R u107 Z3044 107)⟩,⟨⟨Z579,(R (R Z5233 u23 23) u87 87),Z579,Z579⟩,⟨(R (R Z1463 u84 84) u124 124),Z6422,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),(R Z7295 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z5723,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R Z1672 u94 94),Z6742,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2508 113),Z7427,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,(R (R Z4906 u14 14) u78 78),Z277,Z277⟩,⟨(R (R Z1146 u94 94) u118 118),Z6072,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u109 Z1936 109),Z6864,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7668,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z401,(R (R Z5121 u14 14) u78 78),Z401,Z401⟩,⟨Z1365,(R Z6272 u16 16),Z1365,Z1365⟩,⟨Z2090,(R Z7027 u118 118),Z2090,Z2090⟩,(R u109 Z3141 109)⟩,⟨⟨Z608,(R (R Z5420 u23 23) u87 87),Z608,Z608⟩,⟨Z1507,Z6474,Z1507,Z1507⟩,⟨(R u107 Z2275 107),(R Z7314 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1003 20),Z5826,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1779 u97 97),(R Z6777 u16 16),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7464 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z330,(R (R Z4970 u23 23) u87 87),Z330,Z330⟩,⟨(R Z1278 u17 17),Z6118,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1982,Z6911,Z1982,Z1982⟩,⟨(R u113 Z2928 113),Z7757,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z469,(R (R Z5143 u14 14) u78 78),Z469,Z469⟩,⟨Z1398,Z6312,Z1398,Z1398⟩,⟨Z2193,Z7108,Z2193,Z2193⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5515 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1532 30),Z6540,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2319 109),(R Z7335 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3522⟩⟩,⟨⟨⟨Z178,Z3885,Z178,Z178⟩,⟨Z1088,Z5984,Z1088,Z1088⟩,⟨Z1853,Z6800,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7525,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,(R (R Z5065 u14 14) u78 78),Z359,Z359⟩,⟨Z1307,(R Z6172 u16 16),Z1307,Z1307⟩,⟨Z2035,Z6940,Z2035,Z2035⟩,Z2991⟩,⟨⟨Z509,(R (R Z5170 u14 14) u78 78),Z509,Z509⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6372,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u43 Z2223 43),Z7194,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z772,(R (R Z5549 u23 23) u87 87),Z772,Z772⟩,⟨Z1588,(R Z6616 u118 118),Z1588,Z1588⟩,⟨(R u45 Z2337 45),(R (R Z7358 u16 16) u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3733,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z926,Z5642,Z926,Z926⟩,⟨(R u30 Z1636 30),Z6716,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7401,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4816 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1112 30),(R Z6038 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1884,Z6833,Z1884,Z1884⟩,⟨(R Z2757 u56 56),(R Z7619 u118 118),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z389,(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),Z389,Z389⟩,⟨Z1347,(R Z6242 u16 16),Z1347,Z1347⟩,⟨Z2077,Z6994,Z2077,Z2077⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z591 u16 16),Z5247,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1467 30),Z6432,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7300 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z5754,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1754 u33 33),Z6758,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7431,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z289,(R (R Z4910 u14 14) u78 78),Z289,Z289⟩,⟨(R u20 Z1213 20),Z6084,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1953,Z6871,Z1953,Z1953⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7678 u118 118),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z405,(R (R Z5127 u14 14) u78 78),Z405,Z405⟩,⟨Z1385,(R (R Z6280 u16 16) u118 118),Z1385,Z1385⟩,⟨(R u120 Z2094 120),(R Z7053 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u109 Z3150 109)⟩,⟨⟨Z612,(R (R Z5426 u23 23) u87 87),Z612,Z612⟩,⟨(R Z1514 u94 94),Z6484,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2300 45),(R Z7318 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1007 20),Z5958,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1784,Z6783,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7474,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z4981,Z341,Z341⟩,⟨Z1283,Z6132,Z1283,Z1283⟩,⟨Z1991,(R Z6918 u16 16),Z1991,Z1991⟩,⟨Z2942,Z7797,Z2942,Z2942⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z5149 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1404,Z6330,Z1404,Z1404⟩,⟨Z2198,(R Z7163 u118 118),Z2198,Z2198⟩,(R u128 Z3241 128)⟩,⟨⟨Z724,(R (R Z5526 u23 23) u87 87),Z724,Z724⟩,⟨(R u30 Z1541 30),Z6550,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2323 109),(R (R Z7339 u16 16) u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3553⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4753 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1093 u81 81),Z5992,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1862,Z6804,Z1862,Z1862⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7552,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z366,(R (R Z5071 u14 14) u78 78),Z366,Z366⟩,⟨(R u30 Z1314 30),Z6182,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2046,Z6947,Z2046,Z2046⟩,(R Z2995 u124 124)⟩,⟨⟨(R u43 Z522 43),(R (R Z5176 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 Z1429 60),(R Z6386 u118 118),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2227 107),Z7227,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3322⟩,⟨⟨Z776,(R (R Z5561 u23 23) u87 87),Z776,Z776⟩,⟨Z1604,Z6634,Z1604,Z1604⟩,⟨(R u109 Z2360 109),(R Z7372 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5671,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u128 Z1658 128),Z6721,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2483,(R Z7407 u118 118),Z2483,Z2483⟩⟩,⟨⟨Z247,(R (R Z4825 u23 23) u87 87),Z247,Z247⟩,⟨Z1122,Z6046,Z1122,Z1122⟩,⟨Z1888,Z6843,Z1888,Z1888⟩,⟨Z2787,Z7638,Z2787,Z2787⟩⟩,⟨⟨Z393,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),Z393,Z393⟩,⟨(R Z1354 u94 94),(R Z6250 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2082,Z6999,Z2082,Z2082⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z597,Z5269,Z597,Z597⟩,⟨(R u30 Z1473 30),Z6442,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2249 43),(R Z7304 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z5761,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1769,(R Z6766 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2526 49),Z7438,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,(R (R Z4914 u14 14) u78 78),Z296,Z296⟩,⟨Z1241,Z6094,Z1241,Z1241⟩,⟨Z1961,Z6876,Z1961,Z1961⟩,⟨(R u120 Z2885 120),Z7743,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5132 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z6296,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u30 Z3167 30)⟩,⟨⟨Z616,Z5473,Z616,Z616⟩,⟨Z1518,Z6496,Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R Z7324 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1042,(R Z5968 u16 16),Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z6788,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z7480,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u87 87),Z5006,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,Z6148,Z1292,Z1292⟩,⟨(R Z1995 u118 118),(R Z6926 u16 16),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u60 Z2962 60),(R Z7823 u118 118),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z495,(R (R Z5155 u14 14) u78 78),Z495,Z495⟩,⟨Z1410,Z6340,Z1410,Z1410⟩,⟨Z2203,(R Z7176 u16 16),Z2203,Z2203⟩,Z3263⟩,⟨⟨(R Z749 u16 16),(R (R Z5535 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1573,Z6560,Z1573,Z1573⟩,⟨(R u109 Z2327 109),(R Z7345 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3575⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4757 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1098,Z6005,Z1098,Z1098⟩,⟨Z1867,Z6812,Z1867,Z1867⟩,⟨Z2681,(R Z7562 u118 118),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z5090 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1320 30),Z6194,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2050,Z6961,Z2050,Z2050⟩,Z2999⟩,⟨⟨(R u107 Z547 107),(R (R Z5185 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6394,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u107 Z2232 107),Z7240,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨Z811,(R (R Z5572 u23 23) u87 87),Z811,Z811⟩,⟨Z1611,(R Z6658 u118 118),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7377 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3683,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z825 u78 78),Z5608,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1621,Z6678,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7385 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4763 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1104 30),Z6012,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1876,Z6821,Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7574 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z381,(R (R Z5096 u14 14) u78 78),Z381,Z381⟩,⟨Z1327,(R Z6218 u118 118),Z1327,Z1327⟩,⟨Z2058,Z6972,Z2058,Z2058⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z5224 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1460 u84 84),Z6412,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u107 Z2237 107),Z7255,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z5715,Z982,Z982⟩,⟨(R u128 Z1669 128),Z6729,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7419 u118 118),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4866,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1143 u94 94) u118 118),Z6062,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u109 Z1925 109),Z6857,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2819 120),Z7661,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z398,(R (R Z5117 u14 14) u78 78),Z398,Z398⟩,⟨Z1360,(R Z6264 u16 16),Z1360,Z1360⟩,⟨(R u120 Z2087 120),Z7022,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u109 Z3134 109)⟩,⟨⟨Z605,Z5301,Z605,Z605⟩,⟨Z1504,Z6462,Z1504,Z1504⟩,⟨(R u107 Z2270 107),(R Z7310 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),Z5774,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1775,(R Z6773 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7449 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,(R (R Z4966 u23 23) u87 87),Z309,Z309⟩,⟨Z1254,Z6112,Z1254,Z1254⟩,⟨Z1973,Z6895,Z1973,Z1973⟩,⟨(R u49 Z2902 49),(R Z7750 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5139 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,Z6306,Z1394,Z1394⟩,⟨Z2176,(R Z7066 u16 16),Z2176,Z2176⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u45 Z634 45),Z5489,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1526 30),Z6516,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2315 109),(R Z7330 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3512⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,⟨Z1076,Z5978,Z1076,Z1076⟩,⟨Z1837,Z6795,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z7507,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,(R (R Z5061 u14 14) u78 78),Z354,Z354⟩,⟨(R Z1304 u81 81),Z6160,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2018,Z6933,Z2018,Z2018⟩,Z2982⟩,⟨⟨(R Z506 u78 78),(R (R Z5165 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u20 Z1418 20),Z6362,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u43 Z2213 43),(R Z7186 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z758,(R (R Z5542 u23 23) u87 87),Z758,Z758⟩,⟨Z1582,Z6608,Z1582,Z1582⟩,⟨(R u45 Z2332 45),(R Z7355 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z5617,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1625,(R Z6694 u118 118),Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R Z7390 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4799 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1109 30),Z6022,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1881,(R Z6825 u118 118),Z1881,Z1881⟩,⟨(R Z2731 u118 118),Z7613,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z385,(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),Z385,Z385⟩,⟨Z1341,(R Z6236 u16 16),Z1341,Z1341⟩,⟨Z2067,(R Z6978 u118 118),Z2067,Z2067⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z586 u16 16),(R (R Z5234 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6426,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2241 107),(R Z7296 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5730,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1731,Z6743,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z7428,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87),Z283,Z283⟩,⟨(R (R Z1147 u94 94) u118 118),Z6074,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R Z1939 u97 97),(R Z6865 u118 118),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u120 Z2872 120),(R Z7669 u118 118),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z402,(R (R Z5122 u14 14) u78 78),Z402,Z402⟩,⟨Z1371,(R Z6274 u16 16),Z1371,Z1371⟩,⟨(R u120 Z2091 120),Z7028,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u109 Z3143 109)⟩,⟨⟨Z609,(R (R Z5421 u23 23) u87 87),Z609,Z609⟩,⟨Z1509,Z6476,Z1509,Z1509⟩,⟨(R u107 Z2277 107),(R Z7315 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1004 20),Z5838,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1780 u97 97),Z6779,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2552 113),Z7468,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,(R (R Z4974 u23 23) u87 87),Z331,Z331⟩,⟨(R Z1279 u17 17),Z6124,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1984,Z6912,Z1984,Z1984⟩,⟨(R u113 Z2930 113),(R Z7759 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,(R (R Z5146 u14 14) u78 78),Z475,Z475⟩,⟨Z1399,Z6318,Z1399,Z1399⟩,⟨Z2195,Z7112,Z2195,Z2195⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z5519 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1534 30),Z6542,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2320 109),(R Z7336 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3525⟩⟩,⟨⟨⟨Z180,Z3886,Z180,Z180⟩,⟨(R (R Z1089 u81 81) u87 87),Z5986,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1856,Z6801,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,(R (R Z5066 u14 14) u78 78),Z360,Z360⟩,⟨(R u30 Z1308 30),Z6174,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2038,Z6941,Z2038,Z2038⟩,Z2992⟩,⟨⟨(R Z510 u78 78),(R (R Z5171 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1423 60),Z6374,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2224 43),Z7196,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3317⟩,⟨⟨Z773,(R (R Z5550 u23 23) u87 87),Z773,Z773⟩,⟨Z1591,Z6620,Z1591,Z1591⟩,⟨(R u109 Z2356 109),(R Z7359 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z927,Z5653,Z927,Z927⟩,⟨(R (R Z1650 u16 16) u64 64),Z6717,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u128 Z2477 128),Z7403,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4818 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1113 30),(R Z6040 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1885,Z6834,Z1885,Z1885⟩,⟨(R Z2758 u56 56),(R Z7623 u118 118),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z390,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),Z390,Z390⟩,⟨Z1348,(R Z6245 u16 16),Z1348,Z1348⟩,⟨(R u120 Z2078 120),Z6995,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z593,Z5248,Z593,Z593⟩,⟨(R u30 Z1468 30),(R Z6434 u118 118),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2246 43),(R Z7301 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z5755,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1755 u33 33),Z6759,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨Z2522,Z7432,Z2522,Z2522⟩⟩,⟨⟨Z292,(R (R Z4911 u14 14) u78 78),Z292,Z292⟩,⟨Z1215,(R Z6086 u118 118),Z1215,Z1215⟩,⟨Z1955,Z6872,Z1955,Z1955⟩,⟨(R u120 Z2876 120),Z7680,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z406,(R (R Z5128 u14 14) u78 78),Z406,Z406⟩,⟨Z1386,(R Z6284 u16 16),Z1386,Z1386⟩,⟨(R u120 Z2095 120),(R Z7054 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u109 Z3151 109)⟩,⟨⟨Z613,(R (R Z5429 u23 23) u87 87),Z613,Z613⟩,⟨(R Z1515 u94 94),Z6486,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2301 45),(R Z7320 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1008 20),Z5960,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u43 Z1789 43),Z6785,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2574 u118 118),(R Z7475 u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z344,Z4992,Z344,Z344⟩,⟨Z1284,Z6138,Z1284,Z1284⟩,⟨(R Z1992 u118 118),(R Z6919 u16 16),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2946,Z7798,Z2946,Z2946⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z5150 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1407,Z6332,Z1407,Z1407⟩,⟨Z2199,(R Z7173 u16 16),Z2199,Z2199⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5530 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 (R Z1544 u14 14) 30),Z6552,(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u109 Z2324 109),(R Z7340 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3557⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1094 u81 81) u87 87),Z5998,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1863,Z6806,Z1863,Z1863⟩,⟨(R u120 Z2660 120),(R Z7553 u118 118),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z369,(R (R Z5072 u14 14) u78 78),Z369,Z369⟩,⟨Z1317,Z6186,Z1317,Z1317⟩,⟨Z2047,Z6953,Z2047,Z2047⟩,(R Z2996 u124 124)⟩,⟨⟨(R u43 Z531 43),(R (R Z5177 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u20 Z1430 20),(R Z6388 u118 118),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2228 107),Z7228,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3323⟩,⟨⟨Z808,(R (R Z5564 u23 23) u87 87),Z808,Z808⟩,⟨Z1605,(R Z6638 u118 118),Z1605,Z1605⟩,⟨(R u109 Z2361 109),(R (R Z7373 u16 16) u118 118),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5678,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,⟨(R u49 Z2491 49),Z7408,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z4828,Z263,Z263⟩,⟨Z1124,Z6050,Z1124,Z1124⟩,⟨Z1889,(R Z6844 u118 118),Z1889,Z1889⟩,⟨(R (R Z2810 u23 23) u56 56),Z7644,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z394,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),Z394,Z394⟩,⟨(R Z1355 u94 94),(R Z6252 u16 16),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u120 Z2083 120),Z7011,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨(R u30 Z1474 30),Z6450,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7305 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R u20 Z996 20),Z5766,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1770,(R Z6767 u16 16),Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z7442,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4915 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1242 120),Z6102,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1962,(R Z6879 u118 118),Z1962,Z1962⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z7744 u118 118),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5133 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z6298,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u30 Z3176 30)⟩,⟨⟨Z617,Z5474,Z617,Z617⟩,⟨(R u30 Z1520 30),Z6504,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2311 45),(R Z7325 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3874,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1063 u17 17) u23 23),Z5970,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R u107 Z1827 107),(R Z6789 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z7484 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u87 87),Z5042,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1293,Z6150,Z1293,Z1293⟩,⟨Z1996,(R Z6927 u16 16),Z1996,Z1996⟩,⟨Z2965,(R Z7833 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z499,(R (R Z5156 u14 14) u78 78),Z499,Z499⟩,⟨Z1411,Z6342,Z1411,Z1411⟩,⟨Z2204,(R Z7177 u16 16),Z2204,Z2204⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z751,(R (R Z5536 u23 23) u87 87),Z751,Z751⟩,⟨Z1575,Z6562,Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R Z7347 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3578⟩⟩,⟨⟨⟨Z194,(R (R Z4758 u14 14) u78 78),Z194,Z194⟩,⟨Z1099,Z6006,Z1099,Z1099⟩,⟨Z1870,Z6813,Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z7568,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z5091 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1322,Z6202,Z1322,Z1322⟩,⟨Z2051,Z6965,Z2051,Z2051⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u107 Z548 107),(R (R Z5192 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1440,Z6396,Z1440,Z1440⟩,⟨(R u107 Z2233 107),Z7242,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3331⟩,⟨⟨Z812,(R (R Z5575 u23 23) u87 87),Z812,Z812⟩,⟨Z1614,(R Z6660 u118 118),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7378 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34212 ok34212)
