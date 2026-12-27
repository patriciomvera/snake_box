import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s14451 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900818889574252596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 125908377215173) (lf 7852679219) (lf 1008916280780783688)) (node (node (lf 24740957921293) (lf 109959216758856) (lf 24740957921293) (lf 24740957921293)) (lf 1071971074416623758) (lf 3211529) (lf 983056)) (node (node (lf 1253401) (lf 127554355527716) (lf 1253401) (lf 1253401)) (lf 14564368537) (lf 3490139) (lf 139648178307096)) (node (lf 59926403964965) (lf 15638241477) (lf 1135014318682636312) (lf 360488))) (node (node (node (lf 1409392645) (lf 1135006070466347060) (lf 1409392645) (lf 1409392645)) (lf 57729259970569) (lf 112434676557187076642734132) (lf 1144052854756982908)) (node (node (lf 9961593097067773902854) (lf 9298167936022699835476) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 62127843418129) (lf 3522845) (lf 1135020364117164048)) (node (node (lf 10671579283) (lf 129757942218856) (lf 10671579283) (lf 10671579283)) (lf 137453719077018) (lf 3482023) (lf 1134990677303558168)) (node (lf 11289920812058490978322) (lf 66528037642313) (lf 10603749406) (lf 927851479636181032))) (node (node (node (lf 2617368583) (lf 13691125836) (lf 2617368583) (lf 2617368583)) (lf 5302231115) (lf 2056315) (lf 8053293072)) (node (node (lf 12013707411) (lf 130851011411976) (lf 12013707411) (lf 12013707411)) (lf 12544308438262711230484) (lf 3178809) (lf 6862900447727854010392)) (node (node (lf 10671571094) (lf 134152364916786) (lf 10671571094) (lf 10671571094)) (lf 16980353229) (lf 3506557) (lf 837756396002148382)) (node (lf 134702322458773) (lf 15906726059) (lf 13087703092) (lf 138546787516456))) (node (node (node (lf 109960357789828) (lf 983152) (lf 109960357789828) (lf 109960357789828)) (lf 130306155323533) (lf 16980549869) (lf 8053391376)) (node (node (lf 117110136283269) (lf 9003074034455920082956) (lf 117110136283269) (lf 117110136283269)) (lf 1630359) (lf 3457357) (lf 1143997876691894296)) (node (lf 1026919682161262724) (lf 1876131) (lf 112163272884240) (lf 138549069316126)) (node (lf 137451504287898) (lf 1135037413930598604) (lf 13826023502) (lf 109958679560236)))) (node (node (node (node (lf 1335429) (lf 9371864822732938641460) (lf 1335429) (lf 1335429)) (lf 5302198343) (lf 2007157) (lf 954875284275494988)) (node (node (lf 81000834017446539126980612) (lf 9298086866831360507980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 62127843434573) (lf 3375377) (lf 102262098051088)) (node (node (lf 84122707067016) (lf 127554489745446) (lf 84122707067016) (lf 84122707067016)) (lf 761931) (lf 3440993) (lf 837753101628162072)) (node (lf 1351139264859291660) (lf 15906676901) (lf 1597468) (lf 98963563118632))) (node (node (node (lf 9463472261) (lf 112162668904506) (lf 9463472261) (lf 9463472261)) (lf 99135754527527676485861384) (lf 1135041812513980628) (lf 810731499300257808)) (node (node (lf 13892706439) (lf 1144030862041284692) (lf 13892706439) (lf 13892706439)) (lf 62128917192721) (lf 3473695) (lf 1144037459110920208)) (node (node (lf 12550627467) (lf 91270471270436) (lf 12550627467) (lf 12550627467)) (lf 6510321693) (lf 3252619) (lf 109955994943516)) (node (lf 1089970077883973778) (lf 108807751488355205487820872) (lf 327715) (lf 1135017065582231592))) (node (node (node (lf 13355835527) (lf 116562057658446) (lf 13355835527) (lf 13355835527)) (lf 13893197963) (lf 8523833403) (lf 900806791724777488)) (node (node (lf 46731190509587) (lf 8560226073697495678984) (lf 46731190509587) (lf 46731190509587)) (lf 1098997070629994644) (lf 3547567) (lf 9297870665461944008728)) (node (lf 303139) (lf 1585320401323098192) (lf 3408255) (lf 1144001175226777630)) (node (lf 134152566636692) (lf 68727060930667) (lf 98966986162228) (lf 1135006070465789996))) (node (node (node (lf 2885787659) (lf 139654889193596) (lf 2885787659) (lf 2885787659)) (lf 8707800064226900869260) (lf 1720444884832141422) (lf 12080021520)) (node (node (lf 954862087049461892) (lf 129751902421006) (lf 954862087049461892) (lf 954862087049461892)) (lf 6510288981) (lf 3440975) (lf 7600869289869380583448)) (node (lf 2751782949) (lf 1990891) (lf 10939727888) (lf 837756400163045406)) (node (lf 21341651002) (lf 17114718443) (lf 1335408) (lf 8053981228)))) (node (node (node (node (lf 1597575) (lf 954862084565925940) (lf 1597575) (lf 1597575)) (lf 98531217785703672605851654) (lf 68727597867093) (lf 1144026468625399884)) (node (node (lf 13691363466) (lf 9372081008709192351820) (lf 13691363466) (lf 13691363466)) (lf 44535523123217) (lf 3391763) (lf 1135017065582231568)) (node (node (lf 118757524684936) (lf 1605700) (lf 118757524684936) (lf 118757524684936)) (lf 614427) (lf 3539297) (lf 8265069170114444247064)) (node (lf 1958059) (lf 1892455) (lf 116561319460892) (lf 13422362664))) (node (node (node (lf 10000375941) (lf 12483231802) (lf 10000375941) (lf 10000375941)) (lf 128107132035209) (lf 2023543) (lf 918817891967762448)) (node (node (lf 44531361898509) (lf 139646433427568) (lf 44531361898509) (lf 44531361898509)) (lf 123709085556937) (lf 3211559) (lf 138546787581968)) (node (node (lf 1279072873654468628) (lf 8560090981101837107236) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 8389369933) (lf 3506553) (lf 139646432772124)) (node (lf 3557187605) (lf 128108541542600) (lf 13087146024) (lf 112158239719464))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 100344237589254090412032012) (lf 9372081034555501134010) (lf 1144001175226662928)) (node (node (lf 46732801187861) (lf 129751768203276) (lf 46732801187861) (lf 46732801187861)) (lf 729111) (lf 3342661) (lf 83570937102360)) (node (lf 1351843) (lf 123709823844560) (lf 3539327) (lf 9371756724247253647390)) (node (lf 171527303921688) (lf 62129722466349) (lf 1135014320561684532) (lf 13825065004))) (node (node (node (lf 13624254603) (lf 102262635364410) (lf 13624254603) (lf 13624254603)) (lf 12322920481182758551622) (lf 2072801) (lf 98964099989520)) (node (node (lf 1677910023) (lf 129752305074196) (lf 1677910023) (lf 1677910023)) (lf 6510288969) (lf 3424597) (lf 9371756720948718764056)) (node (lf 2751766537) (lf 1990819) (lf 107212584484888) (lf 900806794946347038)) (node (lf 1614019) (lf 1144045712696983758) (lf 16912449571) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 9371954894725486215220) (lf 1597587) (lf 1597587)) (lf 8486430125394151096454) (lf 68727329300565) (lf 123158389456992)) (node (node (lf 17043571204107) (lf 1144027563506401358) (lf 17043571204107) (lf 17043571204107)) (lf 62127843418185) (lf 3391773) (lf 112158239719440)) (node (node (lf 1946378259) (lf 1949806) (lf 1946378259) (lf 1946378259)) (lf 2056413) (lf 3309929) (lf 9298113859841822457880)) (node (lf 16040419471) (lf 15638257831) (lf 138551552344092) (lf 917544))) (node (node (node (lf 13221666949) (lf 13422690376) (lf 13221666949) (lf 13221666949)) (lf 8560262138234951729288) (lf 139654554599654) (lf 1134990677302771728)) (node (node (lf 1225023080250834952) (lf 90169080578056) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1744981) (lf 3391789) (lf 711652306692849688)) (node (node (lf 1302559) (lf 8560226089090658467876) (lf 1302559) (lf 1302559)) (lf 15101305037) (lf 3391869) (lf 14227767324)) (node (lf 7852171285) (lf 15638233288) (lf 8053424163) (lf 1008922871206674472))) (node (node (node (lf 110511187370119) (lf 139652204838996) (lf 110511187370119) (lf 110511187370119)) (lf 100344827939109294114897932) (lf 1711436586065756252) (lf 113254932480016)) (node (node (lf 117110136283283) (lf 93467883945996) (lf 117110136283283) (lf 117110136283283)) (lf 1777863) (lf 3244363) (lf 918817891967926296)) (node (lf 88255274414891845003001860) (lf 1892581) (lf 1335312) (lf 113260301500446)) (node (lf 102816351084699) (lf 1135037413930598604) (lf 12483584058) (lf 983084))) (node (node (node (lf 13624500363) (lf 927851482454802504) (lf 13624500363) (lf 13624500363)) (lf 131405532684431) (lf 3227907) (lf 13422362640)) (node (node (lf 10671562903) (lf 9003074038853966594068) (lf 10671562903) (lf 10671562903)) (lf 5973286937) (lf 3424599) (lf 116558433779736)) (node (lf 10994736873683535806474) (lf 7852564549) (lf 900827138058944536) (lf 927828392710619166)) (node (lf 46734412161093) (lf 62129722695761) (lf 17046683715) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 9298059832039456702516) (lf 1106053) (lf 1106053)) (lf 117111478853765) (lf 16846332147) (lf 109964249923656)) (node (node (lf 42333143965709) (lf 1144024264971583560) (lf 42333143965709) (lf 42333143965709)) (lf 1071970524325265550) (lf 3178765) (lf 16912449552)) (node (node (lf 1677910025) (lf 129753378816036) (lf 1677910025) (lf 1677910025)) (lf 15101272265) (lf 3318163) (lf 7379535382582227583000)) (node (lf 59926403964941) (lf 15638241445) (lf 1144021517937393688) (lf 8053424168))) (node (node (node (lf 4630618117) (lf 1144013269855305780) (lf 4630618117) (lf 4630618117)) (lf 99135754527527676485877828) (lf 134706483601589) (lf 1144052856904466556)) (node (node (lf 10671480971) (lf 9371954912317672259668) (lf 10671480971) (lf 10671480971)) (lf 62128917192777) (lf 3359007) (lf 123152819290128)) (node (node (lf 10671579275) (lf 130857453863016) (lf 10671579275) (lf 10671579275)) (lf 6510321749) (lf 3506545) (lf 1143997876692516888)) (node (lf 102816485367955) (lf 66528037642281) (lf 13087522846) (lf 954873077803057192))) (node (node (node (lf 9597689991) (lf 13691191372) (lf 9597689991) (lf 9597689991)) (lf 5302214667) (lf 8523849851) (lf 810734797835190288)) (node (node (lf 801725406134829203) (lf 90169080578056) (lf 801725406134829203) (lf 801725406134829203)) (lf 1098999269854716100) (lf 3359035) (lf 7600770210677578252312)) (node (node (lf 10671571086) (lf 129757942218856) (lf 10671571086) (lf 10671571086)) (lf 1135030266232471756) (lf 3539325) (lf 1144001175226744862)) (node (lf 99517749035156) (lf 16846250155) (lf 918833290969448500) (lf 12080021548))) (node (node (node (lf 109961364447366) (lf 16912449648) (lf 109961364447366) (lf 109961364447366)) (lf 130305886822541) (lf 16980484317) (lf 138546786926608)) (node (node (lf 810731505810817156) (lf 90169483231246) (lf 810731505810817156) (lf 810731505810817156)) (lf 2023575) (lf 3490125) (lf 98966247473176)) (node (lf 10847144904496058220550) (lf 1925351) (lf 113260637044752) (lf 139648580960286)) (node (lf 137451504222362) (lf 138554371768524) (lf 14228676692) (lf 109959216431148)))) (node (node (node (node (lf 1597573) (lf 8265069185507607035956) (lf 1597573) (lf 1597573)) (lf 6912811079) (lf 68727597867123) (lf 1008918479804039244)) (node (node (lf 9463480452) (lf 1008918474234003532) (lf 9463480452) (lf 9463480452)) (lf 44535523155985) (lf 3408145) (lf 102262634922000)) (node (node (lf 972861642219094152) (lf 129753513033766) (lf 972861642219094152) (lf 972861642219094152)) (lf 1007709) (lf 3473761) (lf 9371783742546483036184)) (node (lf 1351139264859242508) (lf 16443547845) (lf 109964249595932) (lf 98964099989544))) (node (node (node (lf 10000343173) (lf 113262180548666) (lf 10000343173) (lf 10000343173)) (lf 114912455614601) (lf 1135041812513980596) (lf 10200743952)) (node (node (lf 13892837519) (lf 1135023662652391508) (lf 13892837519) (lf 13892837519)) (lf 114912858317001) (lf 3522847) (lf 8053981200)) (node (node (lf 837756402512576650) (lf 93469494558756) (lf 837756402512576650) (lf 837756402512576650)) (lf 6241820749) (lf 3408249) (lf 113254932480028)) (node (lf 1089973376418857106) (lf 108807456308923179341512744) (lf 548904) (lf 1144024264971190312))) (node (node (node (lf 1122313) (lf 13825343566) (lf 1122313) (lf 1122313)) (lf 1679437) (lf 16980598971) (lf 927828389891653648)) (node (node (lf 29139004497941) (lf 7674512144379207122956) (lf 29139004497941) (lf 29139004497941)) (lf 1098999269653250196) (lf 3195205) (lf 810731499300388888)) (node (lf 319523) (lf 193520556802136) (lf 3441023) (lf 98966650126366)) (node (lf 8120606761) (lf 68727060930661) (lf 98966986227764) (lf 12482723884))) (node (node (node (lf 9597722763) (lf 8265096210403906191418) (lf 9597722763) (lf 9597722763)) (lf 8707854109071898132620) (lf 140204511772910) (lf 918833285130780688)) (node (node (lf 954862087250813060) (lf 130851414065166) (lf 954862087250813060) (lf 954862087250813060)) (lf 5973385289) (lf 3457359) (lf 810731503327019032)) (node (lf 22542605918217) (lf 1925315) (lf 138551552344080) (lf 9297996769550045495326)) (node (lf 565315) (lf 16040943823) (lf 917571) (lf 102266661453876)))) (node (node (node (node (lf 1204363) (lf 954862085102796852) (lf 1204363) (lf 1204363)) (lf 13893181639) (lf 68727597867061) (lf 1008919579315667022)) (node (node (lf 112159649513604) (lf 1008919573745631310) (lf 112159649513604) (lf 112159649513604)) (lf 62128917192783) (lf 3178773) (lf 927853678659469328)) (node (node (lf 118757524668552) (lf 1704016) (lf 118757524668552) (lf 118757524668552)) (lf 1007643) (lf 3228003) (lf 927825094175735832)) (node (lf 1368207) (lf 7449944167) (lf 123158389325852) (lf 13690830888))) (node (node (node (lf 11074117765) (lf 138550948364346) (lf 11074117765) (lf 11074117765)) (lf 8560262142083443769540) (lf 8523817079) (lf 927825091356721168)) (node (node (lf 44531361898505) (lf 1144052852273938544) (lf 44531361898505) (lf 44531361898505)) (lf 123159329751244) (lf 3162411) (lf 139646433427472)) (node (node (lf 1279072873654468620) (lf 127554355527716) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 6241755165) (lf 3187075) (lf 360476)) (node (lf 7852171315) (lf 15638249700) (lf 360483) (lf 1135019264605519912))) (node (node (node (lf 40134926016521) (lf 14227996756) (lf 40134926016521) (lf 40134926016521)) (lf 100344827885064449117683724) (lf 2072701) (lf 327696)) (node (node (lf 83418980840614172431630340) (lf 130851279847436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 974919) (lf 3162439) (lf 10200907800)) (node (lf 1368227) (lf 843877) (lf 107212584452112) (lf 102265185058846)) (node (lf 1531963) (lf 68726792233005) (lf 1144013272338382900) (lf 14227767340))) (node (node (node (lf 10403045515) (lf 1135009369001230394) (lf 10403045515) (lf 10403045515)) (lf 12322785372643846045710) (lf 17047716064) (lf 1135006070465789968)) (node (node (lf 2080563219) (lf 130851816718356) (lf 2080563219) (lf 2080563219)) (lf 8120967257) (lf 3473749) (lf 102264782405656)) (node (lf 7046766629) (lf 8929278100447367282850) (lf 83565836787736) (lf 918821193455861790)) (node (lf 1630403) (lf 62129856946281) (lf 16912449603) (lf 123157382692916)))) (node (node (node (node (lf 7158066364012550996100) (lf 98964100481076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1646665) (lf 68727329169461) (lf 1135030264486920288)) (node (node (lf 43431850270731) (lf 9372081009808703979598) (lf 43431850270731) (lf 43431850270731)) (lf 44535388905489) (lf 3440925) (lf 1135019264605519888)) (node (node (lf 1946378251) (lf 1998964) (lf 1946378251) (lf 1946378251)) (lf 1810587) (lf 3285391) (lf 83570937692184)) (node (lf 130853293572238) (lf 16040911047) (lf 139651063988252) (lf 983080))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (lf 8560262142083443769480) (lf 8121147509) (lf 1143997876691730448)) (node (node (lf 3422724115) (lf 1114120) (lf 3422724115) (lf 3422724115)) (lf 64327135043605) (lf 3457325) (lf 711652306961285144)) (node (node (lf 2080563215) (lf 8560226090190170095654) (lf 2080563215) (lf 2080563215)) (lf 16980386013) (lf 3416479) (lf 917532)) (node (lf 99517816152213) (lf 7315742795) (lf 139651063988268) (lf 116555749425192))) (node (node (node (lf 110511187370117) (lf 15033303136) (lf 110511187370117) (lf 110511187370117)) (lf 130306155323595) (lf 1711436586065690716) (lf 116553870016528)) (node (node (lf 99516071190661) (lf 127552744914956) (lf 99516071190661) (lf 99516071190661)) (lf 2023641) (lf 3293515) (lf 927825091356885016)) (node (lf 98967120789636) (lf 1925349) (lf 548880) (lf 116558836432926)) (node (lf 138001260109995) (lf 138554371817700) (lf 12482797626) (lf 16912449580))) (node (node (node (lf 1155085) (lf 9298086864632337252424) (lf 1155085) (lf 1155085)) (lf 1071971074416656582) (lf 3252619) (lf 13825064976)) (node (node (lf 10268893319) (lf 91270471270436) (lf 10268893319) (lf 10268893319)) (lf 8120901657) (lf 3359067) (lf 10201464856)) (node (lf 12550758539) (lf 7852564517) (lf 918841536568459288) (lf 1144001175227334686)) (node (lf 97926681079912863791333380) (lf 1657386792662171728) (lf 17047249022) (lf 139650057355316))))) (node (node (node (node (node (lf 1138821) (lf 918833287546896436) (lf 1138821) (lf 1138821)) (lf 117111747289221) (lf 16443662515) (lf 1135017070347386952)) (node (node (lf 42334217707533) (lf 8265069198701746569292) (lf 42334217707533) (lf 42334217707533)) (lf 1712209) (lf 3293453) (lf 17046683664)) (node (node (lf 1677893641) (lf 134151425392676) (lf 1677893641) (lf 1677893641)) (lf 15101272217) (lf 3375457) (lf 7527109335172172431384)) (node (lf 59926403915789) (lf 16443613413) (lf 98966985670684) (lf 12080021544))) (node (node (node (lf 4630683653) (lf 9372080995515052818484) (lf 4630683653) (lf 4630683653)) (lf 99135164195684672269221896) (lf 139104664330421) (lf 83564762955792)) (node (node (lf 13892706443) (lf 116556286525524) (lf 13892706443) (lf 13892706443)) (lf 53331750363153) (lf 3408159) (lf 123153356161040)) (node (node (lf 12550660251) (lf 134156257230956) (lf 12550660251) (lf 12550660251)) (lf 6510321741) (lf 3178869) (lf 9372080980121890029592)) (node (lf 837768498751226002) (lf 62129453998121) (lf 918821190502735902) (lf 1008916274136809512))) (node (node (node (lf 11208302727) (lf 138552156323916) (lf 11208302727) (lf 11208302727)) (lf 99740291179273090748661770) (lf 8389615723) (lf 10603446288)) (node (node (lf 1220629) (lf 91268592222216) (lf 1220629) (lf 1220629)) (lf 990910679573102740) (lf 3244351) (lf 711652311524687896)) (node (node (lf 10671538318) (lf 134156257230956) (lf 10671538318) (lf 10671538318)) (lf 1843297) (lf 3359103) (lf 10603560990)) (node (lf 134152566751396) (lf 15772246187) (lf 927840490224205876) (lf 918833285130780716))) (node (node (node (lf 109961364447364) (lf 17046683760) (lf 109961364447364) (lf 109961364447364)) (lf 8707854109071898132676) (lf 1139548161054703836) (lf 139646432772112)) (node (node (lf 954846693886673028) (lf 1163278) (lf 954846693886673028) (lf 954846693886673028)) (lf 135254427353238) (lf 3359055) (lf 7379508360984463310872)) (node (lf 1324114368157466630) (lf 1990887) (lf 10939662352) (lf 7822257243650597011486)) (node (lf 8523309087) (lf 1957999) (lf 15033983072) (lf 112158239719468)))) (node (node (node (node (lf 1138823) (lf 9298086853637220974644) (lf 1138823) (lf 1138823)) (lf 4899528711) (lf 66528306159701) (lf 112163273179212)) (node (node (lf 112159649513604) (lf 1144026463994773580) (lf 112159649513604) (lf 112159649513604)) (lf 53331750412361) (lf 3440913) (lf 1144016568389681168)) (node (node (lf 118757524684948) (lf 1392682) (lf 118757524684948) (lf 118757524684948)) (lf 761883) (lf 3490145) (lf 918817894384107544)) (node (lf 1400999) (lf 16443547813) (lf 112163272884252) (lf 1135006070465789992))) (node (node (node (lf 11074084997) (lf 116560715481146) (lf 11074084997) (lf 11074084997)) (lf 128106595147913) (lf 1135041812513849524) (lf 837753097467133968)) (node (node (lf 927828394254614662) (lf 9372081013107238862932) (lf 927828394254614662) (lf 927828394254614662)) (lf 123709085573325) (lf 3178789) (lf 138546787516432)) (node (node (lf 1279038238836817932) (lf 8560054952304818077732) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8389369941) (lf 3424633) (lf 8053391388)) (node (lf 1482805) (lf 108807751488355205487591464) (lf 1597480) (lf 1008918473160097832))) (node (node (node (lf 13745036271621) (lf 138552290541646) (lf 13745036271621) (lf 13745036271621)) (lf 59928551710789) (lf 17114816699) (lf 86869471903760)) (node (node (lf 46731190542357) (lf 90169349013516) (lf 46731190542357) (lf 46731190542357)) (lf 729159) (lf 3260741) (lf 10200875032)) (node (lf 352291) (lf 193520556802128) (lf 3473791) (lf 7379508364282998194206)) (node (lf 8120606745) (lf 68727060930637) (lf 107214464286772) (lf 13422362668))) (node (node (node (lf 10403029131) (lf 954865383100809274) (lf 10403029131) (lf 10403029131)) (lf 8707854107422429315212) (lf 2089213) (lf 927840484519739408)) (node (node (lf 1237015) (lf 8781587005880947834894) (lf 1237015) (lf 1237015)) (lf 8120901717) (lf 3539279) (lf 810731503863889944)) (node (lf 2751782921) (lf 1925283) (lf 139648916504592) (lf 9371783745845017919518)) (node (lf 581699) (lf 17114718439) (lf 1597552) (lf 112162266251316)))) (node (node (node (node (lf 1597579) (lf 9371900851529957670964) (lf 1597579) (lf 1597579)) (lf 13490512007) (lf 66528306045013) (lf 1135023667417153620)) (node (node (lf 13691363460) (lf 1008919574282502222) (lf 13691363460) (lf 13691363460)) (lf 53331750412305) (lf 3424537) (lf 1008918473160097808)) (node (node (lf 1269787) (lf 1900648) (lf 1269787) (lf 1269787)) (lf 1558312547454107674) (lf 3178857) (lf 9298086838244058185752)) (node (lf 1958055) (lf 7449927719) (lf 13087146012) (lf 14227767336))) (node (node (node (lf 13221601413) (lf 139650460008506) (lf 13221601413) (lf 13221601413)) (lf 7969930299079227113608) (lf 17114783987) (lf 83570400100368)) (node (node (lf 1225023080250851340) (lf 1144052852273938552) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 123159329751240) (lf 3244331) (lf 1144052852273938448)) (node (node (lf 10478164980977407000588) (lf 129753378816036) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8389369885) (lf 3219847) (lf 12080021532)) (node (lf 29140480991253) (lf 128108541542600) (lf 112163272884268) (lf 1008919572671741992))) (node (node (node (lf 79791760605864921497911300) (lf 14228062292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100344827939109294114947084) (lf 14020088513050675347548) (lf 109955994943504)) (node (node (lf 99516071190675) (lf 134149814779916) (lf 99516071190675) (lf 99516071190675)) (lf 581655) (lf 3424585) (lf 837753097467297816)) (node (lf 1400995) (lf 942183) (lf 98966985670672) (lf 109961766567966)) (node (lf 3959840811) (lf 139104127639757) (lf 1144021519816441908) (lf 15033172012))) (node (node (node (lf 11476787339) (lf 7822347338732888768584) (lf 11476787339) (lf 11476787339)) (lf 12322920481182758551566) (lf 3162371) (lf 1144013269854748688)) (node (node (lf 2080563207) (lf 134150351650836) (lf 2080563207) (lf 2080563207)) (lf 6510288921) (lf 3490133) (lf 112160387203096)) (node (lf 7046766601) (lf 7047258181) (lf 107212584615960) (lf 9298077834343338311710)) (node (lf 1663171) (lf 62129856946257) (lf 16913031292) (lf 12080513076)))) (node (node (node (node (lf 872488965) (lf 1135006070466281524) (lf 872488965) (lf 872488965)) (lf 40136939708425) (lf 112434676557187077582389300) (lf 10939727984)) (node (node (lf 17043571204103) (lf 1008922872280514644) (lf 17043571204103) (lf 17043571204103)) (lf 62128917192781) (lf 3473693) (lf 1008919572671741968)) (node (node (lf 3959660571) (lf 114362363281476) (lf 3959660571) (lf 3959660571)) (lf 1663131) (lf 3375473) (lf 1134990677303492632)) (node (lf 1466419) (lf 1908841) (lf 10603487262) (lf 16912449576))) (node (node (node (lf 7231862348606289805445) (lf 139651399532616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560262142083443753096) (lf 8121131113) (lf 113254932381712)) (node (node (lf 10109040946669330530323) (lf 114358336749576) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12544308438262711230532) (lf 3162419) (lf 6641539518842936737816)) (node (node (lf 1288046537603203086) (lf 129753781469226) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 14832804045) (lf 3441021) (lf 112158239719452)) (node (lf 134702322573477) (lf 7315742763) (lf 12080021539) (lf 1135023662652096552))) (node (node (node (lf 83572078723204) (lf 15033368672) (lf 83572078723204) (lf 83572078723204)) (lf 130306155323589) (lf 1711436585663037532) (lf 123151745089552)) (node (node (lf 117108257235077) (lf 129751768203276) (lf 117108257235077) (lf 117108257235077)) (lf 1777815) (lf 3342667) (lf 954846689523761176)) (node (lf 125356406513826) (lf 1990885) (lf 1597456) (lf 10604118046)) (node (lf 102816283967642) (lf 130307833233612) (lf 13087752250) (lf 17046683692))) (node (node (node (lf 15944059559947) (lf 9371873840927309676616) (lf 15944059559947) (lf 15944059559947)) (lf 936862535504150670) (lf 3326211) (lf 14227767312)) (node (node (lf 10671546515) (lf 1343524) (lf 10671546515) (lf 10671546515)) (lf 15101272277) (lf 3391835) (lf 10201530392)) (node (lf 1053944578863022218) (lf 15906709733) (lf 954870333587488792) (lf 1144001175227400222)) (node (lf 97926681115941660810297348) (lf 1657386792662138960) (lf 1008913531397734458) (lf 9371783757939645825076))))) (node (node (node (node (node (lf 1204357) (lf 9298077846437966217268) (lf 1204357) (lf 1204357)) (lf 8412634141899923931268) (lf 16846315699) (lf 1144024269602144328)) (node (node (lf 42334217805837) (lf 927853680941187148) (lf 42334217805837) (lf 42334217805837)) (lf 53331750412365) (lf 3211535) (lf 927843783054671888)) (node (node (lf 10330573011789929414664) (lf 1359910) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 14564270233) (lf 3408225) (lf 7600896311467144855576)) (node (lf 11068532857727317475340) (lf 15906676933) (lf 1335324) (lf 900818886352863272))) (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 99135754527527676485877768) (lf 134705544077493) (lf 83565568262160)) (node (node (lf 10671480967) (lf 1135023662652325972) (lf 10671480967) (lf 10671480967)) (lf 62127843385361) (lf 3440927) (lf 1135030259721961488)) (node (node (lf 12550627475) (lf 134156391448686) (lf 12550627475) (lf 12550627475)) (lf 8389402717) (lf 3277173) (lf 327708)) (node (lf 1089973376486105250) (lf 66527500509225) (lf 918841536971112478) (lf 109959216431144))) (node (node (node (lf 13355786375) (lf 139651667968076) (lf 13355786375) (lf 13355786375)) (lf 13893214411) (lf 8389615675) (lf 837756396002066448)) (node (node (lf 15944596496403) (lf 8560036922513145774088) (lf 15944596496403) (lf 15944596496403)) (lf 1098999269854716052) (lf 3350935) (lf 711652312061558808)) (node (lf 87421510402190) (lf 1585320401323098192) (lf 3383707) (lf 86869472018462)) (node (lf 134152566751380) (lf 1941613) (lf 1008905283517022260) (lf 98964099989548))) (node (node (node (lf 1006739467) (lf 16912449656) (lf 1006739467) (lf 1006739467)) (lf 8117504253868195217548) (lf 2089087) (lf 360464)) (node (node (lf 954862087250813074) (lf 114358739402766) (lf 954862087250813074) (lf 954862087250813074)) (lf 1777753) (lf 3408207) (lf 7527082313574408159256)) (node (lf 126455045701766) (lf 1892547) (lf 13087146000) (lf 837756399626174494)) (node (lf 21341093918) (lf 69826572574799) (lf 917539) (lf 116555749425196)))) (node (node (node (node (lf 1204359) (lf 9371873829932193398836) (lf 1204359) (lf 1204359)) (lf 6912794631) (lf 68727329415253) (lf 1135019269370642508)) (node (node (lf 112159649513604) (lf 1135019264605880396) (lf 112159649513604) (lf 112159649513604)) (lf 62127843434569) (lf 3522833) (lf 109959216431120)) (node (node (lf 972861642219094152) (lf 1458226) (lf 972861642219094152) (lf 972861642219094152)) (lf 1007691) (lf 3514795) (lf 9298077831044803428376)) (node (lf 1400975) (lf 15369543845) (lf 116559171977244) (lf 12482723880))) (node (node (node (lf 13221568645) (lf 12483166266) (lf 13221568645) (lf 13221568645)) (lf 128106595131529) (lf 1135041811574325428) (lf 900803493189845008)) (node (node (lf 9346855575561) (lf 138546787582064) (lf 9346855575561) (lf 9346855575561)) (lf 123709085573321) (lf 3162407) (lf 139646433361936)) (node (node (lf 10478164980977407000588) (lf 97867541135396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 6241820701) (lf 3449251) (lf 138546786926620)) (node (lf 3557187621) (lf 108807751488355205353373736) (lf 109964249595944) (lf 112157702848552))) (node (node (node (lf 22541666230281) (lf 139651802185806) (lf 22541666230281) (lf 22541666230281)) (lf 100344827939109294114947140) (lf 16846315707) (lf 1134993975837704208)) (node (node (lf 46731190509573) (lf 1146892) (lf 46731190509573) (lf 46731190509573)) (lf 974937) (lf 3293509) (lf 837753097467265048)) (node (lf 417827) (lf 193520556769360) (lf 3506559) (lf 810734801861902366)) (node (lf 8120508441) (lf 68727060930605) (lf 1135006073083625524) (lf 13690830892))) (node (node (node (lf 11476770955) (lf 9371900854828492554298) (lf 11476770955) (lf 11476770955)) (lf 8707854109071898083468) (lf 2089185) (lf 98963563118608)) (node (node (lf 2080579607) (lf 1212436) (lf 2080579607) (lf 2080579607)) (lf 5973385241) (lf 3391829) (lf 9297969744653746339864)) (node (lf 7046766631) (lf 1990851) (lf 139651063988240) (lf 7600959365160463040542)) (node (lf 614467) (lf 17114718415) (lf 1597560) (lf 113261777895476)))) (node (node (node (node (lf 1335443) (lf 1008905280631341108) (lf 1335443) (lf 1335443)) (lf 13893165191) (lf 66528305913909) (lf 1144030866671910996)) (node (node (lf 1171471) (lf 9298167932724164952142) (lf 1171471) (lf 1171471)) (lf 62127843434513) (lf 3375389) (lf 112157702848528)) (node (node (lf 2080612379) (lf 1933420) (lf 2080612379) (lf 2080612379)) (lf 1810635) (lf 3211625) (lf 8265096191712208519192)) (node (lf 1958031) (lf 16577798375) (lf 13087211548) (lf 15033172008))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 8560226109437932765320) (lf 17114783975) (lf 83570936971280)) (node (node (lf 1225023080250851336) (lf 8781289765007005958152) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 123159329734856) (lf 3309867) (lf 918817891967795224)) (node (node (lf 1279072873654419468) (lf 134151425392676) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 15101305045) (lf 3375485) (lf 98964099989532)) (node (lf 7852171301) (lf 15638249672) (lf 116561319460908) (lf 113257214492712))) (node (node (node (lf 79791760605869319544422404) (lf 138552693194836) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 100344827939107644646129676) (lf 1711436586065756268) (lf 112155286634512)) (node (node (lf 117108257235091) (lf 90169349013516) (lf 117108257235091) (lf 117108257235091)) (lf 1540295949652901910) (lf 3457353) (lf 900803493190008856)) (node (lf 1466531) (lf 106994141370981130044981282) (lf 286736) (lf 112160789856286)) (node (lf 11585104749883086422042) (lf 139104127590605) (lf 12482723875) (lf 917548))) (node (node (node (lf 11476885643) (lf 927851481917931592) (lf 11476885643) (lf 11476885643)) (lf 12322920481182758518798) (lf 3195139) (lf 12482723856)) (node (node (lf 10268893331) (lf 134150351650836) (lf 10268893331) (lf 10268893331)) (lf 8120901705) (lf 3359063) (lf 113259898847256)) (node (lf 1400875) (lf 7315693637) (lf 13087473688) (lf 9371864810638310735902)) (node (lf 1613893) (lf 62129856913489) (lf 17046683683) (lf 12080578612)))) (node (node (node (node (lf 4630585349) (lf 1144013269855240244) (lf 4630585349) (lf 4630585349)) (lf 57729796874309) (lf 112434528969722038816768052) (lf 138551552344176)) (node (node (lf 43432789811215) (lf 1008922872817385556) (lf 43432789811215) (lf 43432789811215)) (lf 53331750395921) (lf 3490077) (lf 113257214492688)) (node (node (lf 3959676955) (lf 127557308317776) (lf 3959676955) (lf 3959676955)) (lf 2056347) (lf 3457393) (lf 1143997876692451352)) (node (lf 11289920815357093109794) (lf 66528037642343) (lf 10940039198) (lf 17046683688))) (node (node (node (lf 1006706695) (lf 116561923440716) (lf 1006706695) (lf 1006706695)) (lf 1663051) (lf 13872496543863466164312) (lf 123151744991248)) (node (node (lf 10403094675) (lf 129751499767816) (lf 10403094675) (lf 10403094675)) (lf 12544200349672429617172) (lf 3309875) (lf 86871619387416)) (node (node (lf 87421510402190) (lf 129754318340146) (lf 87421510402190) (lf 87421510402190)) (lf 16980353237) (lf 3473789) (lf 10603528222)) (node (lf 134702322573461) (lf 16040960235) (lf 12080144436) (lf 1135030259721961512))) (node (node (node (lf 900803497552822404) (lf 139653010145376) (lf 900803497552822404) (lf 900803497552822404)) (lf 130306960662733) (lf 16980599021) (lf 7516520464)) (node (node (lf 117110136316053) (lf 134149814779916) (lf 117110136316053) (lf 117110136316053)) (lf 2023623) (lf 3391821) (lf 83570937135128)) (node (lf 125355399856260) (lf 1876163) (lf 109964249595920) (lf 10604183582)) (node (lf 137451504287914) (lf 138554371817676) (lf 13691805772) (lf 102262634922028))) (node (node (node (lf 15944059559941) (lf 9298113886230101524552) (lf 15944059559941) (lf 15944059559941)) (lf 1071971074416656526) (lf 3178761) (lf 917520)) (node (node (lf 10671546503) (lf 107763145932836) (lf 10671546503) (lf 10671546503)) (lf 14564368585) (lf 3473755) (lf 138548666662936)) (node (lf 24741897609229) (lf 16443580645) (lf 107212585173016) (lf 9372080983420424912926)) (node (lf 117111747322053) (lf 1657386792527921232) (lf 954873085252239432) (lf 900818889037381684))))))
set_option maxRecDepth 524288 in
private def p14451 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x282620d80d111ed09ce139813c84fb085c054827c84530aec114436586ca10aa503c951069501ae035808a940b012c0884a03842609ea27fc9670a7a13fa500c33d130e0b1420481f709f527fe187825493fb137426a84fa93f71504286834c93f30b8c08649f78146029c00d43bb8776131a4d5c053074e26aa4fac2d905c2043a23ec47d000125fe04b897f050527ce123828293e313ac285427385aa09ca4f7c3e704ee09d416a89ed862204f24f5c54509ca110c1f3846905a609da4f4c1f708120b0a253c0ef013e041c24a84a693cf135411249e585f2102416581f7087a08a24e3c07b04d9270e2218985886626124c9c409138d26161f3846892e700c40454547861e11a229dc17b03c514d62218533886611a20a3c125028d14be00980e2894f129c27489e08a5b0e844d54529870a0f6a290c0ef022e04f2287c323082225241d782bc8a070ca41a581170a0a257c09e44a3894604f2280c4df09e513fe4e18458840f0e2c103442f848e09ea216c42f06ba10b227ec33512f513ee21f82d30445067e4b3819e890311dc2404233842608ca27cc0c5130d1386015802f05891236148848c83430c8c4b9419f866a264a0a7c14f034105960a7819e8297052c0b24179829a05e20fdc1eb03f505660a4815889b7143c26d449f8a1e127a23cc52908f111de29a8476899714d426544df8a42138225dc52109750b5e29782d689bb14bc29644d38a76134a05ec53b0179136629d84de897314ec25c44c78a8e1362261c547098511f6263847c89a3131c26842458a060912108c533042111d62998474862b13fc18a44db8a020c5226cc4fb0629134e27e831485af13e416b424589b60912248c4d9048911f626e82448423134c10840bd892202f2000c47d000111e623c800082c7052c0b1498185fe0cf44c2416782ae26020b0c15102c105760a8815c82bf05440af415382a6059a103c1f1040d08660f9821882fb05540be41ab82ae06aa0d4c157035106960ab81a4834f055c0d349dd8606277203cc15500f1278e07b810a93c304f4188827284d7091c13549df86ca0eca278c41b09e1277619c82b106a1276e19a806493b31504271c50f09c513c619a84f093af13d42a049d5822e04c24e9c443066a1162278c45901a213c24ddc2fb066a26ea4b7c44712dd099619c82ad04c92746295843e939b0a344e649cf86360c7c23244d58a5e1352264c51100ca128626484a0891b014c24649bd860226f2100c2c3130a08041ee49bf80a602e2246c9bf016e1354297848c8fc30e8c1d387e0939b082411349b7866626da4e5c0d1026126f621289bc9393199c04187ce938f031416044998a0e14ec24c813289eb143c27a448f8992123a272c54709c92716014808a93870c4c185813093830bb40688417065e0b024dfc3a705ee014c1048291044d147e290851e937b0cfc4cb49b1819a04c229cc9b10a7126ee06689a481b3038406c801a937304744c949b7810604ba4dac247064113be19684ee893703441978417093526ce1f38918936314ec29549af893e143c2a044ef888610cc176841109dd26b6223841308b126ae4ca843e93530edc48a49a7860204324d2c411058125f619a82fb082225f24d1c0c5026113be16084ef09ea14ec287852b0a92150421f846907e70fcc22a49a1875a14aa4b7c2f309ef0c9c4b744358a8e13dc16b4373886a10dc1b9499f8a9a13ae29084ea933b020c468499b85e62666194834a932f037c163434785e20a8c1a3499585a6089a4c9c0cb0261264617882a50691263e194897689571324255498d923606dc47e498b8a1212562978494931311342354987867a0b1a4c2c1ff0585260e1be83da8a1b143c286498181820692032c11d0261018e031800300c925fe1f283fc87d30fa41f6837292fb033424d497b888e11624bcc5410a1e127c09845458a8e15124bbc2f5069514f629d853889e314f427882c092eb253c4a444f18a5e13c24b9c2e912e30b041d7894889370b04278852f093604c24b7c4590696253e4a7853892db0c4c22c496b881211624b4c9510261259e29d84988a631434287853092cb110c22c44a38946151c24b496381f2252a4b0c1230281025619e81ff058901de03b832081230244002809487330df41cc83b2928f0e2c21544cf866e0b1a256c503099d121624284ac842b085400d41fd83d60aec0fe452782ae251a28dc37d0765144e0948127003511d623a8000899b049c0f0447788ee000225ec38907b5124e24984b38a6612f2257c4cd0a36149a242c533095d0e3e0a8803b071e05821cdc1f3009209e41cd82188907120c29984b284df00dc0adc15102b509a6137831704d111ee2818484878b054401d838f02bd01e61e2807902f90d5e23d851306ad0f8e19b82fd06a10f7e1ef835b07c5257e2a384a28f071e0c1d287e289af01e419043b98a42135a1dbc3b906b20eda13ec2ad048e09f24aec06f011508f6091801a846f08f416c823692b70c1c0874959860e04421d7c507075b14ec2774353875e0d4c1d6495789e214bc24d4955865204bc4a9c34912a312644a7c53b0a0d09461208250929b084c12382ab04f9077e10982808227112c232410982260b7408441dd83be0c7c0ee43d587aa0f5c1b9494b824a05024a4c2e906460d2a038c06d00e20c824a3c0c10351) (ReplayFast.packedGroup 6 0x24e619489e306912326464893902d624ea503c3a114b926861948a0711b114ee4d082c081d703ac4a444658a2614ec00d4181830224321eac3d508c903de06a80f69347268c1634aab87460ff2554c15702aa07724f1c50712ce275229cc43307460bb42088539087d0e1e4f1801a870b0e1c1c282c2954f03144ea44ed89da12ac09e4aa5870e0f6a532c44308662992551c10513a9285e50b8a1e95430d8c1ed4a9f89ba10fa54ec5410a1a28ca54dc36107b52a66208896e857b104415e412781de1bfa07bc12701ed2a5e1848132952b0ccc043813295270d7c00d4a9187a60f343eb4a8d810204ca101c3cf08ad00f610184e1006a1f1401e4523879a0cd404182a10266124e24e84a109be150c29140d381a6124c0a74a3385e62a1a4d2c32d134914e629c8456885f0ce41568a33085d005e15683508013005c00449e793ce1422543c3270695251e1628947058d13ee4d781328657147c29f42bd85320cac0fc83a105ee0af2279c409078e044a1dcc3d111a10af615e84f3075a0ee429584fa84a30a2c1284257951a095a267c2fd099d20465438811103908560f982148cb7196c2088662902b104c40a4a8f854202141e88254951b07dc2048a5895170d841b8842a86cb0d641b24a8986be0dbc2154a879022105c4534a8586be0d9c1d94a8386ce0dbc21c8a6287630d7c1b383b0902b104440a4a8187a20ffa103c2fd099e081c22e4259878205f2129c2530612096237cc6f9039e1e5253fc3a307fd29f61d18786934b0bb44d24a7b87de262253cc35b06d210aa53bc38d127923c64788105117d29d64a7897a8fe3104420987f094e710cc4324a0b8bd217b400d424d8a7a0eb419882ed08220af41268a0a94e309fc1418213056d135e22684d703c529be02889e4902310442098810849b093422a4a6d82a2070a100c2ff040129ae37d81cd0fe929a61e3840908c9299e270810a93ff0e841d186548a47116c185c30b13fd138e271852294cb10fc29c845494c707cc17243fb87a20fea4f1c30101ae278a530c51b06fa0f7207bc1a3018703dc06149f985b627e234ec2a1053a0a2434e4a0b8656134a2c7c58f0b22006a2c3c5890b0e006a08fc11f1415297e0e481c3080a06aa2cfc59f0b46006a181c303055e0d42519c2d906a1143e1988a32848b0ba4287421183de09120f6c1ed042128b607c8140812701bc049445d85fa117250cc1c1145909260688a18842f0a0413f8217049129761a382a30a16147c1ff4a53853e096452988c694b704942258341064109960f881f504c9296617e83370585295e0f8836f06be0c0416282c301be10aa52ac44b0641294e26f850a86470c8c24c88c688bb0cdc162445788ae0c2c22e4a11879e0fea4fec1c9070a070c20284288007000c006808e93e305540be836b0035184e019861292fb0e0c49ec03302bd24d61c1892b805a057a1eec36307b9121608e897c877b0ef40bc4163890a058a1cac1d502c9058e020839502c5236608b8329025d1ede14a82a90f6d231e1748a10910312641a647e9860a04322a7c2f305e22202280c2eb0a0102fe178828d069101ce05f807300350b3e17b83a113f909c614983e70a9e11a416782d3069227c4138454f8a9a153c275850d04e20b341a440938066024a3f0c5950742162a3c4c16902e2231a3c3c78907421e1a3c1c7810fc21e0c3f448d7818206aa2ecc5d9125623640c088d69257060c49545d991ba24d40bf893c86e717642ee83728c33005400580928c270e240af46018c3218041478612939327243994a51891e1442527c7f70f0a0e8c3fa4a4d871a0572495c1851255292e019815a80e301c44b94a4992d20d2a523ca171371291603880350115290e1c4815c948300c407441378666021c09a412d825a0c3409b4397872e10e2512c467144a1bf24f4c27506120d22403c32506911f2601b82ca8f8b00dc01d82c480130d84004837101c610ac16345278a4e0f3c1e687c48a4f201c1e887c8849f0cc4127431d861e09c2170c145063a0b84141424f88860f3417e833707c60a1412089c30a92136429e824f13d211521c5c2fd066e29042028527071500e61618039058d0e2e215838b0589290616382c3018200e601c80e2947f0c6418d81e28493092400d409585fe025201ac031006a0b1211ec0fd028a050c07f823c947b04940a140fd824203f40a04a3b883606824b8c32312e1134603f84d09473090413a449b85da126a0f0c44b03c128de09381a88eab0e843aa4a33879a28ca51ac083066604ca519c44708b528c605581428a030cac0fc8500945f104c4b744db89b61502253c209094d28b601b8a2b871a058238bc2f30e2d129e02884a68e2f0bb417d87169453275c4b24a2788662162512c4330e01288e1e989448e33105c209871894431fdc20887f8943f047419a8132942b0aa41a649d58652275236ac329142a266a1d7c1e50da903ae1d789c081cf03ac00380e692ab0a7c0418954943b02ac4a64a1b92ce276a50cc32f142a2522268c08300fa07ec000c4d1000112461ab849089e3110c27844bd878212f250bc951131d2856283896713a9284e0fa832094230c8c1a449ed813e27b413a4a0f813e04f2506c00302a527ae4f580970289140615e850104b126864d0843e9417111c2634a0589aa0b5c11380ed1409)) (q (ReplayFast.packedGroup 6 0x8ee430802f0df6073c3cc423381021a3a109c1171469081e062812c83cf0cbc066812e828311e426281e6821f0ccc041825081db27940628107087a040a06cc0d9058d02a64d789d280b30d044da402f805e216c182867f01da20e405483510672210414d8058815300bc42d828500b22104156884b01da20e4430802f10b619fc2f485ed0b0a1d7404f848d0f310166076883910c200bc42d847110c619fc39d824b01060164052885308222a44280405982822194017885b08e2218c430873b066a016405440ed805e216c4ee884102822194238886310c219fc221830500b217a42f680ed06a20f8c18b8853049a129427385490a6a0f942c28a030eba212c14589e881db00bc42d89dd10820a14157884b048219fc39d808302822194017885b08e2218c221833500b20c5426f8ac50fad02a63fa841309f62592052c30501be081c08440a3935e04d2017c02f0146259c39d832900b204cc33f87ff0e75028e39d83290a0e19fc4c88839069a0a7c55a894d1081016639d8117023a1d744b1882e805f0504432802f105e01640f2875c80b31cec33f85e90bda03e405580a7014628b407e8ab500360c6c06b886110a60d3c28383ad13821fd406d8a5f005a0422017c8610cfe1cec4b1875d05e6025c1cd83290696142426a82d50f3200bc41c82a5150100be0e587f501ee1cec19482f302820d2c288848f0a12137404b839b01da29cc2f485ed04360c1c017843f014a02a4087805900b61192054c4090e760e6c07a80f305e6031406f8309082a214a052c4090632112c4cb846b10c500be04b839d02ea02dc142829f156a210410980a9014a08cc11d802f14150c2641c873b06520d2c28383ad12ce045c2f585e7136e128c42084d113020afc4294141861203e44b1846d08de0504417886310b6218418d8a9d0a611b561a3834c8a631cec19a84fd135a102420888070fe911ae2088852888314c424b4309861211bc42d43098eba1b54236886310c211043fa8a2f105e0c244c444418e7611b443188611466141c29e8329061211ac18c844108b210242088807932e214a184c3e507de212c184867e8fff02043eb46d58eba218439d86d5018a27e22c2c0f90b0908b6172822d022107ee1ba81fa8fe3049422681e280ef01e41e0807702f902be05781068fcf0acc4c082b48d1f25b4099422b874a1a3a10cc3591541011e115804704311f1e40888af1036106c4524787882213f44eb89a48e6f241c0b688ba82e305c40b68928836f06cc0db892e8e6b0cbc4e542f987ce0be44e145d188660c7a2e7c3d3079a1f9a00bc339002d172619a8ab88b8f021c2e2c3d311b9170e4a788068b0b0c1455b8073028113865668504895f03ec02c8958817f0bc410480be840f0cdc2708206837323bc0dc891a883f0de420f442184c6298220fc2bb03fa12bc2104163857607f4257841e82b30754486413f82c60562036c08b00da04fa006c00d000a01822aac00d000a017211ac307042a006c02c82348a6313944af811713d1140e1f38acc89472684168811709462362215c2f312710e6e1798502868f294405a42db92d6133a13cc4330ff5030e07c846d028209e416d80c30ba2173c03940c388de1fcc39a827901860bcc19a89f9018a0d2c191c95113b50c7e17983a1068e14c421f427988da1fe423787f3018609e423687f112dd09e607c8141063e11ac061831b12c203f4236846f0602035c1728279073608541b083710b8e16142e785c90b8a10ac17982931302155411385c2818703e439b81410636030c2378817022a206c338881305520c8c04087c680e704440868043005601ca2e6c151152605822e5ca7d0f0e0e9c3ff40c38b96173407c80d7156e2584061800f13ed035e18080dd14cd030e18089630036048406b80c3058e10140d342f9933e09da113c3310106254c50f4055807e0074057805482070be416a8103044d265e1808996807b0bfc01e49418942150c4b24937928206bc49b4877852a21da1a7c2f3069d2b36272854504e9279e4a4894f09f9151e0338088861b13944af89e684670aac11942d3864a0a7c1a6427584ee09d4169854686130a542768505061a0c2255bc0f9028907ee11081fa93c7031408289e4933b02444ce44ed89ca257c55b42cd8952278c27582cd04ed0c261a6834f061213b2565c5070a7a2b261938aba940b0bdc5024a0185ee2802552c29707f925fe059897e93570bdc4d5487785520a9443b4267954a099a53ac32714ea2a1a276c2d109d90c36186834c89db027c27682748a2f027c14a834d0a0a11ac4af84e507ca145a101c41b0405262e4c58106958f07d40f8826c832f25340cb8aac958b0f4c12a4ac384da09a412382b493c3027c14a89e094db055c5364ac180b2256a55fc24704fd2af64a7845a8fe31fc442b84170ff12aee2238ab9879e116a55ac2a9052a212a4f7c295013e09ce272895f06260c3c1394205840a0b124f6c09f13dd132e26581fa8a2f2ad44f643ab875607ec265851693db0a544f64ab7813e2ada296c0510a592ade4f68ab585aa09da559c3cf07fd0fce1f9843e9563104421f4aaf87de2ab612382ab14052a0602983a7044d297614a8325069214144af84e513d309044f3c09f04e5278e254895f09d614144f4493b87462a02146c1cf0f2502fe14689e7017d) (q (ReplayFast.packedGroup 6 0x13820dbc4e90a960c72046c4d1011a258c166408d811a0b32087c1bb037a0b2a046ca3d011a0044005805f068a17bc2f0836706be064c1da85ad0b0a0ad4299815f1191023619d840903e2002c00c80150022023417f841e811b17842998589059a043c19d800b003203942ae83450bde0234098c5e3082217d2046c1f514b6177c0058015011a020c15981b71195043e19d82cd0bde0d142f0800b03ea006400a8553052a04c42be8411118e16042838a5b09b215ec04680e50ae2043c04182bb049d04c620481f105fe26041648571026215ea19dc2cd06920cec17f80e3147a0bfc22081bf83e2121416281bf031e0772242c18f147d110617f81f10016006400a8011083f260416480c50b0e157420f85de81c707c4005801901c62a2416443498aee178c2f782f30b120d0e066897086770cfc25642fb83ea0cec52a42cd807617720cfc19f0a0d093e15988ca82570ca408b8295013e0b34276812a8263031420f403b8bde13142f0803b05e60474194823b05260d2428285070a8a259c17d8343049e11044dc8441065207c420e81310bc6031419f846d059610942ea444188da160a20ec3291361093e1a1803b06521784179823b05260d24283853d12ce093c20e8abb09fa10442db441d865204742c089b10c29093e2f0803b04760d0c19482f305260d24283853d049e107455d850f0b691076127832905e60a4c1a4850712ce04743078a350ad5093e19482f305260d242838967023a093c2c0813106520bcc14983490a1213542d7860507420414252424f867a0ca417983490a0e14f408e84471576093c2ba4343883a00ec2cf841d00760ca42f082f304760a4c1a485070a7a259c08e834314ae110451a860f15321822220c56b0a1e15821a1c34506860c04194811d02620314298441d88da178401d823b06520bcc14983490a0a151417d856f062a16ea17dc4491309093e4c784410a0d00ee2f2823b0bc2002c00c8015002200ec242841d05f614942c7851508de16640f88a5908120cdc17e859b0866270c2a584dd06a2093c21f858d05621f82292c03b0a4a164423886148b2314942f0803b090a14542fa4525807607c42f1845d14b2134e06284090a49121623884a90b22185408e833508de185c1f389c308021534304851f13ba19f426985fe883b07c42be857108ba296428a811d018a10242c084fd066a25e201dc5e1007616c42238411083a15c427e85370a8a26142378582883b0ae41b7835f0b62114c21484110bc20dac1b3848508de10722d8c00b0572006401d80e50b6211c42c080cd08de179e2f0836b06ce0fc431183e711e516c62388598807711c401d832f065a166201dc03b08e217d201dc2b906de0d7c23884290bc200ec23784110bc20dac1b3841d87e2166c1f3892680771044223836f08e20c140e9836b023a13f420e85370a8a261423784510c222a0c19c80f90075110619a81f103ea259c29e81330882116a2d7c0c5019a025430a4501867e07c400580190a020b122cfc5f509ce2a642f145858b0a0e841d385b08b0b180c1d185ae8443027c110855e8a670a5414985668a6307c416282c9067e10244b785f48a4b0cd44ed84a10a8625ea280c5010585146620885e28a2b07c4005801908ba2964280c42501c5107622382410839139e19e8a5689c303e41828a8289bf117450c8a5889b7116429e89d089a70e845524483810212621dec58100a218120dbc0cd0bc502260db893680d3111c19a8a1f13b6116c01080690112120c1de44d18016006400a80110b3d13160058019002a00442c344ad8896049450944a9866e295a244c48911f9084e4b38212894b0bc44e644a38d5e1dec04f8898868f0d1c1a4449d88f21312248c2a90629082e104820b0921123617583a11561122e06f89a6858f0a4c1f382c6863b082414783e7063a14ca220c3c7138d10f60fe82d2883f020c16989510259100622182410802270a20ec4db0a1d1006269854886ef0ddc3e6424d8482110c29a85490a9a134c2758115049a28e21bbc73306ee199a1d4c0cd09dd0e5623887da86ef11c44ee87db0f9e0f7c548899c86ab045c1a9c441136d0b463e28a2a83fb254451a4163865a058a0fdc90902e623ea0d5c8d703560724003815e8303007c0fd416385d60b0209ec171118904ae09e850505a20d2201dc015003204ac5094033949a00ec0ad400d830223f400683c512210096014806a801b0f1c0c088fd073a00cc486815b12fa29dc48a835311de246c0d6843d001a00941bb81fd083e058c25683cf06aa14641d4435394ee246c019897d122a056c0d681bb121e0d4c006c21b0442003445d4353880210f41bb848b06a60f3c20e83950a490d4e1a983a902de0e4c48381951231122e2008515072b12cc1ca41fd804a07f2006c00d01150e761ce88ce8913060448b417f921a05fc47e446b806e057a042c46b010a021c312446b8c62020435b434f869e0204042873c882b249421e8920873b245c0c1890c869f1a640438640869b027c08b8081016a1224245830d12ce2a5a18cc3c505910c56194811d0102220213ac4ab0aa212a4275809f07ce09d201dc03b0f910c26104829104ed0b1e27088c68537033415f40f1807e03c4083425793b2116a128c49d0942137c2a1845b08ae0c3c12b424d812e050a01ec0e10079) (ReplayFast.packedGroup 6 0x28ea0c1c1d700d3060c03441bd837e138c54741358e720eec09a89630eb606f40fe883f0cfa0b4c109850685f30d1423941fd87e606f441f88510cfa020c0fe841f114d07f60de883f0cfa0f7c2e7899c826b08ec41683bb05f206f441f867d026a0f7423881fc87bb11b42388083023a0ccc451849907d904d60de883f0cfa0eec17c8135037a20fc1dd8857080202ac55b41fd87ba214209ac2a10106047407c833303fa11bc45683cd092604d406287e883fb047421b81fd07d910de15088a1079a143c44f853f0a3e29fc3dc43f388e2214217cc82d0eb6079421b885705f20fcc237886e87e70fcc23788a887e706f441f833b0cf90be60de88570cfa20fc1f9844910d621b414e82f88893020c50f89670a0e0cec169889c886f11b442c4401823a0ccc42a84011091107e1ef809107720e521f9c117023a1d92159ca71056506f61f9847110aa10dc1f989dd083e0ce4237875b129628f416e809706a219f4156885710b2289c2218837047606f4424443787e611c439c83f308de045c33e885710b2110c21b823a888b0cd420984da88830cd40a18413128110de1fd87d2883f20b420f823a865717241958a10883f0fcc20f846f10b1107e1f987390fa6277433e8449023a107c1fd84711155107e1fd847110fe0e844d441bd87ce06f21fdc3350b9226bc546420988660e840db820914090fce42883bf0e710fc607e89f702890fb61948a1487bb03e42248855133608ec28281450a8a02ac4c28848877f0efc33e832910aa266c28389670fa60f5e08e8a8c877f1ce441683bf07750a0e1418018877f258c3ad8117065221544cd850712ce1f4c546867c86cf0a941b343bd951a0c4c2e443bb8df221521dac0810259034e288848f06cd02ee05d80d287630f443d94299928624cc0c288da82170c1407c810a84f70ce44da425383e607d413d80188347068c266417d80de05f209bc0d11382255c09b423d93ee08f20fcc29903f2094a036c029004a01b2165c33f0595004e009800701150ea6040868483f700b40ad41b387da10dc4c441b183f605bc0b4890082eb22ec0ba8914835f243c0d781b30362246c47e8a1911dd0e062a0849f02590dfe1bf865f053a195a1bfc2a9053e1eba07dc0fb15810dce225846485f70bec39f436f864e143c14e89fa85f7114c09c87270f2e1e6c3c7836f146625bc54c85070f2a259c4ed823b1466142426a840905e60bec3c98981067a1e444cb83250d990dbe1b9836f0f2d0dce3c7873f03ca11bc3cf436f8f361e143ce82f3082629d43c7425585420f3412a4367810226fa050c0a108ee121a1aac4450776116a1a9c2bb08a90d2619484c9129109b61eb826c86870cd427f425786b20f7212ac3110626095c12a433b823a148a192c2a313c50c2608e833509f613f201cc2fd007105660ac890e85f70a742e1850e800b001429742f9866a28d41e6808309250b0e1c0837f05850bbe1948a4685ab08ec1548682859b001c03042c9955e2032158c2fd128d0a6e180894681470cd408e80a309f9099e13383de82d7072423089fc827f05ac09f42918a8a14d2113c29f044d0a1e174834284ef0bbc14d4275877e260a132c2650031093e17b852c849b0a5c4f6422185da14ea102c32514a506fe15083fa825304a426b41bd88d2267c1844143822e2a32098c33d040900460aa80fd00ea27c400880a7047904ae143869e80eb0554002801500ea08f2072c15d02b60d6c002817c816b195c32c82890cbd02b62df8474811b0d744ef405f92960b8c4c4402f865e01fc067812e8033017c05680b50032131408b808d0bde17842f2855d005e17ec2fa8533037902b62f784c5015a0b3402f8019011a17844cd850909ba141c29e850506520bcc22681170aba04ac52e851713de10c401785f50bbe0fcc2738518815b02d42f2405f847602d4262808d0bde017c09887170aee178c1a185e480bf02d402f8a8505fe07c400581f30022017411c405f803204e40088015015a17840f8800b00be0ec415a80e5117a247c4738221123903962f082930c0102d61b7808d06be050c0f8842908ba03142548409003204e42f0836b002a0d9c00880ad08de0fc405a855d013e08ec14b88ed07ce17ea05ac36b06ce0fc42628019002204e400a80ad022e02342f785e100160a1407282b100be02d42af85670ade0bdc1d081b708662a7a05ac09f037e02d40de83e7077a22da05ac57f016a180a0dfc6070b0602d617b80b4837b027c17c827505aa283a072c285098a006408b808d0bde17840de80ef037e283c1aa84ab0c1e039430885510a6906fe2b3856b0ac215bc19a8400837b045c2a983530af5050e0f88a590bc602342fa85ef0822246a072c60d07ce184205ac291094d0236236823b0bc20dac1b383f1136617ea01dc0810169006601d85dd011a17842f784d1037a093c16e812505f611bc0a18097037e006412689dd04760b24072858304ee15e2164c59b0b1609de1f3827681cb17ec1f38277075217fa00cc00b003203942c085990c3e185406685e6849b08ec16485830aa615c42bd83e7052e0cd412642c98016006400a80110bf6161c1d485e2837f07c452c81bf01c509de10485350a9a13ac13b8309051e159a127c94b09a1023604685e4837b13444b184d101f2023401d836b06be17f41828a6306e6)))) (q (q (ReplayFast.packedGroup 6 0xf44447408581220f3c20d82c1069e2382009c42d0f8e004c35582c10d5900e6023833701220f7c024823b00721a6c04383b88073110c2e485370a8a00e41818681130a19ea024c081119d011e11d830506720d44142801713ba011c02486b10d4208243484049860a0ce41a88285002e0d34426404793ba110c2e48541093e050c01cc4430d020fcc33c40118dc6004401ac091010a0f7c01c88dc8023045c00880a90269004617e801106720d444ee8017050a00d41a6871508821c4a01ac6370c7218bc21984430765004638e863508821c6a004c4710012004401a8047009204d421683df0a4e28844a24049903a10b41ef87c714462012023c035002208ec0238135085a1a0c4338081082e024446f404787be04d420d83cf085a251201ac011060a0ce44ee801706a20a1401a80890092110c2e48537008e03e44f587ee811300d44ee8135065e1f1c40d881d08660bb422185cb09b500d6182833906a20a1400b89dd026a08ec01a80d113ba0cbc433883b0866088201ac0d109e20e1c27782eb0a6e1dc443c80f913d5004619b8283006a02441ef801101121d3c321852700d5022619b8283006a02441ef801107c608ec044864f0eea0f44035408988860f3c2e485370a8a01ac32684330766261432482af0c9501ae04088dc802303e44b180d700221762024c82110060b944064035847600d4182801713ba0f8c142886710760824426403587c60a144ee8305002e08ec01a80478886172429f851f06562acc1f3877907421dba01ac4430b9214dc182801707c60a1407c89eb0cf60f8c07c84a9079e03741828017010228b455b8123024201ac02389f715362372004c009006900e6044871d07a61c3201ac13501ce10b402483df006a1bbc37686e70dd6149c20880870122238201ac3df065e034401c803511f202261e783d10e1d012609a832f13ba012437786ed0dd61b94221843308220bb41d084da809304d421680e701a223dc01cc41b0e321c8201ac71d05821c6a004c009012202141ef8039006a149c46e4035806a1b1c0e586b880730f7c04280910e3a1714386400985fa002437686290dd6277400b86e504ee1ba2004c2fd0112002431b86390826274c4ee80170a6e18bc0248632806b0b8437f400981020a0c17e8337001200e453c8529119e122401a895c8013020404482fd01c60cdc00486c90d8e110c0fa8381082615240628309130a0ac409886c10d86113c13d408994d61c6a036c40100da217c05184710112042c4128823102a19d4169881e821711c4044842d026a03441c780130d6a1acc35789c113ae080a009c08111ea23540098a40811311c4182811707c60a1404488250cea207c0a1825507f6125c00b830f061a203a044c471060a0ea404486b303961992044c3e3050a0224459834d11360ab444883df07a20bc2044c1430112042c04883df111a0f3c468410b828612842a18497066a0f8c142801702160f3c169891708120972085c13911622264251841304e61162051c4710e461bc439284130c760b4c38f408987a60942036c40101122064378875112c61ff4238882501f2208c33a8081014604d421688150f0e237c062806d0215028e2ea80f90ba60cdc05140898802217c044813508e210b44348471071e034411d83cf040625142a083df09ea27744e081631105022620f8337031611c425480890efe188407c80a381ae0fc2044c471066e0bf4044877d0eda19443bd8413066202041e780a30a7e031425d829b099e06241ae836908060b440bb83db06c61762044c471066e12a407c80d701fa0fc40d28151151602220c5c2fd066e107c391870b0c7611c4040872508260cc4051853f0e3e031425d83cf099e251c0c58a79080a06d4294893e883f1c044b1877d03961d0a200c7d508e21f743ed837708861f643e1823b07e710cc1d94045808a06c2054c0a907e50ff61d08a008153106c054873480730cdc07e803884ef0a9c13b4221882e0e8411043f389361c821d9c2f7074211121c7c41b082e22d2170c0fd066e00e42048a250886274c29b854508d20f9417086fd0476270c37b42e1946202ac17043878836274a039c30114ae01ca1b6c36f04750d8e048833d14890cce19e899685870b0c1d94331866a26b2190c32f066620fa172c28f04ef0e8413b42c185da104416042d3879e0b4c0a1427787ce0ff428e804989ca151418e404786c60db41b4843905ca0124023838684a70e8441e421784a6085a136c34104d906ae197827681bb0c0406e41a78356069a076c2f701d9082e0f7820a85e3092c4ce425186620942116c30704590b6e5548464849f0a9c1274143866a050a141c38f09bd097612e8a58840f076419040e181c204c20fac33512ce14f410382da83e707cc0fa828284fb0bc43b8427b84fa144c13d43e9881213e206ec0dd026107760ee8a3703c50f763a782ef0d890dee1ee898884ab0cd440f880901060954291413f863604544d1401d923222ec48d890711fa2394467801d06f604fa189c09509a62602096c12d0d0202043ec401b9506006a0e1c1c3038909c60c288ce81430c44189811b023209c405041c39326070a1c0c08107021722160ca29058109ae19c82ad04d50aee47789110576246a1eec3ef00320fa21ddc0c514350b4e4d7845684270bec3df41fd81a2) (q (ReplayFast.packedGroup 6 0x1a0205bc0eb020601564a48509092a141c1d689670a0a257c08b82e9019a0a1c077852103ce06ac0e7805481570a1c21d810280cf02ac33b4055881a041c078806700aa008c23f84b308ea059405e40ab80f60794342407b80361912039c01b0ebd018600d83dc80a7006c3a9404d85521b52021c0d1076900ee0298228803700ec00d82f3008603e40a2809712c608ec33b824f0f95006e021803b003611b44b188730d1621c40b887de808700ec07c801b028a28b408a831b08da0ca402180c300fe04d41808073021a2a2c062813f12ce141c4cd8569009a1872021c03b01f2122c09a89490a22123c00d8145012e28b4090811508da08ec03082a9016e012c021406181f2122c03d896300c215740848a5f005a042a053c329054a034c4c840a18ff628bc43440618d0206943414043807603e4194811102120b9c0628a48803700ec07c80fd028a258403080a7008602840c9801b036200b42e6401b812e006c1948781015602043db86d4814302841db40a780c200ec07c8145012e03f400d8329022204244ac8301076e03a401b819303621e04055808110ee1b52030c03b01f2051404b801b091604d44a48511091e018402580b7055208ea030c03b01f2006c24581351292142c28f850712ce0d142398a2d022a0ca40848959018a068409784090102273c11d83c705521e0c1ff404d865225a41f6401b809a00ec2ac80f901fa05144b0804300c2016c183801a80c3013401d80f9028a194c0c98043076e018401681b0814302341cb822c809b00ec4b180a10ca608ec07c811112b2042418083b702ce04d40538ab70156064c0c78097009a09bc3c4892d03aa24c2053c9ff0455028605f803b01f2122c09a896301f22adc05380fd014204341838061000e00b452f40bf807603e4245813502120354050c0db156e02ac04b82710ada1594163856280f7055c1b0815106e210a40e2404d8d1a1a241638686807702844c7803b0196141c4b381cd025900ee05f80a1131e1444247804d00f608ec3e182a90076025c51e407b814201ec02680a10f86263c283896706521fac1eb8668817f013433440a18476039c236825880ff03441a4407b85de0734418405f8902015a028c3c5021d013611d804d014211b4028807b00fe02fc02f8832817f073c0b8878080ff0134028846d00fe017c439407f814205c43ec407b88da0952028c0a107da142426a85070a7a259c282804d055211b419484910fb60cec2238a1f13b613f422d807b00fe01f406283c707960f2406c81bd018e01443e78313067a06ba028c2f5065206d41a285b90fca0c4c19e87e3158601440fb80bf044a083423e813681b30d1436f85730db20bcc54c840b0dba0c4c19e86d715860e840fb8223041604da050c62b009a11b4050805f0ced0286333813d0d05017e02f81230fe10136026823a809f0ca4050404d84820aa4073898f0a22123c283896705f2087409c8209010200ec18a80b9012e013c01f804d0f1e112c5548147024a0b7407f81e302f6050409a850101b105060f385a90b56046c08c8140848309040734137866a04da0c2c32703090876204842504a1040e4c78509092a135428383ad0a0a0bd415183a102060872138c0ab003227da120c681039e194a073c23b0e02039c31540d9867e0362073c3ed0a22123c28282a90da6039c120425d85522aac49d83e70dee016437a424187da142c28f82a90652124412087090d9e2aac49d83e70e0a287438342598c56095637f81710da5039e0928a3d1462025c01d80e70db509461438134849f0ca404082a9068d087606681ab086a087408342418c5a1c0c1208a5113210906367862d06ce1c0a11ec2910a6d08861918a8683330bcc36987cf033213da104c781039e1f62101c7670c8e05c43b541f5879e115c4ba83be837b06f41df41ef9332141c29e8ac9047506f608e841c836b07bc09b41af8da629bc3e64199881210440cc41a5818a037c3c3813482e30cd40b84199866604d20c5c3cf140d062619a84831465061655e8a3282ff1f34076c2a700a2137426a849501d905c61f6850712ce14f41de4163864a04144ca831e81db03b4127413d9596263a09bc447023a131a098c24107ce06f2095c3cf11e1048e0cc8a3c821703f411e40e7852e140a071c88913ba21ea06ec28104fe0b6418b835081af098404840a980da1a8a051c17f119d022615d8134810f05a44834085827a05c40b488c280eb0bec397406d82561a5a035c389125501261e18450808f01d412c403983ca1d12009c00d122d002648b827111f90016200800900721fcc00480cb080200e40808013010223bc0028973119d00e6080803901ce04d406688ee8073040401c8047000a25cc14182fd066e23f4467818502fe245c1e0838507b5011e14182fd066e133c4a3836514f2100c2948a450586293c14c4039820200e40738135085a07345048866807304041c581ae80270734352401183f6056c01b8108801300243f9800910ba072c3cb400980da100423880090022004c01c809107be0124339866b0cde0f3c04388dc8073004c182833913ba005c1a88285047600e4401880d0412208201cc4430b9214dc2a08545093e050c33889850cd9004e0238039026a0344190842d022e02441ef8013010a01ac35881370d3501ae08b806b0936) (ReplayFast.packedGroup 6 0x4cc29e85050986111c0c18184805b088428486bd0e9a1354192402b94ea0fa4110401f833e263a000c23b003e000409a82e9065200ac1a58507075a2704017802d022e10f43f6402f80560aa409a82e906520d2c2838967005a045c01780af075a007c4e0850b0a3e1444247850909ba016c2368001068200e422587c304f20204127807f134202e404e809907460e84064805708fe16f40564039805a04d417483290696141c1d6801f1382016c236800100cd00b600f8001026a0ba4194834b0a0e0eb44e08054803f04d4174802b06520d2c2838967003e010c3ec401f8fee000611d80390002007c09a82e906520d2c01681170a0e259c4e48132805b1f6409a82e9065200ac02d834105520d2c285851f0a0a13944af846d0fba09343e88781155601f41f28aad0f99007e015813505d20ca41a5850712ce000408b802f015e00e402d808113420314064803b005a013404c809d05d20d2c288848f055202e4285851f0a0e1364236803f0bf217dc00f8846807f0d2c288848f055202e4025850b0a3e112c01f831b02120974366402d826a0ba4015808113420314194804d0696144424782a90172045c2838967005e02bc02d846d03a60d0401f804b0056027c04b813505d20ca41a5850b0a3e06b4016884f048e25344fa825312fd00fe026809d013e0d2c288848f055202e4285851f0a121374225843300fa01fc1cf83a300ae11fc0f6813b05ad00ee1a58511091e0aa405c804b02121bf200fc93b07a207e402f4001847600ac09a803b03420ca4174834b0a0e0eb415f84090072016c236850b0a3e144424784d90972259c05e82a90896006c1948081009a04bc05c81150622046c08c803f03c62a3c0bb8001078e044c1a087770b4a013a000c01f03d60ffc0c3818102920002027c2a903d60ca4027403b8476006c3a28073003604d4174802b06520d2c154803b0a16147c3ab893b0e7d01ce00d813505d200ac194834b00b611b4283803b0a16147c26c877d0ee6020c3a38773068a01340df8a8f0262025c1f2823f14e21de201dc23b00361d140158081026a0ba4194834b0a22123c15480b90096013400d80cd0d7e016c06480cf018a142c28f850508da27d401d807280ff10fc53483fe80fb281c27985d08077025c2d0859d0ec600ec3ac8247129a1d544bf403b87ce2aac03f4039826a0ba4194834b0a0e259c01c89d50476016c236809b106a026c01c813505d20ca4015834b0a0a13944af807d020206b4126882b10621f2c2eb85db01920ba4194834b0a0e259c08b802f0a16147c28484d509ba0204026809d013211d426081d105522aac01d893b07ca209c556882880770ba415289ab074e00ea04dc13505d20ca4015834b0072141c4b383d703ca016c23687dc8073016c236802b007204d2027c081009a02e4097803f009d00e600d80390ea501fe01f854509ca0c7404d805e80730ba4194834b0a0e259c00d83d700721d2203ec02b026a0ba4194834b0a0e259c03e80af00360ca403f83d70f02073c3a3407f8ed2073c3a0407d826a0ba4015805b08da0ca41a5850712ce01ec03e83d7016e1c2a03ec3af0dc101ee00d86c10d8a124435d400f801e0b32033c7eb03ca1fea02dc13500b6092409a805b03fa02fa02dc05b00fa1fe202dc02b026a030c08b82e906520d2c2838967005e1414033807b05f21134233807d01ee074c2f985f10bea0b5403f884d07de262417180a710762abc4228955018a256c07d805b05b5029e053879c818701f405f40a7814e1f6a03ec06705f2030c11d802b026a045c17483290696141c4b3802f0286142426e850500fa0aa423381d30fb209140f585b30f9e032c03f8aaf0fa1032e12281eb0552119c0e985b30f9a01fc24687d1086229ea061c23b0056006c0b8874480fb0aa417483290696141c26c807c80ff257c1868a0f048607a407a80f3093901f604183cd06160ba4194834b0a0e14f404183cd040a0d4c4aa406780ce1fac03f806780ce20cc033802b026a0ba4194834b0a0e259c1eb87da80cf019c09a802b05d20ca41a5850712ce050c3e582e906520d2c28389670286045c017853d0a0a1394261895f13ce088422381b5044e047c50f84090832103c06280c906aa01f40e3819d03ae05340bc84b5096e11e41ab821101ea083c4f04067805604d417483290696141c4b38067017b006c3a2407b80f604d44a482e9005602bc37f8135005625242838967028604d4174802b129202bc36940b783ca1bca057c509092a141c4b3850512be045c06680ef0a4202bc0f3407b817e04d401582e906520d2c283853d12ce006c03d86c70d761044119407b875a259c06689bb076a1d1a033c01b06520f5c101402b826a00ac033807a81570d041ea407b8036190c075864c80cf0924015866880ab006c3a5404f803e013a015c13500561a04342846d04761a0c20881f50ccd00ae11d8067065204d4174807b1292141c1d680550d02142426e80ab0d0610cc05e8653074610fc20486810ca60e8c2ae80f700560dcc25789a88057036c015810880ab074c34084330aae156c05b862a805b1c042fb85f900a900ae016802b039102fe00d8760817b055c0a881c2815714f4194841112c901fe03f813480cf019c33b40558156015203fc07f1442279c3fc406780ce11b409a86831532))) (q (ReplayFast.packedGroup 6 0x2714001800a804f23ec0b688b88027277404840038006063400980168043122400b40038006063400b80210432001c05140218006063400b80a3071228340af40038c26065448c88fd0006092c13082631226244401083991229008601381730041000e12b800302a501261c4846a808b0e843c84043879e0ec201fc9dd07bd00ee19c826b085e091c1f5826680430fdc010403380a200ca01bc40703b60122007c1df001e085a010c375043e0e4c1d5401580ee066a003c00708c20e3449e892b1432005c1ce818d0017042445d88ef120e04140b686cc800f0f14003838902be00dc010400782a2273c003893d06b20d6c1ae80150896002c04981e2802b005c0be8012800f11c44e78007078a008401b81bb02be078400b839d078a06440c7807904da29c41598015122500861658088800f005c5218a4b000e03941ce400782b6001c0ae835d1486273c0d481e08017002c055401b801608d200cc0370062002200ac019002a006c14582951115006e05480198d3a006414982970d29006634e86930552221200ac89300da0a7c443400588e20012005c5890032002c19f81f100360c0416280c50029006e005801903e2005406282cb084a17bc2bb81cd0b81005601080150036168a010c0150bde0bcc00b89a10102157200ac00b08e21792005c00b0042005c1b5835f07c2186400a861b0b26171c3054015803207c426f803a8017002c00a808b007d00862fa80210b1100fe00c836b06be00fa010c00b002a022c00c836b06be008401fc33d007d008600d801700160dac1af83e10076058401085c70b4d00661af804b00160dac00c83d90c32010a00cc01900960dac1af83db04c90066022859306d60d7c02583db009a011400b800b002a013c0458327003207c413482ab0b2e16540c5858a809f0dac1af804b07b60054005808f0085013602580450b31012e2c48471008b00042f2404382be00ea01fc3db158d00ee01d85d9002f1f6400b87c303961e0200bc7d9007e005c39987d5003600043a289bd00421f6a00bc7330fb20114182804306ee0e5423787dd086608ec15e848d0f9e137400b81b70fa10116369804b08660112025c395008626ec1d6852b06ee123411d404588de1f72021c1350cce11bc01f873306ee0bdc10d82fd072a1f7411d8443086609dc1d087d1088a005c05287c2807f1b4c0e78780807b1ca4395872d05ca1cc201dc191031e07ca01cc1c90182071201ac1cf0d01007e109801f00e900162378345000900be3cb80010e4d00b614982a90c7900ae2e5878b10360e9440040218056000400f82f901be29b418080210846109c4fc837a8043072401081c68057007c1a280010072012c031855505fe271423981b300561b4c01a88cf067a260404a80e101020b0c0e0805d008a189a015c11700020ca44bb802b0a0e00b406289670f02025454a802e80730d1400f8aa9022e0004239844d0366068c01c86d3006a0cf4094803b076e05d431381890da100ee19e82ff03fe00f410a82c3047100e619489770a0e259c55188ba805f0a343d8402d839e08ec3ec81710d0100ae17a80ef131625da010c1bb0631007e015811d0042007c422843d0d0500ae4198021805a00ac00f836d004100b600d8753005700ac016801f005e28bc1b687ec805f0db4421402d803e00b4015810106da111c42182f303de0662015c02b022e10f433b402d803e00b4017836d0de900be17a81ef04760dbc3e7402d8de620c400d8345007500ae00f88288043006c3ab401f805620cc015802f022e00fc01080010fd6007c3798301005a266c20985070a120d0c11d84dd09aa0314154809507fa209a016c8310057000401c8301005600bc0108329005a0254062806512ce141c1f6823a805b219c4cd8509047620ec16a84dd09aa0e84016842a807300fc01c802b005e0084000804305de1bfa021c33d0dde207441080ef009a0e6c401809f059100e6015802f007e079405088b480570004010831300720c0401580430a9e10241f689870776141a017c05300361d8401780010602006c189802b05e609f2026c3ed01da142201fc03f0002013419e89970812037c04a8301058a07dc433899b0a1208ec16a82cf1075013601f802100020cf405f804d024e219c1cd8097013e2534426404d8002219c4cd85090dfe08ec076883a807f0084000833d007e0c044cb80df0812025402188310476266c28480010602037c19e8997012a0b140fb840905520b3c4134043805613f42a785410a1a0fb201fc01b068a00e437988310077073c17d40398002008419e831300720bd44c781ef0a1208ec0bf87d88073047437e81890da500be010801b00f6285c0408744804319dc000868100420c04179802b0d0500b60628a00804319dc34082f3000200b44cc85070a12259c26a8021007208ec017883b154e0252017c33d065200bc4ea40398dfe0086016868105e62664282895f0a0e14f44b384c3023a092c00082b9088e287c517896f04420614010840b00721484063806903ae053c25f847b03de151a01cc021088e141c29e89670a0a130c08e80690176075a016c01b005a1d82017c2a307420bcc0b1402d8d020bcc000833d003600bc030899b145e0c4c016896e805f1a04179824b12de088420480c5005e06740e3402f823a0ca44cd850712ce) (q (ReplayFast.packedGroup 5 0xf9c354400d87ea0034007c1911231002e0098005050a005c00583f5079e0034010801d02aa06440c780b101660a5c15488d31182225c014800e8017004c0028003003e002c14b82a9054e00543d281970f6900560018005050a006410c80150a36009200ac0030055002e00180050026002c00a801900570edc0d8806b02e9005600a86548017000c0028013003e065c005865905261972005c003000a0a1400c800b004b06c41e2806b046d002e00b800304ea260c1e0819b004a184c005402581460094042401f80220f7c00cc90b003200cc0b4893512050076353829d05260a8c34d86a1032e1a42009c005050a000c00b847108de08ec009802b003a007c331803b0086245a00fc28507c619f400f832d0cc2199432d82ed0886299422a83f70479007600b800508e208ec009802b08de0a14017802d0512277405a8699003a1a6a015c3f507a20fe41e7800d0d3606444ee83b71245004e11d8471000a0a1400b8013079e00340158191031e0372009c23b08de11c40028003007a004c01b803511a2063c05888e8807b0a9c14283e3076e00f401d87ab0f461e9c3d482ed065a10440228a64807700640d883df0c2600ea01ec2a7052e0a141f1802b10ea21e43d0853910f900b6142802f051e00b201ac017002600dc1ce402f8cb2007c350402d8caa007c348402b852e0a8415380e2803f005c00e801f06a20c1401a8636803f0ce4048834f07be237200ec3e30cfa0cb41d182ed08222994342401585460a9c32e401186fe08ec3d682a10cb90026016863e800b0024001803d122600141db8231001606440c783c1008e260c230898d0039002e00b80a3000e0042002c009002e00f400280a300060124035800a800b244c00480030322063c1e08047122a06c4002846308e2118422f898d005e08043f382b7005601640e281d90029001600483c10a52244c1ef825f008e000c0d88005040200dc017400587be096c12f803f031e064400282b513e60b7c2398989003d00160238191085e0012023c007097900fe0c78a3d008d00f600480d7122500de238803e800b0f042388529047611bc0c78191000600f400281c5006e081c00a404388e2004610c851a8013004400480030e6e24d4483816f122900ce485816d117d0066485816f124100460048003002228641c6892b0015004600b8009000e004400c815f07061e743cd823b079e1052008c0170096001c00881c7122e0f1402187c107a61ebc01982bb0f75010e1e28043079e00cc15d87bc80670cf40194011802207ec365823b02561e32025c1ad04de29340dc40218322063c4754009802e0024010806f12e6) (ReplayFast.packedGroup 3 0x8ec00b800b000e0004244846308c2117c00180a3131a01c40e487848007002c003801700021224230898d08be118c051800303620df40468071039207740d381590fd5000600b80050016001c006846d0026000c0c8818f001e00540088019036211841db851b14c20e44125898d0002021c10d81b111f6009c4718905008208bc466814b11fe008c258837909950006005801700060014003800d002606440c7846d001e0054008801908c206c453083b71302065c0aa828500de1084000880b112a05ac01c81cf0062006c3884001855200040044011850a004455f87b50552196200ac2970526)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14451 : (runProg 6 (evenMask 217) (s14451,get4 s14451 0) p14451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u88 Z1660 88) 96) 128)
  have u94 := (R u128 (R u96 (R u88 Z1666 88) 96) 128)
  have u92 := (R u128 (R u96 (R u88 Z1669 88) 96) 128)
  have u80 := (R u128 (R u96 (R u88 Z1671 88) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u28 := (R (R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92) u94 94)
  have u31 := (R (R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94) u95 95)
  have good : Claims4 f s14451 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5622 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1771,(R u49 Z2902 49),Z4604⟩,⟨⟨Z261,(R (R Z5811 u120 120) u124 124),Z261,Z261⟩,(R Z2047 u111 111),Z3352,(R (R (R (R Z4846 u27 27) u72 72) u91 91) u124 124)⟩,⟨⟨Z565,(R (R Z7302 u16 16) u80 80),Z565,Z565⟩,(R u107 Z2272 107),Z3739,(R (R Z5001 u27 27) u91 91)⟩,⟨Z1102,(R u113 Z2551 113),Z4116,(R (R (R (R Z5315 u27 27) u84 84) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5650 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1853,Z2972,Z4730⟩,⟨⟨(R Z326 u23 23),Z5855,(R Z326 u23 23),(R Z326 u23 23)⟩,Z2065,Z3458,(R Z4887 u72 72)⟩,⟨⟨(R u109 Z657 109),(R (R Z7388 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3830,(R Z5054 u124 124)⟩,⟨(R Z1278 u27 27),Z2645,(R (R Z4207 u27 27) u91 91),(R Z5383 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5683 u27 27) u91 91) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u45 Z1892 45),Z3105,(R (R (R Z4765 u72 72) u78 78) u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z6776 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z2178 u41 41),Z3581,Z4926⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z7703 u30 30) u94 94),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R u109 Z2363 109),Z3878,(R Z5197 u84 84)⟩,⟨Z1353,(R u113 Z2714 113),(R (R Z4424 u27 27) u91 91),(R (R Z5413 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R (R Z5702 u27 27) u91 91) u120 120) u124 124),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1985,(R u128 Z3195 128),(R (R (R Z4796 u72 72) u84 84) u124 124)⟩,⟨⟨Z505,Z7032,Z505,Z505⟩,(R u107 Z2239 107),Z3675,(R Z4965 u86 86)⟩,⟨(R Z933 u84 84),(R u113 Z2510 113),(R Z4020 u72 72),(R (R Z5256 u27 27) u91 91)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z2785 u86 86),(R (R Z4488 u27 27) u91 91),(R (R Z5477 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5631,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u43 Z1789 43),Z2946,Z4628⟩,⟨⟨Z270,Z5821,Z270,Z270⟩,Z2052,Z3392,(R (R Z4855 u72 72) u120 120)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z7315 u16 16) u80 80),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u45 Z2299 45),Z3760,(R Z5009 u124 124)⟩,⟨(R (R Z1119 u24 24) u30 30),(R u113 Z2555 113),(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R Z5348 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5655 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1863,(R Z2993 u124 124),(R Z4738 u72 72)⟩,⟨⟨(R u87 Z345 87),(R Z5859 u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,Z2069,Z3464,(R Z4897 u72 72)⟩,⟨⟨(R u109 Z664 109),(R (R Z7402 u30 30) u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u45 Z2333 45),Z3854,(R (R Z5079 u78 78) u84 84)⟩,⟨(R Z1304 u91 91),Z2649,(R (R (R Z4265 u27 27) u84 84) u91 91),(R Z5388 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5687 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u109 Z1931 109),(R u45 Z3121 45),(R Z4775 u72 72)⟩,⟨⟨Z466,Z6869,Z466,Z466⟩,(R Z2205 u105 105),Z3620,Z4935⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z2457 u16 16) u47 47),Z3882,(R Z5221 u86 86)⟩,⟨(R (R Z1359 u92 92) u94 94),Z2736,(R Z4454 u120 120),(R Z5441 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5707 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1992,(R (R Z3232 u47 47) u64 64),(R (R (R Z4826 u27 27) u72 72) u91 91)⟩,⟨⟨(R Z510 u78 78),(R (R Z7064 u16 16) u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u43 Z2243 43),Z3683,Z4984⟩,⟨(R u28 Z991 28),(R u113 Z2515 113),(R (R Z4038 u72 72) u124 124),(R Z5265 u124 124)⟩,⟨(R (R u31 (R (R Z1594 u23 23) u27 27) 31) u32 32),(R u87 Z2828 87),(R (R (R Z4498 u27 27) u91 91) u120 120),(R (R (R Z5503 u86 86) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5639 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1807,Z2958,Z4648⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z5837,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z2056,Z3403,(R Z4874 u72 72)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u45 Z2310 45),Z3764,Z5037⟩,⟨(R u88 (R u87 Z1178 87) 88),Z2575,(R Z4168 u78 78),(R (R (R Z5354 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5660 u27 27) u91 91) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1882,Z2999,(R Z4743 u72 72)⟩,⟨⟨Z357,(R (R Z5870 u120 120) u124 124),Z357,Z357⟩,Z2086,Z3500,(R (R Z4901 u72 72) u124 124)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z7439,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u45 Z2337 45),Z3863,(R (R Z5087 u78 78) u84 84)⟩,⟨(R u28 Z1310 28),(R (R Z2675 u120 120) u124 124),(R (R Z4300 u84 84) u120 120),(R (R Z5394 u84 84) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z5693 u27 27) u91 91),Z159,Z159⟩,Z1965,Z3153,(R Z4783 u72 72)⟩,⟨⟨Z478,(R (R Z6928 u16 16) u80 80),Z478,Z478⟩,(R u43 Z2214 43),Z3641,(R (R Z4949 u84 84) u124 124)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2483 u80 80) u111 111),Z3886,Z5246⟩,⟨(R (R u28 (R Z1434 u27 27) 28) u32 32),Z2750,Z4464,(R (R (R Z5447 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5747 u120 120) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z2017 u47 47),(R u128 (R u96 Z3306 96) 128),(R (R Z4835 u72 72) u124 124)⟩,⟨⟨(R u43 Z521 43),(R (R Z7184 u16 16) u80 80),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u43 Z2247 43),Z3710,Z4990⟩,⟨(R u28 Z1003 28),(R u113 Z2519 113),(R Z4052 u78 78),(R Z5282 u124 124)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z2834 u120 120),(R (R Z4505 u27 27) u91 91),(R (R Z5592 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5646,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1833,Z2963,(R Z4696 u120 120)⟩,⟨⟨Z302,(R Z5849 u120 120),Z302,Z302⟩,Z2061,Z3452,(R (R Z4880 u72 72) u124 124)⟩,⟨⟨(R u45 Z625 45),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u45 Z625 45),(R u45 Z625 45)⟩,(R u109 Z2316 109),Z3799,Z5045⟩,⟨(R u87 Z1190 87),(R u113 Z2605 113),(R Z4184 u78 78),(R (R (R (R Z5359 u27 27) u84 84) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5676 u27 27) u91 91) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1887,(R (R Z3047 u91 91) u124 124),(R Z4749 u72 72)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z6764 u16 16) u80 80),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z2155,Z3528,(R Z4921 u84 84)⟩,⟨⟨Z724,Z7474,Z724,Z724⟩,(R u109 Z2357 109),Z3874,(R (R (R Z5132 u27 27) u78 78) u91 91)⟩,⟨(R u28 Z1323 28),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4357 u86 86) u124 124),(R Z5403 u84 84)⟩⟩,⟨⟨⟨Z176,(R (R Z5697 u27 27) u91 91),Z176,Z176⟩,Z1969,(R (R Z3181 u30 30) u64 64),(R (R Z4792 u72 72) u84 84)⟩,⟨⟨Z495,(R (R Z6962 u30 30) u94 94),Z495,Z495⟩,(R u107 Z2228 107),Z3665,(R Z4958 u86 86)⟩,⟨Z907,(R u113 Z2506 113),(R (R (R Z4002 u27 27) u72 72) u91 91),(R (R Z5251 u27 27) u91 91)⟩,⟨Z1509,(R Z2781 u120 120),(R (R Z4470 u27 27) u91 91),(R (R (R (R Z5451 u27 27) u86 86) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5799 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2041,Z3321,(R (R (R Z4840 u27 27) u72 72) u91 91)⟩,⟨⟨(R u107 Z545 107),Z7288,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u43 Z2251 43),Z3719,(R (R Z4996 u27 27) u91 91)⟩,⟨(R Z1065 u23 23),(R u49 Z2530 49),Z4088,(R Z5295 u124 124)⟩,⟨Z1742,Z2852,(R (R Z4511 u27 27) u91 91),(R (R Z5596 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5623,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1772,(R u113 Z2924 113),(R Z4608 u120 120)⟩,⟨⟨Z262,(R Z5815 u124 124),Z262,Z262⟩,(R Z2048 u111 111),Z3372,(R (R (R Z4847 u27 27) u72 72) u91 91)⟩,⟨⟨(R u28 Z573 28),(R (R Z7303 u16 16) u80 80),(R u28 Z573 28),(R u28 Z573 28)⟩,(R u107 Z2273 107),Z3756,Z5003⟩,⟨Z1105,(R u113 Z2552 113),Z4120,(R (R (R Z5324 u84 84) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5651 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1858,Z2982,Z4732⟩,⟨⟨(R u87 Z340 87),Z5856,(R u87 Z340 87),(R u87 Z340 87)⟩,Z2066,Z3460,(R (R Z4894 u72 72) u120 120)⟩,⟨⟨(R u109 Z659 109),(R (R Z7389 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u45 Z2330 45),Z3831,(R Z5055 u124 124)⟩,⟨Z1286,Z2646,(R (R Z4208 u27 27) u91 91),(R Z5384 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5684 u27 27) u91 91) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u45 Z1905 45),(R u45 Z3108 45),(R Z4771 u72 72)⟩,⟨⟨(R Z455 u105 105),(R (R Z6784 u30 30) u94 94),(R Z455 u105 105),(R Z455 u105 105)⟩,(R Z2202 u105 105),Z3589,Z4930⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z7787 u30 30) u94 94),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,(R Z2381 u78 78),Z3879,(R Z5207 u84 84)⟩,⟨(R (R Z1354 u92 92) u94 94),(R u113 Z2725 113),Z4438,(R (R (R Z5431 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z5703 u27 27) u91 91) u120 120),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1988,(R u128 Z3198 128),(R (R Z4797 u72 72) u84 84)⟩,⟨⟨(R Z506 u78 78),(R (R Z7053 u16 16) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u107 Z2240 107),Z3677,(R (R Z4979 u27 27) u91 91)⟩,⟨(R Z960 u27 27),(R u113 Z2511 113),(R Z4022 u72 72),(R (R Z5257 u27 27) u91 91)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z2786 u86 86) u120 120),(R (R Z4492 u27 27) u91 91),(R (R Z5478 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5633,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u43 Z1792 43),Z2947,Z4632⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5828 u120 120),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z2053,Z3393,(R (R Z4856 u72 72) u124 124)⟩,⟨⟨(R Z613 u80 80),(R (R Z7316 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u45 Z2300 45),Z3761,Z5011⟩,⟨(R (R Z1121 u24 24) u30 30),(R u113 Z2556 113),(R Z4156 u78 78),(R (R Z5349 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5656 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1870,(R Z2994 u124 124),(R (R (R Z4739 u27 27) u72 72) u91 91)⟩,⟨⟨(R u87 Z346 87),(R Z5860 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,Z2076,Z3467,(R (R (R Z4898 u72 72) u120 120) u124 124)⟩,⟨⟨(R Z665 u78 78),(R (R Z7414 u30 30) u94 94),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u45 Z2334 45),Z3859,(R (R Z5081 u78 78) u84 84)⟩,⟨(R Z1306 u91 91),Z2651,(R (R (R Z4267 u27 27) u84 84) u91 91),(R Z5389 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5689 u27 27) u91 91) u120 120),Z141,Z141⟩,Z1943,(R u109 Z3141 109),(R Z4777 u72 72)⟩,⟨⟨Z471,Z6911,Z471,Z471⟩,(R Z2206 u105 105),Z3633,(R Z4939 u84 84)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3883,(R (R Z5235 u27 27) u91 91)⟩,⟨(R u28 Z1428 28),Z2745,(R Z4458 u124 124),(R (R (R Z5443 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5738,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1993,(R (R Z3263 u95 95) u111 111),(R Z4830 u72 72)⟩,⟨⟨(R Z511 u78 78),(R (R Z7065 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u43 Z2244 43),Z3684,(R Z4987 u120 120)⟩,⟨Z992,(R u113 Z2516 113),(R Z4044 u72 72),Z5266⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u87 Z2829 87),(R (R (R Z4499 u27 27) u91 91) u120 120),(R (R Z5587 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5640 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u107 Z1815 107),Z2959,Z4656⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5843 u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z2057,Z3412,(R Z4876 u72 72)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u45 Z2311 45),Z3769,(R Z5039 u124 124)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R u49 Z2576 49),(R Z4172 u78 78),(R (R (R Z5355 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5661 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1884,(R u43 Z3005 43),(R Z4744 u72 72)⟩,⟨⟨Z360,(R Z5871 u120 120),Z360,Z360⟩,(R (R Z2099 u72 72) u120 120),Z3517,(R (R Z4902 u72 72) u124 124)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z7456 u30 30) u94 94),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u45 Z2338 45),Z3866,(R (R (R (R Z5090 u27 27) u78 78) u86 86) u91 91)⟩,⟨(R u28 Z1311 28),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z4321 u27 27) u86 86) u91 91),(R Z5395 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5694 u27 27) u91 91) u120 120),Z160,Z160⟩,Z1966,Z3158,(R (R (R (R Z4787 u27 27) u72 72) u84 84) u91 91)⟩,⟨⟨Z483,(R (R Z6929 u16 16) u80 80),Z483,Z483⟩,(R u43 Z2222 43),Z3642,(R (R (R Z4954 u27 27) u86 86) u91 91)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2490 49),(R Z3976 u72 72),(R (R Z5247 u27 27) u91 91)⟩,⟨Z1466,Z2754,Z4466,(R (R (R Z5448 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5750 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z2018 u47 47),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z4836 u72 72)⟩,⟨⟨(R u43 Z525 43),(R (R Z7185 u16 16) u80 80),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u43 Z2248 43),Z3712,(R (R Z4991 u27 27) u91 91)⟩,⟨(R u28 Z1004 28),(R u113 Z2521 113),(R Z4061 u86 86),(R Z5289 u124 124)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z2841,(R (R Z4507 u27 27) u91 91),(R (R Z5593 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5647 u120 120) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1837,Z2965,Z4704⟩,⟨⟨Z304,Z5852,Z304,Z304⟩,Z2062,Z3454,(R Z4881 u72 72)⟩,⟨⟨(R u45 Z627 45),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R u45 Z627 45),(R u45 Z627 45)⟩,(R u109 Z2317 109),Z3823,(R (R Z5051 u120 120) u124 124)⟩,⟨(R (R u87 Z1200 87) u95 95),(R u113 Z2613 113),(R Z4188 u78 78),(R (R (R (R Z5360 u27 27) u84 84) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5678 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1888,(R u28 Z3056 28),(R Z4750 u72 72)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2175,Z3531,(R Z4922 u86 86)⟩,⟨⟨(R u31 Z741 31),Z7552,(R u31 Z741 31),(R u31 Z741 31)⟩,(R u109 Z2358 109),Z3875,(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120)⟩,⟨Z1341,(R u49 Z2687 49),(R Z4368 u86 86),(R (R Z5404 u84 84) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5698 u27 27) u91 91) u120 120),Z182,Z182⟩,Z1972,(R (R Z3182 u30 30) u64 64),(R (R Z4793 u72 72) u84 84)⟩,⟨⟨Z499,(R (R Z7004 u30 30) u94 94),Z499,Z499⟩,(R u107 Z2229 107),Z3668,(R Z4959 u86 86)⟩,⟨(R (R Z930 u84 84) u86 86),(R u113 Z2507 113),(R (R (R Z4003 u27 27) u72 72) u91 91),(R (R Z5252 u27 27) u91 91)⟩,⟨Z1510,(R (R Z2782 u86 86) u120 120),(R (R Z4471 u27 27) u91 91),(R (R (R Z5452 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨Z247,Z5800,Z247,Z247⟩,(R Z2043 u111 111),Z3322,(R (R (R Z4842 u27 27) u72 72) u91 91)⟩,⟨⟨(R u107 Z547 107),(R (R Z7293 u16 16) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u43 Z2252 43),Z3733,(R (R (R Z4998 u27 27) u91 91) u120 120)⟩,⟨(R u87 Z1082 87),(R u49 Z2531 49),Z4092,(R Z5309 u120 120)⟩,⟨Z1754,(R (R Z2864 u24 24) u64 64),(R (R Z4512 u27 27) u91 91),(R (R Z5597 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5628 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1775,(R u113 Z2928 113),Z4616⟩,⟨⟨Z263,Z5818,Z263,Z263⟩,Z2049,Z3378,(R (R (R Z4848 u27 27) u72 72) u91 91)⟩,⟨⟨(R u28 Z579 28),(R (R Z7305 u16 16) u80 80),(R u28 Z579 28),(R u28 Z579 28)⟩,(R u107 Z2275 107),Z3758,Z5004⟩,⟨Z1114,(R u113 Z2553 113),(R Z4138 u78 78),(R (R (R Z5340 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5652,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1859,Z2991,(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R u87 Z342 87),(R (R Z5857 u120 120) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,Z2067,Z3462,(R (R Z4895 u72 72) u124 124)⟩,⟨⟨(R u109 Z660 109),(R (R Z7393 u16 16) u80 80),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u45 Z2331 45),Z3842,Z5056⟩,⟨(R Z1301 u91 91),Z2647,Z4221,(R Z5385 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5685 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1913,(R u45 Z3113 45),(R (R (R Z4772 u27 27) u72 72) u91 91)⟩,⟨⟨Z459,(R (R Z6797 u30 30) u94 94),Z459,Z459⟩,(R Z2203 u105 105),Z3609,(R Z4933 u120 120)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z7792 u30 30) u94 94),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z2435,Z3880,(R (R (R Z5210 u27 27) u86 86) u91 91)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u113 Z2726 113),Z4442,(R Z5435 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z5704 u27 27) u91 91) u120 120),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1990,(R Z3209 u94 94),(R (R Z4798 u72 72) u84 84)⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3680,Z4982⟩,⟨(R (R Z962 u23 23) u27 27),(R u113 Z2512 113),(R (R Z4034 u72 72) u120 120),Z5262⟩,⟨(R u31 Z1588 31),Z2787,(R (R Z4496 u27 27) u91 91),(R (R Z5485 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5636,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u43 Z1793 43),Z2949,(R Z4636 u120 120)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5834 u120 120),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z2054,Z3394,(R Z4858 u72 72)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u45 Z2301 45),Z3762,(R Z5032 u120 120)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u113 Z2557 113),(R Z4160 u78 78),(R Z5350 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5657 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1873,(R Z2995 u124 124),(R Z4740 u72 72)⟩,⟨⟨(R Z348 u72 72),Z5862,(R Z348 u72 72),(R Z348 u72 72)⟩,Z2077,Z3488,(R (R Z4899 u72 72) u120 120)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z7418,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u45 Z2335 45),Z3860,(R (R (R Z5085 u78 78) u84 84) u124 124)⟩,⟨Z1307,Z2653,(R (R (R Z4268 u27 27) u84 84) u91 91),(R Z5392 u84 84)⟩⟩,⟨⟨⟨Z152,(R (R Z5691 u27 27) u91 91),Z152,Z152⟩,Z1949,(R u109 Z3147 109),(R (R Z4781 u72 72) u124 124)⟩,⟨⟨Z472,(R (R Z6917 u16 16) u80 80),Z472,Z472⟩,(R u43 Z2212 43),Z3637,(R (R (R Z4940 u27 27) u84 84) u91 91)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3884,Z5238⟩,⟨(R u28 Z1429 28),Z2748,(R Z4460 u124 124),(R (R (R Z5445 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5739 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1994,(R u128 (R u96 Z3294 96) 128),(R Z4831 u72 72)⟩,⟨⟨Z512,Z7160,Z512,Z512⟩,(R u43 Z2245 43),Z3688,(R Z4988 u124 124)⟩,⟨(R u28 Z997 28),(R u113 Z2517 113),(R Z4046 u72 72),Z5267⟩,⟨(R u49 (R u1 Z1694 1) 49),(R u87 Z2831 87),(R (R (R Z4500 u27 27) u91 91) u120 120),(R (R Z5590 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5642,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u107 Z1819 107),Z2960,Z4688⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z5844 u124 124),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z2058,Z3434,(R Z4878 u72 72)⟩,⟨⟨Z618,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z618,Z618⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3793,Z5040⟩,⟨(R u88 (R u87 Z1181 87) 88),(R u49 Z2588 49),(R (R Z4176 u78 78) u120 120),(R (R (R Z5357 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5662 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1885,(R u107 Z3037 107),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5872 u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R Z2100 u72 72) u120 120),Z3521,(R Z4903 u72 72)⟩,⟨⟨(R Z696 u30 30),(R (R Z7457 u30 30) u94 94),(R Z696 u30 30),(R Z696 u30 30)⟩,(R u45 Z2339 45),Z3868,(R (R (R Z5115 u27 27) u78 78) u91 91)⟩,⟨Z1315,(R (R Z2678 u84 84) u124 124),(R Z4340 u86 86),(R Z5398 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5695 u27 27) u91 91) u124 124),Z164,Z164⟩,Z1967,(R Z3179 u64 64),(R (R Z4790 u72 72) u84 84)⟩,⟨⟨Z488,(R (R Z6930 u16 16) u80 80),Z488,Z488⟩,(R u43 Z2223 43),Z3654,(R Z4955 u86 86)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2496 49),(R Z3998 u72 72),(R (R Z5249 u27 27) u91 91)⟩,⟨(R u31 Z1477 31),Z2768,Z4468,(R (R (R Z5449 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5796,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z2020 u47 47),Z3317,(R Z4837 u72 72)⟩,⟨⟨(R u43 Z530 43),(R (R Z7186 u16 16) u80 80),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u43 Z2249 43),Z3713,(R (R Z4994 u27 27) u91 91)⟩,⟨(R u28 Z1009 28),(R u49 Z2525 49),(R Z4064 u86 86),Z5290⟩,⟨(R u113 (R u65 Z1723 65) 113),Z2843,(R (R Z4508 u27 27) u91 91),(R (R (R Z5594 u27 27) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5648 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1841,Z2968,(R (R Z4710 u120 120) u124 124)⟩,⟨⟨Z305,(R Z5853 u120 120),Z305,Z305⟩,Z2063,Z3455,(R Z4884 u72 72)⟩,⟨⟨(R u45 Z628 45),(R (R Z7377 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u109 Z2326 109),Z3826,(R Z5052 u120 120)⟩,⟨Z1254,Z2628,(R (R Z4205 u27 27) u91 91),(R (R (R Z5361 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨Z87,(R (R Z5679 u27 27) u91 91),Z87,Z87⟩,Z1889,(R u28 Z3067 28),(R (R Z4761 u72 72) u78 78)⟩,⟨⟨(R Z429 u41 41),(R (R Z6773 u16 16) u80 80),(R Z429 u41 41),(R Z429 u41 41)⟩,(R Z2176 u41 41),Z3553,Z4924⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z7601 u30 30) u94 94),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u109 Z2360 109),Z3876,(R (R Z5169 u78 78) u124 124)⟩,⟨Z1342,(R u49 Z2688 49),(R (R Z4421 u27 27) u91 91),(R Z5406 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z5699 u27 27) u91 91) u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1981,(R (R Z3184 u30 30) u64 64),(R (R Z4794 u72 72) u84 84)⟩,⟨⟨Z500,(R (R Z7005 u30 30) u94 94),Z500,Z500⟩,(R u107 Z2230 107),Z3670,(R Z4960 u86 86)⟩,⟨(R (R Z931 u84 84) u86 86),(R u113 Z2508 113),(R (R (R Z4004 u27 27) u72 72) u91 91),(R (R (R Z5254 u27 27) u91 91) u120 120)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z2783 u86 86) u120 120),(R (R Z4472 u27 27) u91 91),(R (R (R Z5453 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨Z249,Z5801,Z249,Z249⟩,(R Z2044 u111 111),Z3327,(R (R (R Z4843 u27 27) u72 72) u91 91)⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z2269 107),Z3735,(R (R (R Z4999 u27 27) u91 91) u124 124)⟩,⟨(R Z1093 u86 86),(R u113 Z2549 113),Z4100,(R Z5311 u124 124)⟩,⟨Z1755,(R (R Z2865 u24 24) u64 64),Z4536,Z5607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5630,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1780,(R u113 Z2937 113),Z4620⟩,⟨⟨Z267,(R Z5819 u120 120),Z267,Z267⟩,Z2051,Z3384,(R Z4852 u72 72)⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u107 Z2277 107),Z3759,Z5005⟩,⟨(R Z1118 u24 24),(R u113 Z2554 113),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z5343 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5654 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1862,Z2992,(R (R Z4735 u72 72) u84 84)⟩,⟨⟨(R u87 Z343 87),(R Z5858 u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,Z2068,Z3463,(R Z4896 u72 72)⟩,⟨⟨(R u109 Z663 109),(R (R Z7395 u16 16) u80 80),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u45 Z2332 45),Z3847,(R (R (R (R Z5076 u27 27) u78 78) u84 84) u91 91)⟩,⟨(R Z1302 u91 91),Z2648,Z4224,(R (R Z5387 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5686 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u109 Z1918 109),(R u45 Z3115 45),(R Z4773 u72 72)⟩,⟨⟨Z460,Z6801,Z460,Z460⟩,(R Z2204 u105 105),Z3613,(R Z4934 u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2456 u47 47) u64 64),Z3881,(R (R Z5219 u86 86) u124 124)⟩,⟨(R (R Z1356 u92 92) u94 94),Z2734,Z4450,(R (R Z5440 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5705 u27 27) u91 91) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1991,Z3211,(R (R (R (R Z4801 u27 27) u72 72) u86 86) u91 91)⟩,⟨⟨(R Z508 u78 78),(R (R Z7062 u16 16) u80 80),(R Z508 u78 78),(R Z508 u78 78)⟩,Z2242,Z3682,Z4983⟩,⟨(R (R Z986 u84 84) u91 91),(R u113 Z2513 113),(R (R Z4036 u72 72) u120 120),(R Z5264 u120 120)⟩,⟨(R (R u31 (R (R Z1593 u23 23) u27 27) 31) u32 32),Z2795,(R (R (R Z4497 u27 27) u91 91) u120 120),(R (R Z5495 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5637,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u43 Z1804 43),Z2952,Z4644⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5835 u124 124),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z2055,Z3399,(R (R Z4873 u72 72) u124 124)⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u45 Z2309 45),Z3763,Z5034⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u113 Z2558 113),(R Z4166 u78 78),(R (R (R Z5352 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5659 u27 27) u91 91) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1879,(R Z2998 u124 124),(R Z4742 u72 72)⟩,⟨⟨Z354,(R (R Z5869 u120 120) u124 124),Z354,Z354⟩,Z2080,Z3498,(R (R Z4900 u72 72) u120 120)⟩,⟨⟨(R Z693 u16 16),(R (R Z7435 u30 30) u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u45 Z2336 45),Z3861,(R (R Z5086 u78 78) u84 84)⟩,⟨(R u28 Z1309 28),Z2654,(R Z4280 u84 84),(R (R Z5393 u84 84) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R Z5692 u27 27) u91 91),Z158,Z158⟩,Z1964,(R u109 Z3150 109),(R Z4782 u72 72)⟩,⟨⟨Z477,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z477,Z477⟩,(R u43 Z2213 43),Z3639,(R Z4941 u84 84)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3885,(R Z5243 u120 120)⟩,⟨(R u28 Z1433 28),Z2749,Z4462,(R (R (R Z5446 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5742,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1995,(R u128 (R u96 Z3300 96) 128),(R (R Z4834 u72 72) u120 120)⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u43 Z2246 43),Z3708,Z4989⟩,⟨(R u28 Z998 28),(R u113 Z2518 113),(R Z4048 u72 72),Z5278⟩,⟨(R u49 (R u1 Z1697 1) 49),(R u87 Z2833 87),(R (R (R Z4504 u27 27) u91 91) u124 124),(R (R Z5591 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5644 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u107 Z1828 107),Z2962,Z4692⟩,⟨⟨Z300,Z5845,Z300,Z300⟩,Z2059,Z3451,(R (R Z4879 u72 72) u120 120)⟩,⟨⟨(R u45 Z622 45),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u109 Z2315 109),Z3794,Z5042⟩,⟨(R u88 (R u87 Z1184 87) 88),(R u113 Z2603 113),(R (R Z4180 u78 78) u124 124),(R (R (R Z5358 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5674 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1886,(R u107 Z3042 107),(R (R Z4748 u72 72) u124 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6745,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R (R Z2101 u72 72) u120 120),Z3524,(R Z4913 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z7459 u30 30) u94 94),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u109 Z2356 109),Z3873,(R (R Z5124 u78 78) u124 124)⟩,⟨(R u28 Z1322 28),(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4348 u86 86),(R (R Z5399 u84 84) u120 120)⟩⟩,⟨⟨⟨Z165,(R (R Z5696 u27 27) u91 91),Z165,Z165⟩,Z1968,(R (R Z3180 u30 30) u64 64),(R (R Z4791 u72 72) u84 84)⟩,⟨⟨Z489,(R (R Z6937 u30 30) u94 94),Z489,Z489⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3656,(R Z4957 u86 86)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2505 49),(R (R (R Z4001 u27 27) u72 72) u91 91),(R (R Z5250 u27 27) u91 91)⟩,⟨(R Z1491 u30 30),Z2777,(R (R Z4469 u27 27) u91 91),(R (R (R (R Z5450 u27 27) u86 86) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5798 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z2021 u47 47),Z3319,(R (R (R Z4838 u27 27) u72 72) u91 91)⟩,⟨⟨(R u107 Z542 107),(R (R Z7263 u30 30) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u43 Z2250 43),Z3716,(R (R Z4995 u27 27) u91 91)⟩,⟨Z1042,(R u49 Z2528 49),(R (R Z4076 u27 27) u91 91),Z5291⟩,⟨Z1731,Z2846,(R (R Z4509 u27 27) u91 91),(R (R (R Z5595 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5649 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1849,Z2970,(R Z4716 u120 120)⟩,⟨⟨Z309,(R Z5854 u124 124),Z309,Z309⟩,Z2064,Z3456,(R (R Z4885 u72 72) u120 120)⟩,⟨⟨(R u45 Z634 45),(R (R Z7383 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u109 Z2327 109),Z3829,(R Z5053 u120 120)⟩,⟨(R Z1276 u27 27),Z2633,(R (R Z4206 u27 27) u91 91),(R (R (R Z5362 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5681 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1890,(R Z3073 u64 64),(R (R Z4763 u72 72) u78 78)⟩,⟨⟨(R u65 Z437 65),(R (R Z6775 u16 16) u80 80),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z2177 u41 41),Z3560,(R (R Z4925 u27 27) u91 91)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7701 u30 30) u94 94),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u109 Z2361 109),Z3877,(R (R (R Z5196 u27 27) u84 84) u91 91)⟩,⟨Z1343,(R u113 Z2708 113),(R (R Z4423 u27 27) u91 91),(R Z5410 u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5701 u27 27) u91 91),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1983,(R u128 Z3186 128),(R (R (R Z4795 u72 72) u84 84) u120 120)⟩,⟨⟨Z501,(R (R Z7007 u30 30) u94 94),Z501,Z501⟩,(R u107 Z2238 107),Z3672,(R (R Z4963 u86 86) u124 124)⟩,⟨(R (R Z932 u84 84) u86 86),(R u113 Z2509 113),(R Z4016 u72 72),(R (R (R Z5255 u27 27) u91 91) u124 124)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z2784 u86 86) u120 120),(R (R Z4484 u27 27) u91 91),(R (R Z5461 u86 86) u124 124)⟩⟩,⟨⟨⟨Z258,Z5805,Z258,Z258⟩,(R Z2046 u111 111),Z3351,(R (R (R (R Z4845 u27 27) u72 72) u91 91) u120 120)⟩,⟨⟨(R u107 Z556 107),(R (R Z7300 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z2270 107),Z3738,(R (R Z5000 u27 27) u91 91)⟩,⟨Z1101,(R u113 Z2550 113),(R Z4108 u120 120),Z5312⟩,⟨Z1768,(R (R Z2866 u24 24) u64 64),Z4600,(R Z5621 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14451 ok14451)
