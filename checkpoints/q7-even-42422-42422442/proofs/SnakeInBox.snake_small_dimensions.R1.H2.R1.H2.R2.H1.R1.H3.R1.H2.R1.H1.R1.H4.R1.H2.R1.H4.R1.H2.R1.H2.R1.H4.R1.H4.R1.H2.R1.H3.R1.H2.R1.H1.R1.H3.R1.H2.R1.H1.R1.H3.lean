import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 720657313635139596) (lf 57349)) (node (lf 10551960965571011592206) (lf 1008913531397734458) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 173727132655674) (lf 9150422816960100646942) (lf 173727132655674) (lf 173727132655674)) (node (lf 9224371956932425629850) (lf 122605076447246) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40133852274697) (lf 3260721) (lf 9003056021156922195982) (lf 40133852274697)) (node (lf 819747502366670982) (lf 7084261372214724771856) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 55531042086981) (lf 9372062974519473537064) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 116009483042852) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3318163) (lf 936838887815708708) (lf 43433863667727)) (node (lf 96768433094796) (lf 7084306412609045069848) (lf 96768433094796) (lf 96768433094796)) (node (lf 100344827939109294114897932) (lf 1144016568389828666) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 200118431989860) (lf 1044957720908464176) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 46730922074117) (lf 954870333587488792) (lf 1044931877553012784) (lf 46730922074117)) (node (lf 11946721428) (lf 5100650524) (lf 11946721428) (lf 11946721428)) (node (lf 729111) (lf 950337595827666952) (lf 729111) (lf 729111)) (node (lf 2039929) (lf 630578718649188360) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3408145) (lf 76969840934924) (lf 1204363)) (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576082975) (lf 116558836432926) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843423) (lf 950356288330924052) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325701) (lf 3178813) (lf 747687708834709540) (lf 92919001325701)) (node (lf 31339370061861) (lf 1143993478645399568) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 13422362670) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 950357389050527782) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3178861) (lf 792724797640802342) (lf 1187857)) (node (lf 25841409253391) (lf 102264782405656) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 9150485886046581620800) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 1071979318806954034) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691241495) (lf 123158389325852) (lf 9003056040948131495986) (lf 3691241495)) (node (lf 93696104730988573316399126) (lf 954868679756480540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826967) (lf 116007604027400) (lf 1826967) (lf 1826967)) (node (lf 8523833451) (lf 1062937482117349384) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 6125057700878335901710) (lf 4630814725)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 6863008542915004121128) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 1062972117538930708) (lf 876647) (lf 876647))) (node (node (lf 1812062219) (lf 3293509) (lf 96767761154096) (lf 1812062219)) (node (lf 97318121824393) (lf 9371810759746200797200) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 1144050653250650158) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757233557544) (lf 1098994318696153126) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 79724190736521) (lf 3424633) (lf 1062940778772791334) (lf 79724190736521)) (node (lf 11215908654132681310224) (lf 113259898847256) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535388905489) (lf 1008919572671742028) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306159701) (lf 116011630624828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028832560988168) (lf 107213658374184) (lf 936856480001851452) (lf 10330573028832560988168)) (node (lf 31339772715033) (lf 1117009263874179100) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 122606285062156) (lf 15101272277) (lf 15101272277)) (node (lf 16779149532) (lf 7674611221371986198536) (lf 16779149532) (lf 16779149532)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 8560081961807954444302) (lf 4765048839)) (node (lf 11342749829) (lf 7084234350616960499728) (lf 11342749829) (lf 11342749829)) (node (lf 4362575921) (lf 9150449844055423057960) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 14161281084) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932939) (lf 3539279) (lf 6494001601647080685604) (lf 42333143932939)) (node (lf 10994736874783047434250) (lf 819738698689249304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1663051) (lf 116560447045686) (lf 1663051) (lf 1663051)) (node (lf 8255299691) (lf 1062965521945559082) (lf 8255299691) (lf 8255299691))) (node (node (lf 114909770817673) (lf 878301992559493136) (lf 1044928579018129450) (lf 114909770817673)) (node (lf 11289920813158002606098) (lf 10603446300) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 1071972722542493758) (lf 2007269) (lf 2007269))) (node (node (lf 3959676955) (lf 837769597188259894) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 1008893184392413214) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 1071979316256817164) (lf 1007643) (lf 1007643)) (node (lf 8523817057) (lf 882780298319200264) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 738667308729532428) (lf 155655)) (node (lf 86441664369572064459407374) (lf 13087752250) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244527) (lf 109961766567966) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321693) (lf 1004417075643023374) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760533807327459983364) (lf 3227955) (lf 1044923084413141012) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 756683905322778640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 12214255662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 950363985986175012) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3473761) (lf 936838887815741476) (lf 87420906365067)) (node (lf 129754184581260) (lf 9150341748868272947224) (lf 129754184581260) (lf 129754184581260)) (node (lf 61028331806735) (lf 8265096210403906191418) (lf 61028331806735) (lf 61028331806735)) (node (lf 200118431940684) (lf 1099000916437008432) (lf 200118431940684) (lf 200118431940684))) (node (node (lf 10182981046451145187332) (lf 1144021517937393688) (lf 7231979457584931782704) (lf 10182981046451145187332)) (node (lf 134152365310100) (lf 136347495284764) (lf 134152365310100) (lf 134152365310100)) (node (lf 974871) (lf 122606285029384) (lf 974871) (lf 974871)) (node (lf 66528306077753) (lf 7674485120582419595272) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597587) (lf 3391763) (lf 855760899175579660) (lf 1597587)) (node (lf 106113677910161) (lf 116559171977292) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672815) (lf 9371954882630858309662) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 116008409301012) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3309885) (lf 1044925284241702948) (lf 110512261177481)) (node (lf 57728185999397) (lf 100065222246416) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 13825065006) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 122606687060006) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3309933) (lf 801731996895559718) (lf 26939175854089)) (node (lf 61026049810447) (lf 7600923333064909127704) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 9371873836529263165504) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 122608297689144) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282175639) (lf 139651063988252) (lf 127550328635448) (lf 12282175639)) (node (lf 100617327796375) (lf 1117002666804314140) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002143725928598) (lf 950367282642059272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056427) (lf 7010501413119470108680) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 747675607227482126) (lf 13221568645)) (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 1144019871287689374) (lf 9150404808059149271080) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 106994141370981130044981282) (lf 116009483894820) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3408201) (lf 10737909816) (lf 9597722763)) (node (lf 128104984289445) (lf 1008885487811264528) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 9371783759039157452854) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 116009885696042) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520417992841) (lf 3219847) (lf 8781505954281794551846) (lf 88520417992841)) (node (lf 11215908654132681310224) (lf 116558433779736) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858284177) (lf 1117009263874179148) (lf 114912858284177) (lf 114912858284177)) (node (lf 1675403390463279188) (lf 127557509644348) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88520954912905) (lf 1008913530189774888) (lf 1044949469739221052) (lf 88520954912905)) (node (lf 66524816023593) (lf 16643981340) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 1004396184787566604) (lf 15101272265) (lf 15101272265)) (node (lf 8523833455) (lf 7010555456314998652936) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 8781451897892126474254) (lf 13355786375)) (node (lf 1368103) (lf 711647907975233552) (lf 1368103) (lf 1368103)) (node (lf 106115624206496) (lf 927833887450169384) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 129757338665068) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 7010510435711887654948) (lf 9887797105876965343236)) (node (lf 15772115115) (lf 10200776728) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 136351656640566) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1098994318964588586) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638247921714299016) (lf 1008913528579162128) (lf 7674701312056231444522) (lf 7674638247921714299016)) (node (lf 16308953267) (lf 819747494782369820) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 123159530176596) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800679) (lf 1099000917779185732) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 954870335600754742) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 6863008537417445982238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810635) (lf 122606285078542) (lf 1810635) (lf 1810635)) (node (lf 211114689232960) (lf 1071931485487333384) (lf 211114689232960) (lf 211114689232960))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 765688906493804556) (lf 1138821)) (node (lf 105014166282391) (lf 105564055633984) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211743) (lf 10603823134) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1071972719321268238) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869320014209028) (lf 3424567) (lf 7010528441314304147476) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 954873085387358340) (lf 927843783054671918) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 1044951123033391140) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 3162467) (lf 7231979450987862016036) (lf 113810124972175)) (node (lf 61026184060971) (lf 1143997876691910680) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 123157785346106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324271) (lf 122607492366386) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295441557) (lf 107214597963804) (lf 1044932977064607794) (lf 14295441557)) (node (lf 31339772796967) (lf 12214255644) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 1004393985495842824) (lf 1777863) (lf 1777863)) (node (lf 136905641238745) (lf 747685508200841224) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 1062926485121630220) (lf 1409359877)) (node (lf 123705863905425) (lf 1597516) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405471) (lf 819747494782418984) (lf 106115691405471) (lf 106115691405471)) (node (lf 8302034753247350751392) (lf 950363984912433172) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 91270203015206) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 8264979093723850162192) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 14227767342) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 950373881725190182) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3342703) (lf 8707664934791293583398) (lf 44531361882121)) (node (lf 61027123585039) (lf 109961363914776) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712209) (lf 139650862661696) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 127558314950712) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 927828389891956766) (lf 936853181466918968) (lf 12282224791)) (node (lf 855784546461073558) (lf 136347495530524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901717) (lf 1044957718224109576) (lf 8120901717) (lf 8120901717)) (node (lf 17114816699) (lf 747672308692598792) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 8781397854696597929998) (lf 11074183301)) (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (node (lf 35738356260921) (lf 102265856147496) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 93469226459178) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3375437) (lf 104464342564924) (lf 10403045515)) (node (lf 1044931881915957412) (lf 116557896908816) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 9371810780636921724982) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425576) (lf 950363986388828202) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114909770817679) (lf 3473791) (lf 7674647268860702900266) (lf 114909770817679)) (node (lf 12953460881) (lf 9371954879332323426328) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 1144037459110920268) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662549) (lf 130856044576828) (lf 16443662549) (lf 16443662549))) (node (node (lf 972861642219094152) (lf 1144006675268616232) (lf 1062977062656868412) (lf 972861642219094152)) (node (lf 11511308769138242404392) (lf 6862945487022662680606) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14564270233) (lf 116007872462860) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 7674647250169005228040) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208417415) (lf 3260715) (lf 882783596854083598) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 900799095143366672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953452704) (lf 8265069178910537269288) (lf 12953452704) (lf 12953452704)) (node (lf 7852630117) (lf 134155385176180) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940485) (lf 3473751) (lf 765702100633337892) (lf 9731940485)) (node (lf 15906250923) (lf 7600770210677578252312) (lf 15906250923) (lf 15906250923)) (node (lf 59928820162629) (lf 7600923351756606799930) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 122607358115888) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 13087408144) (lf 8560226092389193351210) (lf 3422724115)) (node (lf 133603213631667) (lf 954855485616750620) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 139652204838996) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 1062977070374420584) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 12215148598) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610987) (lf 100066161770526) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 1004393985898496014) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 8560081960708442816524) (lf 1138823)) (node (lf 8191075032088930599054) (lf 12886237248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 113260301500446) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3227961) (lf 7674647256766074994708) (lf 110511187370119)) (node (lf 57727649128487) (lf 837748699420803088) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 1144016568389681198) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1071979317867429924) (lf 7986864231) (lf 7986864231))) (node (node (lf 927820697673220230) (lf 3211625) (lf 765703200144965670) (lf 927820697673220230)) (node (lf 34637904994319) (lf 8264961083723387158552) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 9372062984415078187066) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538450182190) (lf 950373882530496562) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1677910035) (lf 10939367452) (lf 1044932977064640562) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 1008908577555300380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 950357387037261832) (lf 2023635) (lf 2023635)) (node (lf 1121531563521933528) (lf 87970057519112) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 666610814203101198) (lf 2483134469)) (node (lf 1008894837821472912) (lf 14228414548) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200686117023) (lf 927833887449923624) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 950373880517230612) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3178821) (lf 1071947981517602854) (lf 1138699)) (node (lf 89464347826477860678565896) (lf 7379562399781945344016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135164195684672269221896) (lf 1117015860944044078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757368004648) (lf 1062965521677123622) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10035389073414974177288) (lf 3228021) (lf 855775192826740774) (lf 10035389073414974177288)) (node (lf 35737416622121) (lf 10201169944) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 116561655005256) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 130856849883192) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 13087522846) (lf 936853181466918972) (lf 31337759285257)) (node (lf 1107989974220062870) (lf 1117005965339246620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288921) (lf 1071979315988381704) (lf 6510288921) (lf 6510288921)) (node (lf 16443613405) (lf 6494019600652427411464) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 8781415869095107444750) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1144050657881211000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592313) (lf 7600923341861002149928) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 116010423418930) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3359055) (lf 129753110380604) (lf 13624500363)) (node (lf 1044931881915941000) (lf 9372062961325334003728) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560226109437932765320) (lf 1008906378532192310) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020815994978472) (lf 950373881993625642) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114908697043081) (lf 3244417) (lf 855777391849963562) (lf 114908697043081)) (node (lf 32439284424723) (lf 86864505847836) (lf 32439284424723) (lf 32439284424723)) (node (lf 123159329702032) (lf 8265096221399022469198) (lf 123159329702032) (lf 123159329702032)) (node (lf 2040053) (lf 1004417078864248894) (lf 2040053) (lf 2040053))) (node (node (lf 2080612379) (lf 123158389325870) (lf 8560172060188781084734) (lf 2080612379)) (node (lf 34638710399027) (lf 9371702681051725103134) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 1004410478438940684) (lf 761883) (lf 761883)) (node (lf 1148555360443547838) (lf 1044909887320424456) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13745036271623) (lf 3457327) (lf 1071934784022216718) (lf 13745036271623)) (node (lf 100616656707719) (lf 6198817656675055681552) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 123156577386536) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004396186398179364) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3440987) (lf 8560081973902582349860) (lf 25840603766799)) (node (lf 11879620749) (lf 9371657641756916432920) (lf 11879620749) (lf 11879620749)) (node (lf 100344827939109294114947140) (lf 9371810782835944980538) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 950367285326413872) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 1098975073886732336) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 1144006672784883740) (lf 12013838485) (lf 12013838485)) (node (lf 9002984002601856041108) (lf 139654620758136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1099005867393450088) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606868) (lf 1144021519950659638) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004372998013082) (lf 7600896314765679738910) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 950357387439915022) (lf 1728667) (lf 1728667)) (node (lf 3285391) (lf 8781587002582412951560) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 7674512144379207122956) (lf 90117)) (node (lf 10551960982613777399830) (lf 12482723875) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 173727132655644) (lf 9371783745845017919518) (lf 173727132655644) (lf 173727132655644)) (node (lf 1810525) (lf 950363984509779982) (lf 1810525) (lf 1810525))) (node (node (lf 40134926016521) (lf 3309873) (lf 747685509006147604) (lf 40134926016521)) (node (lf 1035927981128999074) (lf 86871082516496) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412128261) (lf 837769590141796398) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 122606552809508) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 1044925280483213348) (lf 81604190059559036492267526)) (node (lf 129754184630436) (lf 7822176175558769311768) (lf 129754184630436) (lf 129754184630436)) (node (lf 1695823) (lf 113262180548666) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933196) (lf 1062972119417978928) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 46731190509573) (lf 1008913529116033048) (lf 1062946276330930224) (lf 46731190509573)) (node (lf 16376021156) (lf 113254932529180) (lf 16376021156) (lf 16376021156)) (node (lf 680007) (lf 1004380791356112904) (lf 680007) (lf 680007)) (node (lf 8121147497) (lf 7674476113383164837896) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1335435) (lf 3440913) (lf 882782497342423052) (lf 1335435)) (node (lf 88521357598865) (lf 1008916280780783688) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216705583) (lf 9150539910550412492830) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 1004399483859370004) (lf 1827023) (lf 1827023))) (node (node (lf 110512261111941) (lf 3195197) (lf 792723705108496420) (lf 110512261111941)) (node (lf 26940786647049) (lf 6863008529720864587792) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 1117002666804314158) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 116009617260582) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3195245) (lf 792724797909237798) (lf 9346855575561)) (node (lf 61026049810471) (lf 9150422813661565763608) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 12885524544) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 14160461880) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 1335324) (lf 104457765879864) (lf 10268893331)) (node (lf 105015642841255) (lf 12885426204) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 122604673794056) (lf 2023623) (lf 2023623)) (node (lf 8523833403) (lf 6125057697579801018376) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 738668408241160206) (lf 9463472261)) (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 864796144299327646) (lf 7084369471799921393704) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 1071972719723921428) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3342661) (lf 855780696961564720) (lf 2885804043)) (node (lf 128104984289447) (lf 8265042144118633463824) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 7084387493895012302902) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 950356289807319082) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520417992845) (lf 3449251) (lf 1071947978161750054) (lf 88520417992845)) (node (lf 1369129474381430824) (lf 9150512885654113337368) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750395921) (lf 13825065036) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306045013) (lf 122608700391484) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832560971784) (lf 819747502097350696) (lf 1044942872669356092) (lf 10330573028832560971784)) (node (lf 66524279136297) (lf 15033171996) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 1004392886252634124) (lf 14564368585) (lf 14564368585)) (node (lf 137455329968348) (lf 8781415865796572561416) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 8781442890692871716878) (lf 9597689991)) (node (lf 15369314469) (lf 8264825971336519286800) (lf 15369314469) (lf 15369314469)) (node (lf 4362543153) (lf 9371810772940340330536) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 14966587452) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559941) (lf 3375445) (lf 6567788577942053109796) (lf 15944059559941)) (node (lf 10994736881380117200906) (lf 837753097467166744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 123157516910646) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 1062972119015325738) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844559497) (lf 878304191582781456) (lf 1062942977796046890) (lf 114910844559497)) (node (lf 11289920815357025861650) (lf 1116979577059786780) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990867) (lf 136353267253326) (lf 1990867) (lf 1990867)) (node (lf 2007253) (lf 1071979319612260414) (lf 2007253) (lf 2007253))) (node (node (lf 10671579283) (lf 878304194132918326) (lf 10671579283) (lf 10671579283)) (node (lf 67623924949035) (lf 10603577374) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608356753915930) (lf 1099000914021089292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817025) (lf 936823494652952584) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 747674507715854348) (lf 155659)) (node (lf 88521357615247) (lf 1116994973108994106) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244511) (lf 9150485867354883948574) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 1044951121556996110) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605864921497911300) (lf 3309875) (lf 738671706776043540) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 1116992771199516718) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1004407181514620964) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3490145) (lf 1044925280483246116) (lf 113809185431691)) (node (lf 26941189349415) (lf 927825091356901400) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 116560715481146) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941739) (lf 116010422566962) (lf 1941739) (lf 1941739))) (node (node (lf 10268876947) (lf 107212987154460) (lf 8781587024572645507120) (lf 10268876947)) (node (lf 16375906452) (lf 139646432821276) (lf 16375906452) (lf 16375906452)) (node (lf 103367511432038938879508502) (lf 950349690455752712) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121032761) (lf 720657313366704136) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 882782497342455820) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 116561319460940) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216672799) (lf 136350046027806) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 122605479067668) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3326269) (lf 765703206855852070) (lf 110512261243017)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 1117005965339246638) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1004407181648838694) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3342701) (lf 801731997163995174) (lf 44531361898505)) (node (lf 34637770711055) (lf 7822284261949826400280) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 116561118134336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654017663182) (lf 116011630624824) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10671546515) (lf 878304192522305566) (lf 129749620326456) (lf 10671546515)) (node (lf 135801968418983) (lf 116553870311452) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 950373879711924232) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 7674584199774221926408) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 747675607495917582) (lf 10000375941)) (node (lf 1368227) (lf 16643981347) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656606) (lf 9371765736944066543656) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 122606553661476) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3424585) (lf 104464342564920) (lf 10403029131)) (node (lf 128104447385737) (lf 9664299024) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 122606955462698) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015049) (lf 3416479) (lf 8560172046994641551398) (lf 97316511015049)) (node (lf 1369129474381381648) (lf 9150539907251877609496) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085573265) (lf 1144030862041055308) (lf 123709085573265) (lf 123709085573265)) (node (lf 1675405039932047444) (lf 127558314950716) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 119307817394313) (lf 11275624488) (lf 1062963868517138492) (lf 119307817394313)) (node (lf 66524816023577) (lf 17046683676) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 1004399483322499084) (lf 16711950553) (lf 16711950553)) (node (lf 8523833407) (lf 7674638242969750470664) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 78069352562702) (lf 10134610055)) (node (lf 30239724216359) (lf 756683904920027152) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953567408) (lf 1008898681950797864) (lf 12953567408) (lf 12953567408)) (node (lf 7852597349) (lf 130852622024787) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797112474035109892) (lf 3539285) (lf 7231871364596804927524) (lf 9887797112474035109892)) (node (lf 1053944578863022218) (lf 1116976278524887064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 139650191573046) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1099000916034355242) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850316) (lf 9663963152) (lf 8560145027595900534826) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 837761893560287260) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 9150593983432754987092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 1044957723055947856) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 7084369466302363254814) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 950349690858405902) (lf 2056413) (lf 2056413)) (node (lf 211114689036352) (lf 7674701293364533772296) (lf 211114689036352) (lf 211114689036352))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7010528436916257636364) (lf 1204357)) (node (lf 105014166282383) (lf 107215269232704) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956087) (lf 1116979577060163614) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 1071979316391034894) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432583) (lf 3506487) (lf 792714902036152340) (lf 84122371432583)) (node (lf 57727112241189) (lf 92368640737296) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 1008908577555300398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 1044957720103157796) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 3228003) (lf 7674701308757696561188) (lf 113810124955783)) (node (lf 34637904994343) (lf 6863008534118911098904) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 9371954898024021098554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61030076637231) (lf 950363986925699122) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14295408773) (lf 107214866432028) (lf 1098976173398360114) (lf 14295408773)) (node (lf 34638441930791) (lf 1116992771199516700) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 950352988990685192) (lf 2023641) (lf 2023641)) (node (lf 1121531563521933528) (lf 765699906710355976) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 1071933684510588940) (lf 2483101701)) (node (lf 123708011454617) (lf 139651063988300) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117051) (lf 837761893560336424) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976714764448) (lf 1004407180440879124) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7379454317793297612932) (lf 3506497) (lf 855775199403425830) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 102264245534736) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 1117009263874179118) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1004417077253636134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 3482023) (lf 91263492096038) (lf 44533509398541)) (node (lf 91276186993368266130636814) (lf 9150485864056349065240) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 13422395464) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255348851) (lf 129756532932664) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159239) (lf 954870333990141982) (lf 1044939574134423608) (lf 12282159239)) (node (lf 1107989974220161190) (lf 139646433067036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385241) (lf 1062965519663857672) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 747672308961034248) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 765690005736996878) (lf 13221666949)) (node (lf 1315073083908046852) (lf 17046986878) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 35738356260913) (lf 9371783751342576058408) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 116009886548010) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3391821) (lf 107762877497404) (lf 11476787339)) (node (lf 8560081976655523119240) (lf 123154966773776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 7822320307239519846454) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 1004407181917274154) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559503) (lf 3506559) (lf 8560090984400371990570) (lf 114910844559503)) (node (lf 106114751733905) (lf 136349643374616) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912791167120) (lf 16643981388) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007283) (lf 130856849883196) (lf 2007283) (lf 2007283))) (node (node (lf 972865490711134344) (lf 102265520603182) (lf 1071984262045827132) (lf 972865490711134344)) (node (lf 11511308769138242404376) (lf 7084306415907579953182) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16711884953) (lf 122604942229516) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 74770817679368) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 936826793187835918) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 927820693310242832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 113260972589096) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 950350791846445092) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174300680324) (lf 3539287) (lf 7010528450110397169700) (lf 79174300680324)) (node (lf 11476967565) (lf 8264852997332330070040) (lf 11476967565) (lf 11476967565)) (node (lf 44535388872717) (lf 8265006138411358617658) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 116010288382000) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422773267) (lf 1144021517400522768) (lf 8707800044979138199594) (lf 3422773267)) (node (lf 133602945163411) (lf 1008898681950502940) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002018649834406084) (lf 136354475212896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 1071984268823871592) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569869) (lf 12214362166) (lf 51131384569869) (lf 51131384569869)) (node (lf 855786745484361882) (lf 9150404802561591132190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826971) (lf 950352989393338382) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 8560172030501967134728) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 801717703244398604) (lf 1204359)) (node (lf 8191210140627843104918) (lf 13087801408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148527) (lf 9150512888952648220702) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 950350790772703252) (lf 778319) (lf 778319))) (node (node (lf 110512261111943) (lf 3277113) (lf 855765297222058004) (lf 110512261111943)) (node (lf 31338833174537) (lf 864770297587679248) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 12885426222) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 950352991003951142) (lf 7449927751) (lf 7449927751))) (node (node (lf 927828394321764490) (lf 3228009) (lf 7010528451209908797478) (lf 927828394321764490)) (node (lf 61027123601455) (lf 100065759117336) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967751) (lf 7600959383852160712768) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503516619794991923246) (lf 1044951123972915250) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579607) (lf 13086851100) (lf 7674701316454277955634) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 12482723868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 1004400582565707784) (lf 1728663) (lf 1728663)) (node (lf 136905708339416) (lf 882793497022201864) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 87970460172302) (lf 4630618117)) (node (lf 1008911880453079192) (lf 14228676692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911309471) (lf 1008898681950552104) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 1044951121959649300) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3195205) (lf 93469226270762) (lf 1006739467)) (node (lf 97318121824421) (lf 8265006115321614434320) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 1144037459110920238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282128667113555558440) (lf 1062972118746890278) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750796) (lf 3277173) (lf 882796790993616934) (lf 10035389090457605750796)) (node (lf 26941189333009) (lf 1116976278525280280) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523123217) (lf 123158724870216) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 134154579509304) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 1044939574134423612) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 1144027563506122780) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901705) (lf 1099000913752653832) (lf 8120901705) (lf 8120901705)) (node (lf 137455329968348) (lf 765686707202113544) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 792711603501269006) (lf 2617319431)) (node (lf 1384613) (lf 684626310076760080) (lf 1384613) (lf 1384613)) (node (lf 4362592305) (lf 7822284270745919422504) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 122607493185586) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 130852622024764) (lf 7453250302387237781643)) (node (lf 1400875) (lf 711652306021744664) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 12214435894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1004417077522071594) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773261) (lf 3342721) (lf 855777391849996330) (lf 97317584773261)) (node (lf 63225878437907) (lf 819741997224149020) (lf 63225878437907) (lf 63225878437907)) (node (lf 696403) (lf 116562057658446) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 1044951124778221630) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378259) (lf 1335342) (lf 8707800055974254477374) (lf 1946378259)) (node (lf 34638710399019) (lf 819741997224280094) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007699) (lf 1004417075508805644) (lf 1007699) (lf 1007699)) (node (lf 1148555359906676926) (lf 1071931485487300616) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13745036271621) (lf 3178801) (lf 7674701296663068655630) (lf 13745036271621)) (node (lf 127005875314855) (lf 711647909048991760) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 9371954888128416448552) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1004399484933111844) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3473755) (lf 801730897652367396) (lf 43432789811215)) (node (lf 15906250917) (lf 756688303369289752) (lf 15906250917) (lf 15906250917)) (node (lf 100344237589254090412032012) (lf 109963645616186) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1004410480854859824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 878304192119652376) (lf 855780690384879664) (lf 1220629)) (node (lf 16443138213) (lf 100059182383132) (lf 16443138213) (lf 16443138213)) (node (lf 9003002017000365523092) (lf 122605479288852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1071986468652433516) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164998020038606860) (lf 878307492936286266) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1126002723126591642) (lf 7822257243650597011486) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 116008006647822) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 9002947931467330224136) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 747685508469276684) (lf 155653)) (node (lf 10551960982613777399822) (lf 12483584058) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1004407180038225934) (lf 6510321749) (lf 6510321749))) (node (node (lf 40134926082057) (lf 3162419) (lf 87970862792724) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 9150296708473952649232) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 864791188308672558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 116009483075620) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 855774093315112996) (lf 81605370723237347941498886)) (node (lf 129754184630412) (lf 8264898033328603856920) (lf 129754184630412) (lf 129754184630412)) (node (lf 61028331806791) (lf 9150512904345811009594) (lf 61028331806791) (lf 61028331806791)) (node (lf 200118431989836) (lf 1071972721602969648) (lf 200118431989836) (lf 200118431989836))) (node (node (lf 10182728842672787832836) (lf 10939990040) (lf 1071953475719888944) (lf 10182728842672787832836)) (node (lf 16376021140) (lf 116553870065692) (lf 16376021140) (lf 16376021140)) (node (lf 974931) (lf 950340894362599432) (lf 974931) (lf 974931)) (node (lf 8121131113) (lf 639585917635510280) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1597579) (lf 3457297) (lf 936825693676175372) (lf 1597579)) (node (lf 106113677910169) (lf 13423108168) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216705567) (lf 9371900839435329765406) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 950357387842568212) (lf 2089183) (lf 2089183))) (node (node (lf 92919001391241) (lf 3244349) (lf 90170691354660) (lf 92919001391241)) (node (lf 57727649128485) (lf 7084369458605781860368) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 622638) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 122606687027238) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 3244397) (lf 7674638259462424887334) (lf 26939175854093)) (node (lf 34637770743823) (lf 9371783742546483036184) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 113262583201856) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 14965768248) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 1597468) (lf 107756703416376) (lf 10671562903)) (node (lf 105015642841239) (lf 1116998268757737500) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 950363984107126792) (lf 1630359) (lf 1630359)) (node (lf 2089211) (lf 738665109437841416) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 7010501416418004992014) (lf 10000343173)) (node (lf 352291) (lf 15033983072) (lf 352291) (lf 352291)) (node (lf 1144019871287689398) (lf 8264961092519480180776) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 942187) (lf 1071979316793688084) (lf 942187) (lf 942187))) (node (node (lf 2885902347) (lf 3211591) (lf 1044931881311469616) (lf 2885902347)) (node (lf 128104447402121) (lf 109960827043856) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 102266795671606) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1004399485335765034) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97316511015053) (lf 3473785) (lf 1098969576328626214) (lf 97316511015053)) (node (lf 1369121227842846736) (lf 9371873814539030609944) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750363153) (lf 1008922871206674508) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675405039932162148) (lf 116012436029500) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 88520954929301) (lf 878301994170105896) (lf 1062957271447273532) (lf 88520954929301)) (node (lf 66524279136281) (lf 1117015860944044060) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 1004393985764278284) (lf 16711885013) (lf 16711885013)) (node (lf 16376496348) (lf 792708304966385672) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 801718803024461838) (lf 10134560903)) (node (lf 1351813) (lf 83572547584016) (lf 1351813) (lf 1351813)) (node (lf 11806208975238779568176) (lf 8265042157312772997160) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 122608298491966) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3391829) (lf 747687701855387684) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 954846689523630104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214667) (lf 9150593966940080570422) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 1071972721200316458) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844690577) (lf 878307490117713936) (lf 1071950177185005610) (lf 114910844690577)) (node (lf 12550856883) (lf 1144001175226662940) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 139651802185806) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 1098994320306765886) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579275) (lf 878307492667850806) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 1116979577059917854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 950340894765252622) (lf 1827037) (lf 1827037)) (node (lf 8523620417) (lf 1044909887320457224) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 747674507984289804) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 1144021520219095098) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956091) (lf 927828389892030494) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 1044957718626762766) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 747678906030800916) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 756683907336044560) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 1144014369366392878) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1004410480049553444) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3514795) (lf 1062939679261163556) (lf 87420906365063)) (node (lf 34637904994347) (lf 1008889885857529880) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 9150539925943575281722) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941733) (lf 122607492333618) (lf 1941733) (lf 1941733))) (node (node (lf 14295408787) (lf 100066497314844) (lf 9003056039848619868208) (lf 14295408787)) (node (lf 1499191) (lf 837769590141796380) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 1004392885984198664) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 7674512142180183867400) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1089541) (lf 3227925) (lf 936825693676208140) (lf 1089541)) (node (lf 123708011454623) (lf 123158389325900) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216607263) (lf 139648580960286) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709890896033) (lf 116008409333780) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 792724804620124198) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 9371765723749927010320) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 1144027563506122798) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 950367284655325222) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398543) (lf 3162479) (lf 7674647266661679644710) (lf 44533509398543)) (node (lf 61027123585063) (lf 105563317338136) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125265038) (lf 123158187999296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017630414) (lf 122609505796152) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 130849266171960) (lf 12282159251)) (node (lf 105015642742935) (lf 123151745384476) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1004417075240370184) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 8560027915313891016712) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 7010510423617259749390) (lf 11074117765)) (node (lf 1400995) (lf 16644333688) (lf 1400995) (lf 1400995)) (node (lf 1144019321196298398) (lf 7084387486198430908456) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925349) (lf 116009618112550) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3457353) (lf 114359947362360) (lf 11476770955)) (node (lf 128104984289417) (lf 1116971880478769168) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 105565330604086) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 116009885728810) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697059465) (lf 3359103) (lf 792726996932493354) (lf 114908697059465)) (node (lf 12953460905) (lf 123155503644696) (lf 12953460905) (lf 12953460905)) (node (lf 123709085524113) (lf 15033172044) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114419) (lf 129756532932668) (lf 16712114419) (lf 16712114419))) (node (node (lf 720660063086346376) (lf 13087604776) (lf 1071971067906097212) (lf 720660063086346376)) (node (lf 66524279021593) (lf 756691601904173086) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272217) (lf 1004400582834143244) (lf 15101272217) (lf 15101272217)) (node (lf 8523735103) (lf 8560081958509419560968) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 855761998687174670) (lf 11208351879)) (node (lf 56628540203047) (lf 79167924437008) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953567392) (lf 11274911784) (lf 12953567392) (lf 12953567392)) (node (lf 7047258181) (lf 130856044986478) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797112474236461060) (lf 3359063) (lf 8560036937906308562980) (lf 9887797112474236461060)) (node (lf 11879669925) (lf 1143997876691763224) (lf 11879669925) (lf 11879669925)) (node (lf 44535388921869) (lf 9372062982216054931510) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 950357389721616432) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252833928) (lf 10939924496) (lf 8781505956480817807402) (lf 7674638256168252833928)) (node (lf 16308986035) (lf 864783491727163420) (lf 16308986035) (lf 16308986035)) (node (lf 102762089264516544363790356) (lf 9371954912317672259668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 1071972723750453328) (lf 16712130803) (lf 16712130803))) (node (node (lf 837756402512576650) (lf 1008913531129298998) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 7600878300367170224158) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 1004392886386851854) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 8560145008904202862600) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 7674611223571009454092) (lf 1335429)) (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 1144001175227039774) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810645) (lf 116009215361044) (lf 1810645) (lf 1810645))) (node (node (lf 92918464454791) (lf 3178809) (lf 792714902304587796) (lf 92918464454791)) (node (lf 31339370061863) (lf 9150341744470226436112) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 12482723886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1062972118612672548) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 3309923) (lf 8560145024297365651492) (lf 711647915559436422)) (node (lf 26941189316623) (lf 7084369463003828371480) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 136351925076026) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 61029808201775) (lf 1004407182454145074) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 954846693886673028) (lf 105564055535644) (lf 855781789896507442) (lf 954846693886673028)) (node (lf 34638307680295) (lf 1144014369366392860) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 1004396184519131144) (lf 1777815) (lf 1777815)) (node (lf 136905708437736) (lf 801728703729385480) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 7674701295563557027852) (lf 4630585349)) (node (lf 123708011454609) (lf 13826023502) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372703) (lf 864783491727212584) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714698912) (lf 950367283447365652) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7379454317793767399558) (lf 3522881) (lf 936839992696242214) (lf 7379454317793767399558)) (node (lf 89462576903014139050622984) (lf 9150422809263519252496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874249) (lf 1144030862041055278) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1044951123167608870) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 3178869) (lf 855775192826708006) (lf 44533509398537)) (node (lf 91277957943850287122169894) (lf 927825091357147160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 8265069196502723313736) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 129757338239032) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 1062953972912341048) (lf 6715326495144419672198)) (node (lf 1107989974220161174) (lf 1008919572671741980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288969) (lf 1062972116733624328) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 7674593206973476683784) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 765690006005432334) (lf 13221798021)) (node (lf 1315106069458231330) (lf 17047249022) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 4362592317) (lf 7379562412976084877352) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 122606956314666) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3440973) (lf 114359947362364) (lf 13624270987)) (node (lf 1044928033423917192) (lf 136349106503696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 8265042165009354391606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 950367284923760682) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520417976457) (lf 3539327) (lf 8707664936990316838954) (lf 88520417976457)) (node (lf 105564995911824) (lf 139648178307096) (lf 105564995911824) (lf 105564995911824)) (node (lf 123159329751184) (lf 17046683724) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712114405) (lf 134154579509308) (lf 16712114405) (lf 16712114405))) (node (node (lf 972865490711117960) (lf 107214866432046) (lf 1071986461069115452) (lf 972865490711117960)) (node (lf 11511308769138242289688) (lf 7600815249972386922526) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9150593986187708924056) (lf 950363984375562252) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 140204310388927) (lf 855758700152291336) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 1044913185855340558) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 9663905808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 9371873823335123632168) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1004393987374891044) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3359067) (lf 792723698129174564) (lf 1171471)) (node (lf 15906201765) (lf 86871619387416) (lf 15906201765) (lf 15906201765)) (node (lf 59928820162573) (lf 105565599039546) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 122607358148656) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 89620398440472) (lf 96761050234928) (lf 82814444134824463330082835)) (node (lf 133603213598867) (lf 11274616860) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117540287063797563540) (lf 139653010145376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 1071984269629177960) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478020865789331144716) (lf 13087719478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004372998078634) (lf 9371765731446508404766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 1004396184921784334) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 8560226073697495678984) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 7674647252368028483596) (lf 1335431)) (node (lf 8191210140627843104910) (lf 1116998271643877440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576148511) (lf 9371873817837565493278) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 950352989795991572) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3359035) (lf 936830091722719252) (lf 84122371432581)) (node (lf 57728185999399) (lf 1008885487811018768) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 1116998268757737518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 1004396186532397094) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764486) (lf 3309929) (lf 7231889380094826070054) (lf 927828394321764486)) (node (lf 61026184060943) (lf 7084387477402337886232) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858267791) (lf 7822320312737077985344) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538449985582) (lf 1044957721042681906) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1677910023) (lf 116559171977244) (lf 8560145031993947045938) (lf 1677910023)) (node (lf 93696104703966975552176150) (lf 1116994970222805020) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827015) (lf 116007603994632) (lf 1827015) (lf 1827015)) (node (lf 136905574121688) (lf 936836692550746120) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 936836692953399310) (lf 2483200005)) (node (lf 1008911880453079184) (lf 1144030866671910996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551866551) (lf 11274666024) (lf 140200551866551) (lf 140200551866551)) (node (lf 942181) (lf 1044957719029415956) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3227973) (lf 1071950180540858410) (lf 2885787659)) (node (lf 92919941079177) (lf 105562780467216) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 16643981358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 1071972720931880998) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 936839987327369254) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 1143997876692156440) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412305) (lf 136352864600136) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 116011227922492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 92369915854888) (lf 1062953972912341052) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 1008922871206674460) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 1004380791624548364) (lf 5973286937) (lf 5973286937)) (node (lf 16779215084) (lf 765686707470549000) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 792711603769704462) (lf 2617368583)) (node (lf 11342749829) (lf 5829855753602429288464) (lf 11342749829) (lf 11342749829)) (node (lf 35738222010417) (lf 8265006128515753967656) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 14161281080) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3440975) (lf 1044942876427747396) (lf 1155085)) (node (lf 10994520702000933650442) (lf 756688302966538264) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560262142083443769480) (lf 113261912113206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1044951123436044330) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817677) (lf 878285499884830736) (lf 882798990016872490) (lf 114909770817677)) (node (lf 11289668611578869858322) (lf 927828389891653660) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 679955) (lf 9150539936938691559502) (lf 679955) (lf 679955)) (node (lf 16712114389) (lf 1044957721847988286) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946378251) (lf 1597486) (lf 8560226106682844512324) (lf 1946378251)) (node (lf 67624193466427) (lf 837756396002197534) (lf 67624193466427) (lf 67624193466427)) (node (lf 1007691) (lf 1044957718492545036) (lf 1007691) (lf 1007691)) (node (lf 1148553160883421374) (lf 1098953083654176776) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 40133852209157) (lf 3211569) (lf 8781505941087655018510) (lf 40133852209157)) (node (lf 127004935774343) (lf 6715326490739862650896) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 136350717116456) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 950357388916310052) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863553039) (lf 3490139) (lf 7010564478907416199204) (lf 43433863553039)) (node (lf 15906250893) (lf 6715371531134182948888) (lf 15906250893) (lf 15906250893)) (node (lf 100344827885064449117683724) (lf 12482871354) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 950373882396278832) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 864780748853870616) (lf 882802288551755824) (lf 46731190509587)) (node (lf 16443138197) (lf 102258474074140) (lf 16443138197) (lf 16443138197)) (node (lf 729159) (lf 14965956668) (lf 729159) (lf 729159)) (node (lf 16577781943) (lf 1099008066416705644) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038557708) (lf 107214866579514) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738222026781) (lf 8264979101420431556638) (lf 35738222026781) (lf 35738222026781)) (node (lf 1663131) (lf 122605076414478) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 6493893502061884063756) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 87970325954572) (lf 90119)) (node (lf 10551960982613777367054) (lf 12482797626) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 9371810767442782191646) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 1004410478573158414) (lf 6510321741) (lf 6510321741))) (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 882793497827508244) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 9371657637358869921808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 1008906378532012078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 122606552842276) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 882795691481989156) (lf 81605370723245044522893318)) (node (lf 129753781928076) (lf 92369177608216) (lf 129753781928076) (lf 129753781928076)) (node (lf 44535523106831) (lf 9371873833230728282170) (lf 44535523106831) (lf 44535523106831)) (node (lf 1639370194860933196) (lf 1071979318672736304) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10182981046450943836164) (lf 13087473688) (lf 1098975073886765104) (lf 10182981046450943836164)) (node (lf 134152365310100) (lf 376860) (lf 134152365310100) (lf 134152365310100)) (node (lf 581655) (lf 1004384089891045384) (lf 581655) (lf 581655)) (node (lf 8121131065) (lf 639585917903945736) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1335443) (lf 3522833) (lf 1044912086343680012) (lf 1335443)) (node (lf 123705863954585) (lf 13423370312) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638307647519) (lf 123155906297886) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 1004400583371014164) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3277117) (lf 90170691387428) (lf 110511187435657)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 136347495530542) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 116009617293350) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3260781) (lf 8560081975002093977638) (lf 44531361898509)) (node (lf 61027123585067) (lf 864774696439644184) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 9150512907644345892928) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017663206) (lf 116011227922488) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10268893319) (lf 136350381572124) (lf 114354578489400) (lf 10268893319)) (node (lf 135802505322675) (lf 13422362652) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 1004407179635572744) (lf 2023575) (lf 2023575)) (node (lf 2056435) (lf 738665109706276872) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 7231862345302922264590) (lf 11074084997)) (node (lf 417827) (lf 1144037461594194016) (lf 417827) (lf 417827)) (node (lf 9371810785588751548574) (lf 100066832859176) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942115) (lf 1098994317488193556) (lf 942115) (lf 942115))) (node (node (lf 5033517067) (lf 3293511) (lf 1071953479075741744) (lf 5033517067)) (node (lf 97318121808009) (lf 9150485859658302554128) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 9150422830154240180278) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 950357389318963242) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697059469) (lf 3187075) (lf 7674701309857208188966) (lf 114908697059469)) (node (lf 1369129474381430800) (lf 8265096191712208519192) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573321) (lf 14227767372) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724918087124272316500) (lf 122609505796156) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954929289) (lf 837761900606865448) (lf 1071964470836232252) (lf 88520954929289)) (node (lf 35737953443865) (lf 1144037459110920220) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 950352989259120652) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 792708305234821128) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 7010564466812788293646) (lf 11208302727)) (node (lf 1876133) (lf 9150269686876188377104) (lf 1876133) (lf 1876133)) (node (lf 106115691323553) (lf 109962437656616) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 127558315409512) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3424597) (lf 747687702123823140) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 1008889885857382424) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 9371954895824997842998) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 1071979318270083114) (lf 7181262891) (lf 7181262891))) (node (node (lf 6493974569610265067656) (lf 107212048007184) (lf 1098971775351881770) (lf 6493974569610265067656)) (node (lf 12282388627) (lf 92362064068636) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 9372062995410194464846) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 1062972120760156228) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550660251) (lf 107214598144054) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 1144001175226794014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 1004384090293698574) (lf 1810643) (lf 1810643)) (node (lf 8120967233) (lf 1062924286098374664) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7674593209172499939340) (lf 1106053)) (node (lf 88521357582479) (lf 900827140743299136) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211759) (lf 1008893184392658974) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241755165) (lf 1062972117136277518) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209030) (lf 3408183) (lf 765693304540315668) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 864793387331960878) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 1004417077119418404) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3539297) (lf 1071946878650122276) (lf 113809185431687)) (node (lf 26941189349391) (lf 10200924184) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 9371900854828492554298) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 116010422599730) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 100060054863900) (lf 855781789896474674) (lf 10268876933)) (node (lf 34638441930803) (lf 954863182198259740) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 950350789967396872) (lf 1827033) (lf 1827033)) (node (lf 136905775554793) (lf 738678308946083848) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 872488965) (lf 3277077) (lf 1044912086343712780) (lf 872488965)) (node (lf 106113677861009) (lf 1335372) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405495) (lf 9372062969021915398174) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764496) (lf 122605479100436) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 91270202982438) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 7084387473004291375120) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 1008922871206674478) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1004410480183771174) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 3285391) (lf 8560090982201348735014) (lf 26939175837705)) (node (lf 61026049777679) (lf 9150449835259330035736) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 127557509644344) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 107212987531294) (lf 882809985133166648) (lf 10671546503)) (node (lf 135802505322663) (lf 622620) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 1044951121154342920) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 6494001586253917896712) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 8560036925811680657422) (lf 13221601413)) (node (lf 1466531) (lf 16643981379) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 8264979106917989695528) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 122606687879206) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3539273) (lf 127554087092280) (lf 13624254603)) (node (lf 792726454291169416) (lf 113259361976336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311039013001) (lf 9150449851752004452406) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 122606955495466) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97317584773263) (lf 3383707) (lf 801734196187250730) (lf 97317584773263)) (node (lf 11879653521) (lf 9150593950447406153752) (lf 11879653521) (lf 11879653521)) (node (lf 123159329751240) (lf 1117015860944044108) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712114419) (lf 129757338239036) (lf 16712114419) (lf 16712114419))) (node (node (lf 972865490711134356) (lf 1116985077504344104) (lf 1098992666072973372) (lf 972865490711134356)) (node (lf 11511056563710617518104) (lf 6715371534432717832222) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711885001) (lf 122604942196748) (lf 16711885001) (lf 16711885001)) (node (lf 115457101795695841518534718) (lf 8781442887394336833544) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 855761998687207438) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 864770297587531792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624206496) (lf 1116985074618302504) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258149) (lf 130856850292846) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940491) (lf 3424599) (lf 6567806592340562624548) (lf 9731940491)) (node (lf 11879669901) (lf 711652307095502872) (lf 11879669901) (lf 11879669901)) (node (lf 42336231399437) (lf 864793388137316410) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1004400585250062384) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 9664225296) (lf 7674728333653995716650) (lf 1204243)) (node (lf 102816619585683) (lf 900812289282998300) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 136353669906516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 1071979320820219984) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537051025421) (lf 12214255651) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911211163) (lf 7822239229252087496734) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 950350790370050062) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 8781505937789120135176) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 792710504258076684) (lf 1597573)) (node (lf 105014031999119) (lf 1008913531800387648) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956079) (lf 8265069173412979130398) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 950349691261059092) (lf 1826911) (lf 1826911))) (node (node (lf 92919001325703) (lf 3211577) (lf 8560081965106489327636) (lf 92919001325703)) (node (lf 26940786663433) (lf 819734300642885648) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276495052932) (lf 1116994970222805038) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1071972720797663268) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 3342691) (lf 8560226089090658467876) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 7822239225953552613400) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 139650460008506) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 1004410480989077554) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 107215269134364) (lf 936846584397135922) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 864793387331960860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 1004399483054063624) (lf 1728711) (lf 1728711)) (node (lf 136905708437720) (lf 87970057486344) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 9002947933666353479692) (lf 1409392645)) (node (lf 864779649745617040) (lf 1008922877850550356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200686117047) (lf 92364077383720) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976446263456) (lf 1004410478975811604) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 1044926383753330726) (lf 7379454317793767399556)) (node (lf 89464347826477860678582280) (lf 9371783738148436525072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877828) (lf 15033172014) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 1044957720237375526) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035244958226898321416) (lf 3195253) (lf 1044926379994841126) (lf 10035244958226898321416)) (node (lf 1450033) (lf 1008889885857775640) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 113263120072776) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255332403) (lf 130856044576824) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253401) (lf 10940039198) (lf 882809985133166652) (lf 1253401)) (node (lf 1107986125593821334) (lf 13825064988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967257) (lf 1071972718918615048) (lf 8120967257) (lf 8120967257)) (node (lf 16846332141) (lf 8560036922513145774088) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1105927) (lf 3227941) (lf 8560054940210190172174) (lf 1105927)) (node (lf 10773348921001831055364) (lf 1144050655733727352) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356228145) (lf 864783492532666408) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 122607358967856) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3457357) (lf 127554087092284) (lf 11476885643)) (node (lf 1044931881915957384) (lf 139647641436176) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 109963377180726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129196200) (lf 1004410480452206634) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316510998665) (lf 3178881) (lf 93462515351594) (lf 97316510998665)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1144050653250650188) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712114389) (lf 950367286265937982) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 107215269134382) (lf 7674728344649111994430) (lf 1269787)) (node (lf 1531963) (lf 92369580261406) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 1004407179904008204) (lf 761931) (lf 761931)) (node (lf 1148555360443678942) (lf 936823494652919816) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1122313) (lf 3359023) (lf 1062927584633257998) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1116971880478375952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 116559507521576) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 950352990869733412) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226311) (lf 3391835) (lf 792723698397610020) (lf 25839664226311)) (node (lf 15906201741) (lf 9150296712871999160344) (lf 15906201741) (lf 15906201741)) (node (lf 59928551661581) (lf 9150449853951027707962) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 1004407182319927344) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 1044931877552980016) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 1116985074618007580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406036) (lf 9372063005305799114848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 1099005866588143720) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164980977407000588) (lf 1144014371850010678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078618) (lf 7084387480700872769566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 1004399483456716814) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 8707800026287440527368) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 8560090967907697573900) (lf 1597575)) (node (lf 8191210140627843072142) (lf 1116999922857476160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705591) (lf 8265096195010743402526) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 1004396185324437524) (lf 778271) (lf 778271))) (node (node (lf 92918464454789) (lf 3391803) (lf 1062930883168141332) (lf 92918464454789)) (node (lf 57727112241161) (lf 9664053264) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 1144019866924613678) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 1004399485067329574) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394254614662) (lf 3342697) (lf 8560054953404329705510) (lf 927828394254614662)) (node (lf 34637770743847) (lf 8264979098121896673304) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 109964048269376) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538181550126) (lf 1071972721737187378) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3691192343) (lf 116561319460892) (lf 8707718984583891894322) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1144016568389681180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 122604673761288) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1044923083607834632) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 1071944681774759950) (lf 4630683653)) (node (lf 1008911880453030032) (lf 15033172003) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200551866527) (lf 1144006672784932904) (lf 140200551866527) (lf 140200551866527)) (node (lf 827427) (lf 1062965520469164052) (lf 827427) (lf 827427))) (node (node (lf 5033271307) (lf 3260741) (lf 96767761121328) (lf 5033271307)) (node (lf 128104447402149) (lf 9150449830861283524624) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 17046683694) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757367775272) (lf 1071979318001647654) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10035389090457605734408) (lf 3408249) (lf 1044926379994873894) (lf 10035389090457605734408)) (node (lf 35737416572945) (lf 8265069170114444247064) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 139651399532616) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 122608297689148) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 92363473403944) (lf 1071961172301299772) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 14227767324) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 1004384090159480844) (lf 8120901657) (lf 8120901657)) (node (lf 16779215068) (lf 7010528434717234380808) (lf 16779215068) (lf 16779215068)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 7674638246268285353998) (lf 4764852231)) (node (lf 15369314469) (lf 6862873421732043227152) (lf 15369314469) (lf 15369314469)) (node (lf 4362575929) (lf 105564391079976) (lf 4362575929) (lf 4362575929)) (node (lf 1925283) (lf 14966587448) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 3457359) (lf 6272640672762163413028) (lf 15944059559947)) (node (lf 10994736881380318601250) (lf 83565970948120) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443753096) (lf 9371873831031705026614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1044957720505810986) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773257) (lf 878288798419763216) (lf 936842186350624810) (lf 97317584773257)) (node (lf 11289920815357227327522) (lf 1008893184392282140) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1745107) (lf 9371900865823608832078) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 1062972120357503038) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959660571) (lf 139648916504622) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 864777994169073694) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 1062972117002059788) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 855758700152324104) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666230281) (lf 3244337) (lf 8781587005880947834894) (lf 22541666230281)) (node (lf 127005875298439) (lf 6862900443329807499280) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 139649252048936) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1004400584444756004) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794823) (lf 3539291) (lf 90163980468260) (lf 43432789794823)) (node (lf 15906152589) (lf 6862945483724127797272) (lf 15906152589) (lf 15906152589)) (node (lf 100344827939109294114947084) (lf 1116994970222952506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194860933196) (lf 1004417077924724784) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 46731190542357) (lf 107212584878104) (lf 936845484885508144) (lf 46731190542357)) (node (lf 16443023509) (lf 105557411610652) (lf 16443023509) (lf 16443023509)) (node (lf 974937) (lf 1004379691844468744) (lf 974937) (lf 974937)) (node (lf 9372063017957968363702) (lf 720652915320127496) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 1423172670715281436) (lf 102265185058846) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 2056347) (lf 116008006680590) (lf 2056347) (lf 2056347)) (node (lf 3350935) (lf 639588116927201292) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p40539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49dc7c187f9092e495c2b385c3249e0de47e887350e9224dc49c87f30fee21f4452840301ca0d1a927cdab249d1fe60c38fcb1fc611749308ffb1fee19c493b8f8325423f441bc8f8d03e2100c3fc88a6a54349847fd8ff70ce21cd495089250fee24e494e52a1a4c23fec7fb86710e114a569308ffb1fee19c493b8f831fe213dc94a87f98ff2249c384529f8d421b4a94acff124ee3e0c7fb92611ff619c40c38fcb1fc6117494a8f8d06f23f4439a893b253b1e1c3a2529b8d421b4294cc8bf252f24bc49d529589ee00ec239867103e215a42018489248a229293bc1871f963f8c22e82f31f8224ac12292771f1a0de47e8926b87be49ac948d25b080149de02692611ff6099c93b92858ace15a47f8927f88ee125a93bc1871f963f8c22e82ff04ce0bcc7e0892b24ee0abc14a8ff51f6a1a9c9308ffb1fee19c436f824504921b443c0874b126a1fbc43582e101864a4c7c45277a4c23fec7fb86710dbe061c7e5870106864a34491523b8dbe091405e84f7247549867f1926105e63e0c93f9277030e3f2c1bf837b1f1a3f5c7e881f1006e1174123817107fe228445188a50fde1fcc3fb888510fa20b493183430782061293bc3d724fe061c93082f31f96092494880d30e5a0bac7fc865325263ed4121869d06f63f5c7e8845d052a4a1493b529380da0a12948cf83030e3f2c7c4812501760dfc7c68fd703e200dc22e80e7068e4a3e406928d929221f293fd261030e3f2c124927f07ae4a2c7da9287050a0064036872d1f120c747fc528b830e3f2c1248317062a4a267fc8f8901a61cb2943c1871f96092432986ad05d63fe4069831d1f114a161c6839125073ed4940c2810506006432982eaa4ff49841798f83030e3f2c124837f06f63e347eb8fd103e200dc22e824702e20ffc45088a3114a1fbc3f987f7110a2464416926306c606141c683910c7a190c1e083c51f6a1ae4141927d8d4e3fd2930c92b1f8209140c38fcb049249f47f1830524c20134935886b10de0dfc1bd87ef0fee3e347eb8fd110f6222422e834724c60d0c090838d07220abc7da8ff50d4e03cc00c8286a47748ec1705261a4c23f0293ecfc11fc649f4930c3df24c149f617f8f831fc624ac7e08245030e3f2c1bf8f8d1fae117492f492b9f82061c7e5922b061e24ac0368f8892573f040c38fcb049248ac18882850d5a3fe23ffc7ff125549de93b8342a4f7251c42f524b817a13dc925527989ee1c1a93bc87f04e2218e3fb8862a4eb21d448bc6490ffe245a939c6df05bd1bae37586ed0c0149c61a1926f90be251c43d526d8cca00ac13f866500561df40d983b8a4d749ac16f8f830dbe0bfc7fb526b817a0b72934c86124cf2524436525da4ba1002932c6a70da1498e0b8835ca4c30dec7e8525f83e202f41ff925d85ba496e92888a0a4b34944405525788ee01543478492a4ab11dc02a868f0929494e23b80550d1e125a928c94710d5221e4a48886a49b091c004805706c20e341435249842608da0c3d2491fe21a3c17d8ff71fc60be47c182ed1f82099405e86df249a3e340c38fd106f636ac92848139202204a928c4770926125c2e1924f8c2a15da415c2110479061e01b81f108ee02f412283df02e20b8c43587ef1056061c2b38496a49b1b7c122837906fe3f5c7e88ffb07be19c439a82e310d621bc3f787f7114224d444484010e8a0efc1af524985f23e0c1768fc1017a0bec7fb86df048a3f8c33984f724923f441ef924ba4760b8a924c03b08e60de41bd8f8d1ff607c42b480eb0912491e4079245927a22f2921c9210e0d49062338f9ca47f249491ec93d10ad244e3fb89130c9148ee381886b128e248291cc24500ba0c841395237903e3fbe4a78846823b162c425894311dd046e08d801902393f0e7f78fc3159614cc5674fef958a34cc29b8d3695fb0f241df83cb15f93f3e1e183cd16293f267f1845f1fad3f0e2a0853b1a853efe02d869704e53ee67dc8fbf1f920c9c7e74fbf86220c347f74fb99f723f0c18d8fbea46b0b5c16786830d9d48ce36782c90cfa0c1a7eec78b0f0a3f72918c58f0b1a034406a8600a45f034c37782eaa45b1ab4374872e919b24cc466522b9f6a3f2c1858fc08db318842e4854d0c611b5e36c864b0dad48a619e8b0ea44f18842af85c10b51489631085cb0c6548063119200897f132425f85a8a4471bd43944ef99df63be42d44dd59baa375c2d4522187d60ddc32d82eaa43f18942258e8a8f6b1ed43d98664a3df47bc11084df83ca00aa26cc4df0b22136290ec4770ae21a2c24b521b8de61bc430052198ba20742578caef01fa2bc290bc5d103a5485648286c19296239235fc6c10c721afa909c60d0ada07dc908c8e7241f250c420520d8c1207dc315920b907e252c482520989c613ea903c6250b521f4430052058b9218842a391ff0bd218ba901c6a10e4d480624f852ca3ff127c8fec6210a8e14a28fdc7b10fb547e63d587c29f5f3ebc7e2829d1f991cb637a82ea8e571cb4329872aa3ef07048fac847129e20ca8f9c77b08910fd62e981d283ab213c4868952839b07542ca81cc87e70fd42ff83f2a3e31b7c38051ef8356078c11051ed8cfe1b3a8f5c61f03b247928f4c70b0e1a19928f3c1e70435479620880cf8342080a065c0cb019e18028f1c245064e0f6c16f51e18482095a8efc04b01e5) (ReplayFast.packedGroup 6 0x215c49e88a508be0bf47c18403080207c41eb92731f19041e7f88fc1018649247da83a9049e061c7d582411fc64b4c3f983a3092e214c4a3886b102e0b8416e86e507ae3fe4356872925aa0a24281834d00ae041c0ff8442892f061c7d58241092d1fce0c38fab04823fac1ed82dd10de21ac49e894710ae1fcc12a8f830cea0bf47fb52d39fae061c7d58fe324923ed47f88fc104820a2c1548ff50d4e4b547f5925d88a20f6c92e52499fe23f047eb81871f560a3c95e92491f124b1e02e832104824b1c13986390c82095496292d6a58f090442f8861128e2524429886d04aa18ec96b52bd830e3eac14782411fd60e4c7f192c7128e214c24bc2552552094c33a8ffb092e3fda924d24124923e72453c92f114d49ce0bb824f030e3eac1bb87310e723fec33c92bd25510fb61f6821508851e76120866f0f1609541e888551292225a1d4cff11f823f5c0c38fab0482193432986db07523e0c17e8ff71fc619d43ce8fb5051e09544298855128e252442f886b112e4b447f592851ff249cc1c692d71f120514969844f069a0f443c0878b0da23fd2969d2d3087608dc7ce52d39f3a084c9698448a5af030c19082e0a4e73fc47e086db0f3a3ed47eb81871f560a3c12083a91f060bf47fb86751fc609544298947250a3fe442f886b25a23fac96b834d069e3e7436d927306423e24109844b25a71c8408d5273830e3eac12082e124e6030c1eb92d2a50b0c8c94252d7830e3eac1208fd71fc619d4147825510a6251c42f886b25a23fac7ce815b08ce0d52942c69d25094b461c992be8f3b3f5c0c38fab07523e0c7f182fd1fee19d436d86531fe23f0412092d104b20954001828b25aa3fac22883db0f394b5612783a305054b467f186db030e3eac1208853128e21ac96a82e307ae4b4296ac857127a22947eb8fe30ca6093c0618f8900da0a241d18feb08a20f6c20052d18db6061c7d5824105c60f6c96a8fea87531b6c7f88fc1030e3eac1208039017a4b447fb86e91fc63fe41d48853128e21ac17182e123c60f5c1918feb1f6a4b561d192b687533f5c0c38fab04820964129866f051e3fd41d48fb4a5a33fc49688fc0a493053c92452d1830e3eac33a80390482096442b893d124a4b42969cf890426110a968c1871f5619d48f852cf8c2215da965c5cf0d9a1e627f8cff1249f0bbc7c18fe31f1a07c41788ff7030e3eac120867500723f8c12c8857127a22947e484029fe3061c7d5824105e23fdc33a82ef1f0600e47f182592596215c49e8925049e0df47fd8ff1249d488612783a306ee488432a80190511493e0bb81871f56090433a80391fae096442c892f127606542b3924ea59b0904147832d04e13fc60c38fab0cea00440298ff109ee1c1c36d82eaa53b4a747fd52cb830e3eac120867500723f5c12c8857127a22941eb83eb1fd6114420052c98c2a1efa963c85f10d64afa41dc83b02294b169288852a587003c08a48c192022302960d27b10a54afe18f83db05be0b74320800704ed4af642c892f12761d1295dc4730ad2121a94ac30f01864a5295cc7c708894ade12786530cb60a2495ac01b06ed4ace7fc8feb23c71b948f152b190aa4abe9468342a55b07c495247f7849e1fdc955c01900420a2432a83768fef093c9558289003601b41bb8f890cb60c3c3fb52ab8ca61ab41758ff906223f0224bc685030e3eac0168041007a3fc47c684770ae2125a954c2410cf20952953c6dd0e014a9605d812501cd4a8e42b893d114a100294ac24105b91fde1758fc08fe702f40c38fab1fd609043f982dd07b63f8a3f9c86f0fee222494a8fb510da1fcc4308853030e3eac01c8feb030e3eac12092a323c218e413883931fad4a8e0c38fab051e3f5a950c5c30b514a5642981871f5600e47f592951fea4a847e883a98d4e092c0c38fab048236ac6d6825904a6199c33c867b05163fec7f886d10da61e3c25f83a900e20a1a950c853030e3eac01c824107c2096431e835f071e3f5a94ac853030e3eac01c866f23c20aa47eb529180e60a1a90ec05324391e7694882e2830f096c0c347958f2a164c3ce491b927a246a0f5c1eb03d200aa945c06d05114a1e12283db08a6497a942c24510be21ac139800705c120364a4880ca4ef21bc4319238a4d710dc39352618cb61c9a3f6c7ed001924de092834092570c6c1a147f18fe20032442c93d114920ee1098f9c9003085c08a47f9927a24923f7d26f0691122623986770ad212223e2c5c30aed1ef64a388848e93200441d4187830e3f5a31fc7bd0bd61f120c3cfe3030e3f2c22e92771f061fe43a4863b0c7e0bd47e0892b017a0b8443587ef114249847c68379126d49867c18fe303e2100a3a4c7f90d1249dc7c181871f963f8c22e92611ff624dc93582f506f23f044958f8d048a02f40f88403114222943f787f710d624e41708645250a1d22935d2771f06061c7e58fe308ba49847fd805500a23fc47c681f10ad2100c45287f71272493e3c3874a926f3f4412387f9030e3f2c7f1845d05ea3f04495926a8ff349dc0c38fcb1fc611749308ffb049236ac6d68ff70ce2099c94a847700aa1fe4182849724ae159c2e1924f06f23f4439a874912721fdc452840107ae0f649458feb1f6a4a1c9408285075e0eb403985a88ff34a5402a8477030e3f2c7f1845d24c23fec7fb82670ce2)) (q (ReplayFast.packedGroup 6 0x4c7e3d587be927324f449c531d8c4a10e410d85ff0fb14bbe0cf841d26394bb630c81e10c56240c4a7819b08424bb2423d2ef108d4c762dc861903c24c24101531b8f5e1eb433253198ac61eb439e53178652461298ac1110a514c4e2af8576a187432c22e90c2a623157c2b9490b921a242a987c1df07fa07e2986c1f9261720fc41a527383b2066c9398202a61347d40df530783364b7205bc4a30b5102d605a800f016d4c163d293038c261efa980c6a125ff19f436952fd810212e297dc17f2567156c95952f986ca0fca97bc76f25eb18943d287d8a5e70d941fb52f18ba6073a977c94f12054bb64238202a5d7189c21a92e98362086a0f2c1e502120862969c5b30ab64b4a973c90d116525364a7894ca5cb048c0fb52e386ca0ed2970c43b0362479a49dc43d12754ad631092b4a5bf127c26e52dd8c3e102c0f08202a5b712f4472c8e525b3252c46452af8ba64aba473c94311cd4b4e2b781bf25a323944a58834a59b1ec43b792bd8c4a10cc3ec52b991ca252c42452b58b964a22959c56f2563239c4a1884103f14abe11281a5039d4aae35087d6a53b1e5c948c74d0eaa1992945c90d109d20fe4a5883ea513184c3195285908e253c457528383521dec1da527d83b247ac939c1f9249f211c4a7883ca45718542e285769ff31dbc7f5c75d1faf17143cb4fcb8b7218aa12bc04104ad3ed61e585bf03813eae27491fe9f131ac435785a89f071bd4393493b8f6221ae3bd87d890bf19ac3c286b890af092c35892909077197c329806705091fde3de88528fe719f436844978cfe1b421f6c857127a24943804107830e1fdc7da849710a6251c435885f1fae3eac12083ed1f82041c7f592d11fc5041e3fb8fb5092e214c4a38fd7030e3eac0838fcb05420fb47e087f31ff20b3c91589c110be093c12083030dd220ec13986910d2e1c9c7fa87d50cfa199436886d30e72173c3cb483b92763e247eb81871f56041c7e582a10fee0fb4915849708c60c040648855129221f41a0812100ae20ea1f6c93b1f121fdc7da83ed092e214c4a3892d10be3f5c0c38fab020e3f2c150824f0482493c0698feb05d61cb436d8ff9062e1a7493e82710e32113c1c692b892771fdc7da83ed092e214c4a3885f1fae061c7d581071f960a841278241062a4b1c02e8fc104e61a747fc872d019a3e0c23192828fef0fb424b8859125e24ec429894710d6041c7e58fd7049e061c7d5824124e63fac1d187f7256e221494282eb1f123f040618ff105c23fe431d86450d5a0a2400d83770e724a72942c06d24820b6414052839fae061c7d581071f960a8494152739fae041c7e58457030e3eac150924f1f820c34939524f9fae041c7e58457249e49f2941c125092e49741a0527d9fae061c7d581071f960a84939d2b1092d49769468854a49f0fb40838fcb049e0c6c18c9288a4930e4c34e92cca4831a9c9454ff7a55e21b27e4c87d0685125e7eb81871f56041c7e582a1092d0fb61eb8fd7030e3eac7f181071f96117415083ec9b571e2c35c489781ae1802442c24f25551cee442885687db4a8c24b43d38b9e16a21d5c5d303a10ea6127873b07564ad414342e5849e0e8c35382c30505041e1728fc105e23fdc1778f83020e06dc1e983a91ff50f4e0c38fab04823f5c7f186750072096442b893d114a21544a48897049e3f243c3840107aa0f4c1eb828b051e0e3494143a985ca3f041be924e85cb3f5c0c38fab020e06dc6d58dad05ca3ed414792bd258e125c7c4885310aa251c4a4889707520d3416a87f31ff21a847e483cf07aa0e343c383ed1ff6490436d86df0e4e1ca47fb87d30a461ee4300524185ca061c1d482d51f6a3f5c7d5828f1fc6125c42989470fe63fe408381b710aa252444b8fc907aa1e1c7fd867f0e720f3c1c686a1069e215c49e88a510d64b1c7c482db049e09049208f83060e02f437482e30cca0f5c0148376a483093c064840107ae03cc00983768fe71b9494243a99fc63f5c0c38fab05ca3ed4147849710aa252444b8107036e0ea41918ff908be0f543c087870f163fec7fa867f25350ea60c38fab1fae0a3c95e8fc9248230d2172cfd7030e3eac7f1824f04821fcc17282a91fea1a9c7c692d51f123fac061832524b90b9608381b7092e214c42a8947129221ac44b83a9049e061c7d5824124fa0a0c00d806d0caa1ab41bb8f891ff20f5c06186e506520b923f9c1871f563f8c120828b069e125c429894710d61fcc35692b31ff23e247f8c6e50652030c17047f3820e06dc7f1828b1fae061c7d5849710aa252444b83a910a6251c43582c31fea093c1208289003601b47c480c31fe20f5c17186df1fee1e2c3f94ff1830e093c1bb873907163f7493943a99fae0e341d183cf08a23faa083c24f24923ed40838f8d1fea01b41d48ff11f823f5c0c38fab1fc649f41a792b305120e341d18feb08a21e72959c06d24fa0ea424b8853128e21ac32a827b0d5a3fe437291e31fd64acc010883aa567093c0c38fab04820ddc1eb82e3017220ea93ec3a9092e214c4a3886b049e0a1414086ad07464aca7c6c6a705864a4a1d4cfd7049e061c7d5828b055249f41424107a4923ed41d48ff11f82093c6d68f89020e0c941948feb1ff20e8c35692d505120a2c16180730e4e1ca47fa85290fa617a47f18fd70f161f043f9cfd7092e) (q (ReplayFast.packedGroup 6 0x25062dc92ec927b0c3494349338c4e487a498c619265d095e33d8256925f0fac910492d849a4a02491c669254d247e12192d6922b0f247e74911848e498a486c29f1f7d081630f820484df090c1374361848e0d821afc24706bd0d8e123836286bb091c1ae4273848609ca13bc24304ed09c6121827085c3091417042dd848a0b72171c24505c50b7e12282de890b11cc242448788e6121a12ac24104a9096612082588a1f186c287456f8ab615ba2b5c55b0ad5082630f82088403187c10042078c3e081a3e7c61d0f9d145630d85148a27186c289450d8c361432288c61b0a21094e120825291e3243447847f5927a1fd2416c93d1059201649e8804913324f444c47f192921fc245dc9491175228e4a488a290ab252442a49019292248a46bc93311ad2096499882490d324cc4344829928620a2433c94310cd23fe4a18940918f252c4634175929605d2469c94b11a523be4a788ee913b253c44e4877929e21da456c8ad12b523f6456893091f722b448f48c3915a230a24ec9010939201e4808806913724bc44d482f925e20ba324c9470c911fb64a387ec91f3251c4964817928e205a324c9110c9123de48a86488bc723fc2f148f591f6178a479c8f90bc523c647e85e291df23d42f148c791ee178a2c5c8f10b152316479858a905323bc2c5449d918e12723fec8c5093905d64148174801b1ff400647f58fea00329efc69704eb090c13a53dd8342080e30f8202a7b716e4315c6190c55479630f91e48917185424552ab8c4a4aaa9cec5d327394a26312928887531abc1d44489807e1222920c24b24813fc61228ff0a527092c949522f849a48ba9ecc6ad244547ee31291fa8e5b0934396448f88ee123a24ac47709291cf62b1873c82f315940bc428784960a1a144c24b051118d631086348c67188431946318c4218c2317c6210c5d0a1612582848507092c141428184960a022bdc55f0af515d62af85748af3157c2bc44eb88f613aa248c4770921124e23b84928a53188c29446378c4218da175c24d05d514ae311852a8a4f188c293452d8c4614b2297c6230a5d1f7e31287de8faf18943eb47db8c4a1f6a7e8c1071fa10dde1278376a7af06a41fa421f8c4e087a10cc6270431086e313821a843b189c10e47d98c4a1f623eec6250fb94c663ba93189f1b092c7c644bd8a8212f29ead2910f2908863138220a7a710149d553d1894216a29e7c2010bbe143a9e6c49f0a9213729e5c19f1f9716e430c81c1264e3f2a9e4c04301594f1e0b080b4a5d3110497453c58caa1b429e1c19f073d122e2af875f09154aae3bc92aaa7831e9443553bf8c46127c2d453bd913e21229ddc26b2161079631381e4a773130c2d453b78ede1e6a45ec7030ff31fe445e52d9a5b2234a9dac6830da54ece0d481d091cb239425b493f927e1e32084c109021a00aa9d8c4d909ae19fc35286d0a75f06948f3530da61a06ea9d6c22725c14eae30f819b04054ea6306817f261d4e9e3d487a70cc9232e4a188ca8adb156c0bf930f242215b29d2c76f27094b9e33292910eda1e4a427c84f25ce119245bd39108c9211645b8844a74718340bf81bb26164c3a9b0c3bb26c1222649e8888a7431dbc9cfc5d327094e763b9879aa7371d643ca538f81064e3a98ac627093e152498a44bd8d6e020c23f84bc8aef171c2bb486b8c4e110443553998ab615b29cbc0e503f54e56306939382fe4b4a9c8c83f1161425e3749340a033425c80c81f123014e3e9b1813d1196250c411538d893612ea9c5c8d9103d0ece30783b2a567183495953898ba61e5a9c3c773270b1d643cb538384920e0a8c4c47f23114e063b78796a6ff212c448839e8ff7003448087fa8ae710f42b945778ec615da9bec67d0cc94dee0cd81bea6f301fc0e040cf8c3e10ac067493b8c4a24ea9bbc55b02f615ba9bac61f084e033a9b9c83f1041209e45b882691b3253c46c53718f564dbe3ac87bea6db0114056536b8d6e3f620e1c7ab25e506ee0e1858103754da62149358a6cf184c9a1c621044e4d0a2bfc5810afe0e7a9b2c0e50a6e04ea9b1c6b70b76020c24d853b09754d8619c840f08c94a0e2ca85a70f2d15ce1b292828917122c2b947c58abe18543b187c4a6bf09ac890533d8b664cf29aed14109ea40322bbc55f0c2a15da9adc1a50c4e088c10c81d3039e04249ad4fafa24e0acc7d7522b8eb248aa9adc18b01394d66135839e90f324cc43c535782fe07e2907c1bd106f183c0728837241e07da9aac193031a00aa9a9c6150f850ece07281f687630ec42d383b2a51b1dec97a486d90da4a341a053518bd617b41fb52e18c4e4b829a7c62126854d3628f811aa5d317b42f292e8a69710f49715349814e485a49fc6c1127d027604e809300554d1e31287a50ef610dc3ec488f87360f94447889f9296227a9a2c55b08fe15aa446c94f11194d0e2e6863291db253c476858aa6831dd43bc8664916b22dc45a495192a2237e49988dea67f02040e052c98ec64b2299ec17f037d4cee3109288a3cf189c21f91e68aef06442bb533986ca0eda99bc6a70da54cd63d387bea6671dcc3cb5331810206f2996c62726594cbe2da85450c554cb621891e6a457157c91552cf8abe4b3a428c8b710a14cae2ff87bea653212c1cd889192862242993c907264b250c41b53238ee21db433253218c26) (ReplayFast.packedGroup 6 0x18244248fef107e1b0448181f7273213cc31555578b5a18342a180e50c56251c48285df11a61b0427f93fb0add037e07180deaaab201c48e55538a3e1552aa8c0cd2a9f010c079554d89c61442aa5c7e116a955269a087d8aa33067ca8c5411835e5042800c0e520014c260bf85b303b24c22a2ac54b0c692d6e0cf819b16b52e563b3876517294c76a2a86330b26165498e54558bda17ac21c94552a8f10e43ec44b791961e1425b55458b92153431b44bb8c36126c25d55438f0a15ba49fc5b1127e15ba9c9c60d033e4e4aaa0c1d9275554fe2df808128515296305847f294954f62718cdca613068498493dca43f126c90f553ba47a203aa9cd5392a7610b42118be8aa772f6c2128c82aa7354e420f842b17b954e6213841b0852300aa98c5b72a61343e3f08d0eaa6f1f84592553583364c249d5553380a649fa90fc081243d54c62d885bf168d54be26684c10b5154b635286a30b5154ae302856e9ad72d2c2dc8d6aaa5353d49d3552791a613faa0ac60b09fe50542b754f58cfe53d239dc2550e76100aa92c0a905a5548e3138625089954863b287671559547e0cf81beaa3b11fc9cc551b8eca1d9c673551983362fcaa8bc34d06115456933887caa2714d44a05511907e07eaa87c19b28b2212c3c393252679070e2f6842f0385543642394deaa170f3403f81baaa13150c0728946aa0f1a9c14453d3a7a611aaa82d1f528d1425e3d28433212e4c7aa81c011015d54062e59386a7e3172c99952e5833607642d9817f0c1a4fc42b788e311d63fbc42292e5040153fe477883ca7f71cfc9fd54fd8e7e4e0206fc0e501be53ee242800d91860032a7cc4ef11dd53de217846aa9eb19f431f54f38eb206c43b9843507721e543cb85cf0d4e18fc235867d05861b4aa78c35308d553be3668558a9db1d8431f54eb80ee09a416b5379879a4de2a74c88d1065539e03393c8a9cb012493f54e388f61802a70c1010401533e21694cea9bf181431554dd8e7e4c7aa6dc337027d536607c813ca9af11fc8e054d58d424c6aa69c6a10cfe1992a68c427299f03e410352e38b2a164c21792e2a99b108410254cb83ce070aa64c6c70d96199284bc7c10d0a4bd484b87daa98f3fbca2c54c58d0a530e3748664a9830bb41f954bf8f620fdaa5ed247090952ee366879aa973177c27f54b781f604e2a5ac0fb040152ce26291a6a8b30784a2c54b180fe498aa57c8c310b952b639187210cc952ae3438492a9431f5c3ec870f080a528428954a983b2033aa53c1d9040552962b594150a01528e3059209282a15aaa50c8e110a20812a4fc83d1fde2364a36d46d04015276345848ea07b03ec81e549b82f60742a4cc1a903a5525e24f8526a92b07640fc54938eda1cf2a48c68b0929523e07d8204a91b126c9f4548b821e00aaa44c06d0511509625786b509665092a43c8470c55521605281cca9071e94a40c76f0fad51fe05281d2a8fb1bf43dd437186e21cf2a3dc6c90cc951e60559218a8ef150c315547591be2422a39c1a503a551bea37856ea8e34e64a37c6c1120a18aaa36c5870a1d51ae29a93e8a8d310740f093dca8cf127c2aa54658c26514aa31c83f03ed51863d587c0a64f4c9c9f2543781ca50daa2fc077026d51760cf83c52679516e220821aa8971264a2552db88fe182c96d9398a8b310949d55457809e124a90fc19b01f606f4992921ea8ab169c10d53f1a7e215baa29c5c90c6551462c381c0a89f09ec3be86b2a89b1dec22087dea89701dc26d544989fe511e46b8842a88b1e54a21c6cd0d92124a9f6d3ed0375510603180aea87f10fca1ec7b10fb150ee3ec87d7080a1c3c10385112873237c42640b780d602da9bbc73f26ed50de307883f11a607dc2ef84fa8b174b440dd448d8eee0da439e40a38146123426b44bb8b16233425d543592022462a19c1e70441503e02280ae835b06b4a07521f9096237490f54318b0e12e2a17d21b0a4613aaa16c49f0a5150ae9d387bea853067c1e281c0a84f126c2875425830e0b62a11c049092150863428798a49706cc925541f8b9618baa0ec19b03b20802a0dd24f0401506605485cf0d9a4f32286c9510a19505e27c941591ae23a2472c60b08fe23949cc495391e2254aa09c5c126754b6625b92d909f150460d5802aa7c350443ab861527c150463ab93caa81f0d9c0bc540d8d16124aa05c6130c6950268f09407a4ba0d2aa02c5df0a1d500e0d58178a8031ab414453ff8ec64c429fec57b24ae0e2a9fdc6fd0c7d4fe63d287daa5af183c0bf933d08fe4b5a47bc7fb11ed041e083818707054fde30993f58b9218ba9f9c68109254fc696881bca7df18442e0862ea7db1e1c2b753eb8f4a1f5a9f4c4e30a194f9e1bc82bf076d4f9630493daa7c70d941d853e18b8a1e5498893130d924da29e7d3112626064c24953cb8d9a1e529c7c5a30f354da60298492a65f185498852fb8eae1e52976c75d26254b5e9689398a57f173c366928789b6168c3cc528184c6098493f52738fea203a931c3c12795497e02280490ae9493603485a8a49706b4015523389f2143446c88d0a44348cc36b521f8c364f3a909c6732495483629d938ea3df187c9394fcf8c1a4bea7dfc243257d1e76154879c92b7092c926494f848a497a4a5c62723dd25262ad9212928f186490644bd8b5e12f24a1c76b26d1)))) (q (q (ReplayFast.packedGroup 6 0xc7c4e949e393c611aa88dc6870d1618fa88bc4af1a65410696180f293c74bd43bc87752082278a889ca9f01ca3292888c26b201543ae02280b2a1d3168c2c9854909a942461c5901d82ee0dda4f1c9e300164bd43bc87750b46164c3d287db25ee4d1c9a094ad0db61ba437a87c10c7e17ac30a8613069a1b4480e909106ee00840099578a1bf03cc1835091a03a42448ca914f233243ec895831f052630f2848d01d089e42448ce9153225e0f6c18f8c94a123437c87486692122249491e90f304aa43ac880c2a9225143ce87e83db21dd43ae1498254a1d3467c1ed9154a1bf100445088ab24a21ffc848919f2262455484cc31f05bd42463348700a03b113c1bf837b06a2155413282f924fe13547e19197203a466c896915121320c7c1ed894e93c74bd49a3901513c541068f494eca06b1cfc9ca5013802200840ca500f801e006c0ca49e38ef20a0a4f0c293053243da4e2c20b01a20452131c2630ec20e0a37fc1c901590f8600e801f2681002e3d286ff0f82002c1cac2f108d5002e9a392f50eea1de43d286ff0f82405487492f70fe61efc9b1870d0ec61f6c374948924fe113c0058395223e446c88c90df202644721cac35707e61f041f0839521e60a4c4e2839122b10e561ca89e107b243c414989c5938627148f443e186ae0fcc8b5957513c5002e1ab83f3268e4bd43ba87790f4a1bfc3e0901521d24bdc3f987bf26c61c343b187db0dd2522493f85a30b26113c00584d5201e0f848809035228e445281ad101206a0f7c8209117222140d634b910122264244337829310ba23ec8db84af0d750f8681a90eb07be0f8489c50eba296410488b90eaa08319bc820514ba276445e2578cfaa06b452c89f911721d9002e1ab83f321d21ba481a800b2aea27848a383952296445c89f5147a376476488bc67b2081002e33790412122214c92887bd00160f8489c8293258e41bc822c51f0e51002e822864506be0d8c00582dd0e52147c88b839505264b1c8375117a2720c9482550918cde096412a8041052644ea822c2e305be030c394851f20de0c7c825504187be100484888a5114248f4928825900060b8a81ad0e90dd2444c1ef840120822294450888924a20b8c16f800b01860d74394851f206a4112889d10521ce44061f089e3872a27864f089e323d143a61258287003e47a2820c6450c820f7c20088a511422224431925106c60d7c00582dd0e520a0c28f903521d241141359238a06b0e541929040a01f40549b1844f206a403c32291172212444c1ef8401114a22241af838f2201445e322863b089e42448e091b900820f8412c88530f7a0a0c1af839522794246322863b07be1004452923d111209640028362a06b47748e49117008219ec12c9575254540561a6846aa0270f64200866f0082229491e8258a01f4d8c227846b069a0bf4141900f222646c48a383910f39403e12383e1201e21bc438923d114e10048e091a722120aa412b46ff86ae4bd43bc87750b46164c3d287db25ee4d1c22786150c264d44abd920d04b60994133927f20264d048f494ad2a221b6c37a828308d60d4417c855509aa3f0c81a86ff227a457c1ca83e119891bfe1ec8401114222ac92887ff201e40548b9916f09ee45c433486fea01f0b8c16f80bd063e403a81ac24723b640d48eb91b922d20f7c9095013a41a096c1ab935125ea1de497b9347003e0a1cabe837f08d60bb417c8a092a2255d4ac0957f07be404c88d909122b207c43c58391172555fe89c91a3072255faac0c3e107b244648ab83952aff0a744e2557da41a18fc9b1c2fb08d548361ab920d0f720e0a906c35725ea1e943ed863f0ec24834a4486f5060e012c1c0520d88d618fc3b083572af64d443d287db25ea0d341a8920d060e1bd439680252681483697a877925ee544419b863f0ec2185493f873f06ae184c3ba85a30b261e943ed80f3004a52b42aa84d5070205ec9b1920ca8df16b4a3753639f861854301936315aa354c5e495571add4d8e2db862b120a241c36088cb0ade31dc5688d5b26c634e2906cad318f232dc6b08d3b1ae603f4906557b80460054124824d27061ee41819579860e0d4407955778f164082abad57507c20f648b05575a3760f7c8b5421b844a086aa86c5ad2a1955ce072813eaae30d44235556f84664ceaa88d4f50da1482e0bf9556a34354444245193a90e08028c8d20b03f5407e80f91a10f0e464280fc78b0f0a464a80dd01b0f16407aa44c015002e4d020fec6ad291107d60fa85d903f955b6351877eaad729942a18b38aad314442eb862aaacf013cab0c0c901e5247604095608d2b0334079449d88ea1a5424e891d0d751f7e14487790d5a1f7a1cec243048e0e72a93d5271209518ea318848aacb2124072860f28c5558e2df81be8bd717ac2f683f8aac303942a08138aab713a4015450d861e0c7485e44df8e2e126c271850d0f9d0426aad81092ab6087c10e81af09bd557e04f8095005555760648118a64f4c9c99e52bd8f624af245dc6bb103323ec42e446f845210c4237450783ce0872255c5950b4a136a02fc19f0ece18142ad85b90c3205fca2e81d9261220cc41a9325084e3fbc476883f0d82241c10081f72732537c283805f017600ec09384ab09e6041424288bb1031556e0f181ab043552bea578484a807078ca0155598b5a) (q (ReplayFast.packedGroup 6 0x32345ed95170832321232dcc691b86196c17882ef0c4a562cac895951932314c20a951719f15656ac8958b083210b464795172af95646ac586250c4e300c5ee8bd1082e545c5fb558b8c4a189cac5959108461034abe9593aa2e2f7aac8c6252b16189c5f38bd90812563ea8b8c06ab17109420584212b0b30fca8b8c9ea493107464c465b9b8624cc6e58ef505ee3c0c33a825510a6216493d889b0cb5478e0ae8efe8cb70334126862505d61cb4329865b0cba3c1c8f18e9f233a37dc198957d2492006c13c83772a723bbc1ec8c98a49310142cf85a105120e341da8ef106ce11441e7802b0086012c6cb81b91c45478e31186270d3a0cb4139805700ba047c6fb4dc39266188c3128dc31dea3b1477c885324a2478c7bec72b1e0d3be6120859d0b3e16842c7825704a64aa477c803d1e1248747114dc39266188c3138dc31ece214c42e927b24a21ffc7be9249064e478c7f8957d1c020d3c08d5249a492248c76f5249ab0a55f41618ecb24923a72ac2c32d06623a747c68df4aafb1894313957b986630fc2128bcc9efb55ec8f18dc905fa3b8a7b3c24104ae094c12a8033007a19bc33c86752afa390417e8dd91afe36fca768de2989b31345e8841918a539066da8e411efa3d9ca76c5712255370e4998dc32b0e53b2abecf7105fa3772abdcf4f05fa374aa76c6230c4e37847738f751ea60bf433783db1ef6095436f885324a20b7c1928e132133051408d4dc39266561c6f08ee71ea60bf41ed8f7b0dbe19d412a885324a20b7c84c83251d7e3e34709493398d2370ca7686250c4e563cabd8e7b1d0e562c2298932aaf7563c31186252af655f43958e98aaf716842c7815b02ae074cabd557d9d0e39e431186250c4e046cac28ded2afa0ca4a10844915320f6c745558f9cf2188c3128627089e562c1a8834d02361cac6f68e992b1b0ca49378a88ab1739e431186210c4e39ecac38e990dca0c44ac5811b1bda030c72d812d0aaa3a3aac5c3110dca188c313812101de396c1a08007018621fc6f68863023e01b473a95898d3a09caac3c6230c4a1caaac2ce790c461894313811b1bda560419289339d1624ccac1d4210891560631186250c4e2f9c65680fb154155fe3728e5aaafb17cc2f886250c4e24cc22583f92a73189431395389923055416c4a998c46189c5ee8c9101f62a62abdc6210c4e08ec72555798c46189437a86ad0e5d55d631186250dea1a8439754ed98d2370c17b9286a58705541674ddb81a61cb2634cc691b9b0bd49434dc183b218240fb4c69a586374c6e68dc91b82096c31186250c42189ca76844f18d208e409083510292372c1828dbd01860c3c72d83410c821b9443f8de110c648e49168dc498d3096c6e092c31b9a374ca7686230c4208bc63485551bb531c631186210aa931a631191db18e214f42a18c6898e3188c3108c710a6e31aaa76c6230c42189c11d823d014e05840af8dcf1bb6372c22e8c5d18b214e462a4dcda586096c6e694df8be217943df4dcd9ba635fc6e485f30be216842c7837b06fe07446e783fb1b9a36fc0dc83df15fd52de2f885e526c552964819488a84317cc2f89420a91316b4a6f542186ca0fea9b1c37b0f854b0e17f92878be217943e0526f8c46189c5e680fb1871483647d8864a3bb018c08b51db8c4618845488a8f0a6a2a328acd1591d8a0be46e4515985da0bcc6e54e71861e396e8ac83409b83096c6e082f305fe0be472a8e691cc6395c72f845d1cb639bc72b91db1cc6397c22e84711869396e36f8311068621ec43e925112020b7c1ef8e5b06f639c43388700a3b70c3c1858de91c9e47663569292a3af00e4129519d8c46189c8ce519f8c46189c18683191dce384c8cec0d3233701b408f5115a22a3cc477882a51d0546662e9879aa22b445478082a91cf5445615082af1d253fb677b8ec5064e3c1a7d4cfa905520a9c7f64fa9a22a0acc7d443998f0a3c021cbc3990b120e5a8cbc5cf0ba602ca8cac03323c1463e039806d0a5145ce91f8702a2d302f48b450458dd21ab48225171807247828b5d2570926012416c51698dca0c441a29159aa2a0b828aac05d0d2e454e18a834524de09ca8a8c6390c821c0a8a7c8c31011452e05e830b05c128a65158a290055451e2d387d70fb21ab41d68288a26b010c0a09560a26344bc69985391a8544be29a853f1a6d44b62e286150eae4c42895c4cb0d02012424a51298b9e4a1a892c537296d447e2b79211076544762d794a4a22319f4a105101863a0cbc89250fd80da1f7a87dc57d0b0e18ac4238202a1e71d9c35b878ca1df0bac06683089f5b012434084cb0925278e13584292269002e97a92f70016278c00f8779268e4054143846b06a229444e689f5004a005c07983c3146226944ee8fad12e1438e23582fb07153eb60729110938f27d44c383c5138d274e4e9910321da0a6c7d649d393a60a3c1538fb693a73f641489136939f27b44c189a1272628da4e3ca3b13ea261c9c989a49387185493f400b849a092400a80232ae2270c97a877925ee0d34a88800a938703cc180400b80164474126824f07e6092412589c3220243bc87d90fd21c60c7c87989d29387093412783f3268e270c4e3911f25ee273c127800b0f16463a88fc41b1379440688e824b049e0a4c880511d849a093c1f9824b225e46648ce915307b6) (ReplayFast.packedGroup 6 0x36ea6ecc05b04e9374e2308f3e9b77196c00280c5126600cc129885510fa3d4c6c3834a98e30d143118627024204a408d95871c25199e19b83030602199c6ec8c712b0e188c31286210c4e3d4c75f805b04de09cc1c6864105be0f5c1ed8f63088e113c1a08121026a374a638c6230c4e36ec312862718e23d4c7098129252a0d041eb83df07b6113c7908f630746111a6ecd5871dcd199e31186271bb2032408f811b00da050c727830b1ca90316002865b066e24cc63486230c4e031418183010cce37640648dbf023e3654036830b1b21376631186251b8648b46ec8df5061637c26ecc30f062a3a726e1cee7061e384a333d5871dce3d4c6dc86671b7e384c9638ebf008618943138dc31eea19bc12a885310aa494443e929507ae0f7c1ed8f211ec60e8c223844f0685374e2aa8f6e9b87019c16280b109a23dbc09691da9b7f188c3138dc29a6b05642aa4c718c46189491640c5800a031417b95871bc10316002865b066e24cc6348309019a31c442a887d018a34d4ac38db9195a384c6c386230c4e0d2c07c80fd1831361e22e8f38995b188c3138cac9a6b188c3138f531b4655e475483151c0232b6031811e8ccf055473740c5818a0d0a063c4d10aad031631186250c4e113c31e80c51e9e3d4c79f86750dea55e4397844b04aa3aa4348838d10a649ec13840c58c4e113c2cf86250b421174794844908960fac79c9579076d0016499865b195a374c00282f7018a031c6c3866698e3090412b825304aa4aa401e866f0cea36fa333c9330cb632b46e9800505ee031406383430cb61884313844f0cce117411e8e5e8ccf1884313823d1cc518f622984571e49031e18b831d018e383c33a86dd07da0952063c6230c4e046c8ce81411b21031617b8dd30c46189c0628317063a031c31e811b02420d2a31ec03304a621743ff8ef91c1d031e0638e0108ba37f2063c6230c4e046c0a1919d1c9d03166e986230c4e03141a28121025204d408d8e08818b374c6c38c70800b24cc32d8cad1ba60cdc6348303000a214c42d927b24a223e446088070c7a199c02080c5018e372431186271a6a0d140908129026a3824064811700ae01b4ac48eb29a831b941704d358c4618842a740c780ee188c2ce86210b1e12a426b8555024205740a3808b00b237a2062c667008219ec37e8dd3018a031c24280c71b92188c31083450242376469a853b0a8a35026ecc6230c42154269ac6230c4e34d2063cdc90c4618843138345024215440638d359db636b43728ff105c2382405c91dc818f188c31085430a6e150469a40c58cce12a424384850ab6182c6e48dd90dca3fc416f82e1018e031430b83451bbe13fc46888d911de1e8c38e87190d36143a6efc6230c42150c29b8d609bb33b3c1a1845d1d95199e33386e51dad18f6002804f0d0e124c25488bb0c790016129800504a918f66e48687009e124c31e86e510a6494417080b901e6361e09083448c7b3b7c6c3863c917719bc34988bb04a9375e34986ba9b93188c3138311062e0c7474e8df51b7701b4064811e9b0f131476d81350689199e31186271dae0c447f882e11c0e02e4003958923363aba31ecd9509963b7a002c6790cde19ec31e863b0cce00b40018005006600f46e4831105c221bc4448d871e8638dc7b4837d1e2e0f7c1b14d878926361c90e8f791f5a36ea6c3cd87099638f26e9c24110fe21ec91e925104ae094c12a8003006600f4333863b0cde19e433a8dbf05ee372418882e09b933b5c70f8eeb0ae254ca6dfce411ee132b632d89331ba637246df825310aa21f42308cac9b7f19e46f1866f1bba19ec6ec8033007a35fca768dbe995b188c3138cac9b93374c311862704aa215443e8461195b0d0c1a5831d0242046c6de465b926616742cf85a10b1e196c6568f6710a6217493d87ff1b920bc41778ddf1baa19d46eb8dc52af24a9c6f04dd785de188c3128dd71b7a3b8c84cc72b1bc13b8e02e832f2b11375e17786230c4a189c069811b023e0d4402b844b0e560e346f0869d04e937264998cad1ece214c928865b0c46189c6e48dd71da6561c7b18ff1213238126e4c9331ece21743ff885324a2188c31286271b960d44233811b1b921cac7374dc99b921b947f88dbd05fa383c33a87009b93372417e8ee31df319d49534dcb8c4a189cac1844a995b24cc31186271b9632b47628ef910a649ec92895871e0e3fc46fb80c9023e01b402b8e9f064656226e1c141023532b66e5893318d20bdc6564cd180ce00aa656cef5195a3c0c33a825510b2229c77a8bed1e0619d412a885d0ffe43bc36d8700995b117c7784bed87ae100232dc93318d217cc2f886250c4e101432d83d707f20fdc1b28cd11b963bd417b8f030cea095442c88a717da32b46468bdb08321002656c6230c4a370c2158cad1cae3bc41c98e9f233a55e46fb8f072b0214248f14dc39dea18943138be70826100266fc8c712092fb65f68ef107263a7c8ce95791bee0cc47834bed8c4618943138cdf179e2fb45fa87171e0e55d4abc82d099bf188c3128627085a337c0808df71cae050c08d4cd18c4a0bc41778dc32b0a562c21684151896545c668558bab0a18943138bcf17ea545c20b8beaab0b18943138429084e103cac78bd89b8718943138dc32b0a2f9c5e684132b25561621584112b09370e31286271862))) (q (ReplayFast.packedGroup 6 0x5a207bcf07017600e4120844f0c46189431382c51e0224bc337869307fe039c1eb80f901fa03dca918c1d13620e8c38887ed1dde0d6c324488b9862475c42a887d10b6201c42c88a710a649ec01c844f151e24dc7718ef11dea3a7c44582c51e0224bc1ff83d72a460e343ce492f83e2395c71181c9125d222e49b8d970246016404381b71116395a618ce7b1d3237b418e8c30989746740698cad059d30c673d844f0c46188405d8937024a21fc43d887d100a205c4068e4b186236340178059011603a408284a90a66153c7474c3198623a62333c63d202a199a618c62319522a7c28481611d1d2a3e6268f068ccf18f422780050be617c433383d707ee0d945478f3f186207c471983791d164a8c8eb4c318be217cc33383f706ca2a3c79f83f907ae18f422780050bca0ffc452923d23ae3a2c5eac2f526c52f3e0918059010d2a3e3138bcf151e2f342158c30979f18943138bd9187e109c6254a8f885a10a45e74a8983e22de253cc1d50f9d199e6f0863d0c46189c3338a792ae2046c544926f1c0929e66f086230c4a189c6dd8e05151e377c5ea8bd914f21c5c1a88f631dee55e418a8eaa951f188c07c81012ae22a3a6ddc6230c4e046c06983510e5a36ec7b14de18c4a55f46f0842d0842314a6f0c6250c4e2f642118bd09bbf188c31380fd01f22f52333c63d0c461894313866706a2046c3958ddf2afa37846fa83311dcd378619383251c25377e313862302363b4c702958d1ec5199e31e844f000a03743118627060a37846f18ed30cce377c090926f02363812333c6230c4a0c4418586671ec5378e31186252afa0c34189831b1d3a48b47734de18c46189477b8ec52afa0c7c7f6922d1d3d377e76980bd1cb61b94ac38f629ba70dec1bf8e2696f3167c31286210b1e2de45b987e1270a2dda631c5f10bca313e1bd87be989b3a6470991d724ba24da601c39116d1275e2cf85a1076a0d9c1b4926c925f188c3108627047202a40b08eff226214246b0488b911637dc6c1812f0681222e3108627047203743118621024205a41a08d9700b2022c254854e8e6f4b04771463d8e6e001406e888b13ae0c045e9892f1ba618f477a84511de12f4e312862707d611224ebc92f1b0e372c4eb834f18c6398c73284511cbd275e2f985f107f231345e98edb1cc924be44580050c4618943138e0f125e0d3c631811b0e56392c6f48e6f23ae214c42e927b24a21ffc7718ff11c9e395416182f11cce248c734492f9c1e1cdc445800501ba188c310862706120c044eb8c0318c608ec6ef9587014a007c0128029059e047c4978c4e9807395c601836507d639946dd8313063239bc72781fd1bd1300e3128627089248bc73283191bd1275e00280dd11160c041848e0f0e6e189431389d71bbe300c1738c8f089239926efc6ef049e18843138c630476029416782d90cfa1a9c332836906da22141754c4f989e36ee6dd831b1bc536ee6f08ef6989f384c7b183191e0d300e31186271c96395c8eb885510fa0d04090812f1b7647746ef4bd398c6399239bcbd30e6e18846964bd38e6e189469887370fc234bc2cf858f27091cde2f985f117a6318c39b8c4f07ee3b6c6018dd29df319e4775c7350e89300e3138c030832104c2068be8980718943138c031992102c5fa4c038c4a189c20384111805374e6e98ef69db7188c312834f02ca053c626872b1ec63d64702850918e51cde76d859f0b421cdc1da4edb9e22117c7864d7d90a61ef41af47378c4e189422483d71b960e345e9888b000a185c2cf85a107020e0c1db817b233a318c0908edb1d0e35f4700803923ae02ec429885b0f7a204c1af835d01d2039c39b81730c1e07e490e883d29f23d0a76dcd871daf117c2308ef09b0f17c42f282f10f81318e31086270479313e31286270895222e44594de97a7398c22f8e5e812718842d086270b1e08ec11e809303a12706142801f0cc9222e5e98c4f07ae096c12480050be617c42cf86250b42189c1bd837f07f60fdc17682e708960e341db919d2af2318c2f985a102f21884313858f1116398c77a8e01047608f418e81d113820272445c6210c4e361c7778e571c4637dc0b8835d047a00dc0f880bb11160484720c81301cd361e22e8dfd1c560c740f88b6698c73d4c6c38f0697a7313c12d86230be617c42cf86250b42189c5e98c6318b239041bd83fb07ee30d422581010e2e0edc8ce95791c25390612d862118ba163c3128c630b3e3902759c27f076d313e12d8c4f1c1d39063f0879718c1383e3108c5d0c4a318c2f885e50fc24dbc6304c4f84b631346278e0f1c813abe1bd83b69c833cfc1fe86250c4238de5b987e516f1313e12d86250c42313c3f28c52989b18943138c4d0c4a189c71b8bd3084a318a71bc6250c4e102c2068bd8991f18943138c8f17be109464f4e0f8c4a189c2244e0780b656226f1c331065a37dc8ce8e9e9bc30c7418b8e05233a3aaa6efc6210c4e048411e8d889b7718843138121024a08f46f44c718842108c6034c698d5a0a125f6c6230c4e052c08d4933872609c2333d22d1d55196e42a887d068903163128627082e10542048c02800b188c3128005213231a4499865b000a0314019825310a649ec928885510fa199c42c88a70c46189c0668c711b76048419e81290236384c7008bed0e5936ee31186250e56) (q (ReplayFast.packedGroup 6 0x7c00c800f0506188c312872b049617c42f7826705f61b4437d92911382323c4eb49b1800a142c13b83511b0e0b944d882fb250d26c673c8d7b19590b960028d870c4618943958351051609446568cf905ca360c15482a71dbe199c1949421187e2a647ae83df13623c726c1cecb1af70ca460342e5800a188c312872b19f20d4414586a705060a14a1080671af60a9c7658329187e2a6479483df05ca3c326bdc3511b2a0ca461f8a991b4e0f7c1728d9a99f30a2c79c82a9054e3dd466fc1ef1b711c1e311862119be3cd46e786dd0cea00e412c885d0ffe1c1c27a85551e59337e14586230c420aa41538cdf00ce0a143538ddd1ee200e436e867504b221743ff870709ea15547b54cdf8c4618846bf8db500721b7433a825910ba1ffc38384f50aaa36b2656c28b1bfa37b415482a71c1a07bc6c142778a160014311862504ee0d443958cf9195a0bb46038dfd19be37c2656c0050c4618943958cf906a232b46038dfd1bea1b946bd8df1051e36f417c8dec9af7113c05e82e110e2229c20083db1bd2119c7024cad889e384c75f8ee7195a0bec7bd86df123e21c445384011cde0f6c2338f6299f333e46bd8e131d7e0c847734d7b9af60cbc1918df49af737c41948e9c99f30bb417882ef195a33e473a8ebb1b8a34a633a86dd00720fb412c4cf9865e37f466fc28f1bd932b675f8f39051e3a6213bc50b000a37dc7788e9f053a3c0413b832f06423c1caba8ec484ef188c3128f7d0a1637dc74f805d1de20014445844f0be2179434e82771fe23b1463ac2f50f8109de437887110c6229c13b8401071a0e4c1eb95231ded142e00286230c4e03d408d8351189a3a7c778829b18e907ce77a81f30a163c9264fc06d0501323e2f8859f0c4a189c246873d06da1132642c14908e1313614586230c4e31346fb811b25261a9c7808ef1056631d66cb81491cad31361458c31189a3834353828500ce37f41568d82989b0abc6fe4c318516188c313811b25261a9c61881491cce312e1578e5e9863312c6188db098970ac41568f3097ef3bdc2f985f11d8a0fe41ed8be797ee03160628be697ef18943138bdf17ee10b467c4bdf8c4a189c64f8c8f15f62f7a603c6230c4e2a7c5f180fb19512fd636e870297d7189c5fa8417084610b42148bf715f62faa5fac6250c4e312c60380c5081e2bec5fa4c4b8c46189420a81011a512f7e6258bdf08262f6a625c419085632125f3c6250c4e2f9c64c841917b92f9e3128627081610345f34c3f8c4e0d4454c9581084a2f8a61cc6250c4e54e45f39249191930c615782b11b3d2f361458ef71e520a5415682af16f3199c7554afb8be617c49794a8f951e0acc1538e92951f36c41548d8c937f00dc0f88e4093630e8c333492f8d4e2702451cd8903de399a445d115125e228c778828f054e222a497d115051639ec7418295055a39d40f78d8c91470a2c14682a105463a940f78d9e91170a2c88a8e9f03de365a388c0670509199e14182810d4e019c6d8463d80ce0a0230bcdc91b85142e14a8ea883e70a2c77a8f25055a0abc6d18f4b03df019c07fc6a70509001631186250e56001207bc37f29bd001631e88a308e2001431e80f711461c444458a93045e2a3c002863d01ee228c3888667111626c449780bb089e188c3138b790f92537c1bd837f03de38bc77a8f11006e05c41a5831d048e220c5e689bf187203fc3fd41ef8c46185c31081f303e207bc6bd8e23063a30ec61c8afb0a16142466f93e4951f001407b88a30e2217c42f28f5316f207c45448e448ccf228c31e8471000a03dc451871111162a4c0a48151151e199c4538881000a18f407b88a30e22222c22785f10bca2de40f88a890696388a547c0050c7a03dc45187111116113c77a8da3069621fc6188899151d30c64518f470e22099c13280f70c4617c431085e50b1e1efc964927f276244c463c4a8f9e4a167c2c787810f2e0f541bf81b91c5d199e07b8b7911461c442f885e50cce2a261bf87be8ccf17c42f287bf000a07c445187110cce18f4227859f0b420dec6e9840107ae0f7ca918e1f233a0eda445c6230c4e0484445811b13633804a6f837f1512379a451c0f70cce18f4311862706a2119c08d8a931bd2222e6ef926e8e23199c31e844f000a0374311862706120c04388811b245e034c08f8cad02420f5c1f5888b0696015c090844f10fe21f491e88051146475c7438d8d07fe00bc043808b03e206dc7258e1902a2403c1c18e8f0ae212c4746488b80ae04842278e7b1dea365c01c91d710b2216c453880707fe021c04581f1036e395c7118151201e0e0c77f857109623bea388c00501ee18f431186250e22222c395844f1d323c1c8eb8125280d24be31186250c4e2f6463a8101187d222e311862518fe30f438b8c728e23113c6f68df723ae217442a88fb10fa0d2c4978e0d2b0e384c4458dfc81ef199c31e844f000a037412d834d0602561c6258c3123ae217442a88fb10fa03dc7098dfd1bee222c706892f06820c5c38882c51be124be3118621024204bc0998d83018e3822445c66f0d2636aa388cdf7089e360c097834a81ef30c48eb885510fa113c07b835b824a0d2a07bc88b1862475c42d880710262164453885324f600e406e86230c42189c7838ef51dc63a7c07b8d97024601640458087095206dc72b82390a9e) (ReplayFast.packedGroup 6 0x430c2288453217d36ee8d5902109ee46926dcc0a90a9d36d63f08a549b631d6431f4dad814a1b4a6d3c5c10c224c426cdc47b0cba11e432b854b1b35367e3b791989b371c9c2934d978e4e14ba6cac5ff0f8117562ea85a89b230d442384d8da98e238a6c4c3ef0c01361e8778302991f1dec6474d838f5618026bfc425291d35f68be9071061e45726bdc6070a6a138ca9394889a53235c4844a5988ee11e405385d109ad287e50f87e70fca296250fca1f0fc22882693c53329ad33e63029191291127e64fc8cdf8ba64e1a656c5d30ac211e43b98c8f835216a263ac1a525e131c621c800a98c754341014c4f83620ee2626c25b18970d3416c4c3f8b9e52ea45bc8b7275130e62e9938098630bec31f4c078796558a5fbc25b070513a608584e90a512fae308857497cf15c424a4bdf8d8a51ea5eac5b31f9d2f4e35086f10cc92f362e6928896f3013c54cc68724fd2a3e65f8cb715131f8465e49b18e2e349a493c24f049a0fea486c6fb0cc9228e02e91528fef090c486470786ca112a333c15729cd185e03380ac8be7206435c45a1809e49fa2cfc14f0235142e3538282873307849d5436987460e0a186c85b100e021a13bc80710b507ce01b92ac835b1344058416f8ea6199207bc3c1261103163538286817319cc91d40938dbe0b82002c0c50172024c19b8005051603dc5e6831b06260c340b78ea51d7e3a7415795751d6d05be18d82e5233d03de05c952304ee537c2f985f10bca03da062c0b904ee17cc2f885e5018a548ca6f80f786f631d41fd40c5800a024c13b80b9066e17cc2f885e5179a30e41fb8bd507f102e613b8dcd000a024c062836901720e642cf816f066e07cc626850b1862113c13b826501ee16841568ecb0dca030c1708871114e10041ed83df1e520e8c78640f784920a2c2f985ef00ce0a14056865702aa036c01580f7035916866ca86e501860b8443888a708020f6c1ef8da70746366a2cfc6230be218942f2922d0f81142e145831d061e05bcabc86ad1d960a1415680671b2905be1458f3902de0ab466f4399800a024c1b4828b1cbe0abc15688a286d309dc2d0859f18c60eda13fcbcb17861f845e440b984ee17c42cf85a10bca02e462783b681730014049828b0b42163c05c81d300ee312c451416f9eea0abc79c40b984ee17c42f28a89018a08bc0028093066e07cc6268c31089e09dc1328249051617cc2d0858f035a074403382850cae1a9c356802b017205bc1798617180d05be0b782af1eea377471e831d024a07c4536416f9c56373c01b81f1024a2a62062c0050126031419b8ed703e503161cc838d04ee099c132824901260cdc002828b0c4a189c0f980c50892372c5e983d705ce0ba420088a5111205bc13f89c10ea6323a0b7c28b050a195c353802b02de0d7478682af1e390316145859f0b422bec1da80c506d23ca415782ad1eba369c41d892e8733167c2d083b9076e2f4c6e5427781260cdc44580048127167c2d082770732142c6e58bd3076e55e40498ef11e720bb417882ef1d063cd46948dce812709dc2858dcb073216842cf8bd3076e55e412686270c4a112417482e707ae0014145866704ca099c17682f51dde3c1c7818707050a2704647837f0126395a383c38d0cae1a9c13f802b1e0205bc491835d11122492333c66704ee142c6e583990b42167c5e983b72af20934313862508920ba417383d7071a00144458381070639fc74c82f11d2a1d4c38386570d4e09fc5478e93008a248c015892102de1ef41ae470785160a144e080670cfe2a3a333c3990b42167c13b850b1b962f4c1db824d0c4e189422482e905ce0f5c1c680050516094415482a711160e041c182f105de199c5478db51b3635fc353867f0cea00e44e082590e6235f2333c067008a0a1432b86a700563dc46ee8f1d02de19d401c835d0fee0962285c39904ee0014145859f0b422bec28583b9018a3ca474582a9054e3d740f78da6873309dc00285f30be21894313844b0732142c38380c507ae0fe417882ef124e11545ef840117d6229491e86671d063cd46e7867500720962333c6671bda2fb48ce8d8d053639d2333c28b051e0aa415386671be22fb46c8492785163c94743828f05520a9c3338ea88e0f0a2c7948e8b051e0aa41538b788a170e6413b85f30be20bb417c82fb07f2031479f8f291da6117c2cf858f0b3a16846ea80bd1ebe1b7c79f94b71e2a0f7c200925b05c50e6613b80050be617c42f28ef511163bdc5fb82f5018a4d8c1fb40c58c4a189c0628be718e22f7a172c6ad050509de00286230c4a142c13b8e011dea0d443958f5305ca35ec76742e58c4618943958f531e4a0bb417882ef1d0e1c1c1478ea884ef142c2278005051609dc1728df711163bc4ac38f07187e3c041598d9700ce0a044d88ec522b20bd478189230cd224944938939114e100c0f88e2306f20dfc7778f0907323baa61fc2e52b0e3c1c002888b04ce142c6fb8277089e0a2c2cf858f0d4e0a0c14280671b2e26c48ac80bb005e048c54c81f11c460dfc3cb86d09533100c07389d7902622a24d8cff110e2229c20083db07be3bdc1d18eee85cb09dc125850b000a0a2c31185f30bde18941a8872b1b0e0b944d88f391d32099417c89d701b63dd41598db900ce0a0414280ad0cae00ac0c581ac93af001414586a7050a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fca7153e78ee60e0c3ca87970d0616542e783b727ce4cda931c08524c5538e1e081c0a9bf007c0128479022a14a2a6cc8d91fde03ec10382050b0e5012a6bc33d1551456607c915889d3152427454d184b60e02a66c56129c5531ea638d1ea9971aac39454c78a8a2af273ac24f1ce9026604c921896270f2c58954c18c0a15aaa36c53d19b9177646c8fef0bc21774a36548d83c25232a3bc60728ed17662ec862aa96f1dec21b87dca93f138ca4ac0fb28d9523e4268fef11be240cab4548d81f25332a45c53f128151f625285a883ab0754104547baa5a1b42a38c7a3132151be0bf856ea8cf13bc4c8545ba62615ec2e19256a89711fc5165449a5563da48f687baa88f03bc0b34be780a62f9a641c411190550e62c88528a81b0b5c9f382ce90cb23f443245758aea5034989542f8e7e51f20f4c18b03d1399e20c8e66a8531d8c8615421a512164c97a541f8ea20dc2a03c2971c0d115e228845721814ff622990d087e7093c12683f2a6a71d8c9a94e798c2a39e29f9c49b0a6612e2143c06d050d4d660d0842726b14f46343868526214dfe0d0842726ea09ac9bf53bd809606529d8c8e110a208029cbc6b718bd4e4669d86b718f14de667d85391a0547de0cd91f704014dbe9de83e6a6c7018c015534ba72207ea1b5c0e508fe25220f4c1e906d54c76050818f039919263248934a5fb0d5c1f24f7d9efa0812641c41519054bce3378258a5e3151c66e52db85ce0fea6bfc1e11afd4b3e12d8adca55b01b408a4f5388fe3d4c954c53329194a8e271944709f54a861e59534a52b0cf4a6c52878bba13e2940c0fb09c6527c0fd526f8d6e31da92dc0e5289238127a9cf532465492623f9232a28f138c8a3523b8a8e347a919c5b10c1615aa916c77d27a148761e483bf1889123e343848ea3c71e9422187d8a3bb127c2a4899ca3b706a4a3c4b0b81f22c2a0b7c76102dd2c2e07d8b0aa36f1384463519f90c6203a8cec5c91ee1466e37c84eaa32314dc9045159867a04ea8aad1c109ee40b28a9c47d2895451e29b850ea1e716643eb50efa2ea0bbc8ab50c38b824b3a84cc5c9093e151c26b50918dfa13f27f6c54125f93f3e343867d09a93df691b813a9ef3187c7bc4f7b8ef61f5a7bcc4e301f614dc73182010b063dd646388489ee3151c3174f6f91a611f427c4f6b81523da633e86ce9dd7096c1a78eea9ecf138c4c84f63883210446734f5f996e0ce463c470787f61c1c1fc4c87882a10446434f5d8a9248027acc2db06013d4e46f88e891eb237c47a4c93882a102c6494f43810a070279fc289094a1ab42974f399f120a1a3bfc6570cc21dfc7254f358ca2195c3674f31859e490416c4d978cae11e432e847b1b2d3cb6226846c9e5303247924cbb99ce109c65d4f2580c60452790c34d08e1390626384c51c813c7637782ea9e2f1244247925700921a0416c4f15a236123a788d2ab2a213c3626886d69e1302a416b4f0782f63c0e12d838a9e0342441c14eff8192045277dc77d0eee47a277bc281050601c47c44ef191a613f2249c4c724be124a777c0d905d53bae04a8279059d175e124824d0601140616c94c91dbd13f627e85d70a013b9ea9785589cf31d8c73c4edf85b20b3c35391ec9db7096ca8b4ed7898a4fca74ac5930b2a0ed2251c5950b260edc7178e948137128c04d84da9da7152c2754ecf80c602b2765c5b10b7e2d22762c3a306ed168634585a09d7f0e9c1d285a89d771dec3ee4eb78b1e1802755c35707013a9639f8df69d3f042ca454e9d9d3a10942168c929d3b344c2108cba9d331e943e04e9584f200aa749c43323f53a3e21083989d1b14d46924e8b93e227d40154e8789b6519c26c44e9893e13a2741c067016114ae295852f093e156273fca930102319a73cce79262539ee217836508d653041c04e798b864ff273ac249070139be29f8ac49cd303e41024e678822102c6644e65801e004408a4e6389c603ec1008e5fa872143a72bc77d094a489a72ac40b03360e648fa8fb49c9f096c1674e4b88f215842d44e45974e1adc5ba40ef81de03c40154e41a5020b621b5c36b034605e271ec58d0b36073a719c1a700e938be127824b076d38ae8be91870ad24252713d17d22fe13c48c14e23a37a46dc27891b8933b137426b868124fd26462ad860b118d26364ce899f005502464c8898d0055023e04780010121387e0d4947e8e730e2c1c0873906ed386620584111545384e2a4942c8c63152c31885910b2a14a42fe82189c1f182ca8e49c184962702497c24b125d22ee15288ba9c1b0f0c8794e0985324552702c60f272d38062df93789b9717a46e54dfd8b5e4b6a472c5af11c91bfe02286fe9bef1814a374d6baa6235aa6fac1a129a1028e2e180a28ffb16fca14455d8c1252520bac55d02e911d623a87fc9b7b18946de4be78d162f9a333c2c10ccd37c635087f28437069410d4ded80e2451a6f4c5cb270110ee0d8945a84af10eca6542418482095a6f3c5ad0c0a51c26e9c1a51ba52fae2e08bea9bc71734ab74de1845a4c726efc613283d122e2e1848a9bbb1eac9644dd586da4c62253c52d0a56129caad4dd3844a4cb26e7c55f254137363008dcb81aa50ba6e4c77b2695371627192329a53150c2808d292911370e0f38218813b088c0d281d303ca02726dec56108f2174c3b785a888a7) (q (ReplayFast.packedGroup 6 0x338ab10d2372c33089c5e65237ac32338c91b9623155148deb0c8ce30b9a48dc29895f0a46f2e44b108ccd17e20764644961522b339a491b9158a503076407285372501588e1188bccac435864b0ecde319c558665f88b910c125864644961d2bb23314ac58aa919b6587ea468543290d58762db85ad19d233843ae8c38ac374a449c05619999a585e9d093d2ac2b039466d56138a86336a734c4151cd158463f28ceaac1f4ad43f18ce8ac1b06f42b780810e7e4b2c66b560b8de613aab04c5cf0da5581e2e7879aac0b1f8467556038b5a18243f387e519d233ac97b84052a6a117ca4753d38fce33a22fecb910c1217f498a8cdd27a618acb00c53519b54f4e0f38cc51722240c482894d107e4c3c6668c71191233ac302c4230e2e1e8c3e743dd86a20f7442493d317e211be114847087bb15a441f846f17e207640cd8dc107ba3314aec8cdb19d65564a53842d191111be1a886050c3251c42378cc4a8e320fc0ef81f718e2336c67584ef28e14f4e0ec93d287bb20fc2ae81d90c0a156c30c8cdb09de13cc46383dd18c5314e2e784dc97b3147c3954bd197a210842118bd897a32f442168c52a8f71a0ca3d41d38b52130c0e943b1849e092c1d855ff83ce1ec421f83f8ab6b190c13a52398d3a1b9419195b4923f49ec92892390c82247a906d161227e0c8483a516f84e6483435c4fc1a2de12cc7e055fd887e4bdaa5cc53f2911251e07294b9128d57ee09181bcabf310442058cc6abef32f419e8ad4a9af535c6444c8381aa04625f4c6b715892f766418bdd17d210245ed4bdd880e103c5ee48099186202404455f5a48e03aa647c625191d49360d3924c9907102c64154cb8cf2465290dc5a92436532aaf9c1a9034a110aaf8c6130c5d23162ad93a9108a23121e9c6d30da21dcc1e955ef8b8a18543ad401380260ddaaf6c29b1f3157ae153829b21cd57a689e828f22113c463d28f10abcf0b2436955e585e218faaf1d1990cfe30e2af0c223275d577e98a85f5277d18de1138636a927174ca5d47b58cca1b443da874f8e9e0db4a49459f8426167a6ecc0331bb24b048f055dd8cea45c2aedc3170e3512ee24d85bf097623143c58749267d5766219800aabaf1d9c9bf55d58b96184cae9cdb10eb2115c3ad45db845a4ad228ac849109a231c46f85830a29137e30f849b0202176c26f4dcd887e50f43ed85a70b323734a1955d18c264dc29fec0730509497e2b185a88eb71efc3ca87970d464e9a0dfc19f078a06fa2bad25f0ae9115e3ad867d0f29114e9fe845308ae4322ae7c34310fe218c7715277a4ee247a3eec76f0fb957363539292921b15842b185f50bee2432ae5c68109294a6627884b1090918de2e686368e8f15a495d92990e8d24461c68910ab9354bc36b55c79a4a35843f28d64ab33565cacc55c58352174491640b9a1a6401c86c80b921751cde39b91e0ab87006400880b0ab83430414690b0ab7f006400880acab7b45f4883828d227556ee39a8360ab2300d4ac8808aab7319bc8f055b7851e4782adac273000e0b82ad9c5ff044156c620c91eeaa3f0ef4a8f55af84565512ad6c101040f068410353f58a9a4fd29a7c231269d4cfe2de933eab57181c2a193daab53018caae55a783c60862ad2c233269d162e2c58e0ea93f23647f781d9293d4a8e30790c31b4e05ec23e92a303e916962a585a49cbf040420a820521f6397a0c2c1710309568eacf8e870ab1568625084da8d171a2ca2b559f8b9e172c2ac559d89ce14baacdca9f067e326aacccd2f1ae61f946bc5597ab2a34c43f08d2cab2b1f8c3f38d749757181430386091755564e124824b059d564613b8240ab1f1ca43eb541b83b2506c6e0558d81a60baa8c9c1d90b6e18248c9558b845e3642ac2cc7d229f31e43f08c7e8db308ac36c50bf85b20b440338288a14742fc851408f8cda12cc047914f0909560e16e926904e156061ef83329eef3cbc3c38f76841307840d0841d0411543e3348697096a1aea87ec12f1f311f7e03180af002204620d7c7df21fa06bc1104d8d8b661834a878d8d28dd24ce14a89329a6f14f469b557d80320a12073c03703e2039aabcc0bb01d155d602e831504e555be03382bd0165431687a910305324392851d0a3214a0abc85450bfa17e0a9415090cea17f431415490beaad31dac1cf538b89c614dc07e851127164d92ab1c6150f4a1eea9acc543290e37d2318c76707864d622f0c93b0ef60bac37b87d68b4b0444318822b0bd217b429485a50431176e2f085db023a08224a8c207040a161c2c485df0bc214544a887ceaab71ec43eb5539805e19a427b84b3090954ce1f5872ca98f0484a638d2ca6b718543ab931e813b4d6c0f1809caa5705fca9a548f82fe47ba2ecc7e51ae115f610382050b021762289c84d291e237c2be8512a983007401181148c6308ac3184e0d8b7638326e5c5fd1b954ade2d6952a9ddf16b4a6043718eee0dc2707c5af1c1d1be637c8eee910b0e8c1f58885256e0baa88fc60d223d017e1e2805e89bf14cc26f52d78b664b5a909c245242534de2a28d36aa4f1b0c3c955238b8a1d5c999538f8b224e3aa8ecabd0fca2b5aa8bc6ad1f05536629e94a5a9b252929d8c0fb27621442a6cc53d29b154363568728a9f32f7c16c54ed8d861e6a324c6490e89250e1e08942a9cf2f7c1a782d8a9c7) (ReplayFast.packedGroup 6 0x2bc243c01901e51146006923716362e4430485b927ca2414360946f19c22aa42e18615262658ac988400d972248dc58d8aa90e7e00345f8819b03b2121c228808119ae2084671860927ca240c4828fef107e0804091807b03ee33840bd85c30c2a4c4a410caa9246e2c6c228808119ae01dc243800d17e21cfc66d8b9103b248dc58d80e509c233840bf85b3129201ec23e883d2132527c66e44e19722039430781d9246e2c6c0cd8da7218611f40bd9437076621244218dc30402235c66e80f509f613848ff4451890e2e440068bf103b248dc58d819b0e7e2aa44108ce119b6183c07284511b4e430c23e817b286e0ecc42488c9106a210c6e18201037a235c66e80f50b7a13ec6fe8cd709c247f2228caa91722336c072860f090e00345f881d9246e2c6c0cd8ce304724f947e58903120a243c7f7883f104e4eac0fd9573080a114419b8469199920865c881d9246e2c6c0cd817f0b6606f441a883f1fd9121e5c8800d17e2076491b8b1b03361cfc5548487104233840bf85b3037a20cc41a8fef107e0804093807a90432aa42988671ac264fbc67144879722076491b8b1b033604c40958201109220fc03d8ce12c264644671407b8c1a05fc0fb400d955248dc58d807b001a01dc040807f188e335c298848727ee338a243ccd70a6251b424f848719d21f9c3f08ccd18e233aa243c6cd18a5003603d853115520034666961319c6184c1168634843b173c9c041dd8ede4b2a006c07b0a6248dc58d800d19c216cc5c8817f0c1a087407a8aa913e627bc0ee8cc5261e4e8c420884307964c94473882519d206f49cc8ddf0332067433b8ce30a8a037c231813683bb01ec554811303b7584c67141138e7e4c8203dcaa9043a0034670811319c601ec0ed8ccd0e7e07749908cc483bb184c5c89237163627c44fa93a307960f1c6748c470b961e54364875a83b703d439f8de119d61874309931f198a076cb13813883b748dc58d85b3172205fc3069471104101ee0898ce3155248dc58d808119ae1724b128aa9246e2c6c0408cd700f201dc0898ce3001a33842d98b9102fe183410e80f50e7e27cc4f7807b03b6207c410882311b21b04992939903ba11f433b85870332426406f8cdd280a07da03dd2371636020466b807900f601dc2d98b9102fe183439f89f313de20f442088d9264a239c0ee93990b0e066424341db843a03d40ed448788fa19dc84c8cdd0a1e138c27294fa83b72aa40ed8b9083bb48dc58d807f188e020466b8b9102fe301c9e58ce88227336c5c8923716362aa4006920b19c1003610e80f51552044c6718c892c2600320edd4d72c2a04ea006d237163616e42b3873f172227cc4f793e5120a243c4138cdb01ca04ec09c833b00f6020403c8c471e0e234c41f8609128e50dc1d98671090e076c0ee800c8227087439f85c10c22430c92d81132c4b162c66641138abe189c5c889f113ea0ff466281e723f21eac385860101aa13ac0899354a4b71cfc861817b0c22170410e80f517222aa4b1681f510862094a9e8ccd29ae04ec298862e8b1708b499d421d8e7e2aa410e858b24b633a4b128cc50c224c7ab12cda72186014c30885c1172254f466683fd0fc633acab1862f295614c466d854701ca58369518cdcaa7b08b4a09525b9b4e430c02986110b8258d43175191a18605ec7f6c3b319b537f691b8b1b0932127c66b85bd1fd9370e42188d71722336c3ddc60f01ca46422c5c21d0c2608746708dc3199a1cfc55487bb19d2172c91b8b1b172205fc31785310b160f1c3ca8c470d6a1b3466b80811bfa336a2c5c5cb172248dc58d817f24b633aca9e8cd70102162c66d553d8b9618bc5c892371636151c66d8cdd09c653fc9b88cc4a9ff1874306855b03be4ea43d194fea4b748dc58d8b910ede50fc3c98cc52746020403f8cd70d9a311a3ddc21d19c2370c6669237163616cc5c8817f0c1a1cfc55483cb264233140ef93a907fa4e8c3f1884100ee020467588e719ae1e949cc85c90f7611f43178cdb0dfa4264298953d24b5370e39f822d0c264cec2ca87bf0bfe086210ecaa919c6087467096431552338cb099625198a2e4491b8b1b02fe18242dc862b120e4c9448286c1199a08fc6e181970b4e4cf460383c719d258346235643ac263384b128cc5172248dc58d817f1bce11f430485b90c56241c992873f086250cc0cb933d037a01dc040807f19ae311c95f963f8f0e33a2b12cb91246e2c6c0bf86090b7218ac482883f0c324ea4a388ccc843b338c5549613043a3334b1f8cc519b62e4491b8b1b0c1216e43158905107e077c1d9817b18e248acb12563f843a333467184312866169cb1f56418c2a1802b1fd2bd2c7b33ac3f0935b19d108766718aa92c262e4491b8b1b0c1216e43158905107e113c11f963d198a079c10e843f2c2158f65c881df07fa381466d56359dae1e52b0ec231256948deb0e923719d627c44fa87e32c6958c6b189388ac771db4b1cd1e91b6158de03b9218813b174c04e561d999a5874b0bc9f113ea585cb1acce92c67174c9c296319b621dc43b691e8ac5f02840e8562dac4e2aa2b14c0f92c5158ae23e817b286d58a62168204a8e31b045c8947127315896b128ceaac4f58545c856258fc233a2b11c5a72709585eb029237a46e585c6388cccac4347a431f54938ede524ab0bd6212c2e))) (q (ReplayFast.packedGroup 6 0x18aa47bc33d0e2e4e2a474c53929112396254848f1a4d233602c84b30116555435f48bf89e6445a427cc9b196e1f9c3f28cbd290632fa422c68128ad207634b829d00ba0c848b74031837200c4046481b8d3a1424082871b11fa2072404c059006a19cc258929902562022044c1b701111fb61eb83768e8300fc95d471585864cda345c4a90d151af633c84b30556532c42c885d252e23ec3a286430d791c4e02494aa8dc31e1c3c290ce8d33246c43743f5814a0fd2338c5cf0ee652ea323c06d023110ee21d85ff10d517f621d85ff2899153611f823d034a50ca287c411077a4c22246c60d02fe102c1fe91ee88df102c1df884f28d105d62398677090a22e445f92970e8a191c39a81750fd90ad613582b482071e9c24640c182fe4e62006d23716362e44006817b02fe3384a148ce3245633a496487a52c0900360068b910182338c3098103199a08d40ed93f52676504c31a8ce919ae16ac67085310a96336c3068cdd1c1e11fc271849b11c623a447288d9119a235c35b850f27e6482462380f500ee03741a98166820703046718613001a48dc58d8b91020633ac9fa8cd708de2fc41159421282610fc6708cdb198a383c90893a888df11bc20a8c8888df2e440ec9237163603046718613001a040c67593f519ae16f49508ce908d31d646f44103972248dc58d80c119c600340818bf10336076420c82031092212c41f86c1264a301c6748ddf0a9a335c66d860f1c1e4c3c6e141038182338c006822b2c1d03060818ccd018233843f28ceb0fce3fe4674410381823384081846908de33ac2c4c7a5259111be00683510f8e11bc2264469aae20032081c0c119c218544fa89f1212e58f2060d237163616e45c88609018220d4992883f0d82241c9cc93e502062fc46e084f319b5040e0608835107e11a40818ccc87bb57942f541039722182491b8b1b0b72030441a86c127324adc1ee800c818348dc58d800d01822104081819b17e211a40ce8ccc88d32e44304930f0fce1f946628ce92bfa33aa081d23716362e44060890727ca040cb008cdc82070304483810319ae52e466d4103a46e2c6c5c8933d018200340818bf1033a333460383c719d25064623419d84523642081d23716362e44425800d03b2080cb0184052ae23332060d237163616e45c88609001a239c95b939908fa030466e8103267a06f403b846919ae127c2a484d70b9e58fa081c10308d2335a081c00d246e2c6c0cd8bf1022216240cb85b90a9248042fe8221043208a466687e519d61f54aef85cf27a503065c88609246e2c6c2ad8619001a1a640608ceb020633340ce81970b12066c5f88229265a322466281df0f46254c302419d8ce2335c47392b71722182491b8b1b0b724e6423e873f267a06f403b963f13e227d42e791290f2e1b0cb1d4103ac2203063388cd711ce4adc5c88609246e2c6c2dc93990dc2241441f890311b21a6433b8cdb0a6a120c38993270b0e06640ce946b0a1e030408147138e7e1e1c10e8ce88dc32e4491b8b1b2c024f9234cc4e319b519c647384699c1e336a060c0bb018201ea081c70f0ab62e443048619001a048491b8b1b13e627bc3fa881b08d219c447b87330e8223bc67481d92906040c38b8cea8ce3182430c86e10e2623bc0ec810288d316e430c87150d32040c0cd882888a31dbca1e41db846a4892051c22908d1003655480a30a6219c40518aa919c2076c91b8b1b0b6600345c8860d02fe15bc475884515524b945f880a30a62377c309845119d218bc66687e30b264ea4675943f19891386306946e88a3184c051853109c1028e0518ce915522e4466d8451001a48dc58d8c531ee233842d9911f03be57446624f7188a2028c6748dfd8b9618449f7875d26264c440c9963498a7172c91b8b1b172205ec0bf8ce10c224bb2051caa9172248dc58d8c530102335c051817b02fe1f1467040a3a46e2c6c2df8aa91722336c07280a3199a11440068dfd07fa33143098ddd28c2338437e911f0bbe50526fecaa9246e2c6c629808119ae16fc5c88cdb01ca183c228800d03ea2104473946f19c24fbc2a387632c19314e0518ccd246e2c6c1e585bf1722336c3078451001a314c0dd8835107e1b04987946f1b8733146ee8ce098a748dc58d8b9102f605fca148ce08ae31d8c6d344e1801a2aa491b8b1b17224fbc31a8ce1045a4b945f840a39722028c66281df08a2003491b8b1b1552336c1008ce109c220f47f7953d17e23a3c64444e19722077c5f583b2840305fc2d9911e81472e445549237163600346298bf125ca33840ec819b08a2336c0518cd70b7a02045f5920e8147314c5f88aa919b62e4491b8b1b001a4b9467084510c22170405182011ee23372100c0e5293e207c89240a398a62fc41008dc3246e2c6c554807f188e01dc66d8b91001a4b94670845109c203940ec83b3107a527c66e85471f56426424f80a301e615c48014dc3a46e2c6c5548c5317e22e4400692e519c211445f5c17b285108065548b9119b603943079237163600349728ce103b2066c22880f504022124426883f11a620941d9813902f606e45f5847d2ace4824978902498a711444a3c22d265a16542c5445199b6003491b8b1b1722338c30485b927ca2414360946f19c21d8c5548b9101ca338c00692371636114466b8559010240dc7fd88218086) (q (ReplayFast.packedGroup 6 0x26e44b393a1083e01e410481a1148a14e4a47441f883a107c4dd49778122286a4b3c07919be585c4f64965a90e529a29cc53918c5257e03c8a448bc71e943b7865d0cae563a104c1e103be262a03cc091146a01e44af82092c3a2592104c209139226b2104c621195a27941eb861b08ee07fc0f080fb041221448968613132e15ec50a879f0ab618342f184e31425257e6f180798b96024403c8a1b28da257c2c589b292bf28d403c80911436259c4bb84e3002e51b401481950c420f5c30d80250ab6182c95a822d046a262c079895f03be05fc29b80e50766400c41e862d11de1e7c2bd49778b96162c4bb496780f2024450d85cb0b1626ba474c22b256901e60488a3500f2286c95a861308ee44b40f081ff0c420f5c11a857b0f3e1e944748967131a2b4430784e492cf138c0f0861b0c162644272884928b225ca474c4e303c2186c4c0895d131226444248d7e89cb066c7bc407981224ad403c840b942608d44b340799bbe14c43098477225a07840ff86210f020f5c51a861b002e00a4012801f12fe28a40cd855b0b6652d42bd899b1092212c3cf860d25ca05fc3609325118e030490f81bd09ca00d403c409191d2102c2e58a2301224e1c4bc40919446102c31089f9137228d423b80170052009400f8cad225a587404889e912c20ff4306928113cd288e51a88e913f226e42058a2314622694a47961d07fa1834940897094470e342e5862103c2186c23b8fdb225a1dbc4c0898928d21e8c4248f6712fd102e2058a4493f3102c4748987139229121fac22307e9272611392b48817272451183d70816174c227856108f21f944dd876f191e478a205c9c91446102c0f087e50a7227e497694ca93f3318c0cb81a11b7a27e229cca350a6214e429e8a2714b225c2976c4790ac2174c647876f089e0f5c8f14a2391d2261a4e4c7e514aa23a44c389b5834a36f2474c9b51392189c47481970b02067c97694cd13da4fb4a2d85cf146e288c306944b0ad953364da88e9033e1f9452a93c1001923a6474948f88ee44b451d48e9946a26d44e489ef071a4fb42e792ed275220fc4828a4511d2289a976c9a10fca523c4d449c98b964fb4a3689c9147627be4d29471001927262e593ed033e00324dac9b508ee44b451d848d1349254e29a8952936b28d44e4847713761e94896862513660f5c4c5857b2752184c41f89b5135e24144f749c993722724a3689a525da28ea4e4c7e513424bb4a5843898712096c4e454cb88ee44b451e54b188ee44b451b498d88ee005c0148025003e44b44c6548f802e00a4012801f012251fe22092f6a8e30ef488f546d88ee1d746d354558f565152a2dc5c50ee6392a2bcc5c50eba15e2a2ac62703ce5332a26cde128931e942bd457188ee15c2a0ac0290cc20ddc00b87591b623c041c28195044a501617d8470a7ef08a499853f383b25564a5453ed8ee64f4e31381b11c954f2e0ec9565294d4ec62fb85f10b514d462f285e72a5948fe36e86750e0248fc8ca4d958bda365238fc7ab26a11c7638e86410e3d4e8ea9487c0a733102c68b5057882a32fa829d0570f16414a9a8d3510f8146368bb8787231945e63c5917890371b7440d4c7588d611c40a48a8984263c922e3c133069505d62188439033a171c1168225151232da03cc07902e92a2665f8b0f153e32545c385b903be2a244ed89dd1b621d6422b95ef196205fca848ca48b8f4e6421c8c750b8e32da63acc75197a1d5c89689dd13b6446caf74c75a732067421c8cb7153e32c42e38cbd170e3294aab817b02fe31d45875399a8ca32849d19399033a2a7c6f18b0f194a25245c353a3a82632c29ccc43119293e567c98f9507be3e624a4c1df0b7a11fc072817f12914e3605493368b8f1f8465f41cf8b8e06440e7491784861a7448b53599f4e0a5c8735337859e541c16c43f5834a0fd2998c43108d94cb621f9420a627039488e530b8eae1efa984c7a52891398e147917682071d4c081464989c2030433b8648919f234427f48c98c264d3a3e4c17f0c1a16ec3e4938d0f161e140dd92d128dd1f2646488cf0d821d249f645838c1e076430e84e30a6e398ca5a93b10b0621243e488c6a5e316f499852ed8c1a05fc20c95b108be33aa95dc41519d53aee2208ebaa49323b44719248a56f09ec39452a18c1e03940ec91a123c94a2e675845f17e14a163748728a4b7084c08d5237877a4e4a908c1d90aba493c101520f89a21562904c55902f6134490c51ff8f0e49228fec2c503dd42de21a846ca14342dc15490a09287067c4a15191878a4e4a8b7c60726b144a630481d9290e4dd2892c3bd224912de25b88dca24b067c88fd3a9222f4c2c99e4f0986a63c2284bc22f28fd40de1e28ceaa04b1d8cab14fdb803e00a40da8e4a9f0b3f6c7dd83291f093fee89b82a522413fceaf58fb29fdb109cad64fcb8ede1f74a6a87d89f57119494291ea9ee3448c82e83212299370e35585250e51349e0cf933e99d707642d9952a99d316e4670c19f29c5224e449928b0411337614182e50ef24faa2bdc025005207b4a6640138ec618543e2857b28b652ac009838899b71cfc9824cd788fe3fca629c5432961311e11a9454980f01fc0f091f697e31834a474b918c1e4a02554c1d92a6927ce39f93928977186c29d8081097527c6185846493df14d49f249538c0e) (ReplayFast.packedGroup 6 0x76e2d8855b0c36126c92441178c2618d4af885cd046d00a64d781170052086caec81db1489086e01481171b6a2912014c029135e045c1c4821b0c26286c99d8de3263e504c39f92e3138d0e26014865d0cae4a2439480798b264faa014c9af071224ec4fa89a500f2045c1df8029135e0e242bc89c903ae47947f788af082228d42b884650ece06844258891073e00a40ff8a350cba009432b801f023e27743948101062e41e22b8c9c903ae479442688250c2624ec23093050e7e37744e38a3113ba4d3c080936512e10e2603c821b8e5e045a03cc0791435076e3f38a1a80f3045c03c87e1135e576452a4079935e1eac0148a450c26378c11a87bf0ae2261c4d289710e7e4b9451d402980f228240ed821b0efe26e408b87cb142e095c4d089830796153451b817f002e00a40ca85bf13da273c3b3819f037e1cfc419888d13b2103c1cf839b04d60d5c1c447cb822e076c10d877f130626e42a689a1146e05fc12b89ed078a067c0f387ab08620fdc1ab8c7114921d942df81bf106622341cd842913b11dfe4dd89b88e4b0f149ca45e38b4e50fa10dc9b90c4e045c3c081a50436178c39285cd275a1dfa392c5e31372086c6e981db022e25e450b45e39372086c0d28025003e10fcaf081192865086e4dc81db00f228042e68227251201e4506811704361f8c4fd421b8c4e17341138781043617b4ad241db83b626e22a6c61528a9141e2a68506881701dc09c41db822e1e0403c8a3508ee11e4012801f0fce076c4fd8a1f03ce1eaca2a843f287e1f6c50986150b26169c387853523ce088408c81490e4a054426b41db822e1f8403c81db18e228320edc1170fc2374c63889a913124fdca2a8a3312e618549058a3c822f045c03c81db12d226aa0edc9b303b6102c2f18a208817076c4b1899114a24b344d492b51bc6184c98f94cb046a262439f92e512e5076e4c8861303b626cc50d41db94a2264451a81db2b4a51b42058ad11302066c4cf85831455102e4d2899114a248944b189b3146a25ec20581db2b4a25740bf85b3033618340ec855b0c36138c4bf88492952529c4b093f10e7e51bc47187cb11dd25fe36094dd0add25ee306899114a256942e5862f0a62258c51a897b09c6527c07288d109fe1bf4a30497b92fe53749724963936629444c88621022e01e451a89fb132607646f1897b28da27fc306861303b615ec4b1879f09ca27f24d9ca51132254044d949c98c4211ec2b086131b0526ce00b8029004a007c4d98e8a8bc7178c52849b583b208124d9c99114a201e44d995d113a926ce00f86570512009408b811f0822113c51a8661005204044b483770886419c826839120d925a64c895d114a1144e215876b14f252a208bc11714a228d428989b3139225a44f28983136a29244d08a2d11ee27624f2c1170a2627244d9844f14a206dc11f89a1036e25a400b8029004a52c42b3817f032a28b40799000939301e450489bb8c2651524d9ca511322172c2c58a1a8a27294428992b51323045c5224513822e08ac522411794a2144c08b89af2bfa295208bc0791412045c28987e527ee286a289ca3114a2178c51a89b914aa14d428989dc92a3029c90c4725941e28549549475291114362da92a911b2143208bca5112a21c943148555003e009408b8a3512e218a44dc8a31047a2642392c079141218a42aa801f004a045c51a89710cba195c9668725136603ec4dc49b38a7a41fc4dc89b314a925465288025003e26bc0f389510862046411085952c45254650d8a5112a21f9452a4951abfa26ba289c1010e2e10b42898950936714f43e694a5291d26be03c8a08932f1014a5347c982fe547a104c19b03b2538203cc07914a2082451a89970f9126b6304935692ef18944bb49978b6e1f844d28a5518e24d1c4dc89dd001a44a429a8a308f93082403c8a35148a378c4c389a507ae11dc00b80290ae2184c4cb8195147629546c689b9045a18d4a2985311e6a289c0bf9087211212cc3e449978c261884a26497798e2512210dc9770872086a4c8c537207925de975897692f31f8c524441f844606949a4420992f2082450d8079132216ec4d2856108f2172420f8997130e323c3974997891a1f8c4dc8a550ef64f4a20fc00d0fc6295420f8987033e27ba4c8ca3b0412170c4c6c4770c2a4ffa4c5c5d1191d25e603c8a508413082403c895f943616ee52885798fce2912104c0791436257c1eb8a2714a208244d285bb130e15c451d85791461257e03c895f143525de0d2877e92cf0ef499f495f94a21cbe3f18a548af3183c23f856c8a7316fc1e68c06883f0f5c104c6250c261e949b3857a8123110443581b12b6501e62f18a3112be28d403c82090122107c30384e30a7a1e8c30d898727b62414a47899103be269220fc989149214f44d481df27ca241441f8539076628ca048c091083e295229cc47702f605fc2bc8a3c883f25dc7fc93470412005c014819507ae00a433083770eb20e12048c091083e286a286c90312a5107e4ee89710f8e195c32e872f07ae00941758a350e2e108c00f819d023e143420f853920fa4164233907920c60f7c18590690746414229cc1011371143632e802505d6195c00f8289089a41f48a4832122d9107e38b865d07ae0094175903f0a1a0d44863420992ee08244b3838d07ae11dc89694148413)))) (q (q (ReplayFast.packedGroup 6 0x22a1aec78b08c60f5202ec2c103dd00f61ae828f0abe00f442d880700ba19ec33a86790cde3b547708ee91dba2de48958dc71b2600e402d86bb0116021c25481b917ce3872186c1911ca509be109904080bb00f402e83911d8e158c1c6856506ee3b341eb8859114e28da02ececd1ca60c346e3803d10b2226c429927b06ba0a3c22f83cf036e285c70e8e750372364c0aa8a3d1be601749ef826f1dba0c547618467059a0d52186ce53061a09442488565071601142af8a3289230944147830d1d9a1244763837d1c3a07c422f873a892309a42fc85f70abe15942cc859b06ae0edc1fd84911c3a011431cc1950392394a248c56502f61ce2186c03d061a3b54020885b100e204c1ae828f1b26016c35d808b1ca6364c2588ed90d76037402082510abe0c040b2819115a237cc23f9578861b216c40386391b8e27942af8491061a364c263c4c728450c3601c835d051e157c2b2805b0d760c340438e1d036e065235dc1230d7527961ae828f0092014c6c98e1d00b606e418689e50d7704bc6f98e5303223b0a248c6391b8e00e41478ed9092201240298d931c3a016c098830c89233b646e3885d11f6216c403855f13fe3b7434b86bb095212424ffc55f2256572c6c984a900b627fa31cc85d11f6216c403828f0abe013c31c8edd2256572c6c984a90066016c046897f92fe06dc524ca171c3918e62af804f0d2e1aec35c84a90f125244774403d807a0a3c2af8a4886bb0a3c2af835d10c2215431c8a498cf619d476a8ee116f2475c6e3463986ba218442a803dab6e00b4019803d1b2638741afca351ca50d767688393051e157c1ae87bd10a60d7c9ef82751dba18e4adb804100663b548958d9286bf0a3c2af800100b656dcadc8d930cf63b748958ed486bb3b3476883930b32166c13483b9051e17e42fb85630aca0fe41bb8ec707b20d741af80092b6928f602185610aca03249b14a3788be100251ac55f0aca28ce0e48194944756e442e88fb1b55285e2af85652779285671881b91b49206e71681b91b411f462c68eb6861b0a4401981b9061a56da38dc127103518b634e8ee310ca1c6a2cfc26707051476325864d0e4d14662a28d3284bf3ddc3c58f3a838b007c01281148323084c2338a33142a1eac519821308ce288c0c8814f046e167c11e8355038a112c1d785990c5a14643118601138a025c16a82fb0f81071610984670b3e188c28e814f047a18b42cc82370b9a14642d38a1706aa4d340c881c50fa2271400e801f00da025c16a82fb04be1bec9a04a338426053c511934d08ce28cc225955b088528ce10984670322053c11b859f144608f41aa85cd0c5a14749a686230352513c9d88e2f1c9616a450f856323d25182516c5af268928ae423948c9453174405592de9447084c233814f1441148631185970a4218022bec5430afa04ea510c1170479283e00d8021022911262fd8f7a838b481c28c862e8323119c0a78355059a167c1098237047a17340c881d10b3601ac4e2811501aa28820c8c44908ce053c109859f0322034c06880d5144217dc51187068323119c0a78213046e07142248f8d0322283c2cc8a232672112a507c213029e0454037844908ce08dc11e85cd06aa0b34732859f0c4616a4a968a0f145217a431680f30a4e26743ea8f83244128a65078e65145109de019825304ee0232514c62f0c4614642a383f101e64882511c5f70b32179c233814f042608dc11e85cd14521f5a224c467029e084c11b823d0b9a0d5416482cd1f1a167c22184492be64ecc3bd83b706fa37a451185e70bee3dec514d34d0c5d288e3bd8623191e4efca96806f1ed2045406480d3060d288611e86230c2618043d587a50891287e2218f7b0891285e1f885a9142b47cc2214a13848225cc8e24a0d8dca0c8c5064a0f8ee61dbc2254a0d9c0e49a417043f187e236224ffc1310115206e02e881a92f30b044bc481b865e02ec40d49fd82ee06524fdcad3067a32da4fcc1e7297d27d6a56948293df1bf474c47ed87a210041c687ec8c8f03240a3851f0c8d27a60e48487281d023e01a808e92f701044bd49e5805e2f3a0dfc5bf037d27660698a8892ef57644bb49d58c0e314a060c5b30181273e339929893931dbcaf149c7828e559a4ddc1411e5113862d984e08e8319dc3a04991808e55ba4c1c47b13211ece3d989829367365c01449af9b3600a24d5c5f51b95036606c919a8a0353e428049a9876249b206fc47301bd26863038d28933f390478b49938dbe484a4c8d4df005126262dc937a93071ddca0f49818ee21a9c8cc49658c1225922bec81f104a3fbc484857c86e31ecc1b8492b88b624aa4bfc1b9011925ee33d94af048125e60338c6890db150438142df8dca0c4443682de92e719d48f040c3861e030c049496992d254ecaee4969807213d409380e892c7440c14f90e48e8f19dc3a3496192c2258c7d782af055a3eda4b1c9611f624484158913692c325844b1829705323f624b1c9611f8a0a7c8bb4961852a0a7414d8fcc92bb25844ae90c5052a0a7487c496192c23fec15082a9224d258687290e1055e43b24aec28d0526398a3e5d56b16991dfe33a91948e5f1cbc85c831121551cbe18b830b2179193e3c48c7c8af342c4860831721b515c632793c48713174c112947281c71834071818303ed086e08084150409) (q (ReplayFast.packedGroup 6 0x22e44619251102a0e3c07581f11ea10d7639f803b1de607c41ae95f509110d762cc858d09e60d7477e42438492031418682fb059619dc239803d017a091412184f306be3c147798e211dfa1b941bc84d11dda4bfc1ef87350d2249d4171435f85961cfc01e80bd048a0d7c372838f10de0f447168f4506f2134478792ff0e6a1a4448943d1807a02f41c78871114e21bc44c82cb008e158c2b283d106f238a471c845d09a23c3497f87810d4e386c14a87ec87a300f405e81ef071e21bc43188750dca0c4412283d10c861cd47858ea11e32117414a84d11cb609cc090805701610f4648989170d223ac426892fe86bf092418682cb0b3216347b6835d8f2e3c32121c249018a0c3417d82cb008e19dc01d803d017a090c1ae835e871f0c446a0435f807602f47218e2106221b94170886f10e64914409848501d212a409081250162018c6f2435d8492031418682fb059619dc01d803d017a17e42fb837907f633f41ef8eed1e3e0c4437282e110de21cc9228813090a03a42548121016a072472c424384920c3417d867708e61a0c1228e2d1de63d441bc83110dca3c3c170873510de491448984850d2212a436940c58e7e19e2047c4f7011d00f62fb85e70f82031401e82ff1ced03161ae80c504863b0c764838f06be0a540f78e9a86bf03142af838f22563b54764835d1b8e3b3401e8e770b32166c1af8e1d03e22dc42b48ee906f60f44763435f807a39dc062804706bd0f468fe8e9b076e300a1c7c03d1cee0314023855f0aca18e41218ec31d923b74157835d1b8e3b342cc858d1c3a07c43cd878b16ed0d7601e825b1ced031601e8e7704b6371c6c9802f04863b0c097835d089e00f473b855f0aca16642c6830504ca3b2415686bd06fe0de47748ec7018a3b743cc87891ca62a541178194818b090c76182ad007a39dc13382490d761e041868ee5071e3a6c35382431d860ab435d87810e6a1b4c254873b1006225404583d100ae0e34062473b8f7a256c045880711060d2a35ecd9304863b0c76482ad1d9a371c01e8e770b36163470e81d103e206e4967438f84863b0c1c7927b06810e3e02d82431d860ab401e8e771006225404383d103720e441c78e1c8d77090c7618df124ca3b9474d8341062e1fba1ecc1491d9d0d767668dc706ba38740f882431d863b2422e8ba286bb00f473b85f706fe179c3df4243807a39dc17d85f70bce1f0c76482431b2600f473b82f91b8e00bc766859b0b1a0dfc70e81d103e206e4967837b05360acc7638e9b1dba06147c6882f1be62044091835c871f0de476342438486018c01e8e77008e0b1c0a580ad0d7a38f40c88ed11c3a092451e8dc71d9217e42fb85990b363b341fc81f10d760dec76383b5071e0f645c646bb807a1aec73b46bd807a39dc1218063058e052c37f8e52848700f473b824306fe1aee2fb85e705f61f0a121cdf31d9200f473b8047058e09242fc85f50ac2157c2b285990b36387417c82fb1b8e036c7668ee1017600dc0f8802b00ae019c74d82430cf20dec1db8ec7072205c45b4898f0fea0a744078edd01d644ac27b8ed48cf317dc2f387c2879f1a5caba435d8176039a1a0c317280d0c3635086ba84ef1f845cf403d9d92094401e8e9b04963b3413b8ec308ba0a8418686a706ba216442a889b10fa19e41a083cf1be60c7477283030d77158c2b0867d29850f3e3538ecd1d8611749209293071a0b141e78d93036e06e470e8a17060119e676186bb1be601b4766845d0cf11aee0908125025204b46e38d931db2010c03382c5035919e6353828505120b141c68d93079e04bc0db81b91492371a1aec2771d860a84129825506ba19d4770430d84ee0944181830d1ca50d762af804100723b545bc8dc6861b0c346c9855f06ba012454c435d861a364c13b8edd04a23b54180803d1d36019c13b8ec3054219bc12a88591136010c0aa8a351c3a19e425480af036e0d7233cc2771d860a84337825510b6230401e8e9b0496158c2b088bb0e823b9477486ad29890c3676e82771d8609442af807705b219e418084b316f23b5213bc03d1d36092c2b18561061a3b9435689791b2609dc37486650cfa1a143438edd1dd23b543c486bc84ef1cec227803d1d360c3477289791b260a9c019825104a6216444d830704ee0b0c35d850a84ef094401e8e9b061a3b944bc8d9300660a9c39d8ecd04a60c1c42c9297114e226c22785630aca3b7413b8ed513623ba43c48ef90fda3b1a4d8c55f0b4109de01e8e9b061a3b944bc8d9300660a9c129885b100e230477084b32a72273c6e38ed90c8e37cc02c82768e773b3422f873a92ff1684ad1473b807a3a6c1868ee512f2364c356824b0ac615842cb85990b1a1cec37486650cfa1a143438edd1dd21e6476a84db0f1212cc690427792fe09da39dc5f70bce1f0235dc38d079e06dc0dc8a48861b0c3435d870f007a3a6c2fb85990b1a1f5c39d87110d4e3b743cd82a90f16320239dc70f0bee16643eb8d93054e31fa35dc03d1d360a2c16082c31b263b74019866f0d26288a186c6bb0e763b3401e8e9b08be0c344d886a705861c446c982a7186a1c5c62c49b18b32163476e879b0f1626c464e430d8e1e17d42cb830d0a5d1cee3e68ed108ce394a35dc7cd1da119e601982a104a6216c403803d1d3622ec2488ee523b237ca248c0590252) (ReplayFast.packedGroup 6 0x158c2b0825b04ce0c14374830d0cca2dd479786ad05323a8a121c25105b903ae01c80371c2d01262af85970b1a0122073c2af1d01012654c848f00921372044c3a3280101460048051017a0b6c19b80dd0ac615847128f0f01d63c6409980e71026220c04486e90602099c1248665061a1ab478d8ea106160a641a240eb80a238940048f0f127a3c4c0f88037017a0b6c19b80dd01d6039c407830505b60cdc1218f1b061a09241804243a47a090c9798e7c84871ba42b1856104921a2412d86650d5a3a84185829916cd03ae09081251bf23964109934c818b157c9294009818a014405e80091e3e3c3c7508311071e494443d8f0b08ba0a541a1400985ba031405e82db0abe0dec12d826501d600247148f371d463cec1c7886f10e6218c409834101ce367409983d10e81002606282dd01d6096c0048e431d7a07c4185829516cd002606282dd01d611741bd80bd05b6157c188838f24a221ec12182711d823ad400487c284e3031416e80eb08ba0c4405e838f24a221ec121886f10c6099412d82db0ac6159434e8295068209c41ec9589071a0484099805706ee0f5c4a78e3b06ba06b471c40eb86f602f416d855f1d4e3d447aa8f23052a03ac5068f491b4200248958f4085bb0b6c19b80dd0601031602880c51e1e0b7417180bd1ea23c8c742838f258a18e2171c37b1ea90b7606282db0abe0b741718f4900120f6e9298f4085c71cfc1c542dd817a03ae3358f511e460e3c34c86930c85031602880c508ba38a4785845d1e6e117405e82db066e03742af838f10e6204c0738133025e0c041bd92531b3a3cec79582bd008e0f42062c051017a03ac35380c51c8638ec188838f24a221ec1218e28818b02f449e82dd07ae0b8c188838f018a494478d887b04863c2a171c5630aca1d2a16ec1f1006e02f416d85f90bee0ffc16e894f114a228445483fb06ca0c44187923d24a2204c70882e301ce327c31d812f04b236dc15e8e9681d717e402882db0bee03ac1ed83d707f60d944a78311061e0a240368e1087b724f42b1856507b60c443a5cf1f1d8a3d821edc0bd05b60cdc06e80c51e3e0e3c439881301ce04bc6cc83610601031649e80bd05b6158c2af856506ee0e8c7938f61071e21bc4399251247a204c43d863901ce090c744812f1eb60dec6d292531eca03147ab40eb80a202f42b185651c4a390c188838f24a221ec3a5837701d60e8c1ed8e308e970144712836505120a0c036828b126e3792075c0bd1c860e3c928887b10de48f418880511c4a0b6c2af8e290c72090c70b8e3b06f60afc72380eb001244ac71a4051817a0b6c2fc85f706ae01441ef83fb05ba38a41c0845d0fda390c188838f10de4944431887b0e96090c70d8e3b0d4e0afc1b080ea8fdb01441ef85f901ba17dc16d835707f60b747148e75070a02f419b87ed0d221a843568e3b1c360abc18583912b051fb612283048c8b099c32242dd817a0b6c19b80dd03e20c0412d8b6b05ba0cec19c80e713ae0ffa16ec0bd05ba253c439833f137d014602882511d5509162b1856129890146742835705b60cdc06e85630ac209241228051070a3d4434686ad0c8b1994374830486c30af438842df842608ea028c05106163a9a028cf23048a3a9c16f82db00a10b7e1c882490ac615843448f510dd2199434882df10c2221c933914b0c8a0d840b88e2c848b3c8c05e8311071e21bc43182450e963a9a3e1d2531d591d2e14a83910d3a09c216fc295072209c2122c0bd071e21cc387825b04ce099412286a705bd091612480bd05b609142af890d153238b47a0803702e211cc3fd805705091d069298f2a8e771b941c7869310ea23f438c46bd8bee43ca35dc2991d21190e15787890d7118e601c82a104a50b7e18880bd071e494443d84631e92090e157834281d711742cd858d03a203ac6db8d850622253a075c12f055a2bfc16f81b91c85002619b800901130374182405181ba0cdc182400984b60924186803d018a19dc01d8473017a1a0c122855f0aca03ac1218d9d1c523c8c79b812f00a20de4372838f1e1621bc1ef87351112201448983630d22002436984a901120652121c0c5007a092418680eb017a090c1ae812f0c720de47168e4308ba0f6231cc0c504920c3401e80eb04860d740978677007611cc05e85f90bee0fec31c845d1ea23c3c1c78a0d0e6a21bc7538889100a1a9c4ad92ff0952022a31cc6830492158c2b085990b360f647a88f1f07be1cd431c86db0cca1a9c1db8ebd0722310231cc3d9048a0b8c72d8e7110de0c2c70889131d7a1a4494943d9862255fa1aec03d0bf217dc6db8d851b420c441bc83fb1b320f7c619424384920c3433b80bd0d060ab414a8db71b0a363c1c783790d4e21bc6cc86d112721cd43c0874481d71cfc2b4858d0b3605ec0e880bd0abe0e1407581f1127a2dc457282431b3a3cdc097838f24b2039a121c55f055a285414a83c11b1e0e8c5c740eb8b1a166c0e8855f1e46368440d82ad1605031633b803d017a092402382cb018a0bec18682430ad20d7407584f307a23d447a2838f1e1a21bc3c089390e950f462b4803b007a02f42af81f107a2230c3a084a907b2039c407880b105a49440c4838f036e3db49e38e6c87b32dc419d8b8487a302f440a883110ea4a940c4838f1cda38441afc1b707b103ae01d80bd0912))) (q (ReplayFast.packedGroup 6 0x3f1c14f918084e30aac87341f38ba64cca075cb0716ea31dc5f88bd681cf084c0a8823c80a316642cd83b4806f103c2098cbe8013039c19b80dd061201442fb85990fae00dc07380eb04e2094c42a887d10a61ef4004803d03e6113c230845b1c5a3d4479e8e6104ea0f3c6ff4275a45e084c1eb83eb0896244478741f3806e039c075827104a6215443e8051001200f40f98e4312560d2c1ad8e31024204bc6f28d8513b238520f9c03701ce03ac138825310aa21f442c88a700a2002401e81f307ae0d6c1ae8f511bfe24ac1a58f3d024204bc6d089d91cc107ce004803d006e039c075827104a6215443e922f06b6039c075803704e2094c42d881310aa21f40288009007a3844495834303e60b6c1af427181ce014474b83771c2e03ac01b8009007a0cdc06e83091d0a07c413a8deb071e09c40698c7518990e3e230838f16da39cc64f8e7b245d09c6742833707020b44740888508ba09c474443cf824a0e4618e834484eb049413a4377866e039c1bb80dd06110dde07380511c2e002401e8e8503e20dda1c7ce97062e2d9a1bbce97011e1a9c7398317170d0d7e18b831d1bdd09d618e92a5251e0d12073c5e7071e17dc3e04037801200f407382f5006e0a3414a8e8081cf00dc14682951d0200dc14a805101ce38a479b8f3303e20c5c06283771e55039e01b82951e4500de13a855f24a6039c1c88eb904ea386c01b80511d7a0a2c756867309ee05c44928929248a20b440984891d4e3b040f8837b254a03b47508def025e09940c28d8f06be39321c8c275071f002417a803c84eb039c73982a11d4505c636e9278811f09342b18561011d039e0b882750d4e0e3c0738e90871f0a841528f2e84eb05c4145871104e90b6e442838084eb09d46c582ad1d0109d615082a31b3909c618d8b7e84873a141508f2282e309c41b081711b4205c41568f2282e3002401e827104ea090c1458051049a07c40b8957d05b636dc6d98d9d055e36bcae680c51b0236a418e837789ee2e0216dc5610aca011c668417184ea0a2c15682b10cf207c401b837b1e163cbc12381712b9a03146fd8f2b01760164952847324e509d612685630ac21bbc344866484e31a9c13882ad05623cba138c6a704e236bc1578d9c84e3002401e80470ac2159412680670056034c35382711c160abc6fd42718d4e090c02882751ee609c47a44275848601441578f371e4609c618e81f1170d090e12186a71c760abc7144243801200f412183611b0a0ab47144243851609342b185610abe03ac70b82a5054638ec6c295cd0d4e44ac6f28e350176049433d825910b6204c0748243011f1bbc9be4051811e0144714408f80a23c8c13881f108c2023c004803d049a0cdc06e8ddb06120c3402880eb07ae0ddc13a838f07fe0b6c452438f851a1aea13ac2751ce6094c42c88a708c20ffa1bbc6ad048a0e2a13ac28b23b20e3a138c27103e209d41bb808f001200f419b80dd06120934186838b048a1ab41c7ce73054a3ad21bbc08f01d601446fd92a5101e0b6e91e91d71d0109d6028808f01d6002401e824d04ea0cdc06e8deb254a203c43182db1d220b8e14c83ce85b70c3418442759bf60a3409283150cb6094a138c0511e45023e004803d049a1bd404780511e5e38a42b185611e4607c412d82670cca1ab4751829916e9023e2b185610d421a0c332405180a2002401e86f5049a158c2b0808f0d5a09c2047c051001200f437a824d0ac61584047827184ce1992047c051001200f412685610aca1a84171827107ae023c7538e1b071e11740f880371152229c4098881254a37bc06982650056018c1a5812f1b1d023e13886a10d2201441718009007a09342b0856505ea096c13282e70056015c16d806306ee023c7168e3b1c7e361422e8669025e00bc1a5887f1236218c40286b904ea0f14043408f8abe07c47a48f4d1b42206c097808f07b50dde2c6859b03a216645b38add062628541f583b716d20e4471281b91b310b6e1eb863905b60ddc0f888a511522d9c4318813062609d40f9838d07d60f62138c6a105c60144004803d0b32166c6ed825b07a218e416d81f116ce0c54705827106f60edc1ec42db9bfe0b6c7a446399bca0b6c71d43d996d22d9c1c883151bf10f461718ea71c3637bc22e803703e24a94947835a85c70a541578eb483e73cf471881f31c050146004803d0dea093419b80dd07160c2402882450d221ab4168895d05c60e04004803d07ae0d941f583d10c723a1470b8e731d1207c41c98b6887a3214c42c927b114e0e3c1e88f3d06ee38c21e8c31312650e3e7538e1b06ef11741aec1f107fd0b8e19b8009007a093437a838b00a2037418482450d5a2574168869101d615946ed8739071a0b8c31c885310b649ec409835d2aea4a9475381f11c350d766ff8e0b08ba1e72171ce851c2e37ac73981f1062a2d9a16ec0190e590b6e0928e08848738fc27b8e3480a3158c2b094d280130cdc06e82db0602002412186ad00a2093c16d833701ba158c2b08644848703741218051049e002416d83370b32163416e837b04b60c14186879906ba0e3c157837716ea07c4171438f9e923ad40f8829516e90dde157864e86bb16342cc87991c8e386c71d82990c9d09c62c685990f320abc5bb878904bd090e028800905b6090c714824f01ba3c8c74081f1066e) (q (ReplayFast.packedGroup 6 0x2b446a380e51ae234e4a2c854101022134412813901f232c2576c613268e11a46ad919d1a722bb46b749ef8c26311c6ad44e59a162d244a181d50c26351c3078b4b15a227bc2728d7093df14dc07284e30c1e2bf446889ef09fd2bf67f78afc9697075459bc2351b21197e38b8cb08cb3196432f872889cb1e8c2728c20928707640ef8bfa83ab2efc5a481d52bb21eac4a181e708620fe46b4839514f1250e0ea8d471ad216e46108b37001a250c568916f1961250eaec800d03b229e42dc8cb126ea44a4425853f0a6a224469c8d711ab6250ca0c8c76966f0754aec8d6914f210bc51a4395872a36c2488c52b0aa907565df8d0b169235a459b8d4703aa16e40ef8759033a53cc568950902f63c0c00689d518ed07566b48b371a8e1d646d88457122e2d7c5a581df001a30840cf841d106e14c429a8d71122228ec6ad87a30ed6173c24f81d50bd21d6a5a5cb5f0eb216e46a3800b270210142e78b4b196234e4610853f22512d7e6a38a35270e10142e789119842244469c4b4b97de24446694b458a5e2cfe2f485fb0f7d2cde5df8d69166e2d2453c8c71001630842028cb10336529c4259325112235bc00681bf0c620f143b3817b18ee0e6c12d8eaa967b3384a748942966f35a4592d34714f12c7e0f087a3084a0752588c0fb093614eca504aed801a2bb48fa953e961b0f0c9bf4b03886a11aa0fac1f526e604fa57fc51f04412bf6610948d19612be6927948c95e7029c6d64aed801a51a46104385a5fa0e12573c23908e129e66b887e11add28de51b8d7094b314bc0144a499276566251bc7e51a5528d63ac9283145528ce0cd8415294d28b66b793711a1528ae3b993870eb236c43ca846b0772173c22b87148bc7178c8f34a238f62285e0f386271b992856053880a941b089c974934293ff0a4c7d8459781b20fc2290c06f0b2e18042908c82803b005400e85d30b9e02ba4fcc17f11712796948863e93af455c190906a8a2b145482d832122411456185830f209109de13b85149393055423849bfa08643dc18790f09363459418e905487f71eac1fd48cd806a23324cbc6570511263e1a0911892bb11e423d85270051256e0b082d6929f51a4a548b2492834c8c3cd493783361384471846b1fde265a497c60b14591cde020867b0e6d1d4630a87a70ea21efa48bc015004e065473a48ef83b2066c88b807a908f20fc03d4515922e211c4778caf1ada34246a28c1f1ab21c5c104861d0f46077c307810109c61452477c55b09c218344718fef2a82305c6078bfd1852186c27181df0f4623ba423cb99125e2ef213bcbab128209dc3f08937108e253c6a58cb51abe544c612484795f22cf45888b450202254c42389b4929f138447186c11fde24141cc8c1d12a630524a0cbab126625046ae8d051ace2d0c5dc8c1b28b205fc0ef955892672cec6a48bb11266304a4a0c9530a6a2414360893d12b6253c5c48aeb12822d8a4adccb316962504611494f83be1b0427089290f462d5a49ecd0d173a1384591493797762e2c5d98b650a6a25045764277aa6e343c13b817f0fc237dc68385351a0124ce2708931a5725502497cbb516be2f1c0f094590f4621245d689298c363d9a48bcb0d168e2cfc59b8b1f15ce2bcc5a8855b0c1a186c08084e303be1e8c7ba89b4922714fc4b249118a7e20da3bbc3152231198e2af964086e7198c3bb802b06e61cf21d7c3af07461cf4497490da6461e5a47ec6e92405230e2168c968dab54b436a48bb83c24dbca3448b988fe14fc6f348a18d061b42437c6a70e2221ba44dc76f2c0d222644490a1215d2256350960891132224867828f21512226149829d214901e603c933a910f01dcab94883a1923e6415990d690e74b2463b4837833616e44b2457d88da20dc21c840506a20d345eb8b750afa31b241bc351069a20dc1a6914f110621ca2becc3d152603e419b80e50afa31e441bcde3256a2c1c41b8c7c91070d441a6882d18f121ce1a689cb139a31e463e8db10eb20bec22b870b071657bc636932302f631dc9c28de70b9e11fc63348719f1a0ee2437c1a927ae485c36b45fd8bfa476410f4837a8ca02d436b8e7f1f2e1e2c7cf48318caa4982416ca930a8631b240dcbd12af5204673f8b06834f31f4005914e8133069c04c480b8ba24f32401c5490e51075629385290e1e03d40ea87ce9003183c93e47fb82fe20dc99e47f5801e0d4c13093368fdb02a495f47c3a69611923ced5f917e6101c600479993fa0e0a3c4cb6907922e4a3a5cbdf0f291d066d39369218512e62de88cb264a514425c46bb887e27e234cc0630a3e053433c467f8ce600ec242467981a60462335c66b16022bf4584466b8cd6310c1e28c608cd70ef457e8c488cb719bc15591e08c9f34ec23f8d68897f1d3439e44958d0212fc2d486cf0b8a1252322c539196d190e2e285a88c731a8437487270faa1f4cac386810c72085c0358e6501a2270c30046398d0212fc2d486cf0b8a123a2cdc6832bcd01ae03588008b331a0c16486d08a73326c3f38cbc8913173c26b444b82520c3c061951506890ffea5b800c87b735aca9885ad0b662d3a1ecc0f90a710f46515837684e309c47d943cf8556429a1dac7ad0fba367c4e48bd2871f1a0433f931086ef1824498435f842641aa138c271227d0d769fa823685b70c84194914284eb) (ReplayFast.packedGroup 6 0x2c621f9c43f07e616ec1b64a3392021c0235dc10d1ae50db621f95ff0d7650f4174836d0ef205bcb10493d9556101c55a479d831e58ba2f1c10d16a616cc3ce85e3021a113c3068bb3176a184c946835d080a24f45f88c01181615b423f8c12927b178c086856707fa4c14600873f14664ae449e4bb592761e72519c48d1466325a5d9d3c10f3b04345a985e3176a2eec08695190f3a2f1c5f88bb297772ed42f1810d02262fcc6458a3310921b04982873f09c1044e1de811327252ed60868bb517752f1e08683fd198e0ef45deccdb27252eee00691251a292ed650b85e2971f50fc5c78b6a97672fcca388c00973f24144a945e38bc604345a98b9f080a4a2c6154b9fa51a178c086800d16a6143c61545e3a78204345c5844f0bc62e7a5d6c60d267a4b440604b9f887e1ec43ed844f087e2e7c11f8452973f57fc5b2943f02222e3e3bc922297173454006912516a5178e2f1823f029e2d925c4c77b0882313a5c2c23f0bc52e063ed87af2b192dfe9f5870b26812dc682e931722992dae21f91fa96d317a437d4b67a26a0b3a5b2d43f087e169ca19465f8a6e197a58cd0c908c64302582cb1907762c125b1c24f002a009c1248387832a0e1a5afc0e5182128be5188a2f29592c9698d948095fb0cf45f147ad880e1eb2576d4ad02351eb62078c948a1b24ec006410da74211a4086443b81ca2ce2086c50d021a2bd45928b38821b1434227810d047e10ec5a6844f047e1dbca1f8b21001a29940ef83fd0f5a22c441f8e0516711eb65878a6526c22c1c3ac81dd166215142ac90d48a1b04343d6893b0a1a1234945841519291436086850d15d91eb628687ad08a210149458aed95da30423d6c00d0a1e067c1de911f17fd1b26613848d1a2114360bf844f047e1dbca1f843b001a067c1de911f1a222accaab8cfc87734de4688410d95fa23a457e810d07721e94435800d161e4bdc202876f287e2c841fe81df2906261c4c2860d0eb21b2444f88d31b621efc37e86e90e1a2ce42f4850d13ea4c5425f8b3106ae14fc23f928707c91436387876f16821ca428692ab0bfe2cc2364c8b1120a4d84a448b0703ba2cc429f8b388bff173c3c943b9969a04363b7943f021a0ee45af800c877305fc2d9819f077a547c9c9911f264a1cfc48387a519fa254c45c8d0319f64c542f487be821b05fc2d9876f287e29046888a452752077c1fe884117aa4c9439f951f001a06c42208ebb10d617fc3d6822107721e5408686ad050a1b245e94b5f8362110475d886b0bfe1ebc11083b90222543257ecafd18224bdc202928b16712bf657e8af515fa11a45924b4b89c60404a50858728752c9697b844f169a2c942218987130a1e943ac81030f2a4aacb1c4b258b5a261c4c294830ede24ec0068b0f225214d429f87591baa2d04598863f295a173c8884afd88d22bb697b8405251605fc2278c27117230245f18aed08862ffc33893a907fa2f5c41f83c7067222c42324aed82fe22e460485cf127600341de94fd272529e64948848916b075445a8d2b1ade29e457e961915d92bf66588c211a5607642e695f10c2614c49a78ad122b203946a34aed8fc635c2251c2231c3e1644a4280a50352079498e818b0212128c01583a313e3043403a494383be0ff40fd48e1887e141a45ac94314f235bc57e87e31ae2285c6b787a510d600343b38b49033e0f2c7658d0b03be0ff42038cb1116a2b4419e88dd88ca22c441f8aec916b32c43d2886b001a342c20386130db208ac2d28d39251201e46ad849b0b2a1c3c6a3861b03ca4aa439688dd11c2224441488b5073e27c47284afd92862d246b783cb14f2184c0ea8c2103b2066c3f18d7115fa00343b391e50822212c99288911f6a0e7c03b826906ba34e4984953f010a2b4463b834f05ad0d761ae945295fb35bc3f18d710f4a0f2c309893b251a342c2028cb107fa395498380771fde22bc232833706720cf463b8ad104b64fd476f87be95db38146a34a178f56184c50b4a79928635bc3f38d6892870754695491d851a44220eac1d5177d0e2601080f283ab07541c4891d1ba63084aec86291a8e250c53c800d2736174c9b887591b624e14ac581a10bd24a0c37e85a315a203942a1865f1962356c47e80f90a4e4824a0d4a2b8ba2029c8ee49ef8a7e34e24a1c1a9085e28ac59245eb872a17aa48ec1d51bc635a247ac0ab266d233e12d8edb0d2b1a5418144e5844a42da1c4c1d51a8e13941128d0b03be378c6388d6914f24abc1c4817b00ee067456880e50a860ecc421882529b611c2272c1d509ca1f1c51c8a3b1bc635a4b198a7889cb250c6a3860f03aa378c68584e515a203946108d71196235a421080f90a86587c1e88f7d0b6e34e419d8d6f292631da272d58b03a9121e29a8d6883ab07545df4209801e121a0eac4e503aa251c1048b488cbf039430784e3293e233a104c1d509ca184caec8d4704122b446108d711962066c07c94cf0b0621346ad8825233a247469c42098c26576411a9545188e197c69c8d5b255232c447088510412308232fcd710cbe356a26fc42d09bd139668581d509ca08b495a861328a634e45a488f515a2020479086d7016a3e7c9378d6e91eb351c6f0822d0b4a356c271861b0e56077c3078d710f46197c9548e6b11e913966858b4909ca07544f78ad115da184c6ad919d1842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9e915817b0b8a18249c38d17261e2104992800d16aa16e4a8f4397a99635b452383971a2615dc1f1cd510c1e48ac0bd930f107e22c44209325107a22341fe912d00a61d5c2e28b51270e339ca8f8407077a15fc23281bb052e511463d439d8f56079c49383978c4e18540f3855f245644b402987570b8a178c8fc94ab0dd64f4499195270cc90cd629f926284f302747fc8d4725ee1104afe860f001a520c38792f7080a1dbc9d08d690c3232c46858b4903be0ff41de819f04f231dc1359361067222bc45987c310ee22344858335072e0e7c9f283e30b0a13b4478427996921d6430792cb13de4f94482883f1e0e4c3a0ccc00d196e09ac63c41738a5200a2084c3bd078e3112053c3f5044607cc313844f088a0e7477b8109216627dc4ef826b13a10276246844f02e602740cc88c9022e14c4afb80a7082e32f46158ad501f207641f98f7c814f029c04e8d78833302740cc8b5284631834118419982e602742078c2a82e7123404e80a726ce05cc6bc8279071a027468a8a4b149e06645a94173891a02749b383e702e62d4a1f3c48d014e02749b38b570226095c67643e583ce08ac31086130f564cec31a858d0b2a1f440f28ed30dd651820ccd4ff081a1e8c0ef83fd275220f444e83e70dce2f541f287351082239c4a6860d0b6615b433b861d0e8a192449a87690f7a1f3cadd869b0332231213cc09d171505ce04e840f02e630ac12b800c83d7399493f41e983520d940f4825b0f3a1aec38392f903d6025c13c9499059e0edc0c885a31c651b8e2f6932a8d9311fc69e436b86d60e0a35dc2e905ce1994015877d1d65167e3b0859e882f105c20c8be48bfb07640ef8c0082e744940b9448d814e027422795988703063c132838088e72574991440f82fe17f21cec39d19921024646439d881e101c64c438589ee44ea136c543110d087e19f833d187505ce30e85b30ab648dc0cf821f077a1dac2098bad106620d499288ed08e619dc446894d0d8255a41ce86e307350276053860d013a05cc13695d10eb2540435d939f001a1dc43b6874f0f9247ac424883f113e0e12136c09d02e657446ef92b52a0212340064173814e02740b993670c26172ca8095d10f4200320b9d36716aa5404ae8800d224a345a04ec0a7140a02743f2817314822914b194173940a2d340b98c270d924aec28783c7001a1d641b28bf718f105ce5a685b3147e290c0538a05013a18342b38173001a095c9c38d110b9e15b43278d4c82e7105c3b5821f077a48dc0cf9125106620d49928bad111a253436086772ad20e6c1368172813b027461684150d7630b49458b54813b29545298a07013a4e7c2f187712c71281e6ba8b55140e003412b8d1727524e1c41f85cf120a34fca5c8d54940f087c1de819f224a4c949938d17120e4dc42f48d552b56043429a8ad71a7e4c546b24a05814e32fc3f28cb6870b077c1fe87a3081a0e149874a03a45a47a21c4d3bd00960e224a7c25b069e23ce5fb8f03201e27f402293368f9326dc4dc96388e9f28145049638891b029c227848d046e1d3c2a581df0f46449459c8b4115ea29e44a747a18e9e44944c289872ba51d3e209876b0c3a156c5908a03140e16cc10f83bd246e067c4198835264a2eb4446894d11da1b0433b839b2ad21b8e34f81728d774e7c3b6877114aa294cb1c409d9aea29545298d17013a077c1fe8ad7176a3552246cb55185a123468b438582f60e122fed28b08aa076430681f910824c942d991ef08b24dea2f1c7ab0e9d16060de813100f5128e12d8bf706d74ddc1c043638b523e249fe41738e6a16cc30e860d0ab619243a287a1126a1f3c3de86e306c605cc47941b38366492c0f592da84634ac470742278ed61874a5481a10239087e2d987c8821b067c1de92d6814f178c086844f044e15cc0538a0d179a08c45108531043e34540ef84a306d645641f9c0e51aa50dae08685e3044e06a4053844f179a08c42e68a0d144257dc10f85730a62345425181df07e6184c6538e05172220f44218cab1fde20948ce92dd2ae6328c2c0807729360daa251c10d0bc6089c0538a0d1855087e5e6823115a9029e11385e30ae6043405381210f4a21ac5e78d1507fa2eec0ec8d4f19722be470240a7821a2b542f18227043e2f3c306810d0ef615cc68a81df27d6040c0d48e2f089e159c2dd86450d76354c2518d63295a17f441f8905297234f42e880a712a2063c8ee45fd8ec24c3c0bd82670715128e27185351cbd087e0d4877b1c5e11045c48223043e17f4088802909450fce3d286250c2615ec1fe93050f82282c6008ab50ec21d4c37e8b7f19fe197ca568d04844f0fcc2f185cd2be214c45e68231044e043456a8c2b1aa6076407291591979202e85887db864242ea3bcc5af06d514e611393ae87e7178c086844f0c1a0fcc35d85ad1016110c00687a50fb21de43ba87db089e16ec29c8c2b149a354c8f491290c7e14d43b094ad1ac5202e0068bb3089e16ec29c8c2b149a354c894916f03b247ac29f853515aa212469e8d63107e029c4058bc71e212f3e0868c2a978f096c1a780a51c9e4cdc13e91e906120c0c06e82e903ee05bc7834bb38ea637521f9c5e3021a1aec1f98bb317772b5468a8d5303be0ff45dac54301ca33e25d9c223089e003429c8d1507fa2ecc860834f19ba4eec63e4bb3866e) (ReplayFast.packedGroup 6 0x343d683bf08761f0a44ec89d27822ffa44ec633014e22d466d809d113a2c849c9800c913b0efc589483d91662b5c0898633014e22d444e8d5501ca20f4457c3fd1a2d20f6306809d1a2e32fc5aa81df08120f2c3e148018f323c0a089c83d022622bc45d41138f56184c089936711661eec5f193210ea61f043b089b7137247a45bf88010e461c3c9c58c1891674d9c6164113916e20f44598113001922ee3d58613013a1efc39f88b307964e4c00688b79276095c61648b395ea285c5aa48af913a184c29c8afd0f75227656b833d197d223e80786fe910f575c006487786ae1b042514843879622da41ec633014e22d2400c613144630421f1c405251a386210dc21b02020f8c42647bba6862a0a319c5770c65121e9d384868c670ef404e88010b7e0f2ca14817b089e1eec3198c2d20ae2aa23ddc5c10c5e1eec43b8ad68f772004a14817b013a18bc6aa860f1bba345c987884311ae077c1e583fd261a18442e08763262211f404087bb107a46746b24801813a18bc400487784564cea41ec3bd1a7d20063f18b54806f00dc00647cf8ec61d023e4c04313d11ef6303961e8e8f1a74aed403f807e1d1a3d9c2911bb1129e4ae84a68f4319a45fa479d817625a23b4c1532aa515b6306856c8e9f0a7ca87465b8066196a33fc4f70cfd12fe3b684be8e6b05244ec40c18c1a0302383c035139d1b9e0ea8ba08d77013c76b469b8bde26aa33cc7e70139029e3c080a68ca3054c9a64501ab2614020e9c5d103a519263ab95ee8c5b564ca7c45d981a631d22c2c3152b9d15b62d9856c882b1424197862c87c7237c1f143bd8fc60272084d19d1aaa2e446b2409d813a029c08488b48367068499491ea821315dc08485d91bba10549f785310c22029c3b194291b4e05ec23e8d53286e20d41de919d1ac619240d943bd814e2d4c1de85848c5f1d8c98241098aee17646ee841528260424053862f04562ad449e8a67159a0ff41de860f2bee1194458883f17d64c3a317cddd014e18bc324c3fd1a2918be2ec8415014e50a40bd8d53100230aa2ecc109001916165a98d271a7907d60408fe28367039420a85c10c2218bc29885848213029c04e88b50bb207d420a85c10aee26342af86130c42029c227810907fa1d8ca148103032618cc6d38a571a320d940d991f8821317640fa8577082a029c227942902f618cc6178d570c1e2d5c0848cc08c671d8c6d394290326184c812835d2955176605381f5278235e20d9c1b3295507d620a857703ea029c2e0898d0bb20ff431941b38f5606cc50146338b82157c3108a4d1a2a1eac3d987632852064c1b293531b4e06cc50194aa8bb310540538d5318562d4c3078beb2b6107d620a942903ea10542e08613014e2b54115863283eb15dc05381212bee32f40bd81b1082a17042af86130c4207d4324922d082a0ff42e0898d014e1d442ec4649882a184c2e0817b03ea048420a83fd036217044c68613014e18bc3a885531cae17663b18257141658820fac415014e354c5a980e511ee358c317919d0a6234f404081f48b0b1d8c951457f8c461df4a3e43e389c60f8a2a6c47908f62962276c7631e0512366ee88b4882b029c22784152b31121e8f49352882b0274053858911690f9e8d69157065241aa0eec34f288d042620a91ee814f04246fe81092a02042430980a7013a0774b0e8ad1184200341f383fd14590f9e9508d4683bb04246ef85310c264ad4053809d089e105c11b835d0242152c6a38c21001a2d2469c8d5b082206848f583bd0b7a126c424884b109a3fbc41f932511be22bc0e093e908d228b40428d7107fa1e8c4a1846522d222ea084c09d014e0774a91810903ba176408187590f4a4e84a91879516c64aac24383e70ca258e2243c0292c710f9e51d89f483bb04240ee84870c2a15dc3f2937107cd121e0ee85d9021107763b78feb27424bdc202948302121d646a381dd184212341fe863f0e1a523c51c8b491a1620dc2f18487295a356a246c00d18ee47ac7f788af26c232c20eecd4725ee10149d086090eb207749c089ef0b5618ac4818fef184220dc8f58b1682130424a918d688213113c2468d690c2a15dc11d8c271ec64dc422393e10212432a246cff91ad1111603f8f96882710447d543e38a66509a084c10916090cfe74f8e1284f305ec55440a7813a029c13c8dfd2a0257449b384691ae22b445a48d0b001a0ef40cf81df07fa10343d1876b111e0d5c46e875915a20cfc5fb8c76871f4f3c1c7879484f3029c04e83e304f21f9420985771ad1104e2098d692a460032209c44f047e1f1c1c684131a220ff422290d0882f183c6a34407a0d60cbc8d6427987c602741ce827887c7029c04e8407082e15dc1f18ff907cd0f8e7fc83e31a25105e2278417146e35b220bd3a115a2105c3048d4701ca342c4a1883f120a56ac5a44417a5ee110400684051a12105c5a381df07fa0ef446e4417867a32ba203c09d073a101a037c06f0a4a19e2203d5fd1ae1029e47480a687e708aca0940a7814e027413c83f30fca15dc5a643f3813a029c1f987e504f217142af87c70c4e113ca9193e10212111477b800d196e278c63c43f3814e1f941f9439d8a9a0e721f9c09d014e09e4a58839c872f084c82e42798fca35a2053c8e9013a09e4a6583970bb2157c2e28757245644b4029839d014e)) (q (ReplayFast.packedGroup 6 0x7e40be83fd021201841cf85731a210e7e09f8061013a48740ec8cb7110e31e20fcc0611ae906ce0308c2682fb060c08480a702fa06a409f82470ef606cc1cf80a51c5e07e419b825b1b920b641b484790ac2262c79a4369814a393c13d825b05b2040c77591e90612361c077864d031608c68ed86ce83f306cc1cf8109014e15dc45a823103b2018464981f902f6476c052836883f3183404e85b1256607e441f88b10f0e11921b4c0611926029c1a7825b1c9e45ec76f83688463029c0308230873f076408481a900c202740538577116a18346e48c93073e0f2463c439f80c23d7c04e80a708ca22c441f81f902f6254436b9391235108c62278a48836701845694199a2c246ec18f913e82fb060c09f8109033206cc0528061190e003404e8767077e06848f5817d10960cdc448839f04d2393a0d9c00d00c23d7c0be419980c22a9c4fd817c830706640c183fd00c234420c1c13f0332018464981d900c206cc4da8183109104fe030813f184d06ce07c8cb683330184053844f14920184053844f0c8a042409f8231033215dc030809d014e115422f8c2701be0764734800d116a21243b381b30b6221da0ccc061014e113c3228061043e113c090823d013a309c0ec8e69109622441f18cdd03320d5485643e398f618c46734231827e01842278121047a042405390c9046206a46e49598846308c404e43bd9f8e048c82e436d8dca016c34e832304e6219438c435faaee40ba09fc679027d0d6635b8083056d098e12d82d0827f04fc12fd3c1048f0184aca809c83d3468c1af90c8827f042404e813f03d208c411180611a220ff486441fb9ea612dc95441e9827e003404e8061077e27ec5698d110f5a0ff40ef84651162060e41f8e051a9904fe030809d014e56542dd8a4106d90436a9786ce8213018404e87e71699018604e87e30c66029c08688b5081e18cc053809d0c2601849a788b50c264fd45aa8985130e2cc43d293050f821cfc3b0875316722dfc38794ad1ea62d02030c09d0fc6018206fc60d082d018609f810d03b207fc30986330c420274053844f01be2b4408487a507c6045c2bd928b0a6201843bd8f7b269a25b45328a9f0b9a2b2c5a58acf240a1c84391851b261205bc647825f0f0a3dda030c10d03fe113c08b85310c2618843d2857b07c618cc568860d013a16c42ad81d90c3e2acc006896f12d625b41fe8767077e47ac0d981a108de49f4424884b109a0d644148183107e1b0447f889111be07ec1cf869f00c22b2c07087f110c24c143e0873f0ec22dfc497856b0f1a1c3c23a84ef05c61442084cad701bf04fc08681d903fe113c06f8109022e14c40f483fd192a0ef467e41e9821a07fc30986210f4a15ec3d2810d03fe113c08b8f7b0206027431980a7116a16c4298934d03b2184c98287c10e7e1d8437e870b256605ec0f494ad240a28bc9898a2483d3113c2a9872906ba476c250835513163bcc2318f22821304fc457810d0c66029c45a81d90c2602740848d3f1aaa3c54702847f1082469447391fe82fb02741df841281bf04340ff844f03d2045c298813f03b2187c319809d014e22d400693050ab616c43068767077e47ac20881b303421cfc424884b048e20fc36088ff112220a42b7856b0f1a0e7c030817d0cda12b406f9159128632520f4c00d021a07fc09f8e67013a0efc457844f088e468a09fc09d027e0f2c1e487ab021a07fc22783e512762d545298a5518fe0d9408185cd04c607a21f2c09d027e08c61df800c827f04fc118893b15ad08c6319813f15a2183404e85b1021a0764006876723d610440d98a9f10920d5c9bf86c109462a4a09fc2310b9a57c4298813f127604340ec8cbf1aaa0ef60729158827f08c42e695f10a6204340ec861f0c66027405393210e7e22d4006855b0b6218343b391eb082206cc0d0884910962134123883f0d8223fc4488829104a15bc2b5878d073e01840be866d095a037c0fd84611efa04fc07d829f093908c61188633014e22d40868a6515ae143c2864231889e04340ff82370c66029c45a87ab03b2184c207835d26421d843a9933b0b2626144c38b5500f252b45a08b11166104361de810c82270cf461e410d8c26044c9a783e503be0ff4309811327ea029c0868633116a302457a817f046230421f2c10d07ca18cc05388b5013a2ffc57a893b26420f2c21dc9f300190f96616810d8c26044c36c85a5021a0f943d2886b045601e438786350a6218cc05388b50c1a184c04e800d224a2cc45a08b39093611fc7a9942f1b890f9630986d90c66029c45a8d5516aa34fc23f856c821b044c11583e50f4a21ac99686130db218cc05388b51642003467d810d19f90f9668b83e50227184c089883d08761eec41e811308764d9c3d286130c660274053884307fa077c45a860d113a4a347bd840515fa1c3c5f18c1101ca4e2c70287c3183221043c3919d11ce24bc604489d8c66029c089883d10860ff40ef88b50c1a10ec9b3809d17ba2bf400683bf16be1f0a421c83d022610ec9b38bfe887710ec42193c11505210e421843b0c66029c45a88b314c9210e21d8633014e22d43d2809d14be29fc1e5886b177a2a8a21dc89d07fa18cc05388b5013a10ec94693c1080a2bf44218af4887718cc05388b5087622ce892800c8877077c1fe8633014e22d4306809d2452) (q (ReplayFast.packedGroup 6 0x334152828d0a1244fc8a08fad22761a0489e868b89e22eba284c00105420a948d481ef80020a2c0f742a385463e9c158910a85470a941518fe4882b000420a8fa7055a43fa20ac00105460a847e9434586762e1a018d35905460a347d9402d82aa4302000c00100623f1c016917f2306461436e90f7061244d482e841522460d148c08fad058a45f42788c6c868b460c8c286750d261c1c8be83451232217c6eb868b230d0d168c1867512021d1a0c2c213255900060188309060600047d383452aa100060008309030a0d160aa818988e22c645d14185861204160218694800724ac89c4001805a00c47f18fe71fd206147c3831d025a14241a2887f10f648f440b89730002000c082418580620c240c281431f310616018802d1fc63f9c7f481851f660c2418181891fca1c1cab38fe08e332a7c2a18cb68e0f12bc2b94189819a4ab49208b030679061633a86dd062e06144b980010312562234fc5d906791a1e7719070805b00c41818309019a00b47f4868180860564079402d80620c24016815d02b23e62016c03106060c2406680f3005a010c0278fa71fce284c36e83ed8cea0fb233cc317063a412a24ec4631f91116e3eb831b8d5e0a220c2c6dd07d9022e33a91730efd00c6018807705b22dd2018c30900620614184831b00b6116c8ea91cd221e04d4019877f10b6230440387070116471c254884488b70d0418b886124f6215443d8345026a44243bf91ca830b061418dc7f121ed0616184803106361f0c0c291d508b6443a0c2c30900620c0c33c818508b621148e590772402127233cd043063a2e1a248c135025241ca22dc309060600cc0c286750efe211442d84a9100e1244835907308c604d4a04431b861200c418d91d5239a443c33a813500661a021c8c14321610c6e1848031072248fc8e5831b23550e4687f91090637118c09a8ba314ea00d60a18470806300d4018426f8dba15b201ac05b0d760c0c01a90f7230a00cc509885324f63b8cac4905d065a45ec13790c0806b0c6c01a839120f2443c18a87bb0066497450943918682218493d885510f61dfc1c8904286374754886834100664b045094035806a441c88786730dba0d040c4ca3310c100d618180331426214c42a927b10fa0d0401a91bf04de436a01ac45b06260d0a018c31b0f861aec18180cd006a1aec06680331426216442d885d105e201c3ff818522fa41748c1918522ea19ec02c86dd0d0e1c0c079804b212a06e4018847f031106160198a1310b220bc06686790cf61a7c83587ad08c62214a049065024206148ef9038830b06e40c2431b860603340a3871921ee443c873806d248243fc08a84631606326c18d910504de429a38cc6bb060600cc509885510fa20048918719228520060a38303019a01b4920811516060cf43f8d183247e461219eca75170e0cf45d147c3a246439c8a0914320961dfc92e83908f7704a41a247ada0e2417483c906f048249744954747a3064a9c8c24719925644e4858826f828e03341374035a1ee441c88790ff208604a401a839100b221fc40280870372422c853804b02ba03ca343c12102ba40ec34390c08d3f04a4343469da0f248fc83b4679806647148d2917d20e219d423186788d0f090442a887d0cf600cc1c88681a812118c8d6467982525022328c65108ca2f64354943e86e34a441b8450d80c61432336c6ad0dea361c144893b0e4d190632082728c670e4c55245bda592494a2ddc4c524ad167e29f8ba6895b134425641ad808605640d6457389e225ea25bc4b70a33150c28c456d868221943a3439182520e422b0c03b026613cca5e80ec8a1f00ec27b867f248e03b2286c14d016113be35082cb276912de7378aca895b058c2ac44a38d0e515a24ec509176d121e5358add01022dba23aca75174e02045744339889e0ce4acd446f8d8224ba232c51f2445087e569821f1a5911860218ece88bb0b74a0044478c263a6221dc6f72b191066acf93be882f06c475d844115fd104e5788a5c88231044539810114d9104607c80fb1705103e37786f9081b225c17543e389c60f8a1fec40d07fa4e64698440d980a30b42068bfe87fb10642128cf487cb018469740a7810216f44659325014d0f8e30f88c71092236ca4a40a3886a028a1e5c88b06c50f2668f847f1a450e7e19d8c7886d313dc8e1425fa1fa401a0d9c1df0401042669287171935029ea1892f080c319e4030409d8916170c916848680c3042403080a7089e027420788b525921e94acc409d813a06ca123d0db064642ea04ec25f013907e615290a6813b003404e810903f201840539125116a1624aca41f9821202741e58061014e1f9c12387a5259222d4207843b0c7e16ec5208d11184e1c343859341287d060e12d880082fb08fc85841098cf202743f18108827f3f1c8bf84b122f904260fc817d07fa060c0848061014e0e7c09f81a90ef638bc2b98ab114020d3c1b4413f82fa0ff40308d11073e04240c1817d027e07e40308c870aee02740538bb3116a2b4c05283c9077e11744f689eb069e096c7278cd905b21a9c8f4830305d21994a64859f0d0233544429188879301840c1813f15a607e41cf8109190e2ecc052834f04b6393cac982d9266e3cc4353801f23d20c0c18482e90cca167c3408885235e432c7ea906d236a20240ae91b0873f) (ReplayFast.packedGroup 6 0x38dc5b648bb815608e2345c6810f161a2a45bc43104711c1e0e581c70b511bd6124824d06050cf66d8833d00021a8431f91ed092e22dc44b95d9102e11c415f84e9060a1c1c5c344e98dea488c27482ea916f18fc00086a123da0cf439587271f06152424f86f3060a14a401a8896913b2ddc5b687e716e51d1e86c90d309e2435219ec0010d4218fc44e833d116e0004aec8817057e0b2c40b8a7511761d1c18248bb9bb60bcc09448b780021a8431f8f830606096c44ec7592a21216612686f513c91bee37d80f2902f0c0c37a8d868e8f1d1c5c3469f8d3e0c0a3bbc3030eee1a847c1481582aa36423e1c4f72019103606c859708191dde18186f51b0e10bc1a24747809a0bcc07980c90a191c1e17981430a19061e09a81868df7010c167433985ae11ac5448470854b0a94146829922150a9687382a5227d044e08983392b360cec55e41139526044c62f44ef84924f5412484ef09a6586a36ad13d09e244ea351c50d2aa6457c185913c8d3f1bd49668d868d1f24ec6ed4617a0960a3482145bb8d064a6a2b0c53f2381154608d943f1bb5143e86b82992161143628690550616412a286c30f0eed13267c3830f1f7904d609a812f20590ffe2488fe3025a3e1a1a2c2d10d5a42fa156c7c3207500066d88000846b286c52a87e5148901a60238616800301a4000889717920ab45e186131bc61f0457487a70f5208d45ba83cd22e908d64d2824922ea11c43c582352302532416584751f8d0ab60349183179226945d7800104921f845e587a50c7e4fac74c868d268217a430a86fb24a60bcc8be84f7202d062627b84f522fa16ec8bf40ed82ea084c188406980021c1c0768069055a29d43a38b75175e011c0c4822f046a2ba45e188170fc20f345e58dbb1d321a3c4e142ad81da0d145ba40ed8e0e01a4182818901da052434f40ed800201a415e88b3170d01a603488591b6203b20c2c0d3030908ce13d844c81db08cc383830500020ab40908bc907fe2f0c3f08bcb0c4a52dc74993eb0f4a365400686f90b26169c331909724a62ba41e280ec87ff08d40c44385a0660c5c80642ad84661c1c1828a75175e2f2409482ad1786184c3e0946108750ab63f085b717963a4c6388b9b170e1ef45b042338e0e000419e8121112e2e8c231863f0eae494c07640b781a64ab2034c707000202dc7d6874700d2562c5d78ae91b620b2c5ba8bc9079a36ea034c0010e0e0c1405b8747000a3eb416580470d060924034895d00ca0e14119846b0bb212a426984c30d8647f445982ad164a0f4c0ba850f0b510e1636b86d10952134c156952c80cb019405681c708e10ab66e88f4d1e823d14339856084df348c6958d1f117234b2119c0050596011c34186d3016202d435180650ba64e24a96837f001101a6268850d0a9a02c405a847100d201940e582330aa2567429785f5249a4c8c36a40b780021a0c3838305049209bc09083ff0e8e26945d780b7055a494c6c8875d1ff211ac1148814855b2dd407682ad111502de00087070d0609bc1ff8baf134a2dd418282490dae1b4425486a70d460e1492984c509920314002816901a602dc9aa87c4870b227414b900d070a45023a3cba30e8e205e6d88bc8902b3f5ca91850fa6460ba4226400980123742076d0211fa646b48d58dbb234a00bc0768673102a1ffc0b843ff84de0484383881709521b3445b8471175e0ffc81091ab0a1e13d4a5948b7902e1b3444bcba30e8e2f2240bc001057e09bc090870724ae205c44b84711b620ffe117823517862ba45e487e1078a0ffc5e548b38cf2450c18a9078912f1c1c137812100020afc92b881708c62e8a443d3eb2b31205e7e99021235a36ec899802f0682467c076426f902e0cf444380010d061c1c182824908d609bc23b925309920314002864928f620f40948a74907b034c035426f867a11c423588170952221c383889d04de143c1568a6a902f000492b833d110e1a0c383846b08e209bc3698a930d4e205a137c1292b9a09ba40bc83d055a225a137c12924b6140c13788171f023f9c7f48fe11f6613dc18b8c369163451489d8569211922be7889598913b3e047f38fe91fc219fc36e84f70ce622f2287d0212356143c8d24897a26636ec14b8a8c91173e047f384f71fc1061e7c08133030d221e00082bf0e0e29d40c48129067a11ac92d8503170e09bc7f483171f6509be0979033206209bc806412982523e040928f8690ef16442974129825204bc7ff4865825e3fa2430d29126461e6c2c886b290bf02c405a85d3249921663dd8b7490871f845e547478fce1f8c5e1844717951c1e3a3800105e606240a1870685630ac414b913e902f205c41ecfb3105f0a547e94817852e20261569132900b2b4c56a87e115ad200609a90d48fe33ef47f48fb306160d0c43f887b10c6494491c47c382523e623ddc7bb1fca0ab48d447bb85620abc7e947478002013417980f301921c1e1888b868d2b3ef47f380c31f0d1a2e7e9906b2356112c8ab431193620c4418790788d0345847f291d1089641d20f7d1610622474a000c00103de0c240168309020a0002284d181055245d2000c1ef21ee00047e382a722e9105614a90fe83df00041818309019a1054284910d03de439c4f0910b1f5a441c340868b221107be20a8509000207bc88582af21fd142600083030612)))) (q (q (ReplayFast.packedGroup 6 0x202213ac27505320a5c7f24809a24620247d9482fa48e03a23eec0b9082912b638390c0882b105414b882e882b3f1c14d9174876b02e414f841521ed0a7e147828d22e90a4601888c921ed02e6256829f052228b405c8aa3076a0c1c12483510afa297c2338683139a3f2a1dac76f259a09341a8857d08ce1f743ec872d004a0ed4adf4aa38172282c14f40b99b6202e252fc76f1b3e290205cc291095a28b452f829f05da011c31f934700163a64346800d08ce270c858826b0171297e78887c2945b28b4256829f0afa119c0054a2d895a0a7c52f8a2d08ce4bda52fc4ad053e002c7888a5988ce220a516d0b12bda4322256ca5f0c7e2ad414f835115460a4452c84ad0eb2282c5468af9145a36ea52cc63f053e0a4452c83510c7e2bc43ac8af9951a09fc072880495e34034810829b1f01297e14f8aa30c7e0d442ac8a5f09a21f0c52c4acd9f322ac6803813121a92a8e148863f15622a8c55ac76324a52ac6148829f1b62282c3e1894d0dae132c4608a8c954723043ac8a8d9aa635343f08d5495131f3465f4a7fa14e42c414790c894f3084411d429f8c7e1d6414f4a7380c22ba2535cd551a461f946a6429f94d60a44acc88af0f4a1f0430a925314da0d540b1889700c2348c14f8c5e94db23045364a6b8c7e1d645354a6d948e2eba535c355144722bc511889c948f01846914a2384e2057c14944f59fce13d47c042dba01a3ecc098913c85230bbc16d835105b6055c0ad82f90522288662f806116e92826696806117850b6e53591350c7e0d5452c8a6b00860d5417c82db001603cc2338a09148e288451142db8c7e0d5417c875905b60c9454742db941253d4547929b05b529ae17c83550c7e297e4a68a598eb2282a44eca57113922f645e8a5780c2317a527c07107a5292e2ac952f0bea2442523c4d12b85282e50581a694731ab41728a390509290e4c08a418f3628fe2e780b4947725e4a5b863c9473006449d872c94671a0c94f4a2da01a0a7481740fb98e62a4c07d8bd6944b055c0218e829447284c5064a2193ae27a414790b094271c646524a0dabd2469a148d0b11f320a448534a0b88ce15f2504c4670f8615f2503d13d22be0c8c8e64a05a332510416a4a03948228643f28a52929b25347f99132929b253414895eb21fd25367d3828f1fa5222e7de831f1fbd12be257888a92573ef44a68fe88f8724ac3e191a9051e442a4f5cfe31f02049c7c3432da3aa450419691bc8313062489e481d8f162072485c67312152496490892524a248f44b489eb21e24584155824093d727ac32d910f1fe2410a4f5d1d31fe241d24b4c9691fd1242e48591f122c9222e25a8fe089e313c48e284f111150c9619289ea895f12bc2588fe493af275c8994a01a3a213d481749fb9ffe412c83a866f208527de4e790b093e74744885879d205d202e405903a8527429c858829321ad00f601e8dff06423a9a4f7d0d71f3242c434b85f293db3e1c1908fbc864b0c94825831f20a90c961958325223127ae83791390642456a4f4d0f121ce0c8482147c38f8624aa4f1d161064e46ea491cfe71fd2248c7f249df93be442c7d382b321fd277e4ef82a705523f924efd1a905563f4a49ed1d322c20ca483a47c3853a0a4c87f46f58dea403214fc93d053e1f0c8a049d985b627464938191048d230627891cb118240c2445c4f320610a7e49e888b053e474427b902e9337443c82183312209250e4cd8942939f401c33790a6935f26c44d78293221e0cb488249b1a3a60cb48dd49af935e0cb4887866f206526be882866f20510ba6496828105060ba4aad864b07c126ae34985f292871bd43e4898b0cdf1a5c33786b9103245c2138c94304e1266e3e482931317474c197907492f747ec5c0494392860a4c14f8fa692df0ca483b496b9e7e0a242fd86af0fad17ce33782ab0be6196a4b4cfbd1fe23e1a4a8cfbd1fd20ca47c3494d86463eca4a1d10b1fca0a4489f46438abe190a49ed1c31fc20a7c89d4247848e42c2493c93d124e450c18f9164927b456c8df8323227124d62c98ef6925744fc87382a92265249e19683272231242e36e8701124619d488548c189e647123e4d10f065e410a37ad033065e3ffa2bad00d024e412a278d15509ea13c4815433da27a3ecc095904a85b70b6c8a191190652412a16dc33d05b60c8c83c433da2ca0cbc82a4189a39a0cbc839400180020cf446086130f821e9c3d2863f23061bd4493868d031246045d7857527ea2e9c92b917d09e212cc27b917f1f8e056480b4575867a000446086130f8218fc493868d0dea460c3d287a7031246042ba919d0e5515d65d78ba724ae45f423f84b309ee2efc7e39017282617043e4857483132f4c012899b1216062480b49278002230430987c10f56205a485c017135e03ca47bc04d05e603cc8a680c90dbe49dc82e48f1854e0a3c7e387112245237611d90c091af24ec17548c985223f1a1dec3bd202d23168c08755853a45d2378c12b20b90cf637a80010c7e0cf446086130f821bc446287550b9626944a048c59182184c3e087a50002225c4628b75170e1cac19d8c4714e9231646086130f821eac000825b102d230631f8759178618fc37a8001112e09fc638800b2bb24d1c74c8b61080a205c5cd800d0c2a2ebc3468bbf034207844d28c630a6a1d4ca568bb6917b) (q (ReplayFast.packedGroup 6 0x2e41a780b9069a026c04380b9051605c4504819905da025c8e89031221a19bc3c087e70756225a04bc09b012e0bb433980d30332021c05c828b03d20b1c5f680631e4a0cf408c8191047e082c05580a10642376c34c8523065656643d88663284629b2195cddb140a11443b88f82864325ecacb89ae858f02e4043809b05da0b520f4c2ed0ce60a2c817910b21ae19d4aee819110ba26c43ff8ddb0ca247245008708812f066404d808701720bb419081710ce60bb4163824d05160cac19e823f047a071c04b80a103d2252c28380250e5907a60f4889707260184abb83ab81ca348a0f4d1990ee207a21c9c3e5112d0cf64e7878b21910cae4a1878b080d0c8616a80b8858f0a2c7a48f4b20ea40bc4c589f321ae048c19591c9047e08f47f291bb015606940e585570a3616a435481e98faa3e0a0ccc2ef013702e41a68171033202e404d8307058e19cc4e8871b03d206443b4831f84aa0c7c808813122bd09568dc8131205107a63b48ab0833302e41a680b901360c1c1638171033240c483b81231fcd06660b880b901360c1c1638087051607a4339920d13ae1a5c334878b0d722464480819923e241520ccc1230642404204dc0b9069a095404d846522c5026e05c808704aa066406480f501ba0cdc0b8867314120cf429889c702762094484948913a2147c2ab81190136173c2e188b5112d0cf633982f9051644d419e87db03221fe4878915f0efe20643a7433d8e3619ca0ccc673065a066212ac0b904aa41dc1a69163064219ca12ac0b9069a0be404380b905160cf434b86690ce627a44eb878b0d72246442a8254867b0a2c8b09075258e442a196c19121ad0b2634a8fde83d33f947de8f8709963f4a043c0b9069e021c05c82cd067a0cb416482ef072607a416d817087270b2419e80b9010e0cb417783ab22810b2605c8087067a0cb416490e7059a3ecc8a0828b060e446436f83930ed2022cab386d487270abc19ec34d01710cb605c8087059a3ecc16490e700664504145897310b6201c7d9904b00b205c419e87192161021e05c82cd0592021c7f391ab07260c1c818834d069e13d419686a11f06376c0f4893b239604c486c8191237a1164319432d810e02e41668fe7072640c41a6834f09ea19cc1fb832c89eb41dc09181708727021c05c82c9069a0bbc8b1839320ee1196339831f237a0fde0c890d88727443414592c6841f056c86c41e98d421192043c0b9069e0d3416682c90516021c183817103d20e4c1d586a11f06376c23287b11562064411f823d0416083ca1e83f70b2607441be863e87570a2c16482cd069a0d3c1c9830707560fb40c8897b29de56621f6c28b21b6401c85386dd07da57721d5c34d069e05c41648307059a2ac40c8823f047a083c4bd95990d9a0eac31f8be7118229aa1c9c3071f4e3e0433a95dd10ba1ffc1c98fe30e021b6c36e958d0ca23fa21c9cf812bba21743ff867509ea1c220f4c171060e093433980b9051607a419783930d423e0c91195870a361a7411f823d034a38cc470872d002200944a587d51dce37fc0918dd08d3b401c091903a87271f2437a81230d390cbe197902d024641ca197c13102563ffa0f4c6731b42368c7d38f811f0e1e74197832b1fc63fa47ef86a11f061f547cc823f047a0694773408781720d3417782af010e1cd43b480f505de0d34339834f05920cdc14587dd032208f40f487f921e2456c33a877f08b20e4c42e8d2d157a1ecc3ff91510a86457a3fcc31f0dbe441404595671c4507a6877831f03d11f7614587dba14e42ec36f808b2ace1d1a39ac673059a1c6e445869583223e62043c0b9069a0d3c1778673059a0b2414589e9010e27b402d80330efe216c40386950e3308fc0db808d076b12a42ac40878cea0d34339834f059a0b2414583b500661dfc42d885d100e1ffc04386d1a0e60c848af408780b60d34339834f05161a5411f81b7010e0234095886d0dbe415234ac7db207519ce5c3806119350ed67d38fe31f0e3ef433a83210dbe247c38c9242855f2764427417194ea018455e40b99b620abc0b880b9000219cc63c83b518fa561431f93472bb231c42db8c3d001a205c5eb912918da2ad4298882d08e20554460467394ae0002286c50d1ee117ce8c19123230245d482e914d099719a440e44ad9dea3bcc25642af817205c415784cb1b6231e4000806118be31f4ac285b70c7e4d1caec8c71187a003440b8bd7156a44a463685310a7e136463345bba4e21fda2bcc78b0be5132e6d883b582e231e405c800100c2317c63e9585034e16dca5b8c711d3210140068c3d17ae18540d09129242222d4416857902fe08bc58342af9b6205c4788958485433ef4185834310f64944ab0869482e302e41da912302e20a5e89f82af226505c66d883b522820a5c05c86d7099644ec33984a91d523a9c89191330542439c02386830b761b448a1900d02e21fe433f43b581720ed4462829985320a548d443b5852e0ed405c87dd052a36c40028683008e16ec78688af1e4646ac368846b08e246b48d3830520421cd438d906a8fbb02e48c18297076a1f7418290171b6222bc2dd8f0d0bb246148bf871b20b91f7605c8ef3052e0ed40028683008e36c4368478f8f1e1e443ee46d1915e1b5c368847109a654b40aa8064853f0a7c87b47dda772217a14bc0b90fba) (ReplayFast.packedGroup 6 0x5ba003c007041e001c00182f9221a028414582c305820d348e891ab1fce196c3c5803310b6217440388fb020a056c3239077076a016404681b7047e43620add1d1239612d435f4105a3a226ac8ea40a18006051400382f9221a02848e8810502b604aa050c2f90142000a0ccc77b19b9056e15491aa81171e3c0f9400785f2000c045834d000e199c51287110c7a174405cc1a90d621abc9d887c10bca02e2003c08b000e277c095c34d1b62282a045c0070006022c4bc815b06aa04ac14582bb00da191c0fe8eff141205c40cc87db047e04649e0959882b7056c1a78a2105f2039e0738f988257000c0458979000e0d5414582bb025618fc00186ad059205c4339800304121564144889b0122225c11e8061207603e460242c9ab321d5c4bf412b80061ab4504817103320b24095823d01220b761048288825740ec09590d485931c9c39595990de64e3c29441999f7a3e9c7f28fe31fa61b7c33a878b0a86151438194350d7d051635682090509022e0038003020a0aec160808b028a213c061817d21ae436c85390c90d2615e20bec06d047e064408c8157a7f2566208cd39d13020a22061cfbd01863fa2045c007020a0d3c0038003020a18fc16082bb141205c44278951011614c408c855504122444224896a82331cfcacc8757146e522448286c11dde2494485408b811641e409591cc8117022c2a190730652457a082c10502ae0d52082ca2106aa05140ad884f05f22544073c3cf21ad030e19382c88173179c7c4408b8dba02e419490750116410a05cd0f122c2022e155808a800f001c17c800305860d44050c0ff001e006486f4087953e2b3c38b8ad6800f000c16186a70e22000c161800714420be400182c306aa056c85382a7219100b610480fe800f000c161835502b63e62001c0b90516021c0008061000e450489180a10f02000c016913f05ae0b440618305201a1764825819906b5030e16882d708e20a2c1f8402d8006021c05c8471000e4504000806102fa00b402681190192050c079402d8172021c003800302fa0284366846b08e244cc3c09123000201841458303059e010c2ec815505c600b41a1823910fe06dc44c83d4800702843c080072282021c891800100c202e414580c3060a0c248068105227e06642e3835b069644f4825812f1f6642c434c80e70006450a0ccc6690655041600380c3201a021c18480a12282000403080b90d9a0e4469140c3800e4504043800100c202e4145810503320b441799135018506660cc81058142001c8a080870002018405c8369008604140ac8d2328861b5208cc28b077902860039141010e448c000806101720a2c0508119060a0c24806817d227e19a416e91330bb21e2c825835b065721fc43e891b12021afc35c84a90722454216ec0070172021c08c82d702fb4504891900d06120004030828b05963ecc097834b10fa240416e935d09ee0e4489e84c52275046605080072282021c000806101720a2c0be832b023211c41f8c15505e60ce4061411982320cae0be80a1010e0cac05c417d800e02848a080870002018405c828b059e11c40be8143077b0bcc061417d809a450417995610187448c88c904b0a1a3fdc06140a181420ef40039141010e000403080b92b321e9431f87c10c2a348c45a85a122761b541e48159015605f21dec36901410e4627b925722750da605c80071f66021c167804d06d203241c880f286d3001c8a08087224602e4145904b08960bcc88c42dd8e0a18ec38440af93861f02016c175015e22ca003c0b9005a001c76d40af844a10c416e80ae825304a41de434195aa2b4c4028acb0b6e10dc6388e99001a2a0c54f86152252494c29884f08673032419c42e388d622cc34f8776800f0b8c01680870002018405c828b0656001c04380b9005a0b8c168832b85960c0c23880cd02aa553a150c5b5122500b60168db1014107a630083f101ae1cb2050c0870612000403080b92b321e943e0861524a60b8c16583930542348a016c0a1010e07a40a08155005a40ec18a867283d302e4043800101420184145832a800f0bcc89a8006820b0b2c08240a1868202e404382d7059e028417981e9028e0e120f4c00100c2348c50486cd108a347c29f91c1079244b469540a18682021c0008061017205c41458d23059e013417980f3014203240f486cd288615642488e268683021c00080612b321e9431f87c10c2a16841a0836902b205543a38d2286d3021c05c82d70682021c00095990f4a1f0430a88b50c7e16842f480b905164aac8f6825b06d10e16286867286d31cfc000812101ba01845048d230b5a0da4298815d0a923494a5184810906429ca0490c086d303741b481430e8d0da62d684a90242384c692853529463f8c884805b2b210d06043800100c202e414582e30657553c89a80cd06060b2c00343218a1a1912171c0b9010e393a163c3850fde3e041a09032855b049481d42a19b761e2c8e88369205d09ce2e8823e8417460c87b8fc722fe45f42588572800f14342f9834310fe21ec43192510416247c83b907501261a5c003827284174584171905483d30134050850d03d216ec34041e9a30623dc34b91808333021c16b80b88233021c16880b881430a847e3409b8de245fa04bc2ad2181021e05c834d010e025c89f863f22661e2c3ac8392812f))) (q (ReplayFast.packedGroup 6 0x16dc39f87c10bd218542d088b5037219b49ec810500ce384c76f41b980c2348c3d28ded01ba34b44438f7b0b26168c357800d19360a2403680670a5e349429a94a322520f2460284d702ba08620a2c0070606024c0018a39028a055e3b794812ab61ebc6c341458006001c1818093147200040308c5f115e221c0b286af0e2100b60038001000600b41828309028a055c0d782bf057a11c42358185087204a411c8d9f068106be51c81b882af05140ab876f000e00b4184800100c2000c55e81af057e0af48cc823f04be43020d7c007028a00b4182800314720514a418157800e00040a287a50f82185445a802d0612494c6ca8061000634b455e8d2301ca23045da90070aaa077c11e841719ea10fc0d741459b62001c001802d060a024c1848805028a0af40948471030a11aa0a2c007005a2014547958506762be480b402d805a096c0a2800700060c0c104866c828b03740038001000605140ab8e93296e003412182f308e211ac0e38439041632dc64a8be30c12077c8d09468848705140ab94b71d26001c0018d870ca60b720abc145000e000c0ab82f308e211ac0e3820b1b622a3a105c31116e1055e6d88805000e0c0c066802d02ae553c16c4157800e00b41818145000611ac23881c70a9a055c066828b04960b149d180f30bd2013c48883ff0415055e31f80cd0ca61954aa78500828b000c0499483110e1abc3bd82dc805b000c0a28157005a0bcc003800308e211ac0e38db103e6083ea5b8cdc83e72a3cac2880506762dc20e3c06d04263bfa0adc7bb230245d41598fc682af00b4179800702ae044c4279185229a43041948397047900b600380030606056c01681b9000e36c40be41b9a96e0ba20beca8f2b0a201419d850921ed059615190f71f8e0aac8c041579b62055a0adc0070002018450d8c5f06060334001824b02b6277c851911500ce010c9e481c70dfe08f401581cb0aca500c79c836f07524e74443415b800e00040308c5f00061a9c08990f711e245d2095c3cb04863bca062cfc720ba45d48be91810f16233204dc4c91f8d01661ff809b1f8d00b60168002800f000c00380c50d5a3e0c02c81058d1e07f202cc0590006001c06286ad1f060d341a782ef05820b0c0b881050ede466411f81238d3a3e62082c0590006001c1a7834d02e20bbc16188970726018469180e506bd031602c834f00b20d3402c800705da0bbc06283ed21b10316003800305de01641618171058208f40be809316ca1be448880bb865e27aa049cdb12b31021e35380ff00e6293a02cc003000e016402ec6ad14723e0a02cc05900ba0d445108003000e0bbc17689df0e22058c32586af27d6566431f875729ca29b202ec003000e0d5409582ef05da0174a5b89df0e221abc0438af9273a2902043d02f20120aa4810405d8256000c00382ed0c7a277a02cc00304961a9c7c6805d01fe142c2a6800f00e601c402c8351115e1dcc31f94f527461d5c3c887150bca179ca97899c80b3000c003850b01fe00642f0807100e601747c686a706aa0164001800706aa142c07f80190bc201c40398f8d05de0bb40958087011a1dcc52585ef122102363539510810f14b41978087221e0a9c8d640599fd236847c38da300660f4c7ef864d085e0baa019c3311511001e0018007060e0aec0198059011a25e47f3809306a2000c356828500e2007c00782e523a23d347a7824b0c7e36c41bf868d02de566484f93a723561c843bd80af0f160acc0dc836314da2c242e8854e8127000c0038307057602341aa803305ca024c818408d806601648e8800722c6000c18382bb01763f9c0628351011a2882062c0330006001c183916300b2474405d8fe705760d54046812a817747547a68f4f057618f438880bb06a2052c4b7884e8177011c03380692b8a02c202cc0331e9a3d3c0018007060e0aec35385990b36173c02c82e5014303fc3b9807106c5023615991aa806702ec1a88007060e000c15d80330d5a4764172828500e601c40509587011a007c0078979049618fc34693a7015e29b40b28883144102ee0018007060e0aec01983550d5a4764172828500e601c40509587011a007c0078979049618fc9a38db10d1a0dec393872b274e1bcc057918f0ab2136c74a84670d3a2012046c59b011a12a40628dff1ba23d0433f80bb024600bc27b882e8143000c0038307057600cc356828500e201cc17289791b4636840468fe501420d447e9878b1b620e4a050c003006625e4003830705760b947c0835501274d1c6d88af8811b1a0c1e940338006001c18382bb0066023402c835114420d4433983070c7e024c15983e702a62ad45364093812624f2046c0330006001c18382bb06a219cc04687110d5e028205cd1970f3502866d88886811b030c4a840338006001c18382bb006602341aa812b00ee000c003830705760d5405c82b3014246b48ab832714b2468a050c0a1204102e68e98007205e000c18382bb06aa028452c89e28143444c5c34093a3a60cb44f1408d8006001c18382bb011a019c0348047016217441b080b90c79023601980071fca3e047de80bd011a3ef4491892124a2030c049408d9fd225a44a88875153e2e1c3ff80e50f41016612586a70d063e342a6859927464e9c5b489e48067000c7c6854d000e0c1c34186a7049618fc9d193a716d2) (q (ReplayFast.packedGroup 6 0x11c0d7814d232e1d644ae890c825f000438582af035a016c0638689049202cc0238ecf241e11cc9cf40c5a2fa13cc8bf40bd85fe05e42ac818681670abc02d9483057622f202dc00101da016c05e80c5025e08f40598f0908e205240b0850d0f4a4fac2d1852d259232a46528cb111ca3282059c001018e016c097823d018a02f4ac580470d1209249f5870b009a0f8423b802921d202ca097c23d018a03b40638249000231c4183812e847b03140638001049207264af804c818b016c0769599053e3214063825b01890386817902d2aee150c6b940c58002031c076805b017a566414f82ff008e5614767847103920a5c13f40bd80b6031c1658f1100b6031c165800500020bfc02380ed2b320a7c6428ecf00ca11c40e4823d00123bca02dc0ed018e000402d80c50f8e038405e812104ee113c17f824284ef016c07680c50f8e03840e382d7113902f602d80ed05ae02f2097c9dd009902f607680c5017a016c3e380e1038e031c1248001034e30f421c8306817b016c07680c50f8e03840e380c700020bfc066827705de04bc4958fbd017a3f92070d123229a46147e3827506d9031602d80ed01c2071c0624243838e0b2412141c784ea0ac2070d12304ea031616b958480b703b40638001038e016c78887a5255648d412482f30a9200a4026405b838e04840769599053e113c01a80c5054a090c1a5805b0fe221fc43182c722860c2c8b2405bab32113c121834904fe1fc443f887b10c6494454682c701c2450c8b282e100b61902152c0ed0575071e0e38303054e031c17180ed08d610e4a5b82a50f8e0a2c12480010f4a4aac91a82f30a620c1c13b830500190c1e28681c500990c1654f8be3197a32dc09281a123262e1a0e3c0ed054e1f1c171828b038d0c0e15282a70f8e0b8c14580ed038e033413b812f1fa6118c3f842f3a7d6168c2c987a50b7a135a153c2e3051603b4063880505d2061c15380c485df219481942a7ab32113c40285550a060a9c09787f0818b03b40628a8e85d30bfc00042e381da3c4415d958485bb058423842b185623eca05ec0bd0e750b261a587f110fe218c163914322ca474c18587f6858f45a44c742bb882a202214bc2bb05320a5a15dd1230eaa4062153d033201a40447c086e50ad9061e0c38fc7202e04c48bf42a580020bfc0634277a0664034808836d1f01071e0e391228487405c163900c81db000417d80c7818e09dc121830101da0a8e9618470853f143454742918e5e031213bc0ed04860c0406381ad04bf050416741c7a29a46141b68fc681db090c18080c70516097c16782d108d603b40ba89bb1f5a483c50981c684bf031c121830104be06b2076c50d124e031439780ed13760b3a12fc0c90df5090e063834d055d071e89e9109239a41cc39b91c082f3547456940cd957a2b543f38ad2818f031c0e3830102f2033461e4179838e0c040638179000230f42868927018a0324035825f04862a4c1cf89cd13961c2c386882d2646281c2aa84190ab1097eac28439038a530402642439d4e0c5c7a841c7818e276461e40c7818e0c0401881c702f2031c1808031012611c4235815701da26ec286920f142602ba11ec7f30dae134ca9640c7818e25340af8a7e818f1f0c0bc8243129a520c3c0844f14fe119c493823d000e1f346ba87cd018d091e7538e85051e3c8a063cad70fd2255c47c871d0a0614f40638a0c84871f0c78889d9151d08f68d19139051e441210fd54b16a50866948875a838f05540dcd5c1214d05e60bc88bd290622720bcc2af060206b401881af0282024c457948302f106be03181ad8a1a213a0bcc093006206b40578157043e54742a18a6a82af0a7c89140cd8a1a050c12340c5a24645341919184815f45fc48e913c81270a9489189e1230100c61488031224501363868b7e805b4a44a154007a286443c14791ac8007050c0e34001819a0004001809302ae096c0d740019b620334003830502ae024c0168121000605e414582bf057a11c41178229028611ac2198305009a000431f87a51d321cfc34680af0c2a03140ea868b0bfa2f545a94179800e055c049800308d610dc66e41579b62024c066815705e63b6c00181572a2e5614001808d019a18fc39f8093005a001c238846b02b605241178229080a18f44c88763085e3d740bc4157819a18fc3468d95012600b409080070006092c182804d02ae0a2c15f82bd08e2050c54789b304161ab439587272b0e4e9c2738e130cc602bc54681d5018a35f434586c882af5614046881502b503366d8800706120c0c049802d0006055c0d782190006001c016809306120c0c0ab81af019a1a9c162847108d6057421984371b0e1cb499b864d0dee03c403986cf0fae164c05784d682af001c1848093005a000c0ab81b90433324423841b98006001c1819517012600b418481570c7e1cfc12586a723da0b14238846b028608bc1148405110a15347ae93a30c2a05e4a7b9337201e53420bcc3db04ed055eac2808d028b27240b240939b62051412d81450c7e024c3d287c106f6179c0018ded1b2a1894003800100c2286c0168c5f115e0dfc0bc8157060a28e44438f7b1269055e12580ef00ce056a0a2c093000e00040308a1b00060c0c0a281570d5a21620a2c145000e0c24181809300020184696802d00060e4c31f8d950f4a) (ReplayFast.packedGroup 6 0x1cb4008802501ae1f4c3ea86250e1a47a4331856324fe08e42e887071d0d06d600380210aaa146c02d87232aa615640c486250002092417f82f50a1a2a7c4ee812923d2011c03284cf24bd065631287d303d106260108001000e016c15382bb0ab211ac23882d7087222ea010c001000e016c37481890e521aa495e81b5055e000400386e903121ca402d86a9257a0a9c15d854f2b163c240da8093187a143439680110f4a036431280d70cc64d1c01081950e7106d600082f5036a14340a88470836b00040038189054e0aec2a78f0905910626000800700b60a9c15d86250e46147c28b851b0a920b1c16e809303120ab461e84390faa1f4c21984370a1a1cb400c8021004a035c238822f036a0b868f486630ac6175216ec001000e0a9c15d82c70a3e0bd428682c9987a0b7405e42c792b63c8215dc6a10fe63da42688e4e8563226c2a742af828e376c18042a7a736016c3b78001000e1a8415392ff099a4e12156c24d0a1a26f2153c2a700b61dbc61f8558854f001c00086e90d421ca42a493011b22058472742a58ede17fa02dc007000223f49cd805a853f1994991874d271208e214ac45705290a5e501823500590a5641085d32a9e008c146d291121906b60bc812583222b32059c23517bd016e0598001000e5664146812511fa016c00080b32b320a34092800711fa06b45ec880505232a3457c80e0835b0ce40a082ff05a504961468001035a049414682d101650a36acc834d016509de18f888a84eb31b463b8c67091e11fc0b94243a74e1cf48f442418052153c99185fe825f04bc3c989cd25210726000812900b2568c97d8b78837319f490781270a5217a42fa85fb005a1efc00a80650f1d02ce059939b024b000447e80068167001c0008df12b32561409280bd0166321400080071be256140928093035b0bd414f40b38002001c6f89585024a024c17f8af901650496ac28df105f61f0a02dc47102920b5a01fc05b024a00fa07dc0fb202d06ae0a4850f218105ce815913b220e19bc8e1413380c22c0462b8c5518ba27e462d40c5818a405a096c1ab2b4d049e23c847b02e5016e0968ffe800f000402d800702663a4c91781268313069c3f98092826b15340264133800e000402d824d024e48bc3d894810391049e003800100b61534126804c81db1bbc12693412ab648ba01fd05d024e45fa003c00100b60bd4076800705a2001c0768093000e5614000805b049a1bbc4e6803e825b405c096902c807f115c01f41318032540a07dc093224643dc337918081d70ab486040af93ee435a01fc8610f29001e02d800105ea00fc0768131000e11c402d85d90516000417b844f1f5a02bc0908161026606b2057c1311f5a000433e805b0dde03b401f80070bb21534235847105ee113c126920f035a02bc36686c526464a443cb93890b2214b411c8fc3031205d2057c805151a049406240078002016c098803f01da0bdc05780fb05ba3eb4000867d00b60bdc090844f049a1764238846b035a08bc1148405000e03aa07dcfad1e1a04d2057c1311f5a000433e805b0dde00fc07682f7241e04d44ae824d2646176423880af0b9e1b0c94e40af8da602d435282250a5a3f0c05780fb20e504d6ac28a8d026a02bc27995bc826700e4459834710fe48f443181330482439c8878ee3208504ce89d8687238d00e687b80c520ba45f401c82412a7655e2092c133024a41ca003c0af2b7a13cc01d844f0bb2001c0ab8679068e21f440695790c2d06b680b9033201a04d42c28ffe807f04c4000867d00b61bbc12695991f5a090c0dc86cd0d8a029404f803f0a9e05340d6403f8d8a1b348968781000219f44ae932317be4a449d38a6b0e621e5c3df85910bd2149c5048799225e28dc84e91c1239e11fc01f41b9848604c40008fad00b60bc417b88bd2b7a04d413a8161037109d605784f314d5090e09880011f5a016c178920f02f2090c057910922fe473489e91c104820c5c42a849d234d090e5358543141104d680b900d051a4022098c0ed059e04d407680310262000402d86ef049a0bdc0e38243038e000433e847102a2153499187590f2e16442668b450a9d090e00082f70cfa1bbc1268a93025215642aa959f0d861304311808f025e16a441e846a838f31e40638a9302da05a4117822901ea2c1c5ba8bd703b25074424883f0aba26b40bd922b18ed04d60768031059e22f2098c0ed00620b3cac240ed80020bc402d40c7818e03b48bf81351fc503b609881331f8d031e80b81351f0102ce80b900d052a408202dc05b27360004063805b01da0bec059868904920b2c38584711f5a11ac8968405038e562c0a4822903aa143411ecb87161e2fc45f141c7a41e25749919385273e28fa076c0ed04b6031a0d6c54d274e4a4499187bf0f2e17a443b40ed81da06b400080c70d1202cc02d8249057611c4235822f045210140758151035f143461e40eb92ba192407541ad81da0004063805b0e16000417f868904920aec54981872b3e4e14097c9cd264502e602380b8817b09d40e391228167016c9cd805b29060abc06381ad01660b2c36680bd025e0544148884e825f031c02d80b30d9a1b14000870b0d1209244ae932325224e9c3cb87bf0b2217a42938a092262281c42740bd817a0002059c0010e16031c15781ad00b61a24124812f0166))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc15140d3803a0004003805b0c4a004400b876f25ee05a40b580d3070a0bd401c40d38cfa1a849808af309a6130c2eb830d0529007600b801100020074457889d012602f40a6806f85ea0c8200ec05b0002001c374801d0a3e07a201cc09314410076000800700b6005c00e82b10002001c02d8017003a1c8c2a4803900de0004389912d0f02005c17a809304e901be02d8001000e1ba4180850d13ba13ba01cc0010e1a001c02d8011002e007437480bd0bae1c8c010c549025e174c2e2813316e9007637486a12602152426680290bae586a00bc00100420bf4010828b0022016c00380010072038417880d305f61c343b4810d002e007486b833d2161007600880070002016c3d281910fb21aa43ba806f0129005e3b793b70f2a226c8cc801d0e9a28143ef801713e9043608692f703221e044f790a681c300e4010828b0022000406982f105f606249cd8645019a275c90681b913d21e2c2ba866f01c2354a0c4c0010042004406982f10072016c2ac81890156226c322823f10150626000802105f600e416a41259a5e01845e4410f89b212bc68f8d3d0fce34ea06bcb3f287100e60108011000e000416686a1250a00e4178851f01a6035c086c645019a0b6c092827681af0004010801101a6001c35092850072147c166805b25ee0644566817081a70d3c01040398042000400386a1250a0b3433e805b00220d3c06982f10071034e008805b0002001c37480bb024e033401e896d005900f62f4818880731a8431285590d9a1914066803d064a048c3ea882b0219008602d80110002001c01080390d421c8c17b86730a1a0b5c0a095a880730004010825b05ee00e41699135011f00441c240398042096c5b3800100420bdc04780070dd2004402d825b0072049c28686450ede1b3416788212712276c948408f8002008417b801104b619cc12f850c80df282452687e7143100e6010805b000e096c01c86a10e4634d4169403980020084008805b000e1ba401c95530ab20bdc286864513ba1dbcacf86cd2222276c97340398042096c0ac82ce8043016c0088007004200e412d830100de1c8c354855102e501be12d8301049a001c02d80390042035c6ed80d3011e57f40378f2505a5023e008805b0002033404a80c70eea50fc792406f8002023c003870d1bb61ba4394852300de093402d876f25ee043c1f58639032a0a9c3dc824281af000400386e90e52096c180824d00b600e40108011024e00fc06b80cc82e700fc0b840398042016c0088001000e00e418085552aa615643918517021e0334094920f05a1043e12692f70d9a0a943dc8245032900e612480210022016c00080070dd20bd42aa95530ab21c8c286864513ba1b3494882a48043001c12d8001004200e2085d1311a7635342998d60814b22d45df409592be47a2010c12100b60a2c00080070dd21e0497b80a5021e0c0408587290d420b4c04a80a90042376c069843f023d00863488713004205cc4fd88a3227e403445f913c8217043c180824d014a016c97b87a50c4a000400386e90e46506412e810b0a46376ca9983ef0e1a12fc33189f5091e0a9a12ec12701af4a4459f80d70a51043e00080070dd2043c39486a12735043e00080a50022016c00386e90e460a640858111021e5064391868904924bdc3b787a50dd2495c12e82a7252227d41218e9f06e60dd422142a79462523c5138a4508fe1582151d29127120b7a14cc249024e05a494882cb0f29029600080070dd2096c05287290d4236e416940a584b6016c00387232832145c167809f014a0c0402d800705a20004389912d25ee023c0ca87b903050a5653c85a883d31ca435082b08023004402d80010016119c17d8a7f0af906e6368913c836b1ba435093010e521494244403985a20b3c3508f6a804300e480b4011800206d400382951be206e402d8c71268e00340088093187a2a4c63e8c7918da2f5c2db916e8023016c003800b0faa00440dc8c71130600040da82951be21ba4124868905fe0bd40f4811b0e4652b43a8816f24a6090c0ea83791c5622c4010829918790a5602d8007268e096c1a28001000e1a840da8f6904b6016c0dc8c7108e222ec16741e98a1a00fc54f41b9836a004402d8007000206e46f881e90126069c20284390fa62f5c238822f052a2dd20f4c0011be20bfc17a87a518e2002caec9347080a0034238822f03d2052405e8b7517ae0a565838bf110e507a62868169197a32545878be300ee54143fe41b984c606d400080070d423da40548e4e836b004402d800700021dbc96681b5052a07a40dc8d9f012630f463c8b0718a231b4549882d0b721ef48bf913d17ae1a8c18983150872551c21d907a83731dbc31286e90d424c043948c711306173c24f867d08e21e5c14f8757002a53040dc899c852b06d402d876f0022000400386e9187e115c23584710872260c12d82d1059e1a8414a85d7053d06d602d80110002001c0da81e927364b3437486a126021ca42e784e9060203c47fc89c923b907a69cd876f1466173c9c241b5a59a1ba4235825b05460b4418082cf0bae1a8418685d90df21ca40ca81898a521ee406bc5912701008671588b106164574847856922cd004600380210aaa146c28b805b0e46554c2ac818900020a9c15d846b08e210e43ea8433036a024c1568c3d0a1a) (q (ReplayFast.packedGroup 6 0x460088528812707e486b408f8d5a092c6f8808f2601017602e8025000e02c404940c79a6201845e54093812601742a68025000e00040639599117a115c42782f105f61c2c1f380d3127a0aa405ec0bd221d034e12586a701931b4c2e7828c818f0d4404940bda0860ca4878409380ba00940038093016306649f5409381260094acc800100ba001c9cd84570a9a026e12586a70da6173c385828c812701740128007041e11c4235805d004a001c000809301621534377888501360bd4ac28383222a277c3dc87b70e22058431e86b10d5e14b41d680d9081a04ac2fc87d0816300042a686ef08d622149cd809b84961a9c33e80210fe5024e235854d000e092c000820b06022a3c344870b27361d64353850b274e0eba043c15b2b0901760038001004a01740498001000e0bec3568285003e1ba439382e50ef6561c4bc824b0f4a1c348f487d90ac64b54043802113be2272049c6ad0dd21c9c9a382e480bb001c012800100ba0c0434486e90d5a0b9408189c0811f152470985cf024e17a410c406f8d5a49ac1724025869e009202bc057205501ae8d6902122d2455a02bd1c722d24572019c67b281100c683a830f22c1009601880250a9a001c125804d00010096019802512be00c43d280010dd2001c125870d2a9200c4019802500021ba400386ad0496025412d816f00d5013e4df86ad051650041a2805700ce3da4254804e80d71ba43568729167e4c6470983a31ed20d1202dc12514121f9c01cc3c91a55009601880070d5a0004374824b25ee115c01c88850042007c01288d7051100e600084570dd2001c35680310e52506401c866108ee27746be8a2f291e11fc51340398002115c37480070d5a00c43b7824b27aa4a4432482bf27120c0407881828067001c01880010dd21ab400587d5268e5004007801f00e600cc033824b0e52006c00c95d918e21e946f6862508e208bc0f6803902ba14a40b78b3e809f564404d403982d2152428b82e080671e946f6862504964a443218c39030500c6000800713660074125803105ee082c4278a8f08ae11ac2388649080a05d4117823d03a900c6000800713660074018867304160bd438686ef2b320a2c12580391336013c32a94e701521c4c01987ac809f092c991929127aa00b49419389058a17b40b38221047500e612586ef0e1a221401086a7273500ce01c9185006645ea01cc31d063246fa018c001000e26cc00e8031151e00e410586ef049611ac23888850452013c35386b104f609f416c844d070602a404f81610f560fbc17387b90a5a00ac275810b0aca3d1c300404f8002001c4d9801d00622a3c105846b110a00e4377824b02de0e0a01cc2f5041500c6000870b0002001c4d9847108d6007400b8301110a092c22b93230452008432a86a70d6209ec3a5862d0f3611343dc81610b1a163c296859680434c8c9488242803b092c37486ad0a3a20c43324017857e4e6a008c5910b464442003c0170022000400e82ff000e22bc44e82fd0125001e0008017003a0bfc008800705fa008401c80930062554c0898c79105a45fa01cc0210002016c0088017003a0bf497b876f05fe001c37486a12602173c3948039019201ac9df830d048e272a01cc2f705fe00c4286959b02ad00860008011002e007417e82ff004200e2018c2f7035d0086000805b0022005c00e82fd0f4a001c33e8021006205040da8b79009e02f2018c001003a0bdc0474021a6020bfc06e86fd02b21aec2a48031225a2dd40308c5718ba31646bd8c5a803b005c008801d06aa00040088017003a0bec511801d002e004400082fb0042052c037814b02a6000400b805b0e1a1e9400386e90d424c040da87290b9e02c400a91dd017b270c98540b188ee001c00080172602173c350805b0dd2586a010c0210002005c008801d05f602c40af8293144102c6000801d002e004417d806f84e22882031c1270e524b9c94880d6804300840938001002e007438682fb000e1ba435093010e52173c709849f0bd22cfc0168757002a26740af8a7f13950086000801d002e0bec003816300c609c44e58001003a005c008805b05f6058c003806304e214c438686e90dfa0084391854f0482173cad0873f0eae11f45ba806101be316c62b8c5d18b23bbc27194168043000400e801700220bec0b1800700c609c438686e900421ca2031c6e90d42200c980401d80b61e9400b80110002001c374801d00de22bc44e8093017a011c96482f524a60c84aa980631d9e02c42e88dc309a901be00e80170022016c003800125ee01bc34d95530ede1e042eb80d3022603ec06380630171031e06380bd1525034e3b786e90d424c0418687290b9e14949df8639091220f410b8301130613ba037c01d002201bc0b9805b0ede567c3ac879280df001c00080170bae1ba4350930100de049c9488b3f285a1ca2037c001002e0074008920f02522a7c28682f500622dd40308a8a803b005c008801d115e227405e81ab00dd02be37480950e522ecc0818111088501be00b8011003a22bc44e809300de000200ec01d0002001c02d8011002e034c070876f0f02043403181490172024c057410d803a0004003805b0022005c06980e1017a2882070d2f70ede1894374867d0d424c0439485cf0bae04440708af3270e110c7ed87b481c31ba435081b502da) (ReplayFast.packedGroup 6 0x7a010c10516d5007e0078001002e0c049178007002201b4386801f2b322924082899701d9007e00780070002005c180922f00da53dc99b401785d2005c0088007001e01b4000801f2b3203343d28187208a00ca00fc0170002001c00782bf0d120044036824b08e211ac92d89c5042600843118e65022a071401880d5100a061c00f899f1386157c3a886630dd619943d58232803f20140c38559005a3a1a00bc011000e003c03680172b321e9400f8033a7d63dec18d401f8022005c00382bf00021a24007824b0dd21ab4822895f0cca1d4492984d900b6470c08791c0802f0004003800f05ea0afc008828b00da11c42358151045200844ae8031002e1a2402a89c3057e01b4125916b0092494c2e18751279a137408f859d0d6203443758664802f048400b84d9003d00c621b831b27d5007e00f8a8f151a031403581ef0f1612cc69e40218dd21ab4393843703f9005e7e38fbd1fd245a47c04011800e004400b400388d6176423880030601005e00780171e6219c43b9800704f60b6400080210062115c036824b00664bdc47e867302f2013c1808fb92aba15644ae8649274e2de401f8b19100204fc68f403f88ae271401f87b9271208fa01fc6230a420a5c37685268067003c00b8f310042001c00083a30066520c3d284410dd212fc0e2862c8067003c00b8f310ce2001c13d82d900020084018824b02f2013c18080030ab24f5c58c94c71a3e07d4596403180da11ac23881850006084c18082bf023208e2010c00108ae003c003824b002e3cc413d8671006224ec9178301028e128c97b948307461ba415380208063003c00b8f310ce2001c13d82d90062048400084570516092c47e8673007e0e8c02783011f72051c0a1895d27ae114c5968d1f0c9201f45bc813f214e00cc869404f8dde48bc059823506e100fe0008457001e001c125803f0602051c0a1895d163234b468f8649146e2de453583c90ac100fe3778235004100f60308ba68063003c003800108d611c400180171e620c04217922e802f005c003402582820af4180401f80ae45f200ec7110d5e019c07f8119148100661758300801f001c0078019058225e4058854d00ce03fc41d800105f6009417880d92b0a2a3c05e893d05520f9a00cc007001e019c01280010032007438880ff0d5a02c40f982f502f9007600c80070496000400e854d003e0134acc401f803a003c00382bd058a007c9f594b70d5e42fa00fc00f08e211ac00e801f003200940008a8f04160bdc01f89110ab21be405588b6803f153400c8025000e092c000804d100900760078007057a0b1400c8067004a092c00086e90d5a0d14ac387270ef64d1c3d28ded0fb2022400e895f0e1a025412185630f72032caa7401d858a0af41a286e90d5a1c9c9a380cd007e007c0704019800e003c033802500020064388883b01fe195c06c4019801e001c008c2c52735003e0088025000e0004007808d0032007417e8001004a00440078007011a006400e803101ae0b94ac2934711390076094835501d6282a00cc0cd100a4d1c66e400f8002006417e8001003200440128007049600c437486ad0e52561c0078727019a1e946f6809700b2156428d801c8063000417b8011000e092c2a6820b009a2a3a007c00100320bdc0088025000e1ba43568727268e002c3d28ded001e0bfc16c400fa80201cc00786e90d5a1c9c3ea958704963da415f830d2a5e125402c8a9f009e35f200cc011004a001c12580010032566406687a51bda02ec0918135003f15542ac849f2b32189412586ad003b02542b1877504e616a200cc34d00220094003824b000204a440281350002001c00880250252033440293472bb200643d28ded0016189454f824b0dd21ab439487d528021174007801f00e60c0434494ad08e2158c3a885a9003a00c454c84d91afa50945624031825203344028c710ab200b62e88238803b00c48c040198d4e0afc144830100323c72008c025000e000402e801106aa00b44d9867302f2007409482f7041500b612592f7016233743d286e90d5a1ca41d1828508ae12fc00f89f48023000400882fd007a0174012805902e1004602e8025000e092c000802d007a049c05d817929061ba4356872900c601bc008403d80ba00b40128007049603ec000402d804a001c12580010d4e19f436680d30dd223f43948559007a049c016405d800203c417e8001000e0094078805d01360bfc0b281c9152501760788007002e312c000845705ee0094003824b0d4e0b0c366846b08e21564093810b00ba1ba414f410b887205d447e820a81f71c3438595a32b3e11dc4a040f18002001c078939b013719f407f801f013503c60008007004a4e6c22b824b0d4e0b0c15f86cd08d60c0437788850ab2049c01040eb85f6277a070c0eb200d0366125845727aa4c8c52140d782520bfc0b240d38a9a001c16282c3000219f4353802504961b3459281790ab2016202ec54d000e000433e86a7004a092c385829e804b000402e82fd0049023e4ef958480df4a4459f4025804a001c06980b10002009402e82ff000e1ba435687290e220a1400f808f02ca035c44e806f034d035e37486ad04964f52047c6e90cfa023a069c05d00020bdc01282ff000e26cc00e820b109e30f454781450d4e19f407f850b0da601c43b985cf0255))) (q (ReplayFast.packedGroup 6 0x8940d281cd242e05ec0c7818b0dae02dc2be809d024218a4444824b05ca327c14185590caa129c7808d371d4902de1128470816302c436b40b38042089423640b18ae255b40e9409f83e2420a04dc08d0c52026c402409d86fe30c204dc021044a3642048c64d1b0d023604480211ba608942e98471270a36c43ac876d05f63c02044c4e5004101961a68b028087023459c402181120194048862900c2008403380cd0f4a4b24691920b116900860448065012201842c480431a561d640bf8a472aae22e410e8020812318a4304959900ce05e46d880b10dfa56ac0728543120a20fc46984ff09fa177c23e807b225a28da032c09100ca026c04487a510d64b2445a800d013a1cfc9c983c50249027603080890136019404886290f4a4b2445a817f1a4602744358a190c7e2cfc386870b262a00a402693410e521914a1f865525561ab404f825b069e549204fc6290c7e00340cf889d04d6005c7808bad264e0bfc279900a8123019404486292b31019604f809b0112018403287a50eb236c4a418589167e1c2c05980911996351c68e801f129e316a059c2a5262a4aac394409182fe18a4030826e80cb21ac75d809117121ebc08892b700c9027e04d80891b621c340598a37073a548c04f40b380c202c43ac8b3f0c5205fc05785cf262a4e1c666819f0166379c993847d07821fb445e40b38c5214d4ae340b18c5229aa057c567013b18a4137409b8112010a04bc2610715024e2a19572811331c43148088806b048401a40598a660162047c493098d00ce299803280230f140084017878e005a045c86f0a1501560308054809709941c5804b06010226047819d012620140448ddd012e0752044c08f033a024c4028a8f0b720254045800d08360224ac28ce9167a0f0413588331af222340084089812a077c2dc8a8d01125422045c08f033a024c4028627086a06c41d890152b0a01fc04d8a551af20f3404b81d501161b5c69f80b526d5026e047819d0126201421a90152b0a01fc58183b103622a3c31387e10846294404b81d50ec6022c31f86d7016a0bec7d48fd4812f05fcaab8a8c812716e43ac94f31b62115c049800d012e1c2c04d809f013a2cf44ea8d54813f1d643a886150b8a263478082490eb502760ea817f2aae31b412d834d11e5026e6d8845712e225b45658649264607549c2817f0b9e22e456240979b62115c4ee89db153e19240ea817f2aae329204acd170fc23452049c43103ce1eac1ca83f8811f261c4c2821f0eb24e6c6d88457167e23f437e864903aa0674532870b16724c8c0728d7b270a2d042c8959f0a4d023629a8b408117157c081809c811305ec0bf84ed03a9021e218846a80fb0034a2e8d2e80e7173c9c3406f943e4fe2036c5bf079a3d0a035c09f0fe901a60308b6080cf29cc596406588824fe48ec809080c7067c3b384ba80bb13840ea405ba8ba003202cc47f0b5e126c0fd403388fe182c019405795d20e645cd40558f120eec1df8b76809f067c3b381da809303f429b83c50ffa20cc41c888d11b22094008954d062e04f2021c061165900fe3ae85cb0c220e3a01bc4e3093614cc47688d109f100d60db807f090d00ce24d8dc48063187c0d08767023a51a2016c5b302fe06f2012ca1100c22662010cab900c229c200ec42d0ce5005e0db89150782333a008c7672785003e38b8b40801324543354007916a1b9a001c00300fe020c5994003958e02145334001800e003c001800902960b041aa8007001e000c004814b0582007451d80011f1a201417e8291000e003c001800902960b0400e8a3b00025614036863d002e1c4417d8f8d0aaa156426780110afd005e0d881a91cca02b2008cf491d0a0aa4791400980220024003800f00063e3400b91d906aa02c40a780e71179005e008800f0002000c0038017004256643d28f7b0ef61f648228191069e0bf456680cc8043001c001800f1f1a4e6a00bc0070006004400780011f1a01b40fe82890d5e4facacc879b2b32173c42782f1069e0bf40bc959f035a030c12a8017006e531a00bd1cd064e457a008c009001e000c0038f8d00224764058808f000e000c007801125261abc8ec8c9f001200041788f8d273a1e6c4ef85cf187a0d4440880c280230d34001400980060bec0004003800e004400791d90162000400b800300124a4c32b883b00da03fc64f9599117a00849ce8301245e00940a480d8804b4b8404988dc80134a4c357806d01fe476405c80b12b31000e9498c9f00da11c40a486ff00061abc35882ff008e01a47418065039612b40028009245900860a08461049628f40218dbf004206a4045939c804305042308981050d005e0038011001e4764058806d01fe005c008815b1179005e00b8007001e00448ec806d00024a4c64f80ff01621abc043879516061e6c3db87b92462045200fc6070669005e00784710286001c007801123b201b407f80b1010e003c008815b08e205440e34011800e003c0008011002e0af4001806d2b321e9400f8021060200c44dd4021a45e008405b401f849600940a6810512ba013200bc011000e003c036801f005a3bfc00b95990f4a00c64358030802f007c003800f00da00b477f801716063cc2018c1fd08b500b60038011005a56643d2800f0002005c12582d91e621a9c7bd877b015e1f62016c00f006a) (q (ReplayFast.packedGroup 6 0x7542d6855b013e077c0499509182202cc0659347031e32940068d53291a0f448948031109634cc2988499112217444ce8631015631b2049c17b03be02f401d81d50b5a024c05993470016101406585430f7a318c0d08c888197075401d80bd01664d1c05b85ad194a354c006948d2252212c448863118da096c1a685190133026447a40b38b5a18a454787bd1519024e314800103e200ec0ea809f1822024c23f80b30185024e0ea85ad0076027c05e8043182251dc4878827120e219c9a3817b016e30ac5f1800d1812024c2d381a327d61ce4128826704b6494c94d8bd709560f0c19d80770569024e04f947924322f5c03b833b012502de05e803b0242075431480cb03b203440bf80b72aae10140058a8c81a318a410f9347001610143e58c6303420032065c09f0076075457a817f0195010e0218c2c817b075401d80bd01ae05ecaab80d30ba603440ec95d90bc61d649cd8db126e2337c04d939f25062cfc47e93510b46036420294d901c2318c0d089e72c71038629885271a8503662f5937081af034c05e803b024218a406c40d3807603440ea80d72aae18a404f803b024208e405e95d903aa1d649cd8db108e2035459f86e311fa11b4178840507f6536405b89fd166a399429540d1813e00ec09080bd01a6075431480d101b3174caec85e30eb24e6c9b8809b25064d440e8920f017258e2069c03b0242075404f862904720354068c17b0197555c60840bd817a032a05bc1d90b5a066c05b93aa8197027c065875919be4e7c068844d01a5032e0ea85ad0196076401d80d92a12038205bc0b7106d0386314809f0076048411c81d50eb24e6c6d880d508da2cfc47e8405089a53649c393e70b22173c4fe8e650a5e34dc41b8b3481b3027c0bd80d701a3337c22680d081af05ec01d8121013e18a411c80d58eb236c4a02838a8197032c05ec09f0c524e8405e40cb819600ec090809f0c5211343ac846d04724e2406880d38eda3c0404e846a81a31d648718db0819700ec0ea809f019605fcaab809f1821032e66f8af481770f0c19d826b06b102de0bf8849109620fc99285808143241c9928905107e240c7f781d902fe066ca0e95fb00f5017e298912880871f84615403b808600ec314805f2bb2201202fc04300760754050958b2bb2027c05b86091af22d540bf819b00a200341e2805f0e864b4a05bd5d918590286021803b03aa16b42ad809f0c121f8461581d900a2003411394a9085643ec424883f0d82562c04f8c2b03b20342028c365085e4be4a7b82f10e3d011e02380450715010e01d92cd03aa027c314804300024dc40e18a83001a2b5c56593f302fe02ea021d58b0076075496680a100a20764006804316aa32fc0bf93752ab23552021c1a1259a16b42ad842b044e259424c85310eb24e6c6d88b3f11fa149c021913102fe03dc36693f318d9028601d81d5259a02da028c365085e4b8c9f1877315f60144a7880a10f350316127824906d5030ea5c9215125d00ee061803b2b162aca01dc0c30076075404f80c5268e002c20280cb198a2ffc81b8b208197027c2fe8c01164605fcaa0955919fd030e01d81d50b5a027c0ef80c32b164e849a38a83001a2b5454f8acb28d244a4aac884b096e05ec44880990c622a4c1a6825b11e9030e0ef803b03aa16b406280c30196002c202800d28d20684424884b12ca20fc360932511220344a2e8b39161e14fcaac8631166205ec583825b0e72006c5328353271903465a98d5300f613cc06040cb813e075457a8c2b001a30440bf819f078a06fc9938bad106a13cc42340c3886e030a062c6290076027c05e40c3813e18a42369571047102f63b7948327361d649a393850d4253d42e786d31e42060c0358238807700ec559809503aa02f4ac58b20817b027c5ff8d1702fe02f400693f319f902f63ac8b3f1b624e6c3149333146a16442e788fd080a20dc2988527077100ee0ef81d5016e02f40bf803b1aaa55647478cbe817b18a400080bb043e562c40240bb8176562c4b689712c6502ee0ea8917017500ee21287a303be16b42ad86090c3205fca2c819b106e21244259559107e1b04463932500f6030405f81bd007612c4074880f248a138433b84848177261c9cd8db129ea1bf43858b3926464e142e78b31297222e423f853f120a07c477840b7813e26dc4dc8c2d15061f84ac58c2b15ea4e6c6d8817f29ea1c2c608932311724e142e78c08812f063c04b4021811200840308d3080431f8404480611a5e00840448061143202da05cc6570cba1c9c4ae409f8112018450c80210aee02e404f81210b6e1e040448021034a18a40309597116a348c072955728ee05ec482890f11a61b0441380bb0ba251e478880c30c7e1cfc05e8eee818700842e8854301ca022409086290dfa13f405ec47d022609b474340bb9a3e0f2449780b3a7f6268204fc0b90f0218a4044802100c202cc55e88b51e2a088c1e4826f02f6521436b809f21b902e6044802100c2049405bc5d3273636c49cf94f50e161dc450d828c816718a420f80cd2742547204fd3971a3d026e1279382811b517c0e6408998e202241a680b6811302cc0ba808d013602240108225034a189c31481cf03aa02e431e80b70afa02ec17c800d000209ac04e809f200902ee44480b11cba39241478e4c816f02dc01040b99ba6) (ReplayFast.packedGroup 6 0xe8c13d901f0172560207dc60d0b62098c07080b903e2550c8c640e38352183435386a5076e03ec07187bf0e7e0df42b781f1021a476c72781410815043605c86d72c6e04da071c0050bee038c9d840fb8d4a1a9c00285e726a2038e38385d11c9e1b5a049c1a908d615dc0ea827f0c1a201400080110c7e1cfc3b0856f0ad605ec0f8809301c20e8c1c080e304f602e4073c13b026e12c403b92191a75038e46780b9050a4a4c1048ffc81c3201413195850172517c4b040938352024c329877d0d4e3abc6c340938462053a046c05b04fe0764402800103fe00440028471021e11b419b834d080a113454780ff01f203644da85770352212442681d50d8220942d8860d011a15bc39f86e10f0e18fc3f986d71cba1744a96408d82f607c4046405b8f4a4b24005934718e2004400281d500b6024c6f18613260a245c3e0857b0e7e1d4c3b091e9009a4aac0a186ad0e4602cc23380e301ce0384577919117b50386070841301fa2fe40d98c0c81cf2d645ae80fd01c1038e39f87a501c64b945858b0f01c303843c58e0b209e4184207830b20a5038e3d2857b082204ac5c380e1078a0032070cdfb0a2a103c82940938f4a4b24638809316c200c461340938f4a4b240708031196e4d1c00680e10f4a4b240ea805b03b200449a38c7100623444a468849107e038c07c800b01ce08e420287c7089e068407d8d4d0fd631e49e5895904b605ec91e87390126094c5078f150c9e411a073d347021e32dc07d800c81c3016c3d292c903aa4d1c00881131fde240c5e180e72911016e3d292c903aa002c9a38c710022001402d8de30c264c1448b87c10af61cfc3a991e9009a1c8c059846701e229a452e8a7d078a0382078ca75126e2992059c6132816514c2a9405b8f4a4b240ea85b1001610149a38c71150629d401880df03b22a745648aa727ba1d9c0d0884910961b04992889128ba18c4531810f1522119c12d836b06ae0e841cd82690f0e393c49780ab158500460088ddd00a2576402d80b303fe374c4a3843102960f6c13f8a8f202a00c4ac28d77167a3392059c011185657646ee801100b602cc990873f1bc607545e492e516a502ce13f8083806235ca02dcddd03aa004402895d914ea201456c8aab1bc6251c99080b314ce2a1439f80f7126e0d3454a40118106377402895d903aa03c44a393210e7e04340088b6100ba23ac3a4805a80234b940cd800d172a0f145c38df5084e212c99280111c020d345ba410d94ea2a0c09a893100b903c607895d91bba056c0ea8083036e014413f823919c6043421883c527261cfc06940f1abb237740ad81d5010606dc028810f08da4cc479083cd080a042c3099453016a111453a8ceb1505020eaec808301e208b46e980d881e3020c6ee81d52bb2057402881191bc6184c9908ae916362bd439f81a116aa52a40788b39109211bc5984119abb237740ad81d500a209fc11c8a8f0086338c0858df502320684ac28a8d10924f2c360817b1e06024c39f864f2465020eaec8ddd02b60574028810f26623c840858de30c26514c36b8f15016a020a085c27f151e010ca8d810b19c505764028de314c9056e018884282a310940a840eb81d62dd2008c5bf11fe4c94448878d1c02070400886b529d62dd2014cdb10e1a1d6404d939b0c2657540a686570052096c8ce86d282b30bec0a64157a9ea1c520a9c5f70be254b49d34135816604d20a8caa108422ada05cc0b918f1053e24b88a10715053699a8f0080bb1cfc3b1805c82972d3c57b808915d504ae38587a5025625d40b78add259e051e02692ab068902762368431216e11c41a687591b6203549cd809b013a1c343858f010193195433080c8828b4d6ca91844c828314640a04143a982071457641419a7615046a6413f98d611fc632413d84b643d209cc28b0782021413580b51f6224b41728c9f1f0904ce0ea9035009504360438ae68097096c1a6838b0266404c3cc93bd00963c7476d404587160e0c3cc83a7074a0e8c022940c812342fc3678f69012102ce0868a7b085202ca09acaad150e109c5504133871605dc1c14113822637d4a348b7c825f01fc016412b95c62bac5708adf01f62b6a094c3cd07822aaa091c7710b9e53b208fc19b10964c9401640eb81d62e6a08ecf97023a4212056d00f01590476807936c82330464214842b17c1046665d8c288227044c5c641158ece2c32089d48d16f5043e2be8470821b10ac059410b83b22c32082c70b23d24c8ca9340438086309a041cb3916922cc404186b719ad02ee706894510d202ea07fc19b1c0247d410140fb8c6203e444940f387661fec07640f1a33a2ce42c18b4081db05eca1481d48047008c00a80f30bad03ae53a8ae916c20f645c340e78a862eba070c937272629f205cc0b9196d036610f8b4c81af2cec5338b430cbe2bda069c3dd263d034625084a50aa5032e19d8be3222623ba05ec33b161d01c6141828110ae1abc8078071244d02e619d8ad2816f01fc09c40b3952e10b453e4099838a26ca01dc9b302a202e2018c09f017a00c4aec804303b200ec0ea85ad0c522a3c04c87e100a200348b78d54813357643148a8f008616b46bc96291fde240ca3b8a8c8127096c1a68098806302f401d81d50b5a027c018809517fe4d1c0058405198a06844b2854319f900c605b80bd0076)))) (q (q (ReplayFast.packedGroup 6 0x4bbc91e888116ea0604129834b0279007e00f8ddd0061007e001835129ee00a4aec862904fe2ba46d887590bc6268c4d2800d175e1c2cb1c874b02462dd400f8ba68053562c00140238d8220fc03d9467018100660ec94632a8100465a88ce701ee31ea007c11f2a81002e1ab836707d203bc7ac40038006002c3ac8db127360274a79809b0e1a1c2c007834d05f6119c1c1838b01a6032480e400f8016000c04e82251b621c2c3868759167e026ca79939b0bb631c4235808702ea084c47e89b312221924991804b270a142c2e780b5001e041c00880b920be44048c5401181122ba45ba807f14e9003e0a084b715a5002e001800b2ba25404014400b800636c4385870d0eb22cfc04d939b0016026447e96310c924c8c11c8f210f2e11c408780d50b22173cacf8157201e43ac2938fc3216a433414d8f9c8017000caec94830ede1d646d8939b274216249c2804b000b1c3444a40038032378c0078011000a002c2c5822d0b1a164c2ca85c10b92043c236940b216e3c84ae481d5016a000c0ba8b53004605fc7cb8f9f1f160a740388f9080472e4c09c8ba88017002c00c861300220264011805b08ce00d43a8876328524b246d381930c7e2cfc3718047031a1ea488d89a905e20bf43a080db233a046a01ac011001e00646f1800b006a2f2402d834d03aa2d4c020805d17ca30042118c2e80bb35e421288c280b7002c04c80190c260044235844d0206016c2e093ef0ec650a49648da70326026c31f911b1df647a43a080d11dae4ec48ce83ad0e561aca02dc011001e00646f1846b080a00d45e485fd03aa2d4c020804b0e7e08044994041985605fcaa0819b10964f2c992812f18dd00d60078ad48047002c00c86131bc6003c0088471021e11b4a0994531e5a3c8400180b50dae3e5c7cf829d05523e447c783a305f20bb417d92551efe3e4c7ca8fa113263e6a005c0190c26378c007801100161e9474c8977260a101496486fd0e1a1c2c39f875303aa245c332804d0e4602cc233893300462f242fe820101ad008e0788a848033003c00c8c7104fe027c6b94019801e00649a3827f004600649a38043100a2a3c07c8011001e09fc2fe809908da10141028849107e00d43b18082806b11c41a6846d021e4d1c4028103001e001404d863f05f63bec8f4838307160e941d1817b11120ecc36b86a51a9e373c0184019801e004400c827f1e5a008e11c85770105006600787a52592020c5e4400f80ca184c6f1805b0022003c145834d202a096c0878093045a008c3858099089a040c00c400f80ca184c6f1805b00220014007858b045a16342c985950b821724238810f08da42dca0595c903aa05d401a80470e7e01740208b1b01762cc202ec60d02ba5484094817f17d224fa023c1590c7d00d605a8a7515d200d472283cd1fb1003e03286131bc6003c5b08a8315ea2f5c1e6807f01160234020c33700fe0f342df801103aa02f4306817f2a1620d441c86c110d201742b780c10c7e1e143a182f105f60adc15c814d06d60e2c0208259071a27f4429804724f649447e98fbf1f75022e3098de3079a01fc045808d8b824fbc3b19429265e064c88d808f1dae3f747ec408b80fe0f340ea817f2a1620d4360805d01963f1484980470159019602d827f011603640078043013e0044046806504b6338c0cf83c5026618543b1814c811b016c547827f100a022c06c800f0086027c008958501720f3403f808d016202f430a87630c7e1b8c17d8e79029a064c21a81b11faa3b3c11040bd83aa05fc08e84671faa223c84d40b180b6003c021827f013e2a3c0088d11084635d2046cb031f8a338c31e935e8117016c007804304fe027c4028005044a069408790b71e4232dc67183c304d6022c37090af1cba02ec77b85d11a75022e0458ea30161003e04686131bc607fc02d80110132003c1a6901504b61134049810300461c2c00cd1e904f60b4416786c70262208400c400f81c202343098de303fe016c00880eb001e2c1c61e881b0b7e550407c80c510921e1c3c586c125ca01740ea863f27de50a40c98da70e1a4da476b919d02364202007c08d1bc6016c00881ff01d60764070800f01ce2c8458780bd291a212441f80e30c7e0bec1c5817b07662ce2073c1d90b7e066c70083cd00fe20d48fb883f01f203cc65240bd96421084587400f811a378c02d801103fe03ac0ec80e108d6101407f80bd001e039c071c76301c60752073d18d0f0a45e2071c1d901fe2c84587948d10a2255442588cb0c262d543b2860516722d0425e919d1661003e30981ff2a221a8436b919d16aa046c5859063001e2c3a070c1ff00b6026404686131bc600440028a75156605742df81510732031442483cd0d822a4c02e9015013618fc3df804b17ee113438685f7274e17049f780d11d7d031667580ed1551024e00887c10f52361a046c01100b607fc04682390aee056c688827f03aa18342d88805000202645478e9d01f25234424884d0d82209443c80c501260cdc1a684672b0a042c0d480e10e7e1e143c3863f20da46cc77d887081c318342d8856f0ad605ec0f880e6812708e42bb81d50b62016c13f860d018a2a3c04c801102b63444402800108d6113408180931df647a407180fb0e7e15bc0f880e104d20e8c13d836b01720bfc19983df203503ee54780fb04d2) (q (ReplayFast.packedGroup 6 0x33d42f18d230a7e347c2e7804a802314c424c81d9019e212430e87a30022144c2828d2480531d6401440138eb218fc0168ba3004230140ec80c70016004c504803f001a033c7f7890306ee347c2e780471a5600ac96440478b5a51dc691403faa46337c9c38d2b165a16ac2e780a106ee347a010c02d1746008400d402d818e00b43f2801c805b031c3f280130099006e001804d003a004e063802d1a46048400981ff022e14c430980c7005a2e8c0ec800b0c1e006c39f803f0b9a011c028855b00a61bf43e085f70f3e1ea43d583e307fa34942a38d1f125e238c01d8fef2952529c00681970afd014e07285310cbe447491d8d24808f07fc5d181d90e7e15dc01fc12100ce08dc100803e803704840ff811717460764981863f0f561bf467a865f1a4a151c68f801b00ce08dc4a4803fa826014200dc1210036049408b85311a3e18fc37e8ba301ca15dc0288f15223a0f243bc878702f6408c17f838a8037002c00d4013818e004c016c7e3007e0492015c7a70f6e012a009cba3180a00ac01683ab1746184c9b3806700ae05fc092860d001604840fb8841264a239c029807d09c2011c0d8873f0f0a1e1c8139303037653d400980810b92347a02bc1df19ea1eac3df873f09c223ac3a4825700f9014e5d1817f024a4c94473950b09c2288439f8f02808f159c1c4402d805a4d9c596402d8b962e8c015860d0ab6031c30e85b302fe011c68f8d230032349429b84e300a61b34338800d0ed6067c02b932511ce20a401691530181015e072884111aa0ecc27f81df0dfa33d4309946080a72e8c510805301fa326a029c07f0a6e039405b881f1046236499291470b0e00b2023c17f0c1a12a469183c901ca1de42a080a70bbe235427d402b8016014401585c124561d5c896875100ae18fc0298047295500ae69180570c224d0c033812527de14c42e0855f1746002c31080591a3e1f143b192c902f6369c015847d00b650dc0068835037d016e0d8922c80b3015c25487ce80af446c3af8da6803b000c026801d02e2031c02b8059180a0fcc028405980ae30142d295af1a4a347c69188e9024a042402c405780c21f8c5b088e9024900760638171003a00fe00587590035007601f8051024a184c3f1934f17462cb46c68cf526421cfc27088e31fde007201fc1ff0c224fbc9a7835d0a96019c0cd803f024a1f8c3b285bf1a46347c69284df193500fe308934f03fe0d7401f4051977e0184695401d803a5502026c0031411012e38680468027004c0a9404780260412022c01303b9010e009804c8083004caaf403b802605ba01ac013282100c600987b4805f004ca56402b80264e9a011c0132681007e009802a8037004c31f84570c26172c3ad40198c264672009c003134a018450d40118f461dac0d081e1236e2c7a007ccf700c22e72005ca1900c2268a002c53b1a3d000e0018351001611acac580050eb200d412d8183008a01aa002c00306a2002c23584051b2208a4ac58031003e004c002952303aa4e1c2e78b4d184e550400788490d82030409f80851a750016001800b1b2208a41a8846b2b1600c400f8013000a01040a283d703aa037c6ba861d169a309c018817f0ab6000c1a8800b08d610143c08121089e0764aa08bf1126e003c424840100321b0445288a9005e030449c88130cee1d143998023118e02fc074400580161dbca418db1273600149c2400b803e004c6b9800306a211ac2028d910452562c018801f0026004400d934700a2010c06c803b1a220764aa08047109222d444f87632592026c5fb879f0015006e008800306a211ac2028d910452562c018801f0036010c06c8041008e123200dc0032b16576400d401180060d4423584051b2208a4ac58031003e004c00887c700860364ac2819b2a8216fc02383cd109622d4554932502f601b43e28d3a8023007c0098011268e35d2008c00306a211ac2028d910452562c018801f00260044020858903aa2d346138047926e1e1c6754011abb23774021801103a9002e12d8eeb0015010600183511b2211ac114844c8037162448b80031b221e941a8825b00364cdc0b0814902aa02a40938edb028e024200dc01b201e1ce2018c01f00262f0a00fcb370005004e00183510c52007c009958b1b2211ac1148405008200c43b180350b12026c2fe821f00864eac2dc8837033639e4424884b0a6205ec0c9818d107e4c946e081bd01ba01dc0b4803b1d3e358c29a8d528083000c6c882292b16007c020803517562d840238ae9270e173c5d38b9b170e522c5d7404780063644114862900822d8401a81d51b621c2c3868759167e026c2278001080622ac456835108d61014ac58013003e2ba45ad87e9134a2e6c0068057175e4c8c0f087a30ed621249c28c63125216442988b1f176d01060098bc8806b1d8c04d80298c2a36c489685c50e1a11dc3ad4013803e18a400183510f0216dc0099347014600a401887e1012a010cac5846b25922d545298a5503be10142fd819b27563fbc5468e791206254c1508193031a359419f8d3e8053004c9a38842802716dc3c0801f0c5200a401a80410062027c3b18095043e003402187510c7e0f1420e82790025010642180358052007c314800306a204842278c710f4a4b240ea803100022d840068ae908062e6c5c383c50ece229445381e126fe) (ReplayFast.packedGroup 6 0xac37e865f006900160008005000e008401580110cbe1bf42234007800e01849b38016800b001c03080050052007c00085470c6e00040088007000a00a4030801f0a8e11a4004800d000600d40ec8115004e02ac51490990d9648149f781ea800b0044003800109520014015800d006a03e4213820710921b0423493050aee008439f892f1169001e008801300020034317819f00c24c14234873f00121c94003401989b600a200ac5c10c22189c2af8005007a111c3d292890916083410886eb0032015c00a40318b9200a2015c02b0007000400887a50016184c018934f27ea00d4009803d080a00e400e954110924b24360802d0006030201cc011001600f401c8025087a184c9fa8029269e004c0188035260a1cfc010806117360784983821b109200cc360854b125e4fbc016403d888e4c1434292f5007e4fe201cc0250022184c9fa8029260a1cfc010803911c624bc2c4802c807300340088613006200d4213934f0026111c98286850f4a002c7f793ab1fda075c0198067002900d603480168067016c00f40318db20012010cbaf00c20082001c003007100b600180508057000c0b84025800619ca011c003022d00860018d22803f000c692401d80062e8a00dc0031935005e0018c04801f000c221400980060492002c001000611a400f800507ca2e92002c003003e111c234861326124d9c9e087a50c4a00a4002822b0b4a508494480790e1616342c885950cb21ca40f286ad2c1618040f18215001e01040049397219d003e0f2801b00ea09940228055004d0016001801f08d24d9c2c48007001e00a400e80230042000c00284470dfa11a4309930926ce4c143d283d70c4a00a4a4e85532be218d42c68593081e4bd49f5820d0e1e180400b960b02623f447fa8fe307be3f02011c00312fa26544a4802480434c14223868500861d4c017401f8b1211a4052855b260a111c34280290e7e0084005806126ce4f043a98013001a067c3b3801f14ea018c5db802f0085007e2d28bb703b62eba005c0030015003e016800f00c22e6a007c003005200ac00e8023172e027c00f8469045616949e09305001e2f34a098cf119861cfc58e8007009e33ba015c02b006214e400040318006048450b8b84805b285c000402b800633d2011d5ff16ca04445c7402180c200a4010802b178a4f04223936717261bf4575802314ee08ac2d2807928262ec45dc870f00662f02011d3050e7e018401188350d821d8c5d8892f178100a601e8028805711a400040298006347a013c0031441008e0cf8966802f000c040801700662c9a010c6290003004402380010b9e4e92000c02d0001005631286bd0fae1bac0114001809a0044000802100061e941278015004e092402e93a10eb24b241c3402180062e8c00180210022027c01580310052012c60240318006011c2e7876f25ee1c8439180351b621d64a5d8443222200c4152404b802200ac97b84051ff220dc02993a10095014e00192f7080a076441b8c63034200d49d08b14806b01cc023402b8006000469740218006000400887a5290234ba000c00300221e940238781174600040268a190b6e182404f8d23180a076496487530ec222d43228021005e3dec01a800d00be00aa010c0031d1a34943158021020217744814035800601ba015c7530ec200bca4b84e700690006026800317461e0400887a50f7e185445a8b3f0c7e011c000809f1a4630140ec80530a623a3401594971c2603d402c801302fe5564a0e4059893e174450a8a2b1f9e025c94d40538006027c60281d90f0228643d287bf0c2a22d42d886030bce18fc37e862b120624144838fef11b220fc992805303e237dc021870d0e161e1c387802313124bd400984050ba2529c87d819728d64efc69240538006027c60281d900f635ec0098d250ba2127c647800d225219ca023c0030002011c029804d00b22e8c45a80391a3e348ca5c88b9018614fc48281f10e7e234c848863e80cf1c84032c723007501662c4801080a7013400180471a46347c0088ff91a562e8c45c93a102fe004a023c01100c20164023804d005a014c2cf8bae80a7000c7fc8bab00c22ebc0288ba7291211fc4818905120e3fbc4698db127421bf400984f90972177c23a8085275628840298b6080bb287403089a6806f14cc271849b0ab6182c23f803680b701845db40578046486a02ac05513a6015c4ff8fa480af0aac4b1405593a60aa402a405387ea3fe43ac947f129d00160028d24807f1ba4011401d80ae007401f8a6f08d22afc9b38052803b0074560862f007d014e5688781019a014c982873f09c2238c7f79191154a24ec9e08a9b155e3a3c540405988aa000202bc01d1581015614e82b31f45014e0018a6100c2296a00ec0030f8e05e431487c70039012e0ea8b2b00c22b9201bd2d90f0600da020c1e5025a0102023c45f000100b6227802c806f186c01b40179a36020459440098cd601540048017165d00fe55d809f14dd00d6011955a805b01343f38124805701342a18abc805301347468d22804316b44948b9e803f33cc0308b98803700d44f8801e8027000c0334011800600b406380111a5e1f8400d4011805a00845d180c70016004c00e80291a56156c2d68011001a337c9c38b2d0b9e05fc05740118c1230143ac863f034210ac11389650022))) (q (ReplayFast.packedGroup 3 0x1aac01980fd0a6e003c02484e30a2200c403b88db1ede006200bc011142e000a007c5af006d000e0018005803a001400d4003802e00043098061006a002c001802b0022008c5cd87a5088e001c01e853103c2008438687d5001e0094a468b4b109a2edc412919d005e146c94a84750ac61734647400f80020044005803d001e005e000861300c200d43d5946126061c3439f800b000600ac0088023004224ec0038531004a00343878df501f2212442686c111be55345db919d005e00a43a8892f177d001e0218e98800b000400880050ef6001c00587a5260a111c3eb870b00c9001e01980010042001400884472782) (q (ReplayFast.packedGroup 1 0x1600884690012002c002802b00c2000c01280171736102430993c1260a111c00a8007001a1bf4385870d005a0084387819f0c161d4c01d802f0d42) (ReplayFast.packedGroup 0 0x2000c00293670025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40539 : (runProg 6 (evenMask 217) (s40539,get4 s40539 0) p40539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [40, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u86 Z1563 86) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z6901 u16 16),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4536,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),Z5265,(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨(R u109 Z2328 109),(R Z6136 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z159,Z3548,Z7165,Z159⟩,⟨(R Z983 u87 87),Z4774,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1748,Z5416,Z1748,Z1748⟩,⟨(R u113 Z2551 113),(R Z6310 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3756,(R Z7447 u92 92),Z320⟩,⟨(R (R u86 Z1142 86) u94 94),Z4942,(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z1969,(R Z5731 u102 102),Z1969,Z1969⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),Z6476,(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z474,Z4100,(R Z7655 u94 94),Z474⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R Z5107 u78 78) u87 87) u102 102),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2214 43),Z5958,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3052,(R Z6722 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3393,(R (R Z6992 u92 92) u94 94),(R u65 Z28 65)⟩,⟨Z776,Z4588,Z776,Z776⟩,⟨Z1586,(R (R Z5299 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6186,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z181,Z3598,(R Z7293 u16 16),Z181⟩,⟨Z1000,(R Z4825 u87 87),Z1000,Z1000⟩,⟨(R u107 Z1818 107),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z6358,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3810,(R Z7502 u92 92),Z353⟩,⟨Z1160,(R (R Z5008 u56 56) u120 120),Z1160,Z1160⟩,⟨Z2035,Z5758,Z2035,Z2035⟩,⟨Z2827,Z6524,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z531 43),(R Z4172 u78 78),Z7725,(R u43 Z531 43)⟩,⟨Z1386,(R Z5151 u78 78),Z1386,Z1386⟩,⟨(R u107 Z2237 107),(R Z5994 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3119 45),(R Z6775 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z7068,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4694 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z5352,Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z6220,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3639,(R (R Z7334 u16 16) u94 94),(R u1 Z205 1)⟩,⟨Z1021,Z4867,Z1021,Z1021⟩,⟨Z1869,(R Z5585 u87 87),Z1869,Z1869⟩,⟨(R Z2654 u56 56),Z6394,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z380,Z3860,(R Z7535 u94 94),Z380⟩,⟨(R Z1222 u22 22),(R (R Z5038 u56 56) u120 120),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2062,(R Z5818 u102 102),Z2062,Z2062⟩,⟨Z2949,(R Z6574 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z590 u16 16),(R Z4260 u87 87),(R Z7776 u94 94),(R Z590 u16 16)⟩,⟨Z1421,(R Z5180 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2269 107),(R Z6040 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),Z6812,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z7113,(R u1 Z104 1)⟩,⟨(R u90 Z923 90),Z4741,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u64 Z1640 64),Z5379,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2518 113),(R (R Z6258 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z256,Z3688,Z7399,Z256⟩,⟨(R Z1065 u22 22),(R Z4909 u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1890,(R (R Z5694 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u49 Z2692 49),Z6434,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z397,Z4004,(R Z7600 u94 94),Z397⟩,⟨(R Z1278 u26 26),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5843 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6618,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4470,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,(R Z5230 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6092,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3270 64),(R Z6849 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z6937 u94 94),(R u1 Z9 1)⟩,⟨Z750,(R (R Z4540 u56 56) u120 120),Z750,Z750⟩,⟨Z1574,(R (R Z5281 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u45 Z2333 45),Z6148,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z163,Z3557,(R Z7183 u16 16),Z163⟩,⟨(R Z988 u87 87),(R Z4785 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6318,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3761,(R Z7455 u94 94),Z328⟩,⟨(R (R u86 Z1147 86) u94 94),Z4949,(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z2006,Z5738,Z2006,Z2006⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),Z6488,(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R Z485 u26 26),Z4120,Z7660,(R Z485 u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5112 u78 78) u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2224 43),(R Z5968 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3067,Z6742,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3403,(R Z7001 u94 94),(R u65 Z32 65)⟩,⟨Z811,(R Z4626 u102 102),Z811,Z811⟩,⟨Z1590,Z5306,Z1590,Z1590⟩,⟨Z2435,(R Z6194 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z186,Z3603,(R Z7302 u16 16),Z186⟩,⟨Z1004,(R (R Z4845 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1837,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6368 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3816,(R Z7512 u92 92),Z359⟩,⟨Z1164,Z5014,Z1164,Z1164⟩,⟨Z2044,Z5773,Z2044,Z2044⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6540 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4188 u78 78),(R (R Z7736 u92 92) u94 94),(R u107 Z548 107)⟩,⟨Z1400,(R Z5162 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2241 107),Z6002,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6785,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,(R Z7085 u92 92),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1622 u87 87),Z5360,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2505 49),(R Z6234 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3653,(R (R (R Z7353 u16 16) u92 92) u94 94),(R u65 Z221 65)⟩,⟨Z1028,(R Z4878 u102 102),Z1028,Z1028⟩,⟨Z1877,Z5662,Z1877,Z1877⟩,⟨Z2669,(R Z6410 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z384,Z3868,Z7543,Z384⟩,⟨(R Z1226 u56 56),(R (R Z5043 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2082,(R Z5825 u102 102),Z2082,Z2082⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6582 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z602,Z4296,(R Z7782 u94 94),Z602⟩,⟨Z1431,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1431,Z1431⟩,⟨(R u107 Z2273 107),Z6052,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3213 64),Z6821,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,Z7125,(R u65 Z118 65)⟩,⟨Z936,(R Z4751 u78 78),Z936,Z936⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5390 u102 102),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2523 49),(R Z6280 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3712,Z7403,(R Z270 u22 22)⟩,⟨(R u86 Z1077 86),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u109 Z1931 109),(R (R Z5702 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z402,Z4032,Z7606,Z402⟩,⟨(R u90 Z1284 90),(R Z5076 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2175,(R (R Z5853 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u43 Z3016 43),Z6648,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4492,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1492,Z5247,Z1492,Z1492⟩,⟨(R u109 Z2315 109),(R Z6108 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z6853 u94 94),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R Z6962 u94 94),(R u65 Z20 65)⟩,⟨Z756,(R Z4558 u102 102),Z756,Z756⟩,⟨Z1578,(R (R (R Z5288 u56 56) u102 102) u120 120),Z1578,Z1578⟩,⟨(R u109 Z2356 109),Z6158,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z167,Z3575,Z7219,Z167⟩,⟨Z992,Z4794,Z992,Z992⟩,⟨(R Z1779 u102 102),(R Z5535 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2575,Z6330,Z2575,Z2575⟩⟩,⟨⟨Z335,Z3765,Z7461,Z335⟩,⟨Z1152,(R Z4978 u87 87),Z1152,Z1152⟩,⟨Z2020,(R (R Z5743 u56 56) u120 120),Z2020,Z2020⟩,⟨Z2802,(R Z6500 u94 94),Z2802,Z2802⟩⟩,⟨⟨(R u90 Z501 90),(R Z4144 u78 78),(R Z7692 u92 92),(R u90 Z501 90)⟩,⟨Z1362,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3092,(R Z6765 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,(R Z7005 u94 94),(R u1 Z37 1)⟩,⟨Z821,(R (R (R Z4636 u56 56) u102 102) u120 120),Z821,Z821⟩,⟨Z1601,(R Z5328 u87 87),Z1601,Z1601⟩,⟨Z2483,Z6202,Z2483,Z2483⟩⟩,⟨⟨Z190,Z3615,(R (R Z7311 u16 16) u94 94),Z190⟩,⟨Z1008,Z4854,Z1008,Z1008⟩,⟨Z1850,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3825,Z7518,Z366⟩,⟨Z1168,(R (R Z5025 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2049,(R (R Z5785 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2893,(R Z6552 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),Z4227,(R Z7742 u92 92),(R u107 Z557 107)⟩,⟨(R Z1407 u92 92),(R (R Z5169 u78 78) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2245 43),Z6012,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3147 109),(R Z6796 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,Z7092,(R u65 Z69 65)⟩,⟨Z883,(R (R Z4712 u56 56) u120 120),Z883,Z883⟩,⟨Z1626,(R (R Z5369 u56 56) u120 120),Z1626,Z1626⟩,⟨(R u113 Z2509 113),(R Z6241 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,(R (R Z7362 u16 16) u94 94),(R u65 Z231 65)⟩,⟨(R Z1037 u92 92),(R (R Z4890 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1882,Z5671,Z1882,Z1882⟩,⟨(R Z2676 u120 120),Z6418,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z388,Z3884,Z7582,Z388⟩,⟨(R u86 Z1241 86),Z5050,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R Z2097 u102 102),(R Z5831 u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u126 Z2978 126),(R Z6590 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4310,(R Z7787 u94 94),(R Z615 u92 92)⟩,⟨(R Z1435 u26 26),Z5197,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2277 107),(R Z6066 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3250,Z6833,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3522,(R Z7138 u94 94),(R u65 Z128 65)⟩,⟨Z958,(R Z4759 u78 78),Z958,Z958⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5398,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2527 49),(R Z6288 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3721,(R Z7414 u94 94),(R u86 Z285 86)⟩,⟨(R u86 Z1125 86),Z4930,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z6456 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4036 u56 56) u120 120),Z7618,(R u1 Z414 1)⟩,⟨Z1293,(R Z5082 u78 78),Z1293,Z1293⟩,⟨Z2201,(R (R Z5859 u56 56) u120 120),Z2201,Z2201⟩,⟨(R u107 Z3033 107),Z6676,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z688,(R (R Z4498 u56 56) u120 120),Z688,Z688⟩,⟨Z1507,(R (R Z5254 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2320 109),Z6116,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z6863,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z6977,(R u65 Z24 65)⟩,⟨Z772,(R (R Z4574 u56 56) u120 120),Z772,Z772⟩,⟨Z1582,(R (R Z5294 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6176,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3583,Z7242,Z176⟩,⟨Z996,(R Z4815 u87 87),Z996,Z996⟩,⟨Z1784,(R Z5541 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2586 49),Z6340,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3794,(R Z7492 u94 94),(R Z349 u87 87)⟩,⟨Z1156,Z4997,Z1156,Z1156⟩,⟨Z2026,Z5751,Z2026,Z2026⟩,⟨(R Z2809 u56 56),Z6510,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4158 u78 78) u102 102),(R Z7700 u94 94),(R u43 Z516 43)⟩,⟨Z1382,(R Z5143 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2233 107),Z5986,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3102 u92 92),(R (R Z6770 u16 16) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,(R Z7044 u94 94),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),(R (R Z4678 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1608,(R Z5333 u87 87),Z1608,Z1608⟩,⟨(R u49 Z2490 49),Z6210,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3632,(R Z7317 u16 16),Z194⟩,⟨Z1015,Z4859,Z1015,Z1015⟩,⟨Z1859,(R Z5578 u87 87),Z1859,Z1859⟩,⟨(R Z2650 u56 56),Z6386,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),Z3845,(R Z7531 u94 94),(R Z375 u16 16)⟩,⟨Z1206,(R (R (R Z5032 u56 56) u102 102) u120 120),Z1206,Z1206⟩,⟨Z2054,(R (R Z5803 u56 56) u120 120),Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R Z6560 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,(R (R Z4240 u56 56) u120 120),(R Z7770 u94 94),Z579⟩,⟨(R Z1411 u92 92),(R Z5175 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2249 43),Z6020,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3201 126),Z6806,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,Z7104,(R u1 Z89 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4728,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u64 Z1632 64),Z5375,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2514 113),(R Z6250 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R (R Z7366 u16 16) u94 94),(R u65 Z239 65)⟩,⟨(R Z1041 u92 92),Z4902,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,(R Z5682 u102 102),Z1886,Z1886⟩,⟨(R Z2680 u120 120),Z6426,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z392,Z3889,(R Z7589 u92 92),Z392⟩,⟨Z1266,(R (R Z5059 u78 78) u87 87),Z1266,Z1266⟩,⟨(R (R Z2101 u102 102) u120 120),Z5838,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6608,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4404 u87 87),Z7798,(R u45 Z622 45)⟩,⟨Z1467,Z5207,Z1467,Z1467⟩,⟨(R u45 Z2301 45),Z6076,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3260 u128 128),(R Z6843 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3540,(R Z7142 u94 94),Z146⟩,⟨Z970,Z4768,Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5408 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z6300,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3737,Z7429,Z308⟩,⟨(R u86 Z1133 86),Z4936,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1964,Z5716,Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z6466,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z4076,(R Z7650 u92 92),Z455⟩,⟨(R u90 Z1341 90),(R Z5087 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2205,(R (R Z5870 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u107 Z3042 107),Z6684,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4512,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1516 u94 94),Z5261,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,Z6911,(R u1 Z4 1)⟩,⟨(R Z747 u16 16),(R (R Z4537 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),Z5267,(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩⟩,⟨⟨Z160,Z3550,(R Z7174 u16 16),Z160⟩,⟨(R Z984 u87 87),(R (R Z4780 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1749,(R Z5521 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R Z6312 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,Z3758,(R Z7448 u92 92),Z321⟩,⟨(R (R u86 Z1143 86) u94 94),Z4946,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z1996,(R (R Z5734 u56 56) u120 120),Z1996,Z1996⟩,⟨(R (R Z2757 u22 22) u56 56),Z6480,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z477,Z4104,(R Z7656 u94 94),Z477⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z5108 u78 78) u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2216 43),Z5960,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3057 64),Z6725,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3394,(R Z6994 u92 92),(R u65 Z29 65)⟩,⟨Z808,Z4604,Z808,Z808⟩,⟨Z1587,Z5300,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6188,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z183,Z3599,(R Z7295 u16 16),Z183⟩,⟨Z1001,Z4838,Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R Z5556 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z6362 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3811,(R Z7503 u94 94),Z354⟩,⟨Z1161,Z5009,Z1161,Z1161⟩,⟨Z2038,(R (R (R Z5764 u56 56) u102 102) u120 120),Z2038,Z2038⟩,⟨Z2830,(R (R Z6534 u92 92) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4174 u56 56) u78 78) u120 120),(R (R Z7733 u92 92) u94 94),(R u107 Z542 107)⟩,⟨Z1397,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z5996 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3121 45),Z6779,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R Z7073 u94 94),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4695 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1619 u87 87),Z5353,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2496 49),Z6222,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R Z7335 u16 16),(R u1 Z206 1)⟩,⟨Z1022,Z4871,Z1022,Z1022⟩,⟨Z1873,Z5653,Z1873,Z1873⟩,⟨Z2662,Z6402,Z2662,Z2662⟩⟩,⟨⟨Z381,Z3861,(R Z7536 u94 94),Z381⟩,⟨(R (R Z1223 u22 22) u56 56),Z5039,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2064,(R (R (R Z5819 u56 56) u102 102) u120 120),Z2064,Z2064⟩,⟨Z2960,(R Z6576 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z591 u16 16),Z4266,(R Z7777 u94 94),(R Z591 u16 16)⟩,⟨Z1422,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2270 107),Z6044,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z6815,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,Z7115,(R u65 Z115 65)⟩,⟨(R u90 Z924 90),Z4746,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u64 Z1643 64),Z5381,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2519 113),(R (R Z6260 u16 16) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z258,Z3707,Z7400,Z258⟩,⟨(R Z1067 u22 22),(R Z4910 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1892 45),(R (R Z5698 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),Z6436,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z398,Z4008,(R Z7601 u94 94),Z398⟩,⟨(R Z1279 u26 26),(R Z5070 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5847 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6620,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4472,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1484,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1484,Z1484⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3271 64),(R Z6850 u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R Z6949 u92 92),(R u1 Z12 1)⟩,⟨Z752,Z4542,Z752,Z752⟩,⟨Z1575,Z5282,Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z6150,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z164,Z3560,(R Z7193 u94 94),Z164⟩,⟨Z989,Z4789,Z989,Z989⟩,⟨Z1771,(R Z5529 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z6320,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3762,(R Z7456 u94 94),Z330⟩,⟨Z1149,(R Z4972 u87 87),Z1149,Z1149⟩,⟨Z2012,(R (R Z5739 u56 56) u120 120),Z2012,Z2012⟩,⟨(R u126 (R u86 Z2769 86) 126),(R Z6494 u92 92),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4124 u78 78),Z7675,(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z5114 u78 78) u87 87),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2225 43),Z5970,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3070 64),(R Z6748 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R Z7002 u94 94),(R u65 Z34 65)⟩,⟨Z812,(R Z4628 u102 102),Z812,Z812⟩,⟨Z1591,(R (R Z5307 u56 56) u120 120),Z1591,Z1591⟩,⟨(R Z2457 u16 16),(R Z6196 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3604,(R Z7307 u16 16),Z187⟩,⟨Z1005,Z4846,Z1005,Z1005⟩,⟨Z1838,(R Z5569 u87 87),Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6372,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3817,(R Z7513 u94 94),Z360⟩,⟨Z1165,Z5015,Z1165,Z1165⟩,⟨Z2046,(R (R Z5775 u56 56) u120 120),Z2046,Z2046⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6542 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4212,(R (R Z7737 u92 92) u94 94),(R u107 Z551 107)⟩,⟨Z1401,(R (R Z5166 u78 78) u102 102),Z1401,Z1401⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6787,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R Z7086 u94 94),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4709 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1623 u87 87),Z5362,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2506 113),(R Z6236 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,(R (R Z7354 u16 16) u92 92),(R u65 Z225 65)⟩,⟨Z1031,(R (R (R Z4879 u56 56) u102 102) u120 120),Z1031,Z1031⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨Z2670,(R Z6412 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z385,Z3875,Z7547,Z385⟩,⟨(R (R Z1227 u22 22) u56 56),Z5044,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2084,(R Z5827 u102 102),Z2084,Z2084⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6584 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z609,(R (R Z4298 u56 56) u120 120),(R Z7783 u94 94),Z609⟩,⟨Z1432,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2274 107),Z6056,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3215 64),Z6823,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R (R Z7128 u92 92) u94 94),(R u65 Z125 65)⟩,⟨Z941,(R Z4752 u78 78),Z941,Z941⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5392 u102 102),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2524 49),(R Z6281 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3715,Z7404,(R Z272 u22 22)⟩,⟨(R Z1094 u87 87),(R Z4918 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1939 u102 102),(R (R Z5704 u56 56) u120 120),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2712 113),Z6444,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z403,(R (R Z4033 u56 56) u120 120),Z7607,Z403⟩,⟨(R u90 Z1286 90),(R Z5077 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2176,Z5854,Z2176,Z2176⟩,⟨(R u43 Z3018 43),Z6656,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4494,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,Z5248,Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z6110,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),Z6857,(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6963,(R u65 Z21 65)⟩,⟨Z758,(R Z4560 u102 102),Z758,Z758⟩,⟨Z1579,(R Z5289 u102 102),Z1579,Z1579⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6160,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z172,Z3578,(R Z7228 u92 92),Z172⟩,⟨Z993,(R (R Z4795 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1780 u102 102),(R Z5537 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2576 49),Z6332,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z3769,Z7462,Z344⟩,⟨Z1153,Z4991,Z1153,Z1153⟩,⟨Z2021,Z5746,Z2021,Z2021⟩,⟨Z2803,Z6502,Z2803,Z2803⟩⟩,⟨⟨(R u90 Z505 90),(R Z4148 u78 78),(R Z7695 u92 92),(R u90 Z505 90)⟩,⟨Z1365,(R Z5135 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z5978,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3099 u128 128),(R Z6766 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R Z7006 u94 94),(R u1 Z38 1)⟩,⟨Z822,(R Z4648 u102 102),Z822,Z822⟩,⟨Z1602,(R Z5329 u87 87),Z1602,Z1602⟩,⟨(R Z2484 u128 128),Z6204,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z191,Z3618,(R Z7312 u16 16),Z191⟩,⟨Z1009,(R (R Z4855 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1853,(R Z5574 u87 87),Z1853,Z1853⟩,⟨Z2626,Z6380,Z2626,Z2626⟩⟩,⟨⟨Z369,Z3830,(R (R Z7522 u92 92) u94 94),Z369⟩,⟨Z1169,Z5026,Z1169,Z1169⟩,⟨Z2050,(R (R (R Z5792 u56 56) u102 102) u120 120),Z2050,Z2050⟩,⟨(R u49 Z2898 49),(R Z6554 u92 92),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4232,(R Z7743 u92 92),(R u107 Z558 107)⟩,⟨(R Z1408 u92 92),(R (R Z5171 u78 78) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2246 43),Z6014,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3150 109),(R Z6797 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7097 u92 92),(R u65 Z70 65)⟩,⟨(R (R Z904 u22 22) u26 26),(R (R Z4718 u56 56) u120 120),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1627,Z5372,Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z6242 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R (R Z7363 u16 16) u94 94),(R u65 Z232 65)⟩,⟨Z1038,(R (R Z4894 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1883,Z5674,Z1883,Z1883⟩,⟨(R Z2677 u120 120),Z6420,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z389,Z3885,Z7583,Z389⟩,⟨Z1244,(R (R Z5051 u56 56) u120 120),Z1244,Z1244⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R (R Z5832 u56 56) u102 102) u120 120),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z6592 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4378 u87 87),(R Z7788 u94 94),(R Z616 u92 92)⟩,⟨(R Z1436 u26 26),Z5198,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2278 107),(R Z6068 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3252,(R (R Z6839 u92 92) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R Z7139 u94 94),(R u65 Z130 65)⟩,⟨Z959,(R Z4761 u78 78),Z959,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5399 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z6294,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3724,Z7415,(R (R Z295 u78 78) u102 102)⟩,⟨(R u86 Z1127 86),Z4932,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z6458 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4048,Z7619,(R u1 Z423 1)⟩,⟨Z1296,(R Z5083 u78 78),Z1296,Z1296⟩,⟨Z2202,(R (R Z5863 u56 56) u120 120),Z2202,Z2202⟩,⟨(R u107 Z3035 107),Z6678,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z691,(R (R Z4499 u56 56) u120 120),Z691,Z691⟩,⟨(R Z1513 u94 94),Z5255,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6864,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R Z6982 u92 92),(R u65 Z25 65)⟩,⟨Z773,(R (R Z4576 u56 56) u120 120),Z773,Z773⟩,⟨Z1583,Z5295,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6178,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z177,Z3585,(R Z7249 u92 92),Z177⟩,⟨Z997,(R Z4816 u87 87),Z997,Z997⟩,⟨(R u43 Z1789 43),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3795,Z7493,(R Z350 u87 87)⟩,⟨Z1157,(R (R Z4998 u56 56) u120 120),Z1157,Z1157⟩,⟨Z2028,Z5754,Z2028,Z2028⟩,⟨(R Z2810 u56 56),Z6514,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4160 u78 78) u102 102),Z7706,(R u43 Z519 43)⟩,⟨Z1383,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z5988,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6772 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R (R Z7059 u16 16) u94 94),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),(R (R Z4680 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1610,(R Z5335 u87 87),Z1610,Z1610⟩,⟨(R u49 Z2491 49),Z6214,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R (R Z7323 u16 16) u94 94),(R u1 Z195 1)⟩,⟨Z1016,Z4863,Z1016,Z1016⟩,⟨Z1862,(R Z5580 u87 87),Z1862,Z1862⟩,⟨(R Z2651 u56 56),Z6388,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z377 u16 16),Z3847,(R Z7532 u94 94),(R Z377 u16 16)⟩,⟨Z1207,(R Z5033 u102 102),Z1207,Z1207⟩,⟨Z2056,(R (R Z5807 u56 56) u120 120),Z2056,Z2056⟩,⟨(R u113 Z2934 113),(R Z6562 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z7771 u94 94),(R Z586 u16 16)⟩,⟨Z1418,(R Z5177 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2250 43),Z6024,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z6808 u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7108 u92 92),(R u1 Z91 1)⟩,⟨(R u90 (R u86 Z920 86) 90),(R Z4733 u78 78),(R u90 (R u86 Z920 86) 90),(R u90 (R u86 Z920 86) 90)⟩,⟨(R u64 Z1634 64),Z5376,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2515 113),(R Z6252 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3682,(R (R Z7367 u16 16) u94 94),Z244⟩,⟨Z1042,(R Z4904 u78 78),Z1042,Z1042⟩,⟨Z1887,(R (R (R Z5683 u56 56) u102 102) u120 120),Z1887,Z1887⟩,⟨Z2681,Z6428,Z2681,Z2681⟩⟩,⟨⟨Z393,Z3892,(R Z7597 u94 94),Z393⟩,⟨Z1273,(R Z5061 u78 78),Z1273,Z1273⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5839 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2987 90),Z6610,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4406 u56 56) u87 87) u120 120),Z7804,(R u45 Z625 45)⟩,⟨Z1468,(R Z5223 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2307 45),Z6080,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3261 u128 128),(R Z6845 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3545,Z7146,Z152⟩,⟨Z971,(R Z4770 u87 87),Z971,Z971⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5411,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z6304,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3738,(R Z7435 u94 94),Z309⟩,⟨(R u86 Z1134 86),(R Z4938 u87 87),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1965,(R (R Z5721 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2731,Z6468,Z2731,Z2731⟩⟩,⟨⟨Z459,Z4080,(R Z7652 u94 94),Z459⟩,⟨(R u90 Z1342 90),(R (R Z5103 u78 78) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2206,Z5886,Z2206,Z2206⟩,⟨(R u107 Z3044 107),Z6692,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4516,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1517 u94 94),Z5262,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),(R Z6130 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z6918 u16 16),(R u1 Z5 1)⟩,⟨(R Z748 u16 16),(R (R Z4538 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,(R (R Z5273 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z6140,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z161,Z3553,(R (R Z7178 u16 16) u92 92),Z161⟩,⟨(R Z985 u87 87),Z4781,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,(R Z5522 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6314 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z323,Z3759,(R Z7453 u94 94),Z323⟩,⟨(R (R u86 Z1145 86) u94 94),Z4947,(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z2002,Z5735,Z2002,Z2002⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),Z6482,(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4106 u56 56) u120 120),(R Z7657 u94 94),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5109 u78 78) u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2217 43),Z5962,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u64 Z3063 64),(R Z6738 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,(R Z6995 u92 92),(R u65 Z30 65)⟩,⟨Z809,(R (R Z4606 u56 56) u120 120),Z809,Z809⟩,⟨Z1588,Z5302,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6190,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z184,Z3601,(R (R Z7297 u16 16) u92 92),Z184⟩,⟨Z1002,Z4839,Z1002,Z1002⟩,⟨(R u107 Z1827 107),(R (R (R (R Z5562 u56 56) u87 87) u102 102) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z6364 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,Z3813,Z7506,Z356⟩,⟨Z1162,Z5011,Z1162,Z1162⟩,⟨Z2041,(R (R Z5770 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2834 u120 120),(R (R Z6536 u92 92) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4176 u56 56) u78 78) u120 120),(R (R Z7734 u92 92) u94 94),(R u107 Z545 107)⟩,⟨Z1398,(R Z5154 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2239 107),Z5998,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6783 u92 92),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7074,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4696 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1620 u87 87),Z5358,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2499 49),Z6224,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3644,(R Z7338 u16 16),(R u1 Z211 1)⟩,⟨Z1025,(R (R Z4872 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1875,(R (R Z5659 u56 56) u120 120),Z1875,Z1875⟩,⟨Z2663,Z6404,Z2663,Z2663⟩⟩,⟨⟨Z382,Z3862,(R Z7537 u94 94),Z382⟩,⟨(R (R Z1224 u22 22) u56 56),Z5041,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2067,(R Z5823 u102 102),Z2067,Z2067⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6578 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z592,Z4268,(R Z7778 u94 94),Z592⟩,⟨Z1423,(R Z5184 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2271 107),Z6048,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6819 u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R Z7119 u94 94),(R u65 Z116 65)⟩,⟨(R u90 (R u86 Z926 86) 90),(R (R Z4747 u56 56) u120 120),(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,⟨(R Z1646 u16 16),Z5385,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2521 113),(R Z6264 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3708,(R Z7401 u92 92),Z262⟩,⟨Z1068,(R Z4915 u78 78),Z1068,Z1068⟩,⟨(R u45 Z1905 45),Z5699,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),Z6438,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z399,Z4012,(R Z7602 u94 94),Z399⟩,⟨(R u90 Z1281 90),(R Z5072 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5849 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),Z6622,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4476,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1489,(R Z5232 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3274 64),(R Z6851 u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R Z6950 u94 94),(R u1 Z18 1)⟩,⟨Z753,Z4552,Z753,Z753⟩,⟨Z1576,(R Z5285 u102 102),Z1576,Z1576⟩,⟨(R u45 Z2336 45),Z6152,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z165,Z3572,(R Z7206 u94 94),Z165⟩,⟨Z990,(R Z4791 u102 102),Z990,Z990⟩,⟨Z1772,(R Z5531 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z6324,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3763,(R Z7457 u94 94),Z331⟩,⟨Z1150,(R Z4974 u87 87),Z1150,Z1150⟩,⟨Z2017,Z5740,Z2017,Z2017⟩,⟨(R u126 (R u86 Z2778 86) 126),(R Z6496 u92 92),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4142 u78 78),Z7680,(R u90 Z495 90)⟩,⟨Z1360,(R Z5127 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z5972,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,Z6758,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z35,Z3415,(R Z7003 u94 94),Z35⟩,⟨Z813,(R Z4632 u102 102),Z813,Z813⟩,⟨Z1592,(R (R Z5309 u56 56) u120 120),Z1592,Z1592⟩,⟨Z2476,(R Z6198 u94 94),Z2476,Z2476⟩⟩,⟨⟨Z188,Z3613,(R Z7308 u16 16),Z188⟩,⟨Z1006,Z4848,Z1006,Z1006⟩,⟨Z1840,(R Z5571 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z6374,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z363,Z3818,Z7516,Z363⟩,⟨Z1166,(R (R Z5017 u56 56) u120 120),Z1166,Z1166⟩,⟨Z2047,(R (R Z5779 u56 56) u120 120),Z2047,Z2047⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6548 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R (R Z7738 u92 92) u94 94),(R u107 Z554 107)⟩,⟨Z1403,(R (R Z5167 u78 78) u102 102),Z1403,Z1403⟩,⟨(R u43 Z2243 43),Z6008,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),Z6788,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,Z7087,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4710 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1624 u87 87),Z5363,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2507 113),(R Z6238 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,(R (R Z7356 u16 16) u92 92),(R u65 Z226 65)⟩,⟨Z1034,(R Z4880 u102 102),Z1034,Z1034⟩,⟨Z1880,(R (R Z5668 u56 56) u120 120),Z1880,Z1880⟩,⟨Z2674,(R Z6414 u94 94),Z2674,Z2674⟩⟩,⟨⟨Z386,Z3880,(R Z7569 u94 94),Z386⟩,⟨(R u86 Z1238 86),(R (R Z5047 u56 56) u120 120),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2093,(R (R (R Z5828 u56 56) u102 102) u120 120),Z2093,Z2093⟩,⟨(R u126 Z2973 126),(R Z6586 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4300 u56 56) u120 120),(R Z7784 u94 94),(R Z612 u92 92)⟩,⟨Z1433,(R Z5194 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2275 107),Z6060,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3220 64),Z6824,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R Z7129 u92 92),(R u65 Z126 65)⟩,⟨Z954,(R (R Z4754 u78 78) u87 87),Z954,Z954⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z5393 u56 56) u102 102) u120 120),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2525 49),(R Z6282 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3716,Z7406,(R Z273 u22 22)⟩,⟨(R u86 Z1122 86),(R Z4920 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1947,Z5706,Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z6450,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z405,(R (R Z4034 u56 56) u120 120),Z7609,Z405⟩,⟨(R u90 Z1287 90),(R Z5078 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨(R u107 Z3028 107),Z6662,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4496,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1504,Z5251,Z1504,Z1504⟩,⟨(R u109 Z2317 109),Z6112,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z6858,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6965,(R u65 Z22 65)⟩,⟨Z764,Z4568,Z764,Z764⟩,⟨Z1580,(R Z5291 u102 102),Z1580,Z1580⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6170 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z173,Z3581,(R Z7229 u94 94),Z173⟩,⟨Z994,Z4796,Z994,Z994⟩,⟨Z1781,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2578 49),Z6336,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3773,Z7463,(R Z347 u87 87)⟩,⟨Z1154,Z4992,Z1154,Z1154⟩,⟨Z2022,(R (R Z5747 u56 56) u120 120),Z2022,Z2022⟩,⟨Z2806,Z6504,Z2806,Z2806⟩⟩,⟨⟨(R Z507 u78 78),(R Z4150 u78 78),(R Z7697 u94 94),(R Z507 u78 78)⟩,⟨Z1371,(R Z5137 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2230 107),Z5980,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6768 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7010,(R u1 Z39 1)⟩,⟨Z823,(R (R Z4660 u56 56) u120 120),Z823,Z823⟩,⟨Z1604,(R Z5330 u87 87),Z1604,Z1604⟩,⟨(R Z2485 u128 128),Z6206,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z192,Z3619,(R Z7314 u16 16),Z192⟩,⟨Z1010,Z4856,Z1010,Z1010⟩,⟨Z1856,(R Z5576 u87 87),Z1856,Z1856⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨Z372,Z3842,(R Z7523 u92 92),Z372⟩,⟨Z1170,(R Z5029 u102 102),Z1170,Z1170⟩,⟨Z2051,Z5797,Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R Z6556 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,Z4236,(R Z7744 u92 92),Z559⟩,⟨(R Z1409 u92 92),(R Z5173 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2247 43),Z6016,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3151 109),Z6800,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R Z7098 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z905 u22 22) u26 26),(R (R Z4720 u56 56) u120 120),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u64 Z1629 64),Z5373,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2512 113),(R Z6244 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,(R (R Z7364 u16 16) u94 94),(R u65 Z233 65)⟩,⟨(R Z1039 u92 92),(R (R Z4898 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,Z5675,Z1884,Z1884⟩,⟨Z2678,Z6422,Z2678,Z2678⟩⟩,⟨⟨Z390,Z3886,Z7584,Z390⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5053 u56 56) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R (R Z2099 u102 102) u120 120),(R (R (R Z5834 u56 56) u102 102) u120 120),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u126 Z2983 126),(R Z6594 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4380 u87 87),(R Z7791 u94 94),(R Z617 u92 92)⟩,⟨(R Z1439 u26 26),Z5201,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2294,Z6070,Z2294,Z2294⟩,⟨Z3255,(R Z6840 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3525,(R Z7140 u94 94),Z139⟩,⟨Z960,(R (R (R Z4764 u56 56) u78 78) u120 120),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5402,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),Z6296,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3733,(R Z7424 u92 92),Z300⟩,⟨(R u86 Z1128 86),(R (R Z4933 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1959,(R (R Z5713 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R Z6460 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,(R Z4050 u78 78),(R (R Z7643 u92 92) u94 94),Z429⟩,⟨Z1299,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1299,Z1299⟩,⟨Z2203,(R (R Z5865 u56 56) u120 120),Z2203,Z2203⟩,⟨(R u107 Z3037 107),Z6680,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4500 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1514 u94 94),Z5257,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),Z6120,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,Z6986,(R u65 Z26 65)⟩,⟨Z774,Z4578,Z774,Z774⟩,⟨Z1584,Z5297,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6182,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3589,(R Z7259 u94 94),Z178⟩,⟨Z998,(R Z4821 u87 87),Z998,Z998⟩,⟨Z1807,(R Z5548 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3799,Z7494,(R Z351 u87 87)⟩,⟨Z1158,Z5002,Z1158,Z1158⟩,⟨Z2029,Z5755,Z2029,Z2029⟩,⟨(R Z2811 u56 56),Z6516,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4166 u78 78),Z7707,(R u43 Z521 43)⟩,⟨Z1384,(R Z5145 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2235 107),(R Z5990 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6773 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R Z7062 u16 16),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),Z4692,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1611,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1611,Z1611⟩,⟨(R u49 Z2492 49),Z6216,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R Z7329 u16 16),(R u1 Z200 1)⟩,⟨Z1018,(R (R Z4864 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1863,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1863,Z1863⟩,⟨Z2652,Z6390,Z2652,Z2652⟩⟩,⟨⟨(R Z378 u16 16),Z3854,(R Z7533 u94 94),(R Z378 u16 16)⟩,⟨Z1209,(R Z5035 u102 102),Z1209,Z1209⟩,⟨Z2058,(R (R Z5811 u56 56) u120 120),Z2058,Z2058⟩,⟨Z2942,(R Z6570 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(R Z4258 u87 87),(R Z7772 u94 94),(R Z587 u16 16)⟩,⟨Z1419,(R Z5178 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z6032,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R Z6809 u94 94),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R Z7109 u94 94),(R u1 Z100 1)⟩,⟨(R u86 Z921 86),Z4734,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1636,Z5377,Z1636,Z1636⟩,⟨(R u113 Z2516 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3683,(R Z7378 u16 16),Z247⟩,⟨(R Z1063 u22 22),(R Z4905 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1888,(R (R Z5689 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z6430,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z394,Z3976,(R Z7598 u94 94),Z394⟩,⟨(R Z1275 u26 26),(R Z5066 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5840,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u90 Z2988 90),Z6612,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4408 u56 56) u87 87) u120 120),Z7818,(R u45 Z627 45)⟩,⟨Z1470,(R Z5224 u87 87),Z1470,Z1470⟩,⟨(R u45 Z2309 45),Z6084,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3262 u128 128),(R Z6846 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3546,Z7149,Z156⟩,⟨Z972,Z4772,Z972,Z972⟩,⟨Z1731,(R (R Z5412 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6306,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z310,Z3739,Z7436,Z310⟩,⟨(R u86 Z1137 86),Z4940,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1966,(R (R (R Z5728 u56 56) u102 102) u120 120),Z1966,Z1966⟩,⟨Z2734,Z6470,Z2734,Z2734⟩⟩,⟨⟨Z466,Z4082,(R Z7653 u94 94),Z466⟩,⟨(R u90 Z1343 90),(R (R Z5104 u78 78) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2212 43),(R Z5918 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3045 107),Z6696,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4524 u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1522,Z5263,Z1522,Z1522⟩,⟨(R u109 Z2326 109),(R Z6132 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,Z6889,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R (R Z6923 u16 16) u94 94),(R u1 Z8 1)⟩,⟨(R Z749 u16 16),(R (R Z4539 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1573,Z5276,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z6144,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z162,Z3555,(R Z7181 u16 16),Z162⟩,⟨Z986,Z4783,Z986,Z986⟩,⟨Z1755,(R Z5527 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6316 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z326,Z3760,(R Z7454 u94 94),Z326⟩,⟨(R (R u86 Z1146 86) u94 94),(R (R Z4948 u56 56) u120 120),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z2003,Z5737,Z2003,Z2003⟩,⟨(R (R Z2759 u22 22) u62 62),Z6484,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4108 u56 56) u120 120),(R Z7658 u94 94),(R Z484 u26 26)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2223 43),Z5964,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3065 64),(R Z6739 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3399,(R Z6996 u92 92),(R u65 Z31 65)⟩,⟨Z810,(R (R Z4608 u56 56) u120 120),Z810,Z810⟩,⟨Z1589,(R (R Z5303 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6192,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3602,(R (R Z7298 u16 16) u94 94),Z185⟩,⟨Z1003,Z4844,Z1003,Z1003⟩,⟨(R u107 Z1828 107),(R (R Z5563 u87 87) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z6366 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3814,Z7507,Z357⟩,⟨Z1163,(R Z5013 u102 102),Z1163,Z1163⟩,⟨Z2043,Z5771,Z2043,Z2043⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6538 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4178 u78 78),(R (R Z7735 u92 92) u94 94),(R u107 Z547 107)⟩,⟨Z1399,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1399,Z1399⟩,⟨(R u107 Z2240 107),Z6000,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6784 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7075,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4706,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1621,(R (R Z5359 u56 56) u120 120),Z1621,Z1621⟩,⟨(R u49 Z2503 49),Z6226,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,(R Z7340 u16 16),(R u1 Z213 1)⟩,⟨Z1027,Z4873,Z1027,Z1027⟩,⟨Z1876,Z5660,Z1876,Z1876⟩,⟨Z2664,Z6406,Z2664,Z2664⟩⟩,⟨⟨Z383,Z3866,Z7540,Z383⟩,⟨(R (R Z1225 u22 22) u56 56),Z5042,(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2080,(R (R (R Z5824 u56 56) u102 102) u120 120),Z2080,Z2080⟩,⟨(R Z2970 u26 26),(R Z6580 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z596,Z4270,(R Z7779 u94 94),Z596⟩,⟨Z1430,(R Z5186 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z6050,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3211,(R Z6820 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,Z7120,(R u65 Z117 65)⟩,⟨(R u90 (R u86 Z927 86) 90),Z4748,(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨Z1659,(R (R Z5386 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2522,(R Z6276 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z268 u22 22),Z3710,(R Z7402 u94 94),(R Z268 u22 22)⟩,⟨(R u86 Z1076 86),(R Z4916 u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u109 Z1930 109),Z5701,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),Z6440,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z400,(R Z4020 u102 102),(R Z7603 u94 94),Z400⟩,⟨(R u90 Z1283 90),(R (R Z5074 u78 78) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2155,Z5851,Z2155,Z2155⟩,⟨(R u43 Z3009 43),Z6640,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4484 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1490,(R Z5234 u87 87),Z1490,Z1490⟩,⟨(R u109 Z2314 109),Z6104,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3283 64),(R Z6852 u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z6953,(R u65 Z19 65)⟩,⟨Z755,Z4556,Z755,Z755⟩,⟨Z1577,(R Z5287 u102 102),Z1577,Z1577⟩,⟨(R u45 Z2338 45),Z6156,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z166,Z3574,(R Z7218 u94 94),Z166⟩,⟨Z991,Z4792,Z991,Z991⟩,⟨(R Z1778 u102 102),(R Z5532 u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2558 113),Z6328,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3764,(R Z7458 u94 94),Z333⟩,⟨Z1151,(R (R (R Z4975 u56 56) u87 87) u120 120),Z1151,Z1151⟩,⟨Z2018,Z5742,Z2018,Z2018⟩,⟨Z2787,(R Z6498 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z499 90),(R Z4143 u78 78),(R Z7689 u92 92),(R u90 Z499 90)⟩,⟨Z1361,(R Z5132 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2227 107),Z5974,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3080,(R Z6764 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R Z7004 u94 94),(R u1 Z36 1)⟩,⟨Z820,(R (R (R Z4634 u56 56) u102 102) u120 120),Z820,Z820⟩,⟨Z1599,Z5311,Z1599,Z1599⟩,⟨(R Z2482 u128 128),(R Z6200 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z189,Z3614,(R (R Z7310 u16 16) u92 92),Z189⟩,⟨Z1007,Z4849,Z1007,Z1007⟩,⟨Z1849,(R Z5572 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6376,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z3823,Z7517,Z365⟩,⟨Z1167,Z5018,Z1167,Z1167⟩,⟨Z2048,(R (R Z5783 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2839 u87 87),(R Z6550 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4224 u102 102),(R Z7741 u92 92),(R u107 Z556 107)⟩,⟨Z1404,(R (R (R (R Z5168 u56 56) u78 78) u102 102) u120 120),Z1404,Z1404⟩,⟨(R u43 Z2244 43),Z6010,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),Z6794,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z7090,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4711 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,Z5368,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z6240 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3660,(R (R Z7357 u16 16) u92 92),(R u65 Z227 65)⟩,⟨(R Z1036 u92 92),(R (R Z4885 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1881,Z5669,Z1881,Z1881⟩,⟨(R Z2675 u120 120),(R Z6416 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z387,Z3881,(R Z7579 u94 94),Z387⟩,⟨(R u86 Z1239 86),Z5048,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z5829 u102 102),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u90 Z2976 90),(R Z6588 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z614 u92 92),Z4302,(R Z7785 u94 94),(R Z614 u92 92)⟩,⟨(R Z1434 u26 26),Z5196,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2276 107),(R Z6064 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3237,Z6826,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R Z7137 u94 94),(R u65 Z127 65)⟩,⟨Z957,(R Z4758 u78 78),Z957,Z957⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5394 u102 102),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2526 49),(R Z6284 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3719,Z7412,(R u86 Z276 86)⟩,⟨(R u86 Z1124 86),(R Z4923 u87 87),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1950,(R Z5709 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z6452,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R (R Z4035 u56 56) u120 120),Z7612,Z406⟩,⟨Z1292,(R Z5079 u78 78),Z1292,Z1292⟩,⟨Z2178,(R (R Z5857 u56 56) u120 120),Z2178,Z2178⟩,⟨(R u107 Z3031 107),Z6664,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z679,(R (R Z4497 u56 56) u120 120),Z679,Z679⟩,⟨Z1506,Z5252,Z1506,Z1506⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6860,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R Z6973 u94 94),(R u65 Z23 65)⟩,⟨Z767,Z4572,Z767,Z767⟩,⟨Z1581,Z5293,Z1581,Z1581⟩,⟨Z2382,Z6174,Z2382,Z2382⟩⟩,⟨⟨Z175,Z3582,Z7233,Z175⟩,⟨Z995,(R Z4814 u87 87),Z995,Z995⟩,⟨(R Z1782 u102 102),(R Z5539 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2579 49),Z6338,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,Z3774,Z7474,Z348⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z2025,(R (R Z5749 u56 56) u120 120),Z2025,Z2025⟩,⟨Z2807,Z6508,Z2807,Z2807⟩⟩,⟨⟨Z512,(R Z4152 u78 78),(R Z7699 u94 94),Z512⟩,⟨Z1381,(R Z5138 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z5984,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6769 u16 16) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z7025,(R u1 Z40 1)⟩,⟨(R Z824 u78 78),Z4676,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1605,(R (R Z5332 u87 87) u102 102),Z1605,Z1605⟩,⟨(R Z2486 u128 128),Z6208,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z193,Z3620,(R Z7315 u16 16),Z193⟩,⟨Z1014,Z4858,Z1014,Z1014⟩,⟨Z1858,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1858,Z1858⟩,⟨Z2648,Z6384,Z2648,Z2648⟩⟩,⟨⟨(R Z374 u16 16),Z3843,(R Z7526 u92 92),(R Z374 u16 16)⟩,⟨Z1201,(R Z5031 u102 102),Z1201,Z1201⟩,⟨Z2053,(R (R Z5798 u56 56) u120 120),Z2053,Z2053⟩,⟨(R u49 Z2911 49),(R Z6558 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z565,(R (R Z4238 u56 56) u120 120),(R Z7769 u94 94),Z565⟩,⟨(R Z1410 u92 92),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2248 43),Z6018,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3189 126),Z6801,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7102,Z88⟩,⟨(R Z906 u22 22),Z4726,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1630,(R Z5374 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R Z6248 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,(R (R Z7365 u16 16) u94 94),(R u65 Z237 65)⟩,⟨(R Z1040 u92 92),(R (R Z4900 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R (R Z5676 u56 56) u120 120),Z1885,Z1885⟩,⟨(R Z2679 u120 120),Z6424,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z391,Z3887,(R (R Z7588 u92 92) u94 94),Z391⟩,⟨Z1254,Z5055,Z1254,Z1254⟩,⟨(R Z2100 u120 120),(R Z5836 u102 102),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 Z2984 126),Z6602,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z618,(R Z4384 u87 87),Z7797,Z618⟩,⟨Z1466,(R (R Z5204 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z6072,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3258 u128 128),(R Z6842 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3536,(R Z7141 u94 94),Z141⟩,⟨Z962,(R Z4765 u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5404 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z6298,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z306,Z3735,(R Z7425 u94 94),Z306⟩,⟨(R u86 Z1131 86),Z4934,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1962,Z5714,Z1962,Z1962⟩,⟨(R u113 Z2725 113),Z6464,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R Z7647 u92 92),(R u65 Z440 65)⟩,⟨Z1306,(R Z5085 u78 78),Z1306,Z1306⟩,⟨Z2204,Z5867,Z2204,Z2204⟩,⟨(R u107 Z3041 107),Z6682,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4510,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1515 u94 94),Z5258,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),Z6124,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,Z6987,(R u65 Z27 65)⟩,⟨Z775,Z4580,Z775,Z775⟩,⟨Z1585,Z5298,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6184,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z179,Z3591,(R Z7261 u94 94),Z179⟩,⟨Z999,(R (R (R Z4822 u56 56) u87 87) u120 120),Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z5550 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z6356,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3800,Z7496,(R Z352 u87 87)⟩,⟨Z1159,Z5007,Z1159,Z1159⟩,⟨Z2032,(R (R Z5757 u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2812 u56 56),Z6522,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),Z7708,(R u43 Z522 43)⟩,⟨Z1385,(R Z5147 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2236 107),(R Z5992 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R Z6774 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z7065 u16 16),(R u1 Z44 1)⟩,⟨(R Z829 u78 78),(R (R Z4693 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1614,(R Z5339 u87 87),Z1614,Z1614⟩,⟨(R u49 Z2494 49),Z6218,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R (R Z7333 u16 16) u92 92),(R u1 Z201 1)⟩,⟨Z1019,Z4865,Z1019,Z1019⟩,⟨Z1866,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1866,Z1866⟩,⟨(R Z2653 u56 56),Z6392,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z3859,(R Z7534 u94 94),(R Z379 u16 16)⟩,⟨Z1218,Z5037,Z1218,Z1218⟩,⟨Z2060,(R (R Z5813 u56 56) u120 120),Z2060,Z2060⟩,⟨Z2946,(R Z6572 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R Z4259 u87 87),(R Z7773 u94 94),(R Z588 u16 16)⟩,⟨Z1420,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1420,Z1420⟩,⟨(R u43 Z2252 43),Z6036,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6810,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z7112,(R u1 Z101 1)⟩,⟨(R u86 Z922 86),Z4740,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u64 Z1638 64),(R (R Z5378 u56 56) u120 120),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2517 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z249,Z3684,Z7398,Z249⟩,⟨(R Z1064 u22 22),(R (R Z4907 u78 78) u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1889,Z5692,Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z6432,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z396,Z3984,(R Z7599 u94 94),Z396⟩,⟨(R Z1276 u26 26),(R Z5068 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5842,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2989 126),Z6616,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4418 u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1471,(R Z5225 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2310 45),Z6088,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,(R Z6848 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,Z3547,Z7160,Z158⟩,⟨Z982,Z4773,Z982,Z982⟩,⟨Z1742,(R (R Z5414 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6308,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z318,Z3741,(R (R Z7444 u92 92) u94 94),Z318⟩,⟨(R u86 Z1140 86),Z4941,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1967,(R Z5729 u102 102),Z1967,Z1967⟩,⟨(R (R Z2755 u56 56) u62 62),Z6472,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z472,(R Z4092 u102 102),(R Z7654 u94 94),Z472⟩,⟨(R u90 Z1353 90),(R (R Z5105 u78 78) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2213 43),Z5956,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3047,(R Z6715 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R (R Z1540 u22 22) u26 26),(R (R Z5264 u56 56) u120 120),(R (R Z1540 u22 22) u26 26),(R (R Z1540 u22 22) u26 26)⟩,⟨(R u109 Z2327 109),(R Z6134 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3328,(R Z6892 u94 94),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40539 ok40539)
