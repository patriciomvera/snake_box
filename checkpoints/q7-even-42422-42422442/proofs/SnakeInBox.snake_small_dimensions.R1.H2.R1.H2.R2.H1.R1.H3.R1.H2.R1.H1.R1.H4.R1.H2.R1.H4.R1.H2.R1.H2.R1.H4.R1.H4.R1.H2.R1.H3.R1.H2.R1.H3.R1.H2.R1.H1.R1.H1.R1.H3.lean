import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816755) (lf 936845490254381104) (lf 57349)) (node (lf 8191210140627843072142) (lf 10939531316) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311931) (lf 927836089560449068) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973286937) (lf 116010289201200) (lf 5973286937) (lf 5973286937))) (node (node (lf 9740205143287027277828) (lf 3522833) (lf 9002812838871671652388) (lf 9740205143287027277828)) (node (lf 129205167038635) (lf 13087244384) (lf 129205167038635) (lf 129205167038635)) (node (lf 55531042086981) (lf 131948912050228) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398543) (lf 3260741) (lf 1062942977796407338) (lf 44533509398543)) (node (lf 62126769446929) (lf 79173159485456) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027432139) (lf 954865383906115642) (lf 14027432139) (lf 14027432139)) (node (lf 59930162339885) (lf 1071944681774759950) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10330573011789929414664) (lf 3449251) (lf 8781505966376422457404) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 954849988058710046) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579089) (lf 8855365009061525962828) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 8707655917696434176020) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1204363) (lf 140204578889919) (lf 1062950677867495480) (lf 1204363)) (node (lf 10773348927599370608674) (lf 102265520914490) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356244535) (lf 131948911951918) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 1004399484933111844) (lf 614427) (lf 614427))) (node (node (lf 1269899) (lf 3490079) (lf 9002947946860493013028) (lf 1269899)) (node (lf 59927477755949) (lf 711647910256951312) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302198343) (lf 116556554731572) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 6936723444023752441864) (lf 7852564549) (lf 7852564549))) (node (node (lf 10805715081) (lf 3244369) (lf 8781496952580097933360) (lf 10805715081)) (node (lf 92487031301390908245950482) (lf 83567179104280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 109959484866624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994217999302828) (lf 7010564466812788293646) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7969822190145161576596) (lf 89619862126608) (lf 9003083068043453907004) (lf 7969822190145161576596)) (node (lf 66524816023607) (lf 1116979577060065310) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972254741) (lf 113258019946574) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329300533) (lf 8707709960891962720276) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13221568645) (lf 8523751489) (lf 1098986071956291652) (lf 13221568645)) (node (lf 12282290311) (lf 136350381572160) (lf 12282290311) (lf 12282290311)) (node (lf 34638307647519) (lf 1117002666804314158) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 950367284923760682) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1417361) (lf 3178801) (lf 7674692302657953431590) (lf 1417361)) (node (lf 15906218149) (lf 1116971880478572560) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 1080963973643763766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 6936804508817045258248) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 8707691962986127622194) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 83569326686232) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 1080980466318344256) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 792721505279934484) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627467) (lf 900827138461597726) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 1144001175227432990) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 1144046255204073568) (lf 974937) (lf 974937)) (node (lf 8121147447) (lf 936838893184614436) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 8707628904894762926116) (lf 13355786375)) (node (lf 96768164659336) (lf 113260637192270) (lf 96768164659336) (lf 96768164659336)) (node (lf 4362592317) (lf 136347764326446) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 1062965523153518652) (lf 2089183) (lf 2089183))) (node (node (lf 87420906365067) (lf 3359035) (lf 6936777505910978658346) (lf 87420906365067)) (node (lf 34637770743823) (lf 900799096754339856) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 1116992771468492854) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 8781587002582412951560) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677910023) (lf 3178861) (lf 1098976173398753330) (lf 1677910023)) (node (lf 93091568025198314593222676) (lf 1080947481775046680) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418129) (lf 8855355999663247949896) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194665) (lf 7674584206371291693076) (lf 7584194665) (lf 7584194665))) (node (node (lf 990895282853200020) (lf 107214597963822) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911276715) (lf 837764095133827116) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 1004392886386851854) (lf 1827015) (lf 1827015)) (node (lf 8121131113) (lf 792727003643379754) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 155655) (lf 16846250171) (lf 1098975076840013872) (lf 155655)) (node (lf 10805780625) (lf 139651063988276) (lf 10805780625) (lf 10805780625)) (node (lf 35738221977645) (lf 1116987273641721900) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564368537) (lf 101165807853624) (lf 14564368537) (lf 14564368537))) (node (node (lf 110511187370119) (lf 3277077) (lf 8707691955289546227748) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 131954482577520) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115943859833552900) (lf 954873077803057204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 792721504474628104) (lf 1990851) (lf 1990851))) (node (node (lf 1225023082331250702) (lf 3375433) (lf 6936777509209513541680) (lf 1225023082331250702)) (node (lf 11879686289) (lf 1116971880747565072) (lf 11879686289) (lf 11879686289)) (node (lf 14027432133) (lf 102262903668794) (lf 14027432133) (lf 14027432133)) (node (lf 110016382146554406048989228) (lf 8707601871202370748430) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560971784) (lf 3416479) (lf 8707746011679214305340) (lf 10330573028832560971784)) (node (lf 100617327796375) (lf 6863008537417445982238) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080978823360118928) (lf 1080976068271931468) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986913395) (lf 7010564470111323176980) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 1148555360443547838) (lf 936852087324147772) (lf 1597587)) (node (lf 11611185285) (lf 109962102112320) (lf 11611185285) (lf 11611185285)) (node (lf 35738356211759) (lf 100063880069166) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 1062965521542905892) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3227941) (lf 6936741474914936373286) (lf 11476787339)) (node (lf 103915460059301) (lf 774698305040252944) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503794375) (lf 139646433230900) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 7010528434717234380808) (lf 15906676933) (lf 15906676933))) (node (node (lf 14027071633) (lf 3473749) (lf 8707746005082144538672) (lf 14027071633)) (node (lf 133603213598867) (lf 83569326587928) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858300559) (lf 112156629106752) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 8707691943194918322190) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 107212048400400) (lf 1098992666073170000) (lf 1269787)) (node (lf 66524279119897) (lf 927828391100006430) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632852) (lf 1144027563506499662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676543674628493180980) (lf 8707800032884510294036) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11074183301) (lf 8389599297) (lf 1099008062188847212) (lf 11074183301)) (node (lf 11879637157) (lf 139648916504640) (lf 11879637157) (lf 11879637157)) (node (lf 105015911309471) (lf 1080977167783411758) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389402717) (lf 1062972119015325738) (lf 8389402717) (lf 8389402717))) (node (node (lf 1679493) (lf 3162419) (lf 9002857875967457067046) (lf 1679493)) (node (lf 34637904994347) (lf 837748703850086416) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877768) (lf 900819987475267638) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 7674692286165279014920) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836929063844724740) (lf 3514795) (lf 7674692309255023198258) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1143997876692058136) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523155985) (lf 131948912312384) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788341966) (lf 855771900063236116) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12684845205) (lf 89620801880094) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 94564442816556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974919) (lf 1117024657305698416) (lf 974919) (lf 974919)) (node (lf 7986798647) (lf 1098968479770247204) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 6789194542823244169252) (lf 11208417415)) (node (lf 1400875) (lf 116559172075604) (lf 1400875) (lf 1400875)) (node (lf 35738222010417) (lf 100062001020980) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 1099000917242314812) (lf 876645) (lf 876645))) (node (node (lf 113810124972175) (lf 3244349) (lf 7674674290458467172394) (lf 113810124972175)) (node (lf 61027123585063) (lf 918813495263854608) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 954865381221597242) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 6567707501054132387854) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893331) (lf 3342701) (lf 7674692312553558081592) (lf 10268893331)) (node (lf 34638441930791) (lf 774706001621647390) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192721) (lf 927851482723237960) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194609) (lf 6936723450620822208532) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613777399822) (lf 112163272884270) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 927836086473326636) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 116009215361044) (lf 1630359) (lf 1630359)) (node (lf 136905775554745) (lf 855777398426681386) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 1138821) (lf 8389566525) (lf 936846589766008882) (lf 1138821)) (node (lf 352291) (lf 107214598307894) (lf 352291) (lf 352291)) (node (lf 11658630518499585720364) (lf 1116987273910353964) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761939) (lf 122608298491966) (lf 761939) (lf 761939))) (node (node (lf 10268844169) (lf 3408153) (lf 7674692301558441803812) (lf 10268844169)) (node (lf 26941055131685) (lf 139648916504700) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 954875276826345524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 936836692550746120) (lf 1876069) (lf 1876069))) (node (node (lf 10805715087) (lf 3391821) (lf 6936804530807277813808) (lf 10805715087)) (node (lf 131953275011216) (lf 774702705234247704) (lf 131953275011216) (lf 131953275011216)) (node (lf 14832738501) (lf 9372062984415078187066) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823949) (lf 8707628892800135020558) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 3383707) (lf 8707800054874742849596) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 837756396404949022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 1080976069077368908) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 9002812830075578630164) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 8523849849) (lf 1098981673909780540) (lf 2483101701)) (node (lf 1368103) (lf 113260637044800) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 113254932676654) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056415) (lf 1004406082137194534) (lf 2056415) (lf 2056415))) (node (node (lf 1187979) (lf 3162407) (lf 7674638259462424887334) (lf 1187979)) (node (lf 15906218155) (lf 79169132544016) (lf 15906218155) (lf 15906218155)) (node (lf 15503777927) (lf 139646433460276) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 6789194527430081380360) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252850312) (lf 3424599) (lf 9002947953457562779696) (lf 7674638256168252850312)) (node (lf 1089973376418857106) (lf 819738701508034584) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 113813078204559) (lf 1144026463994478656) (lf 113813078204559) (lf 113813078204559)) (node (lf 110621361578709332567834670) (lf 7674692289463813898254) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302683) (lf 89620398997528) (lf 1302683) (lf 1302683)) (node (lf 11511308769138242387992) (lf 9150539910550412492830) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 134704470204565) (lf 1144030862041153620) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 747687708834709540) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1006706695) (lf 8121098337) (lf 7674593222366639472676) (lf 1006706695)) (node (lf 11879637129) (lf 954873085252239432) (lf 11879637129) (lf 11879637129)) (node (lf 105015844192414) (lf 1080980466318344238) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832804045) (lf 950362887279837232) (lf 14832804045) (lf 14832804045))) (node (node (lf 25840603766799) (lf 3506485) (lf 6936768498711723900970) (lf 25840603766799)) (node (lf 26941189316623) (lf 954842291477413904) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013061) (lf 9371873831031705026614) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820872) (lf 9002857859474782650376) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10268876947) (lf 3260771) (lf 7674701316454277955634) (lf 10268876947)) (node (lf 64325255864357) (lf 918817895189413912) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192783) (lf 1117024657037197376) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211053) (lf 1062937482922655764) (lf 7584211053) (lf 7584211053))) (node (node (lf 14832378005) (lf 94568939257900) (lf 14832378005) (lf 14832378005)) (node (lf 105016045559979) (lf 900814488306352172) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777875) (lf 116009886015530) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 828753601639153702) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13745036271623) (lf 3211529) (lf 792723701350400036) (lf 13745036271623)) (node (lf 32438747488267) (lf 1144030866671910996) (lf 32438747488267) (lf 32438747488267)) (node (lf 11806208975238779568176) (lf 102261024309300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 6272532570977943535624) (lf 1892581) (lf 1892581))) (node (node (lf 7600770206283894702214) (lf 3408193) (lf 7231970447087142141994) (lf 7600770206283894702214)) (node (lf 26941189365777) (lf 8855364976076177129488) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679437) (lf 102262903406650) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 765699907113009166) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 3482023) (lf 9002857885863061717048) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 837756396002197534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 1117002666804510792) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 6789167512429386874900) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521357582479) (lf 131954482479150) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 1116987273641459756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 950357387842568212) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521802424) (lf 1062942981286101034) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 855785095008075832) (lf 1138823)) (node (lf 1400995) (lf 102265520652346) (lf 1400995) (lf 1400995)) (node (lf 11658900736126696718380) (lf 112155286732846) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 778267) (lf 134154579869812) (lf 778267) (lf 778267))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 9002857874867945439268) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 684626314640162832) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 113258019799092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 6272631650169745866760) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 3408207) (lf 7231970450385677025328) (lf 114908697059465)) (node (lf 63225878454323) (lf 1080947480969199640) (lf 63225878454323) (lf 63225878454323)) (node (lf 1695823) (lf 954873077803057216) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 7010555459613533536270) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 119309428072601) (lf 89619861717008) (lf 1071960072790016060) (lf 119309428072601)) (node (lf 35737953558581) (lf 927828389891932190) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728707) (lf 954876379022393422) (lf 1728707) (lf 1728707)) (node (lf 68727329415221) (lf 9002839851673342902292) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630814725) (lf 8523817073) (lf 1098982773421408318) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 10939531328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 69823216705591) (lf 136347495432238) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 950360687853895722) (lf 1728667) (lf 1728667))) (node (node (lf 1679499) (lf 3162411) (lf 6936804525309719674918) (lf 1679499)) (node (lf 130304812916909) (lf 79173159075856) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 9371783759039157452854) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7674638242969750470664) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3359067) (lf 9003074054247129382960) (lf 10134659219)) (node (lf 31339638579221) (lf 837753100017549336) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 1117005965339246656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 9002857862773317533710) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 1144021517937393688) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 86869740879902) (lf 16711622809) (lf 16711622809)) (node (lf 9002984002601856041108) (lf 9372062998708729348180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416615636) (lf 828752502127525924) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 6936741473815424745508) (lf 2617368583)) (node (lf 12416491657) (lf 927853686511222860) (lf 12416491657) (lf 12416491657)) (node (lf 139650796011678) (lf 8322285614) (lf 139650796011678) (lf 139650796011678)) (node (lf 778319) (lf 1062972119417978928) (lf 778319) (lf 778319))) (node (node (lf 43432789794823) (lf 3424567) (lf 792726999885283370) (lf 43432789794823)) (node (lf 61026184060943) (lf 79173159223312) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 1116992771199860790) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196226605860044872) (lf 7674728314962298044424) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14295408773) (lf 3211625) (lf 936846586007912498) (lf 14295408773)) (node (lf 64325524299797) (lf 1080947480969609240) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843418185) (lf 1144050653250650176) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 6567779561946705330196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1548437) (lf 107213927219244) (lf 1548437) (lf 1548437)) (node (lf 103916399648923) (lf 819749694476828716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777815) (lf 950373879711924232) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 936839992696242214) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9739988966106397196292) (lf 3162383) (lf 6936777502612443775012) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 131954482479200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 112155286831156) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 7674485120582419595272) (lf 1876131) (lf 1876131))) (node (node (lf 927828394254614662) (lf 3547567) (lf 8781496949281563050026) (lf 927828394254614662)) (node (lf 62125695688721) (lf 9150539902853831098384) (lf 62125695688721) (lf 62125695688721)) (node (lf 100344827939109294114947140) (lf 918836586887086138) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 846764700405825550) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 3309941) (lf 7231979464182001549372) (lf 12282159239)) (node (lf 101717107957927) (lf 86869740470302) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858284177) (lf 1117002667073142856) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191877809) (lf 6789194534027151147028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 105014031999119) (lf 100066497314868) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 900814491796176940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 90170691674148) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 828759099197292592) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90117) (lf 17114816747) (lf 96767761514544) (lf 90117)) (node (lf 8191210140077751713934) (lf 13087014964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 954857685445673004) (lf 33539064504365) (lf 33539064504365)) (node (lf 8120901657) (lf 122607358967856) (lf 8120901657) (lf 8120901657))) (node (node (lf 84122371432583) (lf 3358995) (lf 6936804524210208047140) (lf 84122371432583)) (node (lf 129205167022219) (lf 139648916504672) (lf 129205167022219) (lf 129205167022219)) (node (lf 46734412128261) (lf 136347495432244) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398537) (lf 3293509) (lf 8781713122063677227050) (lf 44533509398537)) (node (lf 11216124835161333678124) (lf 1143993478645809168) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130305886871749) (lf 9371900854828492554298) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028832560988180) (lf 3187075) (lf 9002866895261339729980) (lf 10330573028832560988180)) (node (lf 135802102669479) (lf 86867861471262) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178546321) (lf 927853681746493516) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919390896) (lf 9002803822876323872788) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1335435) (lf 140204578824383) (lf 1098979474886524984) (lf 1335435)) (node (lf 10773348923200854310916) (lf 107214866743354) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244527) (lf 8321925166) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 950357388916310052) (lf 1007643) (lf 1007643))) (node (node (lf 1400971) (lf 3522847) (lf 1062939679261524004) (lf 1400971)) (node (lf 59927477723173) (lf 711647912404434960) (lf 59927477723173) (lf 59927477723173)) (node (lf 6912794631) (lf 131948912312372) (lf 6912794631) (lf 6912794631)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517))) (node (node (lf 11879456905) (lf 3293521) (lf 9002857881465015205936) (lf 11879456905)) (node (lf 92487031319405306755432466) (lf 900803493190074392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 1144024264971190336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8781451897892126474254) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 107212048171024) (lf 7674728344649111994430) (lf 7969822186296669536392)) (node (lf 66524279136281) (lf 86869740617758) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 1080977168588996686) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8781496937186935144468) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1220741) (lf 8523620417) (lf 1062963872007028816) (lf 1220741)) (node (lf 15503646887) (lf 136352529055808) (lf 15503646887) (lf 15503646887)) (node (lf 69823216672815) (lf 109959484866606) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 950373881993625642) (lf 1810525) (lf 1810525))) (node (node (lf 1679505) (lf 3211569) (lf 846767996390572070) (lf 1679505)) (node (lf 15906349229) (lf 79173159125008) (lf 15906349229) (lf 15906349229)) (node (lf 57729796874249) (lf 1116992771199598646) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7674674271766769500168) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3440993) (lf 8781478939281100046386) (lf 1220629)) (node (lf 29140480991253) (lf 1080947480969347096) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 1117009263874179136) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374758) (lf 801728704534691860) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1319067) (lf 918841536971112478) (lf 1319067) (lf 1319067)) (node (lf 33539064487979) (lf 94561490026540) (lf 33539064487979) (lf 33539064487979)) (node (lf 729111) (lf 136347764326496) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 90170691747876) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 8781415881189735350308) (lf 10134610055)) (node (lf 101166211170440) (lf 113262784675918) (lf 101166211170440) (lf 101166211170440)) (node (lf 35738356228145) (lf 139646433460270) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 1062972120223285308) (lf 1826975) (lf 1826975))) (node (node (lf 113809185431691) (lf 3391803) (lf 7674647268860702900266) (lf 113809185431691)) (node (lf 61027123585067) (lf 8855337954478412857360) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 1144014369366966326) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 9002947931467330224136) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3195245) (lf 8781713126461723738162) (lf 3691192343)) (node (lf 1499191) (lf 1116976278794076184) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 918844283468480584) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 8707601874500905631764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 10939269166) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 837764097012875308) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023647) (lf 950352989393338382) (lf 2023647) (lf 2023647)) (node (lf 8121131065) (lf 801734202898137130) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 548871) (lf 1144052310303654074) (lf 828760198708920370) (lf 548871)) (node (lf 88521290481808) (lf 100066497396790) (lf 88521290481808) (lf 88521290481808)) (node (lf 68723839311925) (lf 94566322274348) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711885001) (lf 116011094507580) (lf 16711885001) (lf 16711885001))) (node (node (lf 13490004103) (lf 3293461) (lf 9002839860469435924516) (lf 13490004103)) (node (lf 8633913990596238000266) (lf 1144046259834699888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111747322053) (lf 109957605818420) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 828750301493657608) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605750792) (lf 3424585) (lf 7010564485504485965872) (lf 10035389090457605750792)) (node (lf 16174686381) (lf 1143993478646038544) (lf 16174686381) (lf 16174686381)) (node (lf 14832771277) (lf 1144016568389992506) (lf 14832771277) (lf 14832771277)) (node (lf 110016824868412175078228012) (lf 6936723447322287325198) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715631349911) (lf 3506557) (lf 8781532987974186729532) (lf 101715631349911)) (node (lf 135801968418983) (lf 819741997895434270) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080978823360086160) (lf 1117004865827766348) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852679219) (lf 7674647256766074994708) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 103364831281212) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 109964249595968) (lf 15369347237) (lf 15369347237)) (node (lf 35738356211743) (lf 102258876825646) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 1062972118612672548) (lf 2056413) (lf 2056413))) (node (node (lf 13624270987) (lf 3260709) (lf 7674611237864660615206) (lf 13624270987)) (node (lf 11611234469) (lf 774698307187736592) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 1117024657037197364) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901))) (node (node (lf 14027202705) (lf 3490133) (lf 936845486496284720) (lf 14027202705)) (node (lf 837769598262853778) (lf 1116976278525083672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858267791) (lf 1080976068271767616) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 8781478919489890746382) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080595987) (lf 89620398735384) (lf 8781713142954398154832) (lf 2080595987)) (node (lf 66524816023577) (lf 9150512888952648220702) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704738771141) (lf 1080980466318442580) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434676557187076642734132) (lf 9002947938064399990804) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 13221666949) (lf 8389533793) (lf 6272640672762163413028) (lf 13221666949)) (node (lf 12416508069) (lf 139651063988288) (lf 12416508069) (lf 12416508069)) (node (lf 140200551866551) (lf 1117005965339246638) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 1071972721200316458) (lf 6241820749) (lf 6241820749))) (node (node (lf 1679533) (lf 3195187) (lf 936839988938145830) (lf 1679533)) (node (lf 26941189349391) (lf 900799095143661584) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614661) (lf 900819989354315830) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 846751503716155400) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10182981044251920580612) (lf 3539297) (lf 8707709977384637136946) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 900803494800850968) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412361) (lf 136347495694400) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 882793497827508244) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1548443) (lf 107212987924510) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665754) (lf 94566321864748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 9372063014101892137072) (lf 581655) (lf 581655)) (node (lf 113039213253971786519593014) (lf 765703206855852070) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 6936768495413189017636) (lf 13356032135)) (node (lf 32438747504683) (lf 116561319559252) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362575929) (lf 1116992771199516724) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 116012436226128) (lf 876647) (lf 876647))) (node (node (lf 113810124955787) (lf 3277117) (lf 8707691958588081111082) (lf 113810124955787)) (node (lf 61026049777679) (lf 8855355968876922372112) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 102261024358458) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 6936642382528994508814) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671562903) (lf 3162479) (lf 846777891995222072) (lf 10671562903)) (node (lf 65425170178103) (lf 774706003769131038) (lf 65425170178103) (lf 65425170178103)) (node (lf 101553901350691461298487368) (lf 9371873840927309676616) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722499121) (lf 7674593213570546450452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777367054) (lf 113260637044782) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 954857684640202796) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 122606285127700) (lf 2023575) (lf 2023575)) (node (lf 136905641107641) (lf 882798996190953514) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1204357) (lf 8389500989) (lf 1062947379332612146) (lf 1204357)) (node (lf 417827) (lf 100066497888310) (lf 417827) (lf 417827)) (node (lf 95509714830349899919687724) (lf 1144008871808827436) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 761931) (lf 116012436684880) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3424537) (lf 846766896878944292) (lf 110511187435657)) (node (lf 33538393350187) (lf 139651063988348) (lf 33538393350187) (lf 33538393350187)) (node (lf 117111747289221) (lf 112156629106740) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 87970057879560) (lf 7315726437) (lf 7315726437))) (node (node (lf 11879456911) (lf 3440973) (lf 7010591507102250238000) (lf 11879456911)) (node (lf 1466419) (lf 774702707113295896) (lf 1466419) (lf 1466419)) (node (lf 15906480325) (lf 1144016568390221882) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 6567833601843698991118) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119309428007061) (lf 3441023) (lf 8781587031169715273788) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 837756400431480862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 1117004866096398412) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 6936804515414115024916) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 8523849841) (lf 882809991307231294) (lf 4630585349)) (node (lf 30239724199943) (lf 113262784528448) (lf 30239724199943) (lf 30239724199943)) (node (lf 69823350956063) (lf 116553870213166) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 950356289807319082) (lf 1826971) (lf 1826971))) (node (node (lf 11611021451) (lf 3211559) (lf 6936777503711955402790) (lf 11611021451)) (node (lf 103915728511141) (lf 79171280027664) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 837769590544482358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820014244) (lf 6936768480020026228744) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1204243) (lf 3473751) (lf 1062946276331290672) (lf 1204243)) (node (lf 8929061901273685835922) (lf 9150404799263056248856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 954876376337989696) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 846754802251038734) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269907) (lf 107212585041944) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 954849990743326750) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 9150666041026793046100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136355885498596) (lf 765702107344224292) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 1543577607) (lf 8121098305) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 12416508041) (lf 109964249792584) (lf 12416508041) (lf 12416508041)) (node (lf 139650796044470) (lf 116556554731566) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810645) (lf 1004406082808283184) (lf 1810645) (lf 1810645))) (node (node (lf 43432789811215) (lf 3522869) (lf 7010555475006696325162) (lf 43432789811215)) (node (lf 61026184060967) (lf 79171280175120) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 954863183003811894) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 7231979435594699227144) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14295408787) (lf 3309923) (lf 8707718984583891894322) (lf 14295408787)) (node (lf 64325255864341) (lf 927825092565123096) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 131949717749824) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946257) (lf 1098966279941685268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1548449) (lf 94562496806956) (lf 1548449) (lf 1548449)) (node (lf 105016045559963) (lf 94564442865708) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827033) (lf 950352988990685192) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 846768000148668454) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 40133315338247) (lf 3227913) (lf 8707655926492527198244) (lf 40133315338247)) (node (lf 58827831894059) (lf 131948912312355) (lf 58827831894059) (lf 58827831894059)) (node (lf 565315) (lf 1080966172666970164) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 6493893499862860808200) (lf 1925349) (lf 1925349))) (node (node (lf 927820697673220230) (lf 3440961) (lf 7674692304856976687146) (lf 927820697673220230)) (node (lf 62125695688749) (lf 9150512881256066826256) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928820162635) (lf 1144016568389730362) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 792721504877281294) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 3178869) (lf 7674701319752812838968) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 86865713938462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 109959485063240) (lf 132505178595533) (lf 132505178595533)) (node (lf 7583965233) (lf 7674611227969055965204) (lf 7583965233) (lf 7583965233))) (node (node (lf 105014166282391) (lf 10939760686) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029082) (lf 94566322012204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 950362885400789012) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521802424) (lf 1071950180540858410) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 882806692772347960) (lf 1204359)) (node (lf 1466531) (lf 107214866481210) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 113254932578350) (lf 12685107373) (lf 12685107373)) (node (lf 680011) (lf 950352990869733412) (lf 680011) (lf 680011))) (node (node (lf 1138699) (lf 3408159) (lf 8707718976887310499876) (lf 1138699)) (node (lf 59927477723179) (lf 8855121781696298680336) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670170696942895236) (lf 116554675683380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 6936714436824497684488) (lf 7852630117) (lf 7852630117))) (node (node (lf 97317584773263) (lf 3440975) (lf 7674692308155511570480) (lf 97317584773263)) (node (lf 63225610002451) (lf 83571205586968) (lf 63225610002451) (lf 63225610002451)) (node (lf 61028331806735) (lf 109957605818432) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 9002803819577788989454) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119309428007049) (lf 107212047761424) (lf 1098981670956892220) (lf 119309428007049)) (node (lf 31339772813337) (lf 954849988058808350) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990867) (lf 9371900865823608832078) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 7010609506107596963860) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1122437) (lf 8523817057) (lf 936856485370658884) (lf 1122437)) (node (lf 10847144907794593103878) (lf 13087014976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 34638576082975) (lf 8322023470) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 950362886877184042) (lf 2056395) (lf 2056395))) (node (node (lf 1187973) (lf 3195179) (lf 9002839861568947552294) (lf 1187973)) (node (lf 15906250925) (lf 1143993478645399568) (lf 15906250925) (lf 15906250925)) (node (lf 57729796874309) (lf 900819985864589366) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 8781442887394336833544) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3391835) (lf 6936804531906789441586) (lf 12013707411)) (node (lf 64325255864371) (lf 837753101896597528) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 113258019799104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 738678309751390228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579275) (lf 107212987285534) (lf 10671579275) (lf 10671579275)) (node (lf 136351858475160) (lf 1144001175227203614) (lf 136351858475160) (lf 136351858475160)) (node (lf 9003002017000365523092) (lf 1144030862041382996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136355885383892) (lf 846766900637040676) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 7010528450110397169700) (lf 9597689991)) (node (lf 12416589961) (lf 112163273048140) (lf 12416589961) (lf 12416589961)) (node (lf 1144019321196298398) (lf 139646433230894) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1040479) (lf 950362887414054962) (lf 1040479) (lf 1040479))) (node (node (lf 43433863667727) (lf 3506487) (lf 8707655929791062081578) (lf 43433863667727)) (node (lf 34637770743847) (lf 1143993478645547024) (lf 34637770743847) (lf 34637770743847)) (node (lf 972888033719779464) (lf 100063880413238) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860028488) (lf 8707745983091911983112) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 954846693886673028) (lf 3228009) (lf 8707800049377184710706) (lf 954846693886673028)) (node (lf 64324987297813) (lf 1116976278525444120) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 139646433460288) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 6789140490831622602772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1810581) (lf 94568939749420) (lf 1810581) (lf 1810581)) (node (lf 138001394393267) (lf 819749696624312364) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728711) (lf 1004417075240370184) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 1062940782262845478) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9740205138888510980100) (lf 3375377) (lf 7010564478907416199204) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 136350381572192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 113254932676660) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 720657313366704136) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3178821) (lf 9002857878166480322602) (lf 1187857)) (node (lf 35737416605713) (lf 954842294161932304) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249052440094493458500) (lf 927843786141843514) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727060930637) (lf 936836692953399310) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253401) (lf 3342709) (lf 7674701321951836094524) (lf 1253401)) (node (lf 101717107957911) (lf 1144001175226794014) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595473) (lf 9372062992111659581512) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 6936768486617095995412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191075032088930599054) (lf 10939269172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 918828888426643500) (lf 1548349) (lf 1548349)) (node (lf 8120967257) (lf 122606553661476) (lf 8120967257) (lf 8120967257)) (node (lf 8523849851) (lf 846773497706807344) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 548869) (lf 17114816699) (lf 1062946279820984368) (lf 548869)) (node (lf 10805829785) (lf 10939760692) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860085) (lf 954857687324721196) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 116010423418930) (lf 14564368585) (lf 14564368585))) (node (node (lf 9731907719) (lf 3178773) (lf 7674674287159932289060) (lf 9731907719)) (node (lf 837764100167843978) (lf 139651063988320) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681079912863791333380) (lf 8322023476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 747685508200841224) (lf 1925315) (lf 1925315))) (node (node (lf 1225023080250851336) (lf 3342661) (lf 9003074050948594499626) (lf 1225023080250851336)) (node (lf 11216124826914795126800) (lf 9150666003643397701648) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13758980293) (lf 1080966172667281466) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630630988) (lf 6272631653468280750094) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 7674728343549600366652) (lf 84628054252196339615170568)) (node (lf 105015642841255) (lf 1116979577059967006) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 954875277631717452) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507124760752) (lf 6789203541226405904404) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 1597579) (lf 140204310388927) (lf 855787294031331388) (lf 1597579)) (node (lf 10773348927598900822020) (lf 102265521143866) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356244511) (lf 837769590141796398) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 950362886474530852) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1663115) (lf 3178789) (lf 8781713118765142343716) (lf 1663115)) (node (lf 11879686315) (lf 9150296708473952649232) (lf 11879686315) (lf 11879686315)) (node (lf 98531217785703672605851654) (lf 136347495694388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 6494019600652427411464) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940553) (lf 3375445) (lf 8707718983484380266544) (lf 14026940553)) (node (lf 133603213631667) (lf 918817891967991832) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644899552838074382) (lf 927853678659469376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856929871) (lf 6936804512115580141582) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7969822190145161576584) (lf 1080971122617221136) (lf 1062963868517335120) (lf 7969822190145161576584)) (node (lf 35737953542169) (lf 1144001175226941470) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632900) (lf 1117005965608026190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389300) (lf 9002857866071852417044) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1351813) (lf 8389599345) (lf 129753110380648) (lf 1351813)) (node (lf 127005875298439) (lf 10939760704) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216672799) (lf 1080976068271767598) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 116009886089258) (lf 6510321749) (lf 6510321749))) (node (node (lf 13758734481) (lf 3244337) (lf 8707709970787567370278) (lf 13758734481)) (node (lf 8707709976289488486564) (lf 819734301314039824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527527676485877828) (lf 100063880151094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 7010609499510527197192) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074131) (lf 3473761) (lf 9002839868166017318962) (lf 46730922074131)) (node (lf 64324987412517) (lf 1116976278525181976) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 116556554731584) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 828750302298963988) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12684894363) (lf 89620801650718) (lf 12684894363) (lf 12684894363)) (node (lf 34638576115755) (lf 819749693805674540) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 1144050653250650208) (lf 680007) (lf 680007)) (node (lf 7986896951) (lf 1062939682751217700) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 9002776810074652622884) (lf 11208351879)) (node (lf 101166882275464) (lf 113260637421646) (lf 101166882275464) (lf 101166882275464)) (node (lf 4362592313) (lf 100059853537332) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 1071972722408276028) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365063) (lf 3506491) (lf 9002812842170206535722) (lf 87420906365063)) (node (lf 61026049810447) (lf 900799098633388048) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 900822184887844922) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 720657313769357326) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 3244397) (lf 9003074055346641010738) (lf 3691241495)) (node (lf 34638441930803) (lf 1143997876692549656) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 927851480844189768) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 9002749779680795328532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960965571011592206) (lf 13086752814) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610995) (lf 900814488306450476) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826967) (lf 950362884998135822) (lf 1826967) (lf 1826967)) (node (lf 66528306077753) (lf 828755800662409258) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389615677) (lf 846774597218435122) (lf 77978150488493595035746308)) (node (lf 303139) (lf 107214598045750) (lf 303139) (lf 303139)) (node (lf 68723839311917) (lf 1144008871808598060) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564270233) (lf 122608164274236) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3326229) (lf 7010609514903689986084) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 136350381604984) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125907840344261) (lf 1117002666804314164) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 846764700003172360) (lf 1597603) (lf 1597603))) (node (node (lf 1225023082331250696) (lf 3457353) (lf 7674647272159237783600) (lf 1225023082331250696)) (node (lf 132503030833297) (lf 711652310450946072) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906513101) (lf 1080966173472718906) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873101) (lf 8781397854696597929998) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88520954912905) (lf 3539325) (lf 9002893916859104002108) (lf 88520954912905)) (node (lf 105015642742935) (lf 819742001921966110) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823225868432) (lf 112158508318796) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16846332147) (lf 801722104512135188) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1089541) (lf 1148553160883421374) (lf 1062952876890751036) (lf 1089541)) (node (lf 15369281669) (lf 112161125400640) (lf 15369281669) (lf 15369281669)) (node (lf 69823350956087) (lf 102262903357486) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 950352991003951142) (lf 1810587) (lf 1810587))) (node (node (lf 11476885643) (lf 3309861) (lf 6936768496512700645414) (lf 11476885643)) (node (lf 130303739125925) (lf 774698309066784784) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 131949717749812) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 8707628889501600137224) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817673) (lf 3539285) (lf 8707800048277673082928) (lf 114909770817673)) (node (lf 1089973376620322978) (lf 83571205636120) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967695) (lf 1117004865827602496) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 7010609502809062080526) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3959676955) (lf 107212584779800) (lf 9003074071839315427408) (lf 3959676955)) (node (lf 11511056563710617616408) (lf 927828392979054622) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704738771093) (lf 1117009263874277460) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641320661) (lf 1098959680724336660) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13221798021) (lf 8389533761) (lf 6567788577942053109796) (lf 13221798021)) (node (lf 11208532105) (lf 918844288233209928) (lf 11208532105) (lf 11208532105)) (node (lf 140200551866527) (lf 113258019799086) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 1098994318964588586) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828891648376964) (lf 3375413) (lf 8707800042780114944038) (lf 918828891648376964)) (node (lf 61026184060971) (lf 918813493921579024) (lf 61026184060971) (lf 61026184060971)) (node (lf 110514274869385) (lf 918834387863830582) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 8707709954294892953608) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981059645083369476) (lf 3162467) (lf 8781496953679609561138) (lf 10182981059645083369476)) (node (lf 64325524332597) (lf 900803496679899160) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434569) (lf 8322285632) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 936836693356052500) (lf 1974385) (lf 1974385))) (node (node (lf 1319061) (lf 1144021518340046878) (lf 1319061) (lf 1319061)) (node (lf 94905178124558541550600218) (lf 1144008871808188460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974871) (lf 1144046255204171888) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 792724804620124198) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7010555471708161441828) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 1080980471888609364) (lf 25841543503883) (lf 25841543503883)) (node (lf 4362575921) (lf 100063880069172) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 1099008066416705644) (lf 942183) (lf 942183))) (node (node (lf 113810124955783) (lf 3350935) (lf 9002839863767970807850) (lf 113810124955783)) (node (lf 1450033) (lf 918813497142902800) (lf 1450033) (lf 1450033)) (node (lf 13893197963) (lf 1080966172667019322) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 738678309348737038) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3285391) (lf 8707709980683172020280) (lf 10268893319)) (node (lf 34638307680295) (lf 774706005648179230) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553901350691461298454544) (lf 954873078608461896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584161873) (lf 9002758786880050085908) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572064459407374) (lf 10939531310) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001260109995) (lf 94564442964012) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 950349691261059092) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708437720) (lf 936842191719497770) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1335429) (lf 8389369917) (lf 1098976176351641650) (lf 1335429)) (node (lf 1351843) (lf 107214598537270) (lf 1351843) (lf 1351843)) (node (lf 11658900736126696767532) (lf 4295393326) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1007709) (lf 129756533358700) (lf 1007709) (lf 1007709))) (node (node (lf 13490069641) (lf 3490073) (lf 8707709969688055742500) (lf 13490069641)) (node (lf 59926672416811) (lf 684626311284719632) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 112158508154932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1062937482117349384) (lf 7852597349) (lf 7852597349))) (node (node (lf 14026940559) (lf 3457357) (lf 9002839867066505691184) (lf 14026940559)) (node (lf 32439284441139) (lf 83567179055128) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906611405) (lf 918844280247222336) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 6789194530728616263694) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715631349897) (lf 3473791) (lf 9002947960054632546364) (lf 101715631349897)) (node (lf 9076653868811560468630) (lf 9371783745845017919518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 1144026463994871884) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 7674674278363839266836) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 8523849825) (lf 1062953976402378814) (lf 2483200005)) (node (lf 56628540137479) (lf 116559171977280) (lf 56628540137479) (lf 56628540137479)) (node (lf 34638576148527) (lf 6442975278) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 1004399485335765034) (lf 1728715) (lf 1728715))) (node (node (lf 13758505099) (lf 3227943) (lf 7674647266661679644710) (lf 13758505099)) (node (lf 11879686309) (lf 1080943082922688528) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 837769592691966006) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7010555456314998652936) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3490135) (lf 1071953475720249392) (lf 3422724115)) (node (lf 33538930286643) (lf 819738703387082776) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 113256140750912) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 8707709957593427836942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 89620399226904) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 1080950779504492574) (lf 16711622839) (lf 16711622839)) (node (lf 8117540287063797563540) (lf 1080980467123880020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136355885498580) (lf 792723705108496420) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 2617319431) (lf 8120967233) (lf 6494019616045590200356) (lf 2617319431)) (node (lf 12416589989) (lf 109964250021960) (lf 12416589989) (lf 12416589989)) (node (lf 1144019321196298398) (lf 131948912312366) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810637) (lf 950373882396278832) (lf 1810637) (lf 1810637))) (node (node (lf 43433863553039) (lf 3359031) (lf 7231916403891613597738) (lf 43433863553039)) (node (lf 34637904994319) (lf 1080943082922835984) (lf 34637904994319) (lf 34637904994319)) (node (lf 972891882211819716) (lf 954863184882860086) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282160193960349040712) (lf 7674701293364533772296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268876933) (lf 3342691) (lf 9002866889763781591090) (lf 10268876933)) (node (lf 33538661720085) (lf 927825094444171288) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434513) (lf 1144046255204073536) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946225) (lf 6125057704176870785044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1810593) (lf 107213926957100) (lf 1810593) (lf 1810593)) (node (lf 138001528627387) (lf 1080958476085526572) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777863) (lf 950362884595482632) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 855775199403425830) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13745036271621) (lf 3293449) (lf 9002803831672416895012) (lf 13745036271621)) (node (lf 90067113590792198824411146) (lf 131952334995552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 581699) (lf 102262903357492) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 6936615357632695353352) (lf 1990885) (lf 1990885))) (node (node (lf 927828394321764490) (lf 3506497) (lf 846770195413827626) (lf 927828394321764490)) (node (lf 35737416622097) (lf 927820696397660176) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551710789) (lf 900822188377571386) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 801728704132038670) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 3195253) (lf 936849884542795832) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 86867861422110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858316945) (lf 1144024264971386952) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107217) (lf 9002776801278559600660) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282383) (lf 13087244334) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 1144008871808335916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 90170691575844) (lf 8120901717) (lf 8120901717)) (node (lf 136905708208312) (lf 1098971778305130538) (lf 136905708208312) (lf 136905708208312))))) (node (node (node (node (lf 1335431) (lf 8523735103) (lf 936849888300892216) (lf 1335431)) (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 12685099180) (lf 116553870114862) (lf 12685099180) (lf 12685099180)) (node (lf 679963) (lf 1004396186398179364) (lf 679963) (lf 679963))) (node (node (lf 2885804043) (lf 3440927) (lf 9002866882067200196644) (lf 2885804043)) (node (lf 33538393350181) (lf 684626316519211024) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 1080980466318344244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 7674584199774221926408) (lf 7315693637) (lf 7315693637))) (node (node (lf 114909770817679) (lf 3457359) (lf 846773493948710960) (lf 114909770817679)) (node (lf 92484965266054652776169490) (lf 1143997876691910680) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 1080973869248479296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218401956012) (lf 6789203537927871021070) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 6789122479188201341064) (lf 89619861864464) (lf 8781713131959281877052) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 86867861569566) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728659) (lf 1080977167783559246) (lf 1728659) (lf 1728659)) (node (lf 68727597867061) (lf 7231970434992514236436) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 10000343173) (lf 8523817025) (lf 107762877792324) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 131952334995520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823216705583) (lf 139646432968750) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 1004406082405629994) (lf 1663131) (lf 1663131))) (node (node (lf 11611021445) (lf 3244331) (lf 7010609516003201613862) (lf 11611021445)) (node (lf 12684992677) (lf 79169132593168) (lf 12684992677) (lf 12684992677)) (node (lf 44535120437257) (lf 927841584031465526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 6936777487219280986120) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3318163) (lf 7674674294856513683506) (lf 12013723795)) (node (lf 33538661834789) (lf 900803493190172696) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125265038) (lf 1144027563506122816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 747685509006147604) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550660251) (lf 89620801388574) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 1080950780309930014) (lf 1531963) (lf 1531963)) (node (lf 729171) (lf 1117024657037197408) (lf 729171) (lf 729171)) (node (lf 2023543) (lf 855774099891798052) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 7674611236765148987428) (lf 10134560903)) (node (lf 828759099600830600) (lf 112163273277516) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 35738356260921) (lf 1117024657037197358) (lf 35738356260921) (lf 35738356260921)) (node (lf 778271) (lf 1004406083345154104) (lf 778271) (lf 778271))) (node (node (lf 81605370723237347941498886) (lf 3211577) (lf 9002803834970951778346) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 7527172381168909221904) (lf 25841409253391) (lf 25841409253391)) (node (lf 972891882211819656) (lf 1144014369366736950) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925227) (lf 936823496263729160) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3309929) (lf 8781587025672157134898) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 83571205996568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 7600977402648716738632) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210993) (lf 6936714443421567451156) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832607381) (lf 107213927448620) (lf 14832607381) (lf 14832607381)) (node (lf 103916399583387) (lf 819749698503360556) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023635) (lf 116009215311886) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 1071947981517602854) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205143286557491204) (lf 3440913) (lf 7674647265562168016932) (lf 9740205143286557491204)) (node (lf 90068884532267569981440010) (lf 136352529055840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613893) (lf 116553870213172) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 6493920521460625080328) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3195205) (lf 8707718980185845383210) (lf 26939175854089)) (node (lf 62126769446957) (lf 1080943082923098128) (lf 62126769446957) (lf 62126769446957)) (node (lf 12249124504285802504266) (lf 9371873833230728282170) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 87970460532750) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 31337759285257) (lf 3252619) (lf 855787290273235004) (lf 31337759285257)) (node (lf 135802102669491) (lf 837756396002246686) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 1144024264971616328) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507124990160) (lf 7010555462912068419604) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 8191210140627843104918) (lf 13086752820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 918828890305691692) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510288921) (lf 116009886548010) (lf 6510288921) (lf 6510288921)) (node (lf 8389615675) (lf 855780696961564720) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 90119) (lf 16846315707) (lf 1071953479075741744) (lf 90119)) (node (lf 10805829777) (lf 13087244340) (lf 10805829777) (lf 10805829777)) (node (lf 68723570860077) (lf 1080958476085887020) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885013) (lf 122607493185586) (lf 16711885013) (lf 16711885013))) (node (node (lf 10268778631) (lf 3195157) (lf 828752498369429540) (lf 10268778631)) (node (lf 1053944578930204834) (lf 131952335093872) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115941660810297348) (lf 139646432968756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 765699906710355976) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090457605750792) (lf 3293511) (lf 6789203556619568693296) (lf 10035389090457605750792)) (node (lf 11216124835161333661712) (lf 1080943083728535568) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15906480331) (lf 1116994970223116346) (lf 15906480331) (lf 15906480331)) (node (lf 110016824881924623630630956) (lf 6936714440123032567822) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10330573028832560988168) (lf 3391869) (lf 882808888037507132) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 86869740519454) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855378520966094717072) (lf 954875279510765644) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506990543024) (lf 6936777493816350752788) (lf 132506990543024) (lf 132506990543024)))) (node (node (node (lf 1335443) (lf 1148555360443678942) (lf 882808891795603516) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 107214866972730) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823350956091) (lf 100059853537326) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 1004406082002976804) (lf 1810643) (lf 1810643))) (node (node (lf 10403045515) (lf 3195173) (lf 9003074047650059616292) (lf 10403045515)) (node (lf 130304007577771) (lf 711647914283483152) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893181639) (lf 8322285620) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 6936741458422261956616) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879587985) (lf 3391829) (lf 9002866888664269963312) (lf 11879587985)) (node (lf 133602945163411) (lf 954846689523826712) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967755) (lf 954875276826345536) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856897103) (lf 7674674275065304383502) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7969822190145161560200) (lf 89619862355984) (lf 1071971067906293840) (lf 7969822190145161560200)) (node (lf 66524816023605) (lf 900806795214782494) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762089264516544363790356) (lf 9372062995410194464846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434528969722038816768052) (lf 9002866873271107174420) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1613957) (lf 8389599329) (lf 134151156957288) (lf 1613957)) (node (lf 1035927981061849222) (lf 13087244352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216607263) (lf 113256140750894) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 1062965521945559082) (lf 6510321741) (lf 6510321741))) (node (node (lf 1417349) (lf 3326257) (lf 8781496947082539794470) (lf 1417349)) (node (lf 26941189349415) (lf 819734305340571664) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135164195684672269221896) (lf 1144014369366474806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 7231970428395444469768) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 3490145) (lf 7010609522600271380530) (lf 46732801155093)) (node (lf 64324987412501) (lf 83571205734424) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434573) (lf 1144030862041055296) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374734) (lf 846764700808478740) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269909) (lf 107212987695134) (lf 1269909) (lf 1269909)) (node (lf 94902964506261946789871642) (lf 94562295332908) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 679959) (lf 139646433460320) (lf 679959) (lf 679959)) (node (lf 8523800631) (lf 1071946882005975076) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 6567833613938326896676) (lf 13355835527)) (node (lf 101166882259080) (lf 113262784905294) (lf 101166882259080) (lf 101166882259080)) (node (lf 4362592305) (lf 954863182198259764) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 1071979319478042684) (lf 843877) (lf 843877))) (node (node (lf 113809185431687) (lf 3195197) (lf 6936804527508742930474) (lf 113809185431687)) (node (lf 34637770711055) (lf 7600977371862391160848) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 927843783054721082) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 6493920524759159963662) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691175943) (lf 3309933) (lf 7010609525898806263864) (lf 3691175943)) (node (lf 31339772796967) (lf 774706000413687838) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843385361) (lf 8855365006862502707272) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194641) (lf 6567788569145960087572) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777399830) (lf 109964249595950) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 918828887084367916) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 1062972117136277518) (lf 2023623) (lf 2023623)) (node (lf 8121032761) (lf 846770199171924010) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1106053) (lf 8389566573) (lf 855781796473192498) (lf 1106053)) (node (lf 319523) (lf 100066497658934) (lf 319523) (lf 319523)) (node (lf 68723570810925) (lf 1080958476891324460) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711884953) (lf 116011228725310) (lf 16711884953) (lf 16711884953))) (node (node (lf 9731907717) (lf 3375385) (lf 7231970443788607258660) (lf 9731907717)) (node (lf 1417261) (lf 136352529088632) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 109959484866612) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 882793497022201864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956873) (lf 3375437) (lf 9002812845468741419056) (lf 9731956873)) (node (lf 16174686353) (lf 774702703086764056) (lf 16174686353) (lf 16174686353)) (node (lf 130306960629957) (lf 1116994970491748410) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 6936741461720796839950) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715631349909) (lf 3359103) (lf 936852083566051388) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 9371765731446508404766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 1144026463994642508) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 8707664924895688933396) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 1071960076145508412) (lf 1409359877)) (node (lf 1026915284114751620) (lf 112163272884288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356146207) (lf 1144016568389681198) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827019) (lf 950362886608748582) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3326245) (lf 7010555472807673069606) (lf 13624500363)) (node (lf 12684992683) (lf 9371720687753653223440) (lf 12684992683) (lf 12684992683)) (node (lf 13893165191) (lf 136347764326452) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 8781415865796572561416) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844690577) (lf 3359063) (lf 8781587024572645507120) (lf 114910844690577)) (node (lf 1089971177395601554) (lf 819738699360550936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532717255) (lf 112158508154944) (lf 131405532717255) (lf 131405532717255)) (node (lf 110621361578709332567834702) (lf 7231970431693979353102) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3959644179) (lf 900827138058944536) (lf 1071986461069115496) (lf 3959644179)) (node (lf 11511308769138242404404) (lf 954849988864278558) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 134705007206549) (lf 116556554829908) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 9003074038853966594068) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1105927) (lf 8389402689) (lf 6936723459416915230756) (lf 1105927)) (node (lf 12416589991) (lf 927851487487967304) (lf 12416589991) (lf 12416589991)) (node (lf 140200551833759) (lf 116554675683374) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 1004403883784994864) (lf 8389369933) (lf 8389369933))) (node (node (lf 1171471) (lf 3391797) (lf 6567833617236861780010) (lf 1171471)) (node (lf 34637904994343) (lf 927820693310537744) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614601) (lf 927841587118587958) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 8781496930589865377800) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645284720644) (lf 3195235) (lf 9002857882564526833714) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 918817893310365720) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 139646433230912) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 87970863185940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684894357) (lf 94562295316515) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559987) (lf 94562295382060) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038938879508502) (lf 1144050653250683000) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114800375) (lf 801732003874881574) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1122313) (lf 3178761) (lf 7674638258362913259556) (lf 1122313)) (node (lf 58827831877675) (lf 116561319788628) (lf 58827831877675) (lf 58827831877675)) (node (lf 4362543153) (lf 102258876825652) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 720654014831771656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 711647915559436422) (lf 3375425) (lf 7010609518202224869418) (lf 711647915559436422)) (node (lf 35737416622125) (lf 927820694518611984) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634004080183119200394) (lf 1116994970222854202) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 747685508603494414) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 3342703) (lf 8781496956978144444472) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 819741997224280094) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 101553901350691461164236816) (lf 1080973869248675912) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161841) (lf 6567806583544469602324) (lf 7584161841) (lf 7584161841))) (node (node (lf 88521357615247) (lf 13087014958) (lf 88521357615247) (lf 88521357615247)) (node (lf 7010609527555859234970) (lf 1080958476085624876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 950352989795991572) (lf 1777753) (lf 1777753)) (node (lf 136905708437688) (lf 93469226631210) (lf 136905708437688) (lf 136905708437688))))) (node (node (node (node (lf 1597573) (lf 68727329366077) (lf 846777895753318456) (lf 1597573)) (node (lf 1368227) (lf 1144021519950659638) (lf 1368227) (lf 1368227)) (node (lf 11658900734477227950124) (lf 109955995041838) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 761883) (lf 129757338665068) (lf 761883) (lf 761883))) (node (node (lf 13490135177) (lf 3522841) (lf 8781496945983028166692) (lf 13490135177)) (node (lf 33538124898341) (lf 684626312492679184) (lf 33538124898341) (lf 33538124898341)) (node (lf 7822338331541218279556) (lf 113256140750900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1098966279136378888) (lf 7047258181) (lf 7047258181))) (node (node (lf 88520417992841) (lf 3359055) (lf 7010609521500759752752) (lf 88520417992841)) (node (lf 63225610018867) (lf 83569326538776) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854109071898132676) (lf 927851479636181056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 6936768483318561112078) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119307817394313) (lf 3506559) (lf 1062952873401057340) (lf 119307817394313)) (node (lf 1515577) (lf 900806791725056030) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 954876377143345230) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 8707691946493453205524) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 8523849793) (lf 1071961175657136190) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 116561319460928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 34638576148511) (lf 131948912050222) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 950357389318963242) (lf 2056403) (lf 2056403))) (node (node (lf 1417355) (lf 3326247) (lf 9002812839971183280166) (lf 1417355)) (node (lf 12685025453) (lf 1116971880478523408) (lf 12685025453) (lf 12685025453)) (node (lf 57729259987013) (lf 837769594571014198) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 7231916385199915925512) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 3539287) (lf 8781713125362212110384) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 837753097870065688) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 1080977167783411776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 8781496933888400261134) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1532059) (lf 107212585271320) (lf 1532059) (lf 1532059)) (node (lf 136901614297241) (lf 1116979577060327454) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002018649834406036) (lf 1117009264142909524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498644) (lf 801730904363253796) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4764803079) (lf 7584096321) (lf 6789167521225479897124) (lf 4764803079)) (node (lf 11879620745) (lf 1144024269602144328) (lf 11879620745) (lf 11879620745)) (node (lf 139650796044446) (lf 136347495694382) (lf 139650796044446) (lf 139650796044446)) (node (lf 794719) (lf 1062965522348212272) (lf 794719) (lf 794719))) (node (node (lf 43432789794827) (lf 3408183) (lf 7674638261661448142890) (lf 43432789794827)) (node (lf 61027123601455) (lf 1116971880478670864) (lf 61027123601455) (lf 61027123601455)) (node (lf 7969930299079227113608) (lf 1080963973644025910) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757368004680) (lf 8781505937789120135176) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14295441557) (lf 3178857) (lf 8781532982476628590642) (lf 14295441557)) (node (lf 64325524299813) (lf 954846690329395224) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395977) (lf 136347764326464) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 6493992585651732906004) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832607393) (lf 94568939520044) (lf 14832607393) (lf 14832607393)) (node (lf 103916399648939) (lf 94566321913900) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023641) (lf 1004406080123928584) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 882796797167697958) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852274697) (lf 3326217) (lf 6789203550022498926628) (lf 40133852274697)) (node (lf 90068884532267570048622626) (lf 131948912312387) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1614019) (lf 109955995140148) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7010402333927667777544) (lf 1876163) (lf 1876163))) (node (node (lf 927828394321764486) (lf 3522881) (lf 8707709972986590625834) (lf 927828394321764486)) (node (lf 62126769446959) (lf 954842292282884112) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162629) (lf 9371846811632964010042) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 828750301896310798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282224791) (lf 3277173) (lf 9003074058645175894072) (lf 12282224791)) (node (lf 105015777091763) (lf 1116979577059917854) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595529) (lf 1080973870054113352) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 6567833605142233874452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014032031887) (lf 139651063988270) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 900814489917128748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 116009483894820) (lf 5973385241) (lf 5973385241)) (node (lf 136905573990584) (lf 801737501433020464) (lf 136905573990584) (lf 136905573990584))))) (node (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 101165808025656) (lf 1597575)) (node (lf 10773132750418740527108) (lf 918841538850160698) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 6442876974) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 950356289404665892) (lf 1007691) (lf 1007691))) (node (node (lf 1171595) (lf 3473695) (lf 8707800041680603316260) (lf 1171595)) (node (lf 59926672416805) (lf 9371630615761105649680) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 1117009263874179124) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 3539279) (lf 8707709976285125509168) (lf 114910844559503)) (node (lf 92487031319406406334308386) (lf 819738698689445912) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 1117002666804314176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 6936777490517815869454) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7969714099905612644488) (lf 107212047908880) (lf 9003074060844199149628) (lf 7969714099905612644488)) (node (lf 35737953558553) (lf 1080950779504230430) (lf 35737953558553) (lf 35737953558553)) (node (lf 1744981) (lf 1117005965339394126) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 7674692292762348781588) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074084997) (lf 8523751521) (lf 1062957274937262148) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 131954482479168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705567) (lf 1080973869248479278) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 950363986388828202) (lf 2056347) (lf 2056347))) (node (node (lf 13758505093) (lf 3326251) (lf 7231970444888118886438) (lf 13758505093)) (node (lf 130304812884133) (lf 79171280076816) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745221) (lf 100062001102902) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 7674647250169005228040) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013756563) (lf 3375457) (lf 828760194950823986) (lf 12013756563)) (node (lf 33538661834773) (lf 918817891968090136) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 116554675683392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 765699907515662356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550627475) (lf 107212987432990) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 1116979577328959518) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 131949717749856) (lf 729159) (lf 729159)) (node (lf 8121147507) (lf 882795697656070180) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 765702103586127908) (lf 11208302727)) (node (lf 101166882275492) (lf 1144026468625399884) (lf 101166882275492) (lf 101166882275492)) (node (lf 35738356260913) (lf 131949717749806) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 950367286131720252) (lf 1827023) (lf 1827023))) (node (node (lf 81605370723245044522893318) (lf 3277113) (lf 6789203553321033809962) (lf 81605370723245044522893318)) (node (lf 61026049810471) (lf 7600959357463881646096) (lf 61026049810471) (lf 61026049810471)) (node (lf 972891882211803272) (lf 1080963974449463350) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449976939) (lf 8707800026287440527368) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3342697) (lf 9002947954557074407474) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 1143997876692320280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 918844281589432392) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 7010501419716539875348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1810621) (lf 10939170862) (lf 1810621) (lf 1810621)) (node (lf 138001394393259) (lf 837764092986343468) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728663) (lf 122606285078542) (lf 1728663) (lf 1728663)) (node (lf 2039929) (lf 1098969579281874982) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740205143287027277830) (lf 3457297) (lf 8707664933691781955620) (lf 9740205143287027277830)) (node (lf 102815948431499) (lf 10939760736) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 6442975284) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6936642379230459625480) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3227973) (lf 8707800044979138199594) (lf 44531361898505)) (node (lf 62125695672337) (lf 1116971880478933008) (lf 62125695672337) (lf 62125695672337)) (node (lf 12249124504285802504260) (lf 954865382027067450) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722466349) (lf 1062937482520002574) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330428896601853558792) (lf 3277175) (lf 8707718990081450033212) (lf 10330428896601853558792)) (node (lf 105015777091751) (lf 86865713987614) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 927853679867445324) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507124990128) (lf 7674638249566820237332) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8191210140627843104910) (lf 109964249595956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 927836087681400876) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 122606956314666) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 882802294725836848) (lf 8523833403) (lf 8523833403)))))))
set_option maxRecDepth 524288 in
private def p37266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a91ec1dd0c811f76755828f10c649521bec22d1d0204ec4318eb9042a0aa41568ec91dbe0df4918832b1dc60d3440b8ec306ee3b5422f8cf086fb0ab476f82a91d9208ac147813b0092218c75c821507c20fb41f5827f05023b5422f837d0d121e3c0158ee3009e0d34761824b1d463b7416786bd0eca08ec18185af9162260c460437d90c63ae47648ed508be3b7c1228ee3069a205c761824b1d460b3c61d4245842a46cc76a813b009237646ed837d048a11ec32085af0f710916347802b048a1a3c01587dd0b5b05e41c9437d842a46cc09d804910c63ae46ec8ddb04960dec1be83b31d46056c16785ad13ca17b434784b1005508b64318eb9045a3aac90f828f05520ab41158ec91dbe0d2c1ac8ec31dc6092c3c78ea31dba1af43498765247a0f8476a82cf08be0c0c462886112b61b4c3ef87b2a47b1e3c10a832d076a1eca90fc215119619cc33a86af1dc60d6476483d706620084145422d90c63ae410a924f045a09a614a8edf008a48f2116d24306c6493c92b8ee306a63b0c76e826910c6092c9088eb9042a232c33a86ab045a487c1978edf09e20084370876504ee22e4066885b01f623041825257842a1abc3c7822f00260cba927c26910c63ae4147822b249e3b0c1258ea324223b7435e82c11dbe1b84349876504ee22e442d895712c21b4c8ea87df0f3a3b8c3c787b2a48709a44319243051e493c761925584963a8c9088edd0d7a08e4459885f1176494e13b86e124a30b0476f524f8696493615e8ec8a487222c76183532485222e13488631d7208541258ea324223b7435e82391166217c45d8045045e1aac76f86e1052a09da431c215056a0954761923b1d02218c1a9888aa497261445d48638492218a445c88b1dc5491e09a831ca4470b6c9118eaaa48b0854008822e91171abc445522385d20b9c91152439dc6487635788ca92e70854117486390c63b8c35782b511970854445c045045d218e751888b1dba0ad44658ebf06c6095476183691daa25cc764881110c525ce10a921c90c7095476187e50d2a48ec74086bd12e61b5c25a92430f5625dc43189010da64914923524988ee01343588498a48f0ad492387611dbd491e3a686ab0e361b943ab8ee0a48b48ec74084f1248a3b642398037091149163b085131dbd490e2cf85a31db248fe23b804d0d62126a4b9c2b504aa3b0c3f2869524763a0410a895910be25d44b987aa911748ec74082b5042a222c4b9c5a312e5222e75182b5042a222c4b9ced9009a1ac4117488b9dba1af412a8ec30fca1a54107923b1d0200dc445874d0da6255c4ac885b10be22c444384df00120532445d23b1d0200dc76e86bd056a095476187e5041e222c42d88b109be016473c923f1d2116e630385b8911711cc34a88fb12ae25cc24486d30f5613c437d871d1dbd219e433888aa483260c45c48cb856a09547618367041e1e2c91d8e81026a0c84465885f1166232442d89571dba1a543f286bd09be1b4c02c8e910e9a39e491fc11b062148f6355822ea4770734748523980320a2291bc605246b194c2db523392fa23fa918c78f066148be4b2922d92fa22a2915c69f006a089a914c6f5015e0a2a913c3d71d914896357878f0662004c11752239cf23b8405492218de20a2290fc6910d563b7c370876504ee1c2445c898312c148761e7921b86560cb40098675045d1c86161871d8e3a19cc3904ed78422016416e823a9d77034c69c4d678cf61c5a6aec991113103de76b8d5281eb03d400c80f695bf3a7476483551d01153656f8ebb0a9a15642a18af095bf35742a68ae30a8e2b7a6aecd5d1ac215246b34d5d8ac215546ae4ed7908a20c44248d5495f32b0457c87a316113aee2b3855b0a9e36022a6cae715d6153456e4ea98fc23aa2757c0550d7a08ea754c761101e3722752cea51d523ad41718eba9d530b341648ed69d4b3a9475782d71d5139de2e985d1036a39ce05786409ce339cc7388ea9059639da738c2d5059239c2739ceb51ce60b8475252198d1e1cec38d52178156190290ac0a90dd60a32909c6c50dca1d2a486c971121948467518eb9058e3aaa907c01f001e1ab424d520d81ca4822905c30105ea2c62904c1b103f5479632f91e4a40f1bc43a2520584360f841988683050d480e3798288a4030fdc8ffc809100e1a3a8fed1d3040647ee0dd802aa3f312a4255824689bf1af411e44d989be175426c51f788ee16c4356849ca3eb1bbc3768640a3e718340d151f1836606d401551ef8c1a06928f6c9410db7262449346d98db6199c36c44fb89c613ea8f5c4ed0a7d47a67df82551ffd479e10a821704c54796253853ca3c7201441551e189ca145a8efc8050f260cc23a4c6f105191d1e3a4867b0e8d47760c391db9132264444751d98fb6115a8ebc3b70c1e06921f8c285051206dc37981a78dea19020cec1a70bb206721f7c3f10c7e0fba8eac6e10e0d474e0b881b90405474617a9112a39f06f40fe51cd873210848e5c31506e547262f385d7012e136a8e3c31507fa0d7a8e2c7590ea6465a8e1c091033d47060d881fca2a31084635c31522a12cce5998c6b19860e6c6414b33968a2ccc1cc8b2a98d70e941cf8c6aa37f05940f351bd9dc23b7c3aa8eb8a37702840528640a3731a1c33991b7809208ba8dac21105c60f0413b51b382760cba8d8c20d0445) (ReplayFast.packedGroup 6 0x1a7c8d8497b80163a748d8886b8d323b72431c6050bd9216e106821e86fb1a648d84269809647da005c8631d72487c1348eab042248441258ec31dba498c005837d1d9211a44358ed50782494c45c885b11820c0c3b2925090d7218c75c921104963b0c1be8ec908d2002c76e921f24c2002c931921104d23aac108821524be494c75f83bd070a0cac196801b0cfa091a1bec2bd24c5002e93182691d56218c92a924f1d7e0df493182c110c649a4005886b0f0e31ca435c86b24224954120824310c609a49278eab1d720b2c73c9263045208ac005821513fa0af404f9265240121ae4318eb92422092c2378ec28fef21ac4bd47ef8fde175c3fb52619172216c4609260a4c748441258ec310c63ae42379262a4d723144adc97d12b5495690882691d56218c75c821524a949a64318eb90ede3b72933c1c124cb06fc0155263a43e002c5e75255859a0b2c7708e790d8a01941235211a4220af492a52618ede0c0a908cec904d2218c908800b1d7211b460a525f84d23aac108837d24a5497610888b1117208ec0038278a4b7206c398525584d2218c908925490b321640065255a43e002c5e151bd80ca0a2433d82468f030b5c181426984d2487c0058863042a028c14486eb0de246f43c0431f841e0d9c18f485d90ba0032926c78f1dc52f560fa8e908f031e045ea52278dd60a22912c1f901dd487e4318eb9042a0a3c90286730d563b7c14a8eab01460a2290dc75b0da5481614788caa3731bcc32051b792fa25924bac975130a25624bcd2590e3d25de0e98e9092d311dc464c5130939225e23986a10b461222287c215236d140e28785030c8121b64c188c890cf21b444b47a98f5205344338978916b11dc24e485f80d617b2231c47309121ea418cc90104ff25b44bb422f930a230a116c0a90e91002e116800b077a085413f822f1d86118c75f83191dc60d4c45a4319842a4892117c27f045a002c1de821506321abc1178013009248c47408ebf067e1f7620e8ec8863309fc116800b042a3b8c18c8ebf10be3b243ee83591d5625a474043199dba1a541258ea30d7a09fc116800b10c6085418c8315068e3a04024822f0d561ac476f8ed908e625a475592110dc208e433788b3130a253a4b4d1b9045a002c1de821501460a2a45ace81009204ec11786750661217e13f822d00160ef420e43eb842a486a13fc22d001608541558eab07d63afc13f8ec3249a1f761de83c11daa0ddc196832b0f1e04ec77183591d0109fe1f58ebf045a002c1de821504fe3b7c15f8ec906960d347408ee307db04ec918427f87d63afc147827f24990fae1558eab045a002c1bec3c324990c5e435896884ff08b400583fd077a218c75c8215062e04ec740835906963b8c761878f04960cb47518edd06c60ddc13f4317845a002c1fe83bd10c63ae410a923106563b8c1b1834d1d86092c1bb8ea31dba09fe76a86bd0eca0b3c45a8302848b260c458422d90c63ae410a820f0422084c7518eab1d7e092c761822d04560aa4764834b069a11a47408ee3027648c43c7827f05020f841f683eb048908b61078ea304963b0c1098ebf04223aac10a921f1d02012409d822f0cea1abc1988ee307ae0d34764400b845a3afc0058ec3066a4934231400ba4aa002c134c2a9055a218c913400ba4aa09a476e824b1d461af41be822d1d7e3aac3ee9253062e22ec42f88b30476002c92d8edf0d26481292dc2c124ab01141168ebf042a08bc3578ee306820d1c764924383b23a0245ac8c50472218643088b4a40b222c37088bf12ab19bc435895484d3218c75c8215051e48141348eaaa40b0a3c76e824b1d461af41be822d1d7e218c75c8215014648147708045045e19cc34886ab0d621abc1458edf1db23b8c15086df08e61e2c764866f07a2253c76a885f06da22cc11c520581460a3c10a922088c7085419c833b1d02118c771437d845a3afc431821506fa48441258ec3066a0ce419d8ec91d023b8c02486af057a08ba1bec8631d7208541be8ed5240a3b0c1258ea305a60b447708e790de202a4146828907a20ab4913cec91dba3ae476f876508da3b7c76487871026354a902c215066a0ce419d8ec91d023b8c154846380921abc117441588f2019c29a86c309650df64318eb9042a0b5c16782d51dc23a8c73c86f1049602a47618289066a0aa4764422d90c63ae410a822d1d02012409d837d237208bc33a86ab0d5e46cc1988edd1dbe3b8c3b28463244e10549278289240a02a476a82d51cf1489e14a82a111cf489c755441586062304461885b10be22e4473888b1d560f5c76488170829222e370827688c708b4740821500920df4117867523660d8c3578ee302760cc44318eb924863b241eb83cf1d563b5444584631d85490e1a6845f1d860ddc76a437d845a3a044318eb9042a0df475592431d86092c3ee8ea324223b741b192530d7a46cc45c878f10b63b8c4ab86950ede1b4c3ef8e91031e0eea921d255045a3a0410a924323661e3c771834d08363b22921c2c12485496637386e90c81490e1be8eab10c6493c92988b910b6230492a828f1d723b7c92c8ec9079e490a92ccedf051e218c75c84690ed20c0a929c28f24a5493e755924f1d7149561be822d1d0204ec10a923106563b8c1b187dd1d860d34926524fa4220b241c28ed4a4873b7476a876508c6)) (q (ReplayFast.packedGroup 6 0x25ec73c81131bb2376c47383e31d2207548fa48e79d2207d4473845692f7027416e827891cf1cfc07a488b85be1afc92e423f86d208fa385c13f1d86002c74e82b71d920d2415d8edf0d3e0a94755828f041a088415b8ec90dba0a3c0058e9d041a22944c188b90e1609ec1de86e88e1722a44be88e9027e3b0c0058e9d056e3b241a482bb1dbe19ec147821b013a39e40328247070a3b5422e83c10827204c20946e98dba002c74e820d04f60f0476a838524c9117e409870a882f07d4077422d81520a2209fc9771d9204fc1bc8ea306ee3b541b1845f0436002c74e923b045a3aac20b828f05463b7c0519226882f08b47558417114a260c458800b1d3a083476e86bd04720a94911441780163a74740803512f508b60058e9d1d0200d4764820d052e089c4c188a512f5089e45888b9047d04fe116800b1d3a1ba476f813f05460a64473413f8dd23b7c0058e9d027e48ac77186a3045a0ef422f820d044e0adc7648adf102e222c20b51d5801e2f565ea80ee91171ba476f845f044e0a9475586e1027e48ac77182b71d922b7c0058e9d0d4608b41de820d000609ec45e849d92fa22a411042278dd23b7c09f922b1dc6002c74e8227006a3a040ec8ec915be205c5eb4227827e48ac771800b1d3a089c56f9242844f1ba476f800b1d3a04fc9158ee30d4608b41de820d044e22a44be88e9093a3aac1eb83e11d923b5440b846108251276454897d12ca22944c188b90dd23b7c0058e9d027e48ac77186a3045a0ef422f820d0dc2222c13d849d013a3b5473c83cf02263b2418888170e9a47525e1d24111491ba61168bc3036e1ba2915c21b0f1e0cba5e1c13f04361e4c19746e99bb2376c19486e8920724f448146e988be0aec3744adf8436002c74e8357249a0cba435c7170d4e204477147dd848a229220bc227115225f447484168dd304fc10d832f0a2b19d4341871e827f008409f926f051e086c0058e9d052e0a8c75584dfa44e3b7a194c5070a2a190209fc00b02763a041168329027e04cc014801304361ba456f87dd1dbe137c77186a700163a7401a820d24e9137e0058e9d006a08343518227115625b4444814d0292167c2d184df02f63b6437383bb0d52126c347860b095213723eec13b00161ba456f8e9d041a3a0491588a912fa23a44b28ec900163a7434f822d077a3b743b08813082647542308eab07c23b52374c00b1d3a04ec7408035045a0ca409f83bd08be08346ec8ddb10d60f5c1e783db1d563b5424e87dd06b63b8c3748edf111622f44be88a904451ba615c86a70f661ee43f586530b6a190428186e90e3d1f760058e9d041a089c45289831172222c76f82b91785137e6ec8ddb0b3e168c76c86a924a1127616d824f1d4508b63ee821b00163a74106927306c60ddc1bc8ed51d46127426f8edd0d321af411188a5130622c411e823900b20b6c1748e791d5608b477044df8436002c74e80351d0204ec0ec92311d920d5c771449da4e60de475183771daa0d8c3ee821b00163a74106849d066248c477186a309be0882934c5050c81137e341800b1d3a0834452898311623b7435e84df0472016416d8e791d5602a4146449da4e60de475183771daa0d8c3ee800b1d3a08340098029026604ec1938e81006a1274771926924eb1ee42cf814d111225b4455886b044d49a60058e9d041a19cc34882271dba229435e8983116249a224ec00b1d3a00d410d820d0d46089c45288ab130625b44588889029a167c2d18ed9093a19cc76e86bd24d349a411c82db1d5512760058e9d041a127476e86bd0472032c91152738fba117c10d800b1d3a0834196832b0cea1a243c78013026604ec7718e810d4600d41ad8227114e22ac4c2896d12b222240a681490b3e168c0bd8ed90776126c3ef824f096a3b7475186bd0dad1f760058e9d0436117c3ee8eab052e49be4bb8ec88fbb0a3c3ee800b1d3a0a8c9375271852e0a8c755926f9dbe028c3759254847f0b6c1e0827704ea19ac003823ea4d3086c0058e9d041a0a3401080a9066639e41b1805904794956152828aa49f1d3c92a51d7895600aa75cc4730b46121a22fceb9249e49a41de83790436002c74e91d724de091c3628edd1dc21a643ad92711d560f5c1f08ec91daa0a7416b845ea4e3086c0058e9d041a0a4416686e304ee22f44be88a9044600d48d98e80a4df0de410d801b065d475e1de8379043619f4341878f048e3b8c00c80651cf23b748eb8eab05120f5c1f0828f1d923b5416a876f08bd475e0058e9d0d4608341658291013a09d445e897d1152475c11092439d920d6c9215269a49e0de410d92690cfa487e90f8246a4db1d140f1851901bd49a610d83790659499610d867b0d06091c00d8332a36b1b8c8da445fa3ae117c453822f0605498e00c8021048e19f419952618276086c0058e9d041a46cc1988363077a0f5c11b8eab1166492c13a486b801621ac74e521180163a7401a9242a3af086c0058e9d041a0fec14e925f1dc61e3c90892611dbe1a7c110822315be00b401c91b302763b6435685b102b61edc0e691d6a4c3002c74e820d119221ac11148c98d4e002c74e802d007200d476c8e8108ee16c4464525f841a1a8c1ab8220a4ab1b7c3835253917222c413b82750cd6001c11d52518a061272927c00b04c1487e00d832aa4230dec09e832e98e7) (q (ReplayFast.packedGroup 6 0x264449f4eab9132079a458c60f116139e60ba920c9bb706ec07081fa924f0e9449348c98bee16444644dd9928e2f7e4a488f4924f16442fb815f028e060c44788911322262444c892703ce185c2d44bd58c161fd24c7c991131d2f160ab81e0978711240bb91ce87c7112c1f14b67835a1ff432e8165062a10dc1e588e31312226c0f3415182aa05440154987894e13724bbc989130d23ae32e8425035a079a46ec31506bd23262d481831177249c4c48890917305ac0d048b182de0682454c5970f5e47d4347489592922282445c06f02151c6e44c899111dd1ba630387f08a0717f433242238072088a26fc6050ca616d224ec651091616d222fc3ab0c06061a22ec0a32441106636486c70bd90f8e40283d98fb620a21e0c6950fc21b4a1c5d22b0f1e00a434743899292225213bc28f0e3109d640e87570e6104fe37580a305620a2a06fc0df027e002c133422f845e229a11fc6a70e3d089e3f386d2843f1f9c3ab86d2815b02b432040df843609d406f841924dd037e10d80df04ea0fb4755926f04ee3b7c13a823f117622944c1821f04360e24089838b1dc21b8c4458ea3070a0194113438b8226037c3bb8310871309dc76f8275047e22ec45289831172087c06f821b00163a741068ddb1cf202743338ea3070a1ba41d78ee10d8a1ddc1238745003601ac19985390cea141c38d427b8436498a13bc275047e22ec45289831172087c10d800b1d3a083437082770032026c04f838b04f109de06f8277043e0f043708275047e22ec45289831172087c10d800b1d3a083404e866704f23a8c17283851dc21b1490f42778dc2002c74e869f04ea08fc45d88a912fa259413b4275843e037c09f8ec300163a7410683bd07c20f3c7558ec906920a5c45d88a51152260c4be88b912ca09d476f869f0dc209ec04d809d1cf20e2413bc4f108bd09d610f83e11d56002c74e83cf1d920a5c1de813f1d860d2445d88a5130622e41f183e501be08346ec8ddb065209dc13a809b013a0f061c48e7884ef376c6ec821f07ca0f8c19483e11d56037c10d82770032027c1c5ce7905ca0b747708ea30d8a0e141234277871209dc73c438982264754066427785ca3b843bb871c843f087c0058e9d12ee3b2414b8eab0782087c06f821b00163a741eb80a31d920a8c26f421f87820ef476a80df027e3b0c10d800b1d3a08346ec8ddb11623aac13b8ea32446494c4c188a5043e0d3c1a883491d023b8c764921107b60f6411186a50d3e3b6476f804b0a0647da10fc00b1d3a083445d821f24223b2213bc00b1d3a3b7434c88b11d560f0476a80df027e3b0c6ed827707120e2c2328bcf178e0d3c1a48e811d920f6c4148bf5088e2da40e791ce84ef0ef476a813f1d86086c0058e9d041a117412386c51dc21b8c1718277178e2f1445e83990939117676a813f1d86376c03280691cf20b845e38bc508ba10ac7648b6707b2080a458c3c11daa037c09f8ec300163a741eb8ec9069211745e746dd8d8a1bc491c824687833b5406f813f1d86086c0058ddb04c625dc764845d08322f7c4ea83c11d560a1c1428bc724ca006400880a908760e248fe8b688833002c9388e9c87db028c142423f827e3b0c005823f1d39037e15b80de847f0d3c1a88e811dc6086c1f640df81be0a9475540df827e002c131813f1d86002c74e8ec906920a3c1068309117622944c188b901be1b1411f8ee11cf20ebe37182e5013a09e206fc0df02f63b24147813f1d86002c74e83491176229c4c288dd075e22944c1887911720c2c10d820d1bb6091c00d804f00ca01ac73c809d11623b5446482e51dc223a41de827b0dba1b843a28edf0a72139420c48e984360caa464c09d00163a74106827504f20ef436e86e308a249b477048b1813a107c17088b0875f04fc761800b1d3a0d241b18385075a117476a4227847e091a06fc21b044e3a8c06f8edd00ca0a94755828f027e3b0c0058e9d056e3b241a48309047e091c1b183851daa11741d7423f80ca04fc761800b1d3a0d2445d88a5130622e433e82430d8a3b8437191b51daa08fc0108bd4847f086c0058e9d041a0ccc1de827b01362f5206fc2271d4608fc1528eab0436376c73c80df05c20b9476a8ee1070a1b14123830b003601ac3a28edd0a7213944648ec9079e0caa464c13f1d8611ac20c8edf102621ae3b08d5288330a3c09f8ec300163a741a488bb115225f4474846b10d6106206fc2a51d5602741138ea3047e0a3c09f8ec30436002c74e820d056e3b241a488b1070a22ec4528983117221e413c82750dc21b8c1de8edf1dc21ddc3628745048e146402780df03c6114245dc00b1d3a083446448b1851e002c74e820d1daa0f0413a88bd12fa22a4110869f05763b7a113c2a51d560a3c09f8ec300163a7411388eb1cf2027416e80590cce0d3c1a883491d023b8c764878f24c1199e02c82dd041a22c411d86670cd608845e1897a9163083445888b31306261445288bb044219a44bd422780163a74147820d1daa0da415b8ec90692089c4c188a51193088492f821f0d3e3b8c4648ede95bf03bc03185ec91d73a4408d88e783ea082a385c96d11d50ebe10686990fce08841d788a7130a237211fc2a51d560a3c09f8ec300163a7410686dd05760adc76f8ec90d3e0d243858ea3044222944c188b1117208fc76a888b1dc2) (ReplayFast.packedGroup 6 0x249a1c5c21b071509d635b827492db0e648e3496b86b24aca4b1c5771da9257e32f926292a7195c93042238d4a088a4a8c66323a9253e10c91bc929b1a4c92743ed854a0fb24a4c21924a923e6107897a8dbb086436e42138426491a0f4c65d03d108de10782368643084c190432384260c8a18ec213063908ee107823a8473083c11c4279842209e213ec21104f912162398484890f11cc243448988e61222110c20d0441147e32c851e8b5316442d445a58b2216920f6c65d03d9079632e81e483d719740f5481f8cb6207a292c6590a49148e32c85228a3b196428e45218cb21482112c20d0449234e47c88d290d32524434487392fa21ca499c985126521764c2885c91fb261447e4887930a221a453c985114d24f64c28962922b25c448a487f92e221fa441c981110524c64c489309223262448848cf9312233a312c9910c4904de4c8813691c3264447048ed91da25ba49dc8ed12bd24164768904894b24f42524923927a248a43ac93d10e91f2e4b687ca91bf25b446f488992da222249bc983126d21664c188589273260c4b54879930621e23e5c97f0f9519be4a8866e926f2534337493592a619ba499c94f0cdd189649c8624926324ec31245cf9266173a483c9370b9d220e49885ce90d324d42e744a5920e129209bc883026d0036434800ca5c31af411ec20f04794b7e0b281e78cba079a96ec5fd0ccb195c332437b8f1e04f41bd832ea54706c4102816b03f948c630792a291630edc458432b84360caa26fc59709bd225e01b8896875f08441d7422d843208b222ec21908b939e63318e78a413198c904521584324852901c21b246147e610b91f8a3d7086490151e38cc2478a8efc65f23d53afe10d91de8e9308643a4449588ee125224dc47709351e562cd8794828316740a04247842e091a142c219050916ee2cb85ba8b6b165c2da44ef88f613ba24bc477092d126623b84988a73197c29c44b388f212ca146c21905190a1e10c828685170864145428984320a2229dc65f0a7514de32f85368a7b197c29e453f8cbe14fa417c661105d209e3308826905719844154e9d80163a7206fc0df1d7d0cc610d83308667086c199432f84360cba196c21b065946ce10d91b28403198c10051c18cc647020fdc66303f507f633181fc83ff198c0ff48298cc220a2416c66110594a1e2249286a49b1f54926413f843204fa914c2192451474e33191d2a5b7082405d80b125b300ac0a88169033d4b5e3248bf28407198c10151f78cc647da8dbd1b703054b5631581e0a4e3198493852d3895217b295dc147179d16de3318e790162043c0158171241112763298597072e17f496285b7093a137c5f3847d091e4b4c03784cd030e05740af92bb0bd94b4e3d685830ca627444ea92d109ba2fa42f084ab0952138c2a291f1115213e437c877ca58b27444ea814302b2054c0c1815d02be2da433182071cf24b12967c1e50c42147a2bfd2d117d2137426d857f08fa4b3c5f352d1894e15e426e52cf8df64b3627184f8a597006c0ad52c997b24b1e0b185038bfa195c0c3925f0a05494e0af9252a58b376c015520d8cc2113c90652c38a8215f42bb92a717cd4b060b18374a53b051c94e52bfa5522fc295ec65303c205640a992b8a577198c5b452b9816200aa95bc65f094e17b295ac83517e94ace1a9835b21054ac6303883517ea4abe3e787f4a55b238c44d4ddb8cc6376a8dbc16317b123fe8db88fe931724ac4c552ab8f2e1fba072c84b17dd038607080e500554aa65f9884717d94a9e27d8be897bf19740af81e69217260448548a191422f7c23852a591de11c2951c7d3076e1fd2950c6610e7a209c41587db08a10f66331844f07b14a7e331873d01d2209c2f39262817f02fc01545a78b22169a94ec79f11914a6e48b887aa5331f4c1db87f0a52f1f3c3f84865801a24f4432529582be060a1f1c66107c549c62a085530abe2fa49388be6a37f197422091be9dab129c76a52938bd2067a495c9491255220647c8880a44f224c43e49179322245a0c4c219244d05fe0c485c302fd4a4644988f2a51f165c24e528d8fa21fb2945c6610f9e20a2944c57723c94a1e3318177037a080a942c4e50c814a0e26785eca503057c464527f82ae05bc30481a0a4fb16443cd85a89787198c5e1527b8a5a03d2046c08d010600aa46bc1ad11ad48de2cb923691af0dcc1e588d711c7262447152798b2211fc2d252778076033246ac99111a92f163298bc4925f264449785cea4eb1f543ec868ea46b165c91a48f791f223da4cac995123b25c448e527380ee061a938c73d094e139429b51cb8f820e748e551cf8cc611348e7526f828e0602936c59b0c81498e2bd853ca07711fc81d52618bf2159433248a391f2228a46cc98111b1497e4a188939302224a92ec7d10f9a1a3a76ac73d0a6d3aae32b81ad0cca24fc4c8815f08763aaa44cced51131494e2fe8657035a476c0f3525190062004347524d8b3620043ca52438cae155c33245b98b2e16e291dc2e5224148e63308805089a20ba911c5970ca216da910c5970b6d487e8038fe105be3f32908c16511d548360bb91f68b67165c2d949479292251a195c13b0655476e8ed8182a3fb057c47551f7840e47028eac175236b12ac2f64ee3862a451a770c7350e721a3a76fc60f03413b761cd83729dab)))) (q (q (ReplayFast.packedGroup 6 0x58c1cd81848af3011c24c40d997e615e442e8bef17da03645f48aa890bb0364554856917d915e658785790bfa2fb22bccbf3179e2fac2bc8bed10ba1924332894311262da4587457997e62fb442e8bf3179e2fac58780d9155201dc5f291c717da192433289411286224c488860500de2f9c0a18579256616c43f74be797e62c3c06c8aa900ee2f945f686490c0a4a3c26f8be708fa4b0c75552e781da4822972c09f01992f3e5e78bf2a3ab15dc8ea4bcf97da193433289410db62c3c5e792e38c9a051c3d185a8a5af05dc3ed844f071d2f662e5818696d3181c5b48bcf17b21fd2020c04101314b4602d8098a59f034c4be52c9889a4b1640288288f1306dc4028788a57f20a4413841f0e4607ac29092bb923a227a8dac06323694ad60a388c897b31f4c5ec52b38af24ac626584daa55322ec0bf52a7a3760332950c5cf121a132294fc68f24e313ac39b8536a4c724f44ac5261837a080a92ac03d01311ec633e87b0a49f227448d897ca48f00ec0668019013148668fa853309dd4756253853897b32f648dbc1630736061a755c06f09b2137423e84a7254d2fa62b28be524e24ad25b4cb0f072e0ed4964497b8942147a48ac041092d19be353871882f3139c320417382f205ca06cd2bf17e62fb4324866f17d203644328be50aae030c5f34865812a182c968466f961e17f406c85410a9615145f28be7012a182c26c84dd025e11f42f38beb0cde169c49688670af22f52337c09501b21504097866e8f9724544944789904e149c32047278462098224ec171005503669548bed17e2219406c4483898240aa1b5c1fb037a114a072c7230a45036658787890e4e250c44985fd01b2039403781190f960602072c483161e17f41b58beb0e4e250c449857902b22c3c5e785fd0e4e250c44992c507362f643e9849d01c90dae58785fd0c8a25ec33289410db616a42d3879708fa15fc5f2847f17ce0dac3c444838f1204942418b69161e17f43c486450cca250436d85a90b4e1e5c23e857f17ca11fc1b58be68aff182c2bf84da96d325ec241c48317d521965f6814317e23aac5f5860710ca023c04a91b690cb050c241c6070ca616d43c480c30256120a3e5c15d02be48245b44789961e21943e5878917e11f2e8ea80d91e9a1f2c5f58865161e05645e7839b17b21f4c90c87af12e63f041a481d92051486630383970fe51276303830f093a1fca8eacb0f10ca1e2406c8b0f10ca05f40a18e91012a023c3e58beb17e2181c8dbc6530b6a4884061903b8d5a12623e5cbed161e17f481d91b710ca191433289410db61f2a8dbcbed236e2fc28dec0df066e3a728dbd03b0c8a2c3c2fe8865072e19944a086db255616a281dc59f10ca0364587817d1d22023c04a8be5018640ea3ddc4e50a6d1ed63dd86750f6940ee5f3849720753b568d8822f060d2f1e271851e93ab188428f4865a57e21945f649d382e205024e8c6c5048d273e8fa874490cb21945f9497b979e2c3c2fe8645028e199492f857890cb2c3c06c901d076a2f640b18bcf0bfa27444ea86490cca250c44981830286051c5f586530c0e48843d687af109620d45f78bf5061e3b843c245ad848216b242ec84717e11f2e3f185a88f130ea45e74729809a1ac44b94727a5ae4b7206cc0d9257d1c96271851c8cdf3aac5f5457f8bce1fca2bccb0f072e0ed48db44cb8bce1fd224ec7af12e6099a240c4e50a7106ae20c87d3048d04be24584d8825b22ec2d340d9961e081c5b48bed02be17f406c812d025e2fac0d5849c825f0364097812d161e2fb42fe86530c0e12045f3864725ba250c44984830b6a4b145f983972561120e5878be70c8e4b744a08911127e245c23e848317ca2fcc4258bef0af62fa425084e30a3a13e439186f90efd120e303858309962fbc2bf8bf2890303641b58bec83572c3c2fe8beb0c8a4b7449f894112861b6c449836b17ce19bc0d591bd17c906ae48b8d5d0b222c3c0af865d0fbe03ec4e989cf096a160c2bc860b09b62fbc5f4849f09c625f4497851d00a2035c42e85a70b52060c24084830f1206aa337cbeb161e11f476a436b8b0203920d5c7270e521c9433787cb126a0dac43281ab17bd03665878bed0bfa081c5b4815f01b225ec3298607179e030c5f3864725ba140c4a188930302050c1a792210b6a3a743d78041012a12624bdcb0f17da17f41038b6902be2fac24ec64525ba250c44992bb030103665878bed0bfa081c5b4806f238e0c3c06c8beb0ca6181c0618be70c8e4b7449f894112862444449849d12f616cc2da87af02b24b144b9839704cd25ee5f286070ca60c3c587815f13a227549248bc704ce2fa41cb92c524421ab43d6878712f61e1224ec60709ba179c24e8bd481b32c3c2fe80d8a38f03945f64bc7922e35742508bc681b3191496e893f1282357448b86db01b22f940618be7237b11fc76ad2bb0b4d2f1e4be80db178d3aae95d8b0e81b301bc587815f01f6274c4e784b50c164b4426e84d917d2127c23e897d0b4e035c06c885d805e051403d885d10e1264625384d4931300f402085b4930b01842f64983892216ca072c0e517e5260635386a90fda179c26a417382e600aa4bfc4f90a3a245c48748a98f5a22a24bec659259d25ee37292188b6f081c2db4971a53e4a82231c6a108c50fc610c83f092df17f475549278cba) (q (ReplayFast.packedGroup 6 0x1a643ad86b727660882a17c75b285b1adc36a542b80b20baca1354298cc235546a988351a91509e35f823aa84b1bc4362874aa84702a43a45421927e4d0e2f89342a83f08eca0ec6d5283724ec45b541980b603c2a0bc65f0cc65056054806501f1173630787f486e30d2c1a7909886df0dc42e6836ea82700c48d842a78dd60a9c1165411a45e1c22a07c6e3059a0c149258278a81b016435e940985a20c142d7823aa27b12842a5851e871b17ac41388290d8a0e341234f95a8123e5484283432279502e1a7833920cd5026a048f8b069e41f2a04c33706723d821c3c13d070e0cbaa03c6e50e2d501639d84ad0a6d500e32884e50ae61c44248851689ff17cc27f54018d4e1fb29ffc5bf0b96199444c81e6a7fb055c32986090b6a488435680bb018602c424c809317d2067a9fdc0a3051943660ab85b4898b155c2625071a0e243d48498291223941c68388293053a417a838d071052e43629fcc73d0b0a1e1a0f7c1ef014e03ba9fbc01d003e49d29fac7610d261c12959c5f125654fce440894aa6bb17c49ae4361925a234c1b053f1a0ca429c14a9074a7df1bc4143516185323d428add15b21c60a6483e4f859f0a458484083531eb145861a8834f1f213e168a28f8506b641da89fd3ef22c21f8c89f53ef8fce1f848a24029804e00a493a52fd8d8a4bf29f6c847170d4fae29093e98c2619929f3c82b105a1f64928461b8c36220a9f2c0ed01d600aa9f1c95d0da94f862c293df8f0e14b43bf53dd842e085413053db8ce61d129ecc6530b654f5e39e857b0f094f562459390a7a7107c39191e2a7a319243238c94a6db4db44a053cf913e247444e865d01a61284441861b0a3d4f363c786a70f651e4619687930f2220a29e5c7b30d5a16d29e4c62b0c5a0fd29e3c58309b94f1620c8246a78713b4015528f8c0a4a3a9e0c60509b94efe0a0802aa77b3a242608ffea7770b447ee53a58086011c2da40e1a74e038295ec8d5131e4e941ba51fba3e24af2070c0e104034e9c10081ff02ea47ea047d27510590216047808500554dee022937aa773027c07953838aca4e0a9dbc5770e7a1e129dac72904c116de09880bb0b6d4ece36a93b1927622ba262c47f0942191426253af837a07fa9d6c5d90bd2136a9d5c4af01ce14e23dbc6830f6d4e4604a9390a7274eac9c98343067e3eea9d5cf43201a0d547db53a991324b725b3c40516cd4ae605d92b8a64b4c9424249d38372274a9d3c17123814e96169881ea7471b5403d93a190ea25729cfc52d0b114e762a2939589c614828e5d1cb272a2faa464c14711914e6e31d882a837f06fc197449d82ea12729ccc33d1f11244e01d92d0898b13ec990891312161f8426252a18cb2128495051cb82ca472a4aac14712a94e5e0d984ef0c814e5644a88daa6ab4d540f644ff8c9611fc27f53939e8e0cf479d51cb886e472a464c64d119123462d488d106bd237646888dca723160c26c538f8f3a1e6c64d538d85220a7c14e90f6a7170a5c14c911ea597003c965404980924e26357897288734e2421c844516e14e26220843508862e529c3c0110042056a940c6452501476e0af91db17bd4e1602588b4a70701dc28153818c9616a29bfc5f10bee17cc5a5537d8d5e1eda9b6c91109f94dae3f086d8a6d34db49b4834126d54dee35582c112e54de67fb8fcf9fc60b1c7e7445b8cc6198422d537782c6060a9b6d03126da40529bac47f0b4d4dce3cf8ac2a6e31e3c8d9536f87e647ac1f749558c9a25529b6c33d1f914dae1ab8fb6a6d340341a28fbaa6cf0ac40c4536586ea0bac40f492b8086056a468c92b11a1237620288dca6c7180403b885ca497492c4615361894e15dc26e51ef812e0ecc0b791eea6bf06dc995448f891e056426f535d91324d0a9adc54526b3138c06d92bea6a7182c26a495582c61e8c9a9494f80220262038c0a9129d00364aa807100194d5e3788288a6ab4aec2915353873623229a8c147269f0e6c0c1534d81460a229a5c5730a754d261978021002603329a3c47b0c814d1625080d50a454d0e3228664a6831cf429b533f9aba24fc4a9533d88fe461299dc5eb04054ce622080d103d54cde9288826a66b06b4999c43b03d14cc635588caa65f1a9c372868e926b24d44818484a65b123426a532b900a0fca5f3c0d317ce1482994c0d303c94c9e32a8640a64b241445753238e821cfc34747cb8d5212620ddc1bb01d607ea27fc5a50f9613fa990c64b09f61f2c2d2531f8ffa18928e3d1c703c94c766ae81e8a63719f43d953198d5a125298bc78d0f654c562f384dca627129c29b5311810e05b40cf530f8f9a1e52986c8272617175c2f5819ea613011c24b53078c1e0ee49808bf58bd606825f9c04717e31ab424d4bed81a607a206ccbed01b22fcc423883517e24c0c5fa530589421c92981c7cf2603183c1dc87f4a5ff0ee43f752fd80ca091a8f0c57323c14bee44c8664a5f30ee4048819ca5ef1f3c41352f5864a1e52979c5d50bd2068a978c4e50a7d4bbe30783b903454bb635888b4a5d7157c33252e98e4620b296cc91d12894ace95985a8a587169c959c6db128219928e3c5cb0a3d3aae2a2872497df11f426d4beb886e06b496f4be982da4b625f3c62103c92f962538588979f017c12f4b698bce14fa587c44f03f92aa62cb86410b6a011c28292a690bb) (ReplayFast.packedGroup 6 0x71e0e38640aa4b02bc14655238956218aa90c5d70bb20e42287c6b10a1d49f62fa927c871f175c2ec838eaa3f1e34405551d8956022c26d551b8ce61a0c3d95519a0423d440be8e94aa2f0a94a8055158d5a011c45a551382be4ca2a88c7410b11543e3ed882caa1b0aec38e550b8ba61902914c6612452028c32088030515542635386a90b75541e33a86830e2d4c7e32e931eaa0b18149b055038d5625caa80c0a3019953fe2bd853aa9d3194c91b94e8a9fb357425254fb8ca61902a7cc65327c74f2c91a447588ea4f8a5e7cbcf04cd53de21d946ca9eb1c3c3474bcf979e02629fcd3f90efd53ce31d8826a9e301bc28154ef8a8a34da09cc1b1238207fc04f813897cb136c5f284d8a9db1abc3d954eb8a7614fc253858c993b1e6c3ce8c9ca9d349242dd54e781124b6aa72c55715c5514e3049452a9c712ac26e545184d60f3265cc42b084a32e2a23d44728a22e52a70c72b2729537e007801101dd537627180d303ca536e95d851ea53b192c94e415382a6056401554d987fa10041ff8bd6925724ac0f050dba0e6165486d54d7a20a467c14b90a69e233c443ce879b18f93c46642879f1a893c2679a8f09052e3c42a6ac28b29a719cc4b9539788f216642f640bd804216749cb40b3816602f401554d1a1b2182481d945297d317645f451c38bae17ac8e154cf8ba2177c0cf53f1a7e2533c14f82912209533e89c829921b953360b4814097eb175c5fa54cb82da01b2a64c21b042e0e42a63c5dd0b360cc41c851799f3645e42d19182a98b45fc8bc84f722f54a4e2ea9292a8a31094a2854bf8ca61824a5f54c38c1a025c0cf54c18ac215742a38aee81031644325893080ff01fc0008080932b26549ca531f835a4c7a044c16d0112067aa5fd0d928a61ab49d28498a8a7055c91a47b78ce61eda9bac7db0faa0cba0bac64b26e904e60ba8139005551462108427171d4ff610493fc91931e8c464544581520a1289ec62922794e2e2239452a6735144a2252b38c8a4aca1b8c35306e11656148938a894b059499c4439903610e209bc595026d11d623a84a4a96f1984a5b43c98d5a0f221c6c06907192c3e0bb8b0ea5c717dc97149638cc2258a111c20d04450fb610c83eca58717c432292c29cf3081c73c53c38a7a14ec25793c2a97b06c410281e0a9771f643ea92511dc220aa431c59710c514762a584a10a3952e62cb86532433190489ec0ab243122e610288b88967018426684b292ff138c4bf4a8f89c644f2521ca8f109e211c5214a8f948e215454754b78b3211e430787cf0bd952d651b884f14dd2786211842113c14f6687f912d052646428d3c60727b1436632990d8a34b46948958755234d52ce7c28f99066e3d92a58c7430a7d52be31f81e0a94f160ca5354ad8c1a136a1f3c3e70c8113fe2ad84fea9574fec16254958fb652525f6c43f17d9296688c8f2f059643c2527ca590a8a155c5274a5994b2152c52650d98c124362a54c1b10c814db6323854509c64db49a154a788ee11e4049860d09ad52962bd94a0a947150c99e54a188f611e49a0535388ee11e49a95491a922527e42b884b148e1a3aa4ec6072937194c2da54998c0e16d2a4bc60f0b3211e43e9949582de17b29aed35d03cd5246a48868ea92705dc1c9549194762134540548f9e860d1479d548d945e11fc51b547b94be295c23f8a7092930a7c14c911121ce028c4a440e381c613b429c4e35a80e1c5c3738826932315dc4c843c98b62126a1e3c3c90c460f1a710c0a926ad38767108e351c7a0a7470e4e35852651ea710ce531c420a5c71a5479801e00640664e2ba8f238ac14e82a31cb138ae71082a11c5525a602386a912d1522e5698d290ab6346aa44c8351a75521e2f185d30fe9521632f8663001e004407c49f393e627d43474c4781a6311aa41c0d5175952066de8dc9106a372a9b3c0a326cd38367068e17054637eaa3fc21b04320fdaa04c7950d1d39267248e3d0532398a724c29705463922757c0592811083e1078eaea8fb4ec4369547b8522389aa3cce631ca60a7c7135475a8ea37eaa3bc0a3050951d670182911bfd51ce2f285d303a60682a38c11b01e951be1bf84589827302c4218c12a8db06b45ef44c58bfe1312a35c93912ad51a6456887500f1519e43a88ac9cbb37344218dbe9c9f393c72e54659496518e5239461906a28eaa2fc8371b89517633086631436292c21f89be9bbf034c6ef5441a8822e92a2dc43f196551663708278a8a3198ca1e9451088e10f45c854518cc2198c5d2843b19e550e633094512872373c4218dc2a8a319846ad8d4d1076355aa1ed43d28a1515e2238cf2a8532b6c41a8ad29cdb1984a2b8e6d2852213c6e04e6d8cc221347365457906620dca144c319862034c55854558dbe1c22a29c433088a309aa28c6610cc65144617843316e151463308663084a109c5bd544f909e20dc62d544d986a20d461e4e6d9096353a734ce6d1cd2203c7314e6d90262044736544b80a201ea3eec7dd285551265d288351739511e219842d084e2e22727c46b08da393a72ece5d08de394aa22c6610cc630ac5b9843f1879510e02a9426a88310dc679543f90ae21044268dc6a87b19843318431085e108c5ca543b80aa08f2a1cc661107a50de42a88491b8d50d632f8663013e5062a19c6e304f150660879418a863))) (q (ReplayFast.packedGroup 6 0x580e522960190862a426becd21108635f2affc3a5073633128decd571086373a761d1bd1d8525f62a980d30bf2254c250893f27d2245c4be55fd8d5e1ee2afdc7d10fe957e635387b8aaeb4e24aba8972a4db29046a1926d1a7157de2ce859b065d57d642b95f3909e32b2af8c1e30186082aaf7c7cf0fd9574e6ae80db2ba557b6640884b190957ae6ab884b1aa120fe6ac883f1aa13556af58d5b10963552af5c83f106a354aaf4cc87106a3212af3c835168d579696c851eabc73564af0c8351aad577e0f1820aa7a74f4c9a1481d8aa6357448b95d9103a2f9a395c55101b61cac9f581eaabbb202439b8b2eabb7007c012847901de14e2aecc9171aba034c4eac1eb03d2172c4ea556f82be07aa597c65f09ca15ccab787ba87530ea4590839d165d575e0229560abab18349d681a2aba710bc0f555d1887632caae7c09504cd57363cb94531e214d1e2cc9346ab971cf49a555c99596571e2a98d16ab7356e456585691a39571656c85691aa5570e3618744ab7717442ce95bb005557068cf90fb052a448aadfc5650a962b3aadec40319e156ee043955eab7315942b18ad4ab6f06dc0e980cb08ba0fd2adac6450b4956ce03781a2a69713949a5526d8b2e197c2728573280a49b2942c65f2509124e24985b4a3c3197c2728573280a4784388870d12e156c606d8af4ab4f14342838536a9fb23f44ac4be78aa62f9a999c1ad2665537603b810aa7d3227c6ae891d127e4fa428f54038cbe50144b853d3a9fa24fa975c82710521c8c20f93eb03d2185c310866525b214828e3c5530c8e199449f8d5d122e471a273c85510a2211c2738d52a53b191c97544e79076215442384e71ab549b6a0194dc92e31a3c8ff926c8c27185c33244e7a53a0f8c4b88855108e17ec3ef81e315b2082c5218cc509ce34bc323855f0cca24fc6ae84a51875139e4028661036e19542738d3b09ca55bc9a044e78caa0f8c6628165148a201433081b70aa6034c9e9893f2b4e19946a286130b2e436495f86410922139a9e9c0d31aba245c0f593d317cd471e27180d3238d56be48b95ad927e4b729f5c89f1aba247449f93eaab53123428b534189ca15cc9a0529d92e2215442385fb03c62b641058cf1035a4a74697855f0c8e199449f8d5d18764cce0689332a53b06b4423883b10aa356c3ef94390bf64a74662816f0fb630ec068843b03d222746ae890b127e569c6a285970c1243640ab928f0bda11f4690849f0aca131c037955eab4f19149a189530aa6348469d935b89ca258a94ec84710aa472c642497190aa211cad495a7108e0824ac38855198a20ec6ad88511aa61f7c5a3929d12e24d6c2eb87d5039a53e24b8c64719e22fac6ae893f12e24b7294ed5a710aa211c6628209168e0e8cac38d45253a3212ad5c57b26814d6e40288270e7a30ec9ad8d3a89cf139c93a55a790aa211cad395a9818634ba940c1472501569e41d8855108e356c323820910aa214442383e3168e354c6788c3b12de25c62ab85451a4234ec4b8863b12c553be2ae94eeab4b493477054bba97620a2ad1c6a9116951fe0db947eab430a647f3559f80621a7c11243c988fe2d5a025c04b079156763cf8926aaef10acabb449b8d62126aacdc8ed116d56662da903b244112ce25985ec91332264a36559782ca10ac0f54cb9886632e2a18c29d286156560a99236ab27086c10c83ee8a8f151c69a45b38d521a9c2d9559188a220a2392c5e70bae1c92ac7c43b18794e562a280db2729563633d8718a3bb057c8ee81e4ab174ab41e6558980b600aaac3c15f02ca2cd2ac2c0310449554667a955119f1560e57d8ae508fe2bb2ac0d58105ea0bdc583558195720c0462f557f85de0bec55c557d8a124c22abdcc4d01a62ae2abcc2f5021555de2178c24aaeb12442dd4bed835a2fb2982d1bb09dd482e03280ee9537150c9824a95a4162a5417b8a9aa4fb193493e55738916436292ad2cb24a955c61fe8d08aadf176c320556d8196107298ed31d11dd55ae32091f509dd2fbe2c18786963f127c5f743ab882a17b21d0c3a1074e0eac58f4bc78a8a2f1aa2dc44528b555a623f9564aaab138caaa556788360782ab2c5f50c961692ab1c09726c14e3eaad938f194d55861559500aabf05bc1d981a2a7fb436423b93fcaabb0ecc811555ba71e1e7c6d755598dea13baaabc54909f553768ff86408b8f034c271864f0cba06b421287fd03d2537444d85c712612c5617c8b14aaab152428f55538bba209aaa0c7b520453276aa08c9d1959475e23c91d687530ea41d18c64aaa311fc6804173816e05caa6ec65d29b9553e3ed8826a9bb138c069854929ba07942e28931113555361798ab09ce739cc1f8408189c60202aa5d54b05ee0bf45e4554b98aa0bbc603554981821172aa3c903090d53862a380db29c14aee2a380db03da4aeca7041b58e9254940da86408e4b025426e462589c6245c31285c50e4953fe39e94fea95f18aca575545887630d298dc6712635550e8b883552115550664e879f1b6954fe12384ad0d8a14fa6b3c6711acd3eb67c18faf0eca3eb2a9ec47b09da0542a58c67f08f21a1423d94b0a70b19c49c2553b801e0332a9cc09f2a6f016c0775535809a4bb2a99c775104d54c6913810aaa5f027c077552d8ce619d4405552b82760cc2a94c3e31a11549e26989890931) (q (ReplayFast.packedGroup 6 0x14dc29d84af01dd1fc630787f0abe31ee4a4c87b2abc70164168823a9eb73d6c1a3908aabbf06c40ff55d99f923cec2d18fbe87430e8459955cb8f8e0dd2adac6f3050d56a63c6952d0f7153762cb859b0f71511e2b294dca807157c97d84a4905f1f6c41753eb87c61f6c14686f3104d4ce630e81eca5d3154cb0a881d255724fc3094f99900a209a7c9c147090d3aee26084849b4f0f843a44d6b80c6019c2f681932596181c1dd4d1191d20cb400d867d048d33f607d95b91a36159c6a44ce79f263e641ab8f5a98d71bd41444bed835a10940f444b3a806139c8de923103ca500c6aa857309222fb427384b3237a183c0f1845519fa2fac21b889b0db631ac65c95731a0626449b0847d032a4aac97a4c6b99fa15944a993430c92340ca2987ad190a0cb463544b383ca24fc6ae84b319ce06b49998d111ad6366e61d884b186d35f6660884b198935ae3e7873d2b9620b4067841f03d1344649f8d5d1a22339a6a3ca0b111705bc3e9888a9a234ccc61e8835187533f666388351989339ea0184b3260612445f6ccf3106a33c2259c93f1aba12442738cef266630e20f2c49103c60794a0184b30a82154c2b28bed1086213c67387cf0c1e29945338d6917aa06541db84dd09b25644254944699cf154c6d44cd1873211c25f6c49119ce48c465e8c7b16ce34ea445c3b7299112ce0f284b32606500a259d4030966222c9a18bed1086366cab98da92b5235aa5f6cd332ae634ecad48d169117500c25981e5127e35744458beb17da210c9188cd097db35745f592311979222e24884b319ce210c67e44b381a6500c0f2849117da4d0c44584b30c262b6c65c95731a07340c421884f1b75340e6a288351a8d32e66be8835109e348a259c43f084a10dc6a384b3198d222e5f6940303ca48c49a180d30922222c3098adb197255cc6818ce9106e340265cccf7106a35f2309c1eb03d2170c3094bed927e3574aec8cb926662fb42128c3c997324fcaec81e528061244918888a89670edc3e9841f02de0e4c307859721b2055c0d18243267212ca445ccb928b633ca40ec89f27d624742df852283cb139c0f285531039079627381e5103b34e44278da483cb369c0d6940309ce034c0f295d903d224fc56d9343103a213c44541e59b4e3444a0184e7084a355c32481e52686254c40e41e5884a10dc66187db083e034c49f8d5d122e07942e592e90a45369e24884e719de35ee4278d0e9a23500c24884e71a22369c2a98d7a9b4f139c69c88431b4d35ee27395b51d7624fc9a18adb1af6210c40e4d119a22210c67751bdabc6213c8de4ebb81a606b45f68ebb03d156d66ae8bed2bb23aee2128d5883cb06b40f288eb1d75511e246925093071ebc3038982a87b32e4a23513d8c7a44f24c0c60b13014bd62f895b48e4b160c39247d78fae4bd20bac5f302e902263068088a67350f499c55258dea5492932c38507c209ec932828c9553194c55447898cbe1e229e7c54f279d47ee05d91faab8b212c63055a98c92254a5b4cb6910595086256853e95b717e42b280d315b5500e07d95dea59f1e3c3dc44cb8baa132a625c0d301a2312a6dcc5532c2a50826bdcdb92ae635ea40ecd432ae6347a248d5f104121244967881d15b225f642b8b06903b4b3c40e84e72be212444be87cf0c1e19540db8661100a4d1ca0195c509ca4a142cb859b26aa215cb0883e319be2a1c62f864526461294a008d5d127e254c9a18d770a8256a2ae2d2cf103a139c248897d0f9e20149aa872317ce368aa01d2cf2be2139c104881d092225f440281b70caa5714a018d3b250a165c6a29343127e357461d84a52bbb0f8c66254038f9e20149aa872317cd4d5640292f6a59f213c96795f1041212444258ad4a59f213c324881d09ce57c4248897d0f9e183c32a81b70cc220149a3884b07c64bdc6608c37147a1c8c2528be71aba34dc49f84e50e7e1d044a989711a3a50042b895a892fb583c42795ea89232074af8820909ce25f49818655036e201459786611b4a2c246ab80d30aa64b3cb0a893f268636dc1f1859728a643642488ce10c821ecc0b284e10faa4afa967c42f18c125f632a81b7103a20145978661268e57c410484e70c92213c1f1930312f949b624f852497cf20a420f80d30aa64bac2e185bf257e18849aa497d95ae34e46618c390aa6059422095d912fa24fc9a18d42965f1cf4597497d836e19542cf957324da25f468f481d903a582440e884f1aa9222e6db95731af12076af8820909ce222c40e8a9115262c2c6e78be71b524b3c9188ce2a59f154c0698d5b02ca10ac0f59615127e4d0c6dd95731afa17e456dc4a127d1207644595f1103a2b6cb018843148e2f9c69d4adb9116139c8de481d911657c410484e7237a210c56c881d2462331240ec55301a6210c0b287c7088a07ac40e893f26863514ab98d7d0bf24f3a445d5f10412139c324884f106a35645258adb14922f9c69e888b02ca48c46634be7836e195427285732bba4784a0186ad25fd222e30780d30aa625f4691857d2ae6351c9a1893f1296357448b888117ce4b3c391849f0f0a1374176888aac2b154caec5613a716331c2208c3cac2336d442b8d449b47368c42b8d3aac1f57ac42b8dc8ac1b036c975560b87364a02b04cd551086215c6e64a8ba9222a2ab03c1472565581630587250fd9) (ReplayFast.packedGroup 6 0x1ea2b58c04511964e2433a86b120123ffc2d180370f523fdcb56c3db06611ea609a878b068e1ea2231c1d91e820114b5688cb271219d4358900906623ffc7fb85a3006e1e2c1a38462ad5f0a3c381841d2d5b07647a0804507b6232c9c48ff70d624024a748fff068e168c648561d81225872b55ce7925715aa6948847099bf10940d68cdead4f534424b49d59232226c4ea52b18c164ac2b52c60b2d471f4c1da87f4ad432f54645400d80ea0032b4fc03b01315a0eb418174ad3b01dc2a78104ad3712742f6569582ae18240d1561d8c1e5872658ccb12d2a31fab4cc4a10a9e148ab4accb12d2a329c424930319495a5e3e7851f0a42127c39185ed0c6e4bdab4accb12d2732a441b8ca6ac3b0ee40d24cb199624c0cb0e4cb1990e32144218cb0990f20d464356918c8a1924650568f994a2124653568d909e32c2b45c84f14095a266528ca72d0f212463f561dac3a211c642968590aa32ba643c84f190d5a0e492891715354e6e3e792c496d34e6c5b456818e5a207ab3fc7cf259159f606a9578ab670e5cad952fba666157c97d52d988e21c6c8fe51db80ee49cc237810a99bf0e9466bc14723b533066608cde8ddf1bbc2774cc19982213c66b52ada55a4b6295bc6710f721fb276fc60b256d023630780b1017659f4041808d02a205a476f567d97d20692b3dc78d0c8159e630584dc9d771a5c75d5677837a201422683f4800f1afc37182df000d23e612292411dae19ac47c5675a1ea430c16e8f32ace7081490456718476506c369566f9fc23fec14b8fb4acdb155c9a1461b913e247444e865d0942036c30d8524abd757ac42388511aa559aea5b8a4aa5cf05b49734bb1803a008c0794b8197622e020d0c19f04b60682b34c59b0661599e0d88b0eaccb0be461d5567836e559aac6c66101961404b258640970b2ec45c24b8197022e1aabbc7b5201102ae05580f2976355dc5df87a3176155de3ce879f17652e26abb958d1712108c5b7558d884210a45b84b818f362e02a4ac661292956164768278aaef1094abb5373a60a1902788c6712b192be657c937315a136ce7888d571a861e8c64146a38d46561264ecc9d1b9232ac3d18db2984f30ac5b98437184d30961e282db06da3092ae1c5ed23ea570ab31c16f02d61142b30d1f50a4e13ba9b9c79b26e5597e39e92f69ce706dc1f48e72acbb1e5c493565b87c656d49f78826aa87119c8124afb953617e43238afaa38b550c8e2918f0e9e4642aa1d19323321d8c8ce4595aa864e342ca90d0aa8741ac84a829520b1339e3f3965a92d7339c4b59542a0ef0d5c83b513b8682451283cd13b06760d4483c513ba1060d1489d565b8fc6466ab2ccbf50b990d8620583a5028e0d84971547183ea51c2a28c02f0d2a13042d1848729fa1b5a0c5c199031617b2950c1b707be39ca57bc4a10c064a8448387e710ce49ca09cc04302712b4657b8ad0a5b31ff4203945095f74b643324af795ee213c57d53399136227c498891d0b8a1492451c65d1236247c44188a32671595e0bc868eacab10a4238871b2c81594e0b183a3030559469bd8260a5bf0e6445092deac9f1c44347564d9312566249ac4731269592e402841cac4f0c0c46288612855551e3e7882ca44354242dd92210a2618142bc4d559aaa3d1c8188353202d35566aa8f45069a3d4a6aac34b06b2408a18cc6a1063120ce6aa8d491a9e20cc6a6545589ee12f424243198b463ae418c87aaa777168c75c83190f4d38467768fbd05c23eca707c343068e3f221e1ce111c1e17b21dfc3c3204a0efc1e28fe6907f213c6034839907e589c07b88511072353a1e1c3bf07863fa28a7c8ad0b46551a840ca43200f28ec540884914f93e467c8900718ae212461a5007909e211c61c4f9198c2316442a8c3a8fbb1f74112436b86d61162780cf91200e4eec7804f919f220b641758fcc9f233bcc1698eee9f0f346c2a78d349eb33d648a78f8706ae0cf47c84f599eb2420484c834720f1420619f835921013d667ac8f5d06823d927c3d14f1f0e0d147d2514f86b60d541a1914e8eab1d54a2a56498ea65152b23d647006a00e47ce56479eba00dc84756458d460d6c01a8224a8cf00cca33807a917f1a641124279916e22fc003c23b000e09e2417c177105e590e31f8202a6ef0e7c9bb564181b658fe0b281eaac7b1cf493a9336a4e71804939563b8c8e157c96e410785e2041ab1cc05b277106e60dc81faac6f06c41015635a55205d2a6dc14725524b8a9ffc0db085e07a49ff94daac670ddc474405780ae01f2b18d62917ca1632b17c025002e0332b16c023002a0332b15c6ad0af158a6305858c9b9713ac29f4ae38036008407948418ee2130c571483f907e372c42088571b89372e6de88431b9503de07b9627907a214c42a8dc0907f20fc6a55467a8ce088ab12c0a905194aee0d692baa7e74fcc084562384ce097c02f8246ac4311340de92c523c617ac7108202ac3f1e3c196561d995e213c641561b835a059421b81ec8273073409c56198d261af426187630da9585e34b820f090a23f44594f938d4a229c47e8f930449583e7dd82911fcd582602d8099002203ca99dd2192675170e2e185cb09914516b049081229e0d248a25609ac12426419b9170ac130cd419e908aa68f198c0d89346a7970e9446452238c1219449e59222ac07))))) (q (q (q (ReplayFast.packedGroup 6 0x12d41478fe1008a4e247fa8fef0eca1f9436c895911fa1f8c24dc0371d710d960998fb304270a3c394414b82663ecc147814b0e523faa0a5c1331f66052c10982551fde0d947f38e8709823f948b08ff5069a1f943f78c8c86cb3a1c26091611fea076479f8e871fca06740be83531645084e7f082a11fce076414781331f6601140a58e871e7e053c7f5924909361444aba414f805e0a3c0998fb3008a3f849c48ff50d36084c4808903120a22244ae887706ca3f940be8353029e4bb21b2c24b1f963fbc35e84c10eca1b52109c02f051e04cc7d9804527123fd434d8eb9029f13047f7414b82663ecc37c828f007e3fbc349814b1fc21d941508fe727123fd412682591f963f9435e87e50da6255c4ac824511fa578c778810f00b609bc04c945303b213c424d8f3f112e3faa0a5c13304ae3eca099c29f05323f840a58e8704b604ca0a6c6bd00b2507a09ac4f1090904ce10e9237053e0a647f0814b1d0e1a7c37c8c91111a0a3c0a78979006a0d3c1098fed110a04cc92d84f7044a22b4481848509763fba099c34f006a089445588890d5a0d3c01a8123007637fc0ef81cb06ca033428286410f1a1ee42cf814d026604d47f183db2405221614c86f90d3e0a7c7f0814b1d0e087491b814f04263fb44bc834f006a380448487e50ec60894457893b0da61af41288fca90e3134c380d6a70131084e4bc8123007637fc648888d051e077c0e58365019a1404109864086cb077c6ff91bb04270d3c01a8225114a21b4380841d1fc60ef41ea821306ca3fa20a7c6f903b222320a5c2990df222340a58acd0fc5052e37c89090ec21be4484814b05320a7c7f0869f043a496c2608031111a07644bc824f1f961af402a88850da9052e14c829f1fc21a7c37c8c91111a0a3c0a5817b03be072c0ec897902fa3f940a78ff50d5a24243b088710fbe1d840238dff0d3e093c1da8fcb0d7a0154369967112b2229cacf83431fc61e3c380832d0c820f3c2828fe9254e0b9c0898ef090e30eec1b1824f1f961af402a92e1116e24ecb0c86d51fda12d42848578829f1be40a787611211053e37c888d053e0a640ec89792c8a22bc49d814b02fa3f947f0869f049e24247e586bd0da61be43f0890882970a6437c888d0fc60a640238031053e3f846ff869f0df23244446828f029e0d0c1ad8acd1fc63fd438081df0396052c8dd864100a2141477881130199052e380837b0436011c23b806f03be072c8dd86410a0a58aca8a80cd096a167c089807d10e2221c0a5813324564ae48eb837900d91c061ed841c829f011c0188225115622b4444887525da12d40a7859f092e24242848700959b087491b834f2b3e22b443a88ab1112050c037819d02fa00d49b592ed05321be401a834f02fa567c45588891c025424566827f096a56842848fed09863fbaad0c69f0df22c9498487030b3e1eac3f28908aa13168c0a7536ba46e05f41a7959f115a21d4455888905321be47f7803525da12d426084c3159a3fb4284962aa5db01f40048148a4b72b347df52379f720a647f25161851e48728a7c8fd1276121437f86d49c2f3ecc7e2829b1f7538067fa8299209132466fe82991c292b3681f82991fd525e68b08f3e92133fbc14c90448933011c24c92371169223644682a32b4122367f88297205922164ac895d1f2621d403e47f78d7a59c23f1c1d91e7d1e9e34186a7083a1ee432981b724b11e2e2f387ec8e03130c7f646cd8d7a50ea264c7ed0fa61f3419744a38d061ee2231c6d7274201f21e2c28f08390dd6a8d871e864709543f7423595d2213c566416782ce408c3f3904682cf1f8c3f0901e813753f436c407384de0a3c0b39475046a026c19181df039601cc4bc4323acde0a4cb0740738136077c039409b9c020a446fb407383b2026c35480731f7e0a447ff409b9e820a4479d40738d4e1a44147803700e640247da900306b6026c74486a30982453a04dc35b0076033400c96450b4600dc45588ad1112240c0a78eb902f612d404c4073851e1c7435386910cea0a447e18fc901363a0c01d80cd254e01cc01083472d5a3eda04dc0370e9a130475c890312ba4daa039c28f03b2542435486a70522576456882f11f923f0c38e874d0d2219d433980cd254e026c04f8eed02023f043ba8fc70fc21b8c35b80730da63edc4ab83db1272496c405423582ce51d4147826f1bfa3f847d9829d1fce07640ef81cb1e7e00d492c871f0d221a9c3548fef1fea3fac1ad85a3044a22ac45688891206053c75c817b096a13049238e8682cf4dec13740738f161a842398211006e04d42d1814d15a2221444682f1248221b442c8937120a1fdc13e832102ce08d43e484a3112e3ae43d383c50bfe01cc2ad86cd0992242446a87e306e909be14784630e02385c70a8ff104220a4c148902d1f8a07640ef80451ea24a9c066938900424124a7496af25da404c81f81350f160d1c23986a10b4600dc0a68885111a21b448287f706463ae43d3904504de1b3449b4701851e0a8414f82951f6637fc7f38dfd008a07640ef80cd1e7e4a9c010938929d23fd434d96af1fc61c041a387031196324435885a31fd55abe1ed8e038f260cc2380cf3f29d23fd43d492ed1fd5118e1478fe1200a380c700829905363ed47fd804503b2077c0668f41254e0084b5784630e025ac23d4c5a3006e) (ReplayFast.packedGroup 6 0x59c02b8fc10a1203340ef81d9014a027c7768135049e3ec435e82dd041e22dc49d814f096a13d20a7c4972b3216342c285d50ef214fa02bc0570ec6059c0238dfb1bee1a4c37084c3029e3bb404f80cd03be072c2788145049e3ec413696191f8e255c4ac91f5048a24f4107870505b63ef440783d51046547c7e4426d8d6e1b544ab824505be083a0b3c6930246044c0958fc10ec63a0c776814f898605241278fb082931af436a941b1dad014e0298fc2828b011c93492a680a709543948ffe806f052c14a8133006e014c7e182552005014e01b813300a63f0a09bc28f0621014e02980370afe076414780452712411c80f806f08fa3d3c0ce817d06a6168c0b3813680a700dc0a5829500a63a4c12b900280a704cc7e180378afe052c14a813300a613040ec8037026b04d412a82591d1104d67da805784b63a0a01bc0530982052c14a8133006e3cec73d82571e8100de099814b026a014c2608e83007612ec14a8fb500ae48dc7e08dfb1bee00dc25a857f0d3a11f41478145029e052419c8fb70f1e09b43da826f21b2491a137c59f1d0613c49118489013223ec18c805b048a1af476b8eec84db1e3c01d81df039609b4280864107b60cc4196801b11620262136c03b019a491c01088b12455052614784bb09820a547da80571d0612d437081490b3e1ed41369659248d09b614a81cb1f82142c7da80571bee09b49a1894b11020434561958d190d09b60e5850b194e5634108cc7f106e32a20a7c7e7246d052626084bb1f6a015c25b84bf096a052425d84c10d3a2b040868ca510fe25144a986490c8e4fd447f8488829311f40a481df293105267da83190d7a015c7418df51bf21a741478ad1021a22040a485cd0ec2491c36984f112b223f424441498f7a2fd43e98907164e058c63341459f9257640a2413580a612ec260857f0d3a11f40a582950df2458409a85a302923a248008ff9024a1f941a9824d04de3f3427886bd112e2404481827f12ba1eac37e86d2829304d412b8e8b028b1f941a981450fde327a0a2c1df0b7504de59585b9164d04d680482571d2d015e091812b1d21014e2bf814b0266014c01980370c32015c14a82570635015e14a826d1d11014e2bf814b052a04cc14780530cda1af409a8fb51f9a0114125824d27123fe47449009029e0d4c02b413580a61af4336857f02660a3c18c81370266052c14a86e10afe014c09a86bd0632014435b869d051e3ec47e3824f246e0514a2a8fc10ef204ac1884145920a21dc03e817d0c3104d635b86bd0d3a04d418c81451dda3ec47e3811300ca4ee428c852d1f821d8c27b9455120648cc4b3895d12421c1436c88470ad5051635e866d051e04de12a82491fa201149c48fdf03b2053c1a98f3c826b1af4336828f1f6a3bcc1368fcd042a011404f80650636092c9c48ff92012053c1a9833b11963d047fb8677027600aa029c57f02960a54099828f028a04dc0298fb504da3f34022831b04964e247fc90090fca514402bc1d91e81014e0a281370d3a0a3c029824908ea3bbc36b8045013e044c4ac80cd11fa04d2029c133028a04dc18c857f0d3a052c370829504223bb47d8811300ca093c91b93b900a61214481895d0fce1b5a029c5191dda37d46fc869d08e613dc37f81d91f821b5479d852d12ae25644ae817d1f8e24e449b88fd10ea01fc02b872f090e01f408487c30b42014c497887a828b05242bf869d08e6052c1088133013a3b5c290895712b2257447e8875090e121427885930632014403e8859028a173c124861983b23cea2e7c1d91e79164e0a5829502663ed47e68073049a03eca258e888a431a7427ac7610da911d612a82491fa21f9402293891fbd0c6618c8e8504923a0a18cc25104ae3ec20a4c69d1166453c45b4137826e0d942bf869d02960a54099828f063609b412b825b08ea48dc278848503b223ec48089031e760914444895d047608e436b800907460e740a4426d851e3ed401f825927123fe40ec900906323d0209bc57f0d3a052c3708295042204cc147826d05ba0b7c16d813706361d8436a895911fa121427884f708ea01cc092900088eb095c776803b02464b9218dc28f1d063a2412a80451d164e240ec8e971cf60c663f28353063104de34e847300aa1a6c4ab895912ba091449b885911fa21d4a1d859328aa3aec243807d00f6058c18d87c50dfe13d42fb8145021221ec43f8917026e148430c84750b9d1a6e02a869d08e61b5c36a96190dfe3aec49a88fb120a1efc122885910ee50ec03e807b02c60c6c1d1810906e6236443e457f8d3a052c14a829b02661be41478e171ff6011412a82570492405c746902b1fa600cc26080550d7a0d9416e8ef9013e044c06684f11d7623ec4818905048a257443b943b0dae0e8c03e43658d7a1304019869d2c2e083c37f941c863300dc34e849b06324eec48186fd0cda2574368414f8fca1a74019814f090a1c0c37f87a512ea1b620a7c901120609fc4ae87a50dfa1b620a5c1331f66052c7f2814f1fce0a8412a8fe0829f052c7f283651fd604cc7d9825904aa3a1c0a787e2829704cc7d9916102663ecc34d8fe705423f847f7836504ae052c1cb8ff50afe0d3440b87e5195d1a6e1b28feb02663ecc34d916104ae09247fa8fef1d0e3f2c3f286bd28a21f8a34dc1331f660d947f5869d0296)) (q (ReplayFast.packedGroup 6 0x294c2a785431346030c52d451f962221344278a3314f247f444f887f123a2274449889b035a1ff40bd8025003e147c52d80c301e2268c10580d3159a3bec2be8a528a3f1964271864f1262171428f80db13dd2c464e591fd1aba24fc0d684250d0a1a24346867f0cee52440bd8a33004a007c5408a890bfa0c6452e80c301e226a40698b108633151418c4b11950203ec2a991c710ba082c52e8a550afa3bea57bc84315b720dc5404acd82be034c8ed4ac18b064d4a358c47708f61ac2556c44f004a007c0bb920d01e658da533c4772935298e10381e0946728cc5338a62955706dc22a4a67909e299a4eecf8529660ce41a1908a911b223470b49db8fa6198c0bb939693b31a2434686770d0a19fca4849d78c6e18c42f649798dbe1a7c383922f282525d6375822c92cf4fcc33246f592ce46f46e242858bc6177437a828507ba19024b3d4371ab6211c6a749378e2653d249ac6950982126a495c6af259d24860fa953692131424b53490781861c72482c163269d240604f953b277123fe1878786916301dc45848fba3ea1d2a46ec163062a3b7246bc607246922f60b59672916f4f3c441861d265122c61d285b8912f0e940a392949113113ca8748878fce3bf2442c3992ca921f678b887783ea03d2439c5e70f9a4a7a0d3c1a707f121760698adb2c2a4aaa382c5eb2392025c13491f28d371e1c997878488eb057c9c14473919e2242137c26f08e90c6e99f933284fb48bc111426f8e0a2174322826f04fa036418d84730f9e2f545fc88770f2e21cc55689530aca25044a586db11024bd423f8bfd0d362c4c3fa80770baa4d04600967d179521de13e87ee90e71e5c137885d01b211cc439841f0f9e09f42e68b1310fa21dc5f1487d8f2e1f3c9648b6d124e2f5a43bc3bd01b22f5ca6c841d074a249c80b820716d921ce3e780d904fa20a49cd8bcb17ae592c5f1842307fa17348b383a5162521761378c0504fa217460887cf0f492176382885501b120fe32394028e0b09bc605448980663aea1b0c7350ded09be244826f04fa0d843f745bb8f46051c971839b11b90d865e4870516220d8455585bb01b21c8c3e7827d06360bd45ea873d17ee2ffc3f1c077094203542a7810b2536148a2ddc36115561c1458889d913ae1f3c13e954725ee3e643df8bf70c0201dc3f1925117a61ebc601814725c624b4433885d17b6113c2dd80d88fc71f3c13e92f7100219c43d547c3ad5249ca3dfc7cf17a91eae3dc87a58c0e1fd21b0c705162209f406c831b061e4abc3038c0306c2099c0378bd3074a536a1b0c797043a0d845e94705a606122624480d88da31104b2046b18caa145a34dc7cf0b9918668568f1705ba43422e7c59d0b2e18e449545bb97a62f845b58cdf180500f601e815a8b73051cb1a45a1a63a11c20c2c8bb0309164e07a8f168aff06b48ee456b8bee337a25bc31511ad09f613e84b71812302c42480d8896f09f4137847301b109f606c831b04fa2f4c4278bd686370c6c6058857181d0c6e426883e84fb11d418d83b50f9e4b143c8841d01b20ee413e856b0afe213c2058b1117b612dc60184290f46460a2bfcbdd17c610a4a6c8ee28ad711d418d954704fa1f3c4148801258a036430395ef0f5e15ac42789dd13b63b822b5c3b9162212dc605447588ea0362290c6590a9e01dc57b44f580ee54c4939431b81b20c6c2448472897f11c46ec93428913213c4248c0888e7302c42a8c10863709f420f8397076a0ee406c847308ea1f3c25f8bd717ba302c42b85fd181e0c6c2288b6d100a3e64391873d1802036cb208be725d6227455685450a96224c5fe8bf9252a4f540a38c04863703641da8bdd02c62f5c4ed89dd072e11345f1841d29b20c5427a95ef0f2e122418d8c0489eb17f40b1860b0c0e2fe46028645028e4e0c9bb8aad1122030c36d817517f912fe06c827d076a0ee423a8473109a213c6038bd317b612fcaf7860712aa300a25fc0d917a6275c4ec87cf0cc2107c3cb84b7089a3e640db8b6b0e72249c6018653115112de3cb80d917a6102c1da8bdb13ae27641cb841d17c20c542448c03028e23749714489876a1ebc3d68ee1065a4bdc8a695b521c20b7c16690b3049e442223acc13109e20dc606447381b22c4c4278b1088cb051cb41431b8c8a4ad218cc6470cc909fead78a9a84fb2f2c5e4826f909e03620a5c051098201ec9d086d8826b0f3c196413387a60f5419440a78dca1ddc337407983ee029cb0180f480a730dc62a884f18bd00de14786f90266052c14a803700a604d46fb8dfb1c2e3ed491b8fbf03be072c0ec8f3b083a01e41ea83cf028a3edc09180c306723a0c0ce817d164a1c0c59640798df204cc09a8e17051e10741de814b00a60a547da9237006e3efc0ec8f3b0396077c6fd8df70dc209bc1ed814501f6048c0898e831dda3844028817d005e027413e88bd10e601e2137c133026a3ef437c8e17051e1074029923703b23cec0e58fb707f20ce4b25846504db57a463f416792761b620a7c6bd00b20b74b38413580a600dc0a58295026a084c7ff901b051e01149c4904103b23d2c1a9903d0fca095c747819d02fa1fbc5954135806e052c14d828f0e52409a02bc17d005e01f2029c03702960a5414d81330df20a3c0298e1704aa3fea029c05311961ac48f4405380a61a4c7da8fbf008e) (q (ReplayFast.packedGroup 6 0x6d2533c5992b7516de10385b692930a8c4a44a578bbe531a527d5db01e1293604a93c690bf10cca2d445b88b6091c034885e94871f442e64a378ce219f43e887aa928b06b4999843b255921ee43d887f1aba251430947d7900e1f5a3c0c4670f01216e34c80352766216a519c17d00f9289e32a86531169287e3529325044528762ad85670e11285e02389690a264f043e5409d85960274a2c4a07a10e1f8484549ff98be30846288b1912aa3302249c6510925128e33984a293ef151457842018432004401280a9040127a634f9412931b0d0c4c645af860616bc11c49e793ce3f741668fca93cf0b4c1638ff293c33f4c7fd82d3205d27765d78bb90f362eda4e1c09125dd27069d388e9201d09fe06d842f03d103c613f80f10fbe401a4ddc5eb2591234e3e08163125d09fe07887df148503c6469827f140e03c45198a2313762a144e0844b13de271c508816501b620143e78a3714b6138c95f85410a864d4c52949c184fe03c45118a0713764e6c54249bb84fe28ec13f8ada935f00dc80248d3935e09fc0788a23140e2a04b3f88d2935f28ec13fca0714661a1433f8a6d137609fc4d789c114e2270cb3f874b13ba081c5e149dd8cfe007c12382072cfe191c2a28ac114ae17e44fb8685004a2bec332893f122e2a3c06782e505d63c047e5830d0511270e538967f0d0a1a24346867f0cee2a2a4e0c81b08e526be0788a1f13ba59fc52f427f942e03c45038a6d1376289c5608a4f01e228cc39189e104fe270c57d89c084ff2b0413f8a4d0bf2293c51989af13bb210c51749af94be1f3c40289e884ff2b045278a330e462b044ee84770c8e43643299499028626bc515827f135926be32389e7127e250c48b889315363aac4d789ff0b7e0e9494a49e7a5ba213c4db49dd8e9a279c48b893f06324d0c2fc89dc93cf1c8c5608a9b272a279a50dc84314ad278650f8a1d139717e454d891713c126ee50380f1146629f450d89bb144e29bc3918a3314ce1f3c962841f25d2272a533c6850cfe1d2a513ca6f26aa11ca082c94b1102041250bca17147e213c5444a1b940e11ccb3f8a1b01e2289a50dc0f114ce286a566c60b09b5286e4278a1a94fb29f44cf4aad909e267a53ec84f135126ee06989ba94db29b45384a5594aa20d452b4a7181e229be50d884f144d29b651b847293eb279442789f49397272c42789be94cf59fc239c473148e20d45254a519fe23f6c16e82c71dfe044c8024a37900a198423d8599036e4c9a50bc6850d121a3433f8677293d285687990d7053a41724ddc0d513750d7e306949481e303c450380f106be21548034a07948629f24fec0db266920be227882e86bf28ec0788a428307113c1ec81772c8503c61de8a33002e1a14012801f030603c41af80fb140e28542a989ad148e192496e894b1102279414680f301aa25bc4df8a1702160bb44fe96a5089e026473849fd935a285c4fe8a0c942f01dc50b860b145527f64d692dd1286224c2fe91b713f9285e23b847900de01dc26d8a2a942b060c51d49e9ac1a27a2504c9b700ee2952503ca33030603c41af8a0728c2060c5234a0793722a145048a930aa60ef434286890c92202c96e893f1282357436d92e314e2194c9a389cd035a544a4eeca6d15822942466c4a10a964fa2312c7b90fdd16d64ee8f8506760d147ad435f940e060c4cf8a4b0186060c51d8a2f0c8e28cc50a8a2b0a9603c44d68659148e1ff41af89bf035a4b7449f8d5d0c4a2f7c391841f2a8d0d7e0c18a47147628bc3238a33142a28ac2a580f1135a0ef434280250cfe007c9068207141a2794146824706be1c0c06080d886bf28bc250847706be52344bf8feb05be3f5a1afc7fd08ee181c8d386530b6a27f43cb8143080a0c541cd835f119a206250ac1830d0a1a24346867f0cee2b044b64a078306518a4f0c93f0631276e3278a8093ab20d44db49319e463cac1b38f0c8b8b45142e2907720f117168a2834d20f116f634486770f71147e0e4923c81e303c428f8183146628ec4cf85bd137e171452345bd9476154c23b81ad02ca10dc9ae90d9146d03c628f860f03060ef4519859908f2009400f8a3b133e28340b79495292e276cb35945d137e03c43ff8ddf0b7a12cc51745bd8c8e138c2a98659035a034c4ea91c70b7a24c228fc1830a3e28ca4c6c34f2015147e523851f018628ba4b6d491147d17160b588352cd5147e2718a3b0a8a11dc34286890d1a19fc33b90d9146e20d4a48966b147e05aca5389bf1456193c2c8847f0be64c7c487892509f2203c2d241838306147c4d993030b89234e41b8a848b8b2b6c542451f8a3e213c4e588d3109e10940d688430b8a25b49ae815d02ca52dc9188a1692db11dc86c8a6e91a7213c0c189b6919b234c4c6451f909e060c23989b702d652da239c84f10862a4a0c1c8cd1086213c54988cd109e17f428f85c5155a28540b1839f08e652d49a189431126060c0a38a0688e728541cf84770c0e281c8d38a6707fa0c543cb814306be11cc9bb48cd9466147c23b8acd150229ac3fe84010c0e469c32989db0f2e16d450189e11422050c1d2831512da27bc0b188cd11aa238448b837306de0f2c1e385c905ba188416f8524959b2a0428f8837150a2ab4508895514051716519854b0a824d4c52a451f9622213c4e38b11109e28cc28f854126a6) (ReplayFast.packedGroup 6 0xe4c31b831d087a108c4148cc6907700ec2cc859d013e5622209c46b0825089e1888e450d321af43a688bf115e24ec11347bb872e17742ef821b042e532471b8e2d06ce27e23cdc73f1c520a6c70d473f85460a5c72346f58ba2542a298c031069e05f4a3482248637076401581cb0281074635f942b2b361cca0cbc6a729b9046e2b285691ac104260fa811b17f251c432f810924f614a40cb845908a220147cc85dd0faa07440f780ef0c8202a40eb873e83a307d40cb84590236042493d84511f321f542ee85eb0bae201418d87df28e214a45fc865f00b6082c0db85330c82075c0e881a304aa0cbc3da8f590a6114ce2cb94fa832f046c0fa831b021249ec0cb954f06bd14c6b4484e727d9065e0fa811b17f2065c12a82490a62175c2ec839107ca380a298c1f502360424a38852b0c6e14c422b9495041514c618d844b06bd009600f802501dd0d7e3ef86f5107a20ec2984197832e07d408d820b0766300c131419783ea046c105819703ea046c105818d02de096c4ee431ba8e2042429581f5023649ec2a080cf0a661e6c4138f9908a218dc1059231292a0d7c30487bb128a0c6c68f4945949e315c6e18945181221341858dbc949f299c49f8d5d17da35ea3cdc53328e2042429481f50236150432f841f019e175c2f585dd0f7a2f245e987db104206dc32081d70caa0744329820b0f360fdc18987bb149e2edc62b8aff19b2565c0b2889d113e236443f83732b6655e25dbca67127e3574acb884f19c1299e42793431b6d1e6e0fa811b0212082ca38852905da107c06787a903460e5c3dd879b149f34b46a18c3915ae352c5278cc28f371eec7c8879b109e364c6db8b0919c2293e2f8883e8f37190c3dd8dad1b8633646c5884d2b2e36f444d89630db6319c3cd87d98be649e23ddcba10d9f2edc4278bbe831720f40c5453383ea116408d853317ba082a299c1f508b2046c10592310315042608d81f5041607d429981090d9e1e7e5d28b9d106a2e8a367c1090a6607d422c92310316139c6a78531906235320c5cd592bc2352a084c53303ea046ca38865f05da033c298873d0a6a2094608879f18162e5c08487bb15a6352463f8cfd0d9e39aca4a818b197e0e748ba4109883e352c5d08ad72b7204223cfc60f0c121e7c6a58ba118722b5c6a195b9268624fc6ae9335094a33bc2258cc28f3f2e5c3dd8ad31a7e352463f8cfd0d9e1e7c3da91a88f77139c4288b9e8a6351c429885d50bae53cc29b453183ea046ca38853118410c6e6a58ba11872355c56b8cef0c920c6a298c1f50236304ca3887bb149e2fe4a6f865f0c5218d431d863d09ca13b42758531292a2f5c41394d12d4e03bc9fb87d90faa00743da8c6b14cd2e5e68d8d1f09ce2e5a3ddcbff262514cea38811b03ea14cc10587bb262618345ffc98709da54da3ddc1f502362ffc2998c1317f2537ca388c270bce2f4c3ed8821181a1eec0db84ed09d65344b5380ef27ee1ed46488a678622106c1158a670d6532460fa811b28e22ffc6138c0d09da03bc00e853329be179c3dd862910421f543ec85dd149e197c635c77d126e4a9a633cd79109e35c2613c1f502362ffc2999471104e18ec610c09f2c05304e5e48f99041648c4228453397fe51c408d81f5104a082c60893010a6530463068097130d14ce0fa811b041651c45ff873d0622537c29980cb29a114ce08d947117fe1cf418880cb0a65299e15395070e7f0cbc1fb4533a8e2197c08d81f5149e14cc5ff874110461cfc39e831114ce112c10594df2d4e075420d947f036e19044b895f704560fdc3da82a70d65299e0fa811b041651c45ff8825104614cca6f865f08a2598c1d994c9013e07340e181d514ce1902607cc0f0ac215745704c0f95ba15a46af4c0d8bce209429b4c0b87722f243fa4945976e341c6e1894515fd30163ec87d5126d2ffe08d81f517fe082a601c09f2415300632f85db0a6219025ffc1f508b22f76918883d8dea210c41e88371b852776a9c81a292d7157c084c87b02111e6e4ee879b102225aa3cdcd4d0f36352a4b5c47111de23c46ae86db2b2e332466c899f19b50dc64b58bdd06e23d741a88fa48b8b171483c914497fb34b469488471a5d2fde5fb8cab195e21346414bf9803600840774bf797c632144228c8097c7214c4248cac8b8b44ec2e24be1994211fc6474bdd92d60dc41a4834d1ec92f6e430896497af1144aa7845697a747642284bcb844631cc8c44bc98fa61f3c22c43e787d20f9a5e1c3851a212ebe5d782f5060231525d7cab305ee2bf2333cf3121e64304333909096db0ed419649f593ea44d43b0913693eb1d443ab913293e306f499549efaaf60344ad849e5a6321fb24d2c9f513dd267e3cd95689337266c51f89e505f2267a4cdc99b13e20bd44d2499b85ee0c044cd4b6b813e0454296806501e52cae5c48c269083040c4204b278066585a592c0351f25287e01c8a1e9243180cb2947a981522482350c6a10f510d86401836090bb153c42e4b238fb6596a34ec69d28a92c6623695429627034c9744a578b3a295a04ec2950139276e32389da826b0ddc09a4b11840a4b9a57dc10f2a71126e350849a949f11ec5274adba96203c2547c635227902be0579558951702bc63549838ca2260a53ed4a101e129c6a5280f094df0bd417880d894db160cb0241b58de2)))) (q (q (ReplayFast.packedGroup 6 0x104630493e28763212466c43ad885e108c5c9439385ba0b94863435f8d5609821a4c5f91af10d06162859504dd0cd642b8cc0857f1674b3442a98c1e4a6211ec4d3122908de16c8304844f203c383421d855209ba0d1c6372aa505f615f826e807b0b34a194009844e0022017d4fd0da9002671d86390c6e166c2ce803d07ea0fdc1978363070a0ddc716802f1c6638e423480091c3608549bd8e47054205f441d8e451bc61d9435e82d10b5d05f60048e1b008a00bc7198e3908d2165c2ce8dd30346056c6f7817d06962c820d1c5df0ba2068c03ec1cd034900f62cd859d066238dc71d80091c36165c022807d066a0cfc1a08e391bde00f4726407d8b3616741988e371c7601f46e9802f1c66002470d937b1c8e0a84722821d01b22f4411594dd191e205c72640d98b2e176c2e884db09ba1424a9a407d805e38cc71d80091c364dec72382a1042a20ec7228de30eca01f471c8469049a38b435e82d106ce16ba03ec00904b2386a01ec15b07724df2017c0091c360ad401e8dd30012386c03e80491bde00bc12482551c5a38e472280550d7a036472084c1146621bc122823d06c60d9c92b8e3681b300243948e1a80fb00f40048e1b0bba174472680d9049209547168e391c8a1fcc34a87e50a1e391435e8dd300aa176c2e88e4109b600cc26086d712ae25741228875047a01f41cd8c8c81b3002470d80d904aa38e206cc03d1ba637bc01780091c36165c0be82491c5a391402a86bd0d2a1f94a288e41247e12d4231403d8012095c70d40098b2e16740048e3901b208dc01e8dee846f03640048e3904b6002471c80d906be378c01a8e451c6608dc452824506920da635e95e286bf00d472280d9001238e40878dfd032a0d7c7198237115e24ec01d883b25a2085c25a8e2d0ede0c821afc0091c72096c06c434984a638b2190c69902c31af436a40d99ba6391410e80d91c6639146e98031046e22bc49d88ad10ea22941228699001238e41278e2d00aa1af4970807d0dae0d8c0bd87df077503666e983211c86040c0188237114e230c457893b115a248c43a80d9051e37442c78e450ee2130c0b086d910aa0c1a190cdd30642087472243219ba639140188237115a21d411c8de3115e24ec45282450d3250bc7258b6b1c5a015435e820f00f60be436a431d85a6510a0b0c10300621a643b884c304721b5436c856d00f601fc2b786b70d761ae430184e302c2220c48d8524846f03641478369236108762cb831c807b064401e40d9843a1e5c2ee85d101b21fb40c5c35f0315036610e80091c72177406c87970ba208dc1908e450fda3aa44838e468643002471c80d9043a0c3c11bc6370bba209c3cb85db0ba20c443bb877904b6391c7218e450fda374c26e880f0fc2130c6bc422589822c9a10fc50d2a190876726819704de1cfc1138e3a81b338cc1138e3b053a09ba004c0d91c66089c71d829d043a0024162826e801337f42cb8969043e374c7228e41001238b402f80d91c6608941138e3b053a1a6411088ab11be00ec09081cd1bde0c8425a809902f608da190c0d91c6608941138e3b053a1a6411088ad1206002471682170b361664a18849b1c963934362932e843f03641cb821d00de099a06cc2271c7611ac0048e2d043e392c1288dd30d8a085c1cb859b0b32176c2ee85d101b21b9434786a70d52391472687f31c82136c3f284c11a3d03661138e3b0e7e03647238e3b10260c2c4358e44863f1ddc3728744843f08940048e2d04a2374c72280310d321adc45f88af1276087a18ec4b50982130c720957d1c8508e602880fd00f508de3f3846f0761089e0e98dfc844b0d241a7866d1c7500261cb8231046e00241a483370472295c71d83cf1c6d00261b48237044e00240848dfc8013089400483671c6e08dc2cd83630b3a0ccc1e78e3b077a22ac385831e844f0c7411381211bf9089e112823700120d9c71b859b06c6167419983cf1c760ef4455870b044e0c7e7198469053a1042113c2250726390401c823700120d9c71b859b06c6167419983cf1c760ef4455870b0642089a18ec2250726390401c8de30fba392c02c823700120d9c71b859b06c6167419983cf1c760ef410d88ab0e1608c42ed85df1ba601b418e831f01fe03f47218e330ef20c44190c28f0576104c723431f8a620c7a18ec5990b3a4ae2004c225114a21b41228237072e08741908e3b046218e431b85dd0bbe189c72286bd25c250ec027800900b2374c6f1809f1076043c079821b299238dc18e825f077a0adc229962d165e0c42190cdfd044a22ac46f88a5048a11ac1d681cd1bde1eec0be8dd31076378c02c83208cdb37bc0e78dfc872722bc49d866d1c860e4c722466d808e165c2848e452a2a125c35e8e4d096a1f9436b43938b2e25a472380470d7a1d8c36a86d3096a1f945f88e4c844b0da41124237846e0da634c8e44846f08dc45988a70bba0e5c2ef8231072608e4112c225006a0c7e6f781cd1bf908de2ee83970bbe08c41c982391c7e0da411b886d114a0c7c190d2e11c890c7e00088bf1c8908e619b95f71c6d08de11c8e3f06d217741cb85df04620e4c336883d1c6e0c8418f8009046e108c632483d8bba0e5c2ef8231072657da11cce3f06d217741cb85df04620e4c2cd859d047208f4004883d065e38da41ece3f06d217741cb85df0462) (q (ReplayFast.packedGroup 6 0x3442d04e178e5a386a466c5f911990a0639b82811c2d3fbe4278d92980b1cf42bd8f99180a1e0a4bdc4e312f53fae184826e907311e423d88389fcb45bc87382e51e493f7e21592de96f747fc0d3868e96df0e94634442d885a2dbc5bd4fdd909e3f5e4218b0a9fa33cfc5814fc781e215ec6464f5b8c0e1fb24bdc54312f52f0630396a297772eec4218bc097773d6c5dd41bf87de06fc1fa4d039a063f1a628c30105ea31427e5cae323a525f6427897c8ca3165c4c1865102f347fcb2b412f8afa04ba071c7d124ba47fc0bc408581c60212681c8371a0636ba7e3cd031b613f0e7e18857109e36427e1cd89109a36327dfcd851b5621346d74fb18a7203c27d2c84d194d38ee71d8d049f27496438c4f858e2a09ba7bcc1b901093dd630695629ee3155c25f4f6f8fa21f3449b4bc1909e2f027b2c2ef135d3d6e41b8bb8885b10c42164d878bce361c3824f4fab0a1cc27a5c30b04dd3cfe41b8b00979b213c5854abb8ab63632557caaf05ea0bec5e64aaf955e0bbc55d4d959ba2329a6c7cd8f106e210c6c64d8f9b1e213c6ca40c5818a09ba79ec5d90bd61fb2795c60b13213c361da87ee99c720dc6714cdd99ba20dc4218cda99c7210c5ae4cdd99c6213c66e4b8f96ca213c5af4b6f885e10a45c7442d885a4e2c5b741a5885a3342041c16d0106069272ed43f1cba213c41b8dc09dfb213c6574ee38f46370a770c4e30a8a4ffa76ec73d251135ee6bd8d068c3f187c1e54ed799c210a46304ebb8ce2588a75cc84f15fd3aae3ed844f292539162eb85d91c8939ee73d92389d2f21346e14e939712209a745cf1724764342743c44d23c53a16416882b0bd6590a741d2c91cf711342f59260837b11340de83f89ce3140428586409cd739ac80b4c6b858a31aa737d26d149900960128451011d39ae2378ffa9c9b213c4d94e4b81b6152c9754e4796520e6459848cd81b6233413f402588f60092722c8290c7e07f2721d3fb068138de33e8e3685730ae41374e41a4a24bda71fc84d160138ee4268d089c6f1a0c3a244139c6e104a040c27f0102226a5b0c857109e2d8271cc84d16b938de42b884f1779104e2098bb89c67215c4278d0c9c5b330442b884d19b506ee0dd80ed0055386e06a9698841f09141074e1789d61bda708c6ff04dd12a6254874a9c071f3c700d4011c6937fea7585889bfb1fbc3e687b8811f023ca5d4df9ab6a4bda6fac44f011e0f626f7c70d2c9d361e2be80972cf120e629f80f083df01940f740bf87c620e205ac0b5017d1eee6c3884f0f75361e6db88551a893616b08884f10963502693cd851a4d26ee4dd91ce94cf20140de8663089a4b2453391e29b0b36144278d86963f555458f84fa9bc702bc1f34c01a14a467419e91628157019c2ed8641180202aa6efc015003a183c30580989bb30cbc7ac4dd396be20dc5ae48ffa1ce0b74792408581d2081c2bd88ff18420c3c04281309ba3210cb464b499692579c5a04dc59a0634fa6cdcf79222a0d1c88348ff840e23fa655ca45149220d451c48ff81d215ec65585e91816139447f4a8394fe2a0c41b8a3891ff19e434380c10e3e23fa655c0e92411327e7ab835920e9285650a8cab052e327a655ccab212135861ad910e9abf024c30694e325b535662608cfc9a8704a47dd4d2d806233f602a86bd27451a5634a87e10935337e783906b05964162664d0f905b23c3a0a5c0330295308623d8c2099572854149906e993f43cc148911a99233eec7f382911ff5323623c847b0a6e03c2635c26f0b2b16546358c8d05260a848304c8da0e60a6c82a4c6b8b2a4e3415190da8f1717543c54c279c422a2c29c47d98c961f62610c479181603c2040c6590101304e16890a898230d4c7e44c0b8af614e201fc03f2a05302601b902097ff3d041488f3e97bb00dc5f68bdd20092fb601b8ff097bb0a447e24bd997b23dc4876834721bd2f665ec8f75067243925ecc35306763dba5ebcbd717b23de41a1910697b30d3c19b8f7697af41a4a058f5697a706b4ac58bea97a311fc2ab92c297930cb4474868300420a2a3d8c6710f612ede07591de971318ec411853e96fb18ac4134105820a4d0a597c80507f10a1e0a1892083830a24545828703821902595cb8916562cbc21a844117212cbeae88b8a964f073c8e04a678bba4cea52bd2190405293e30595ee94671e3c09a49f98bba47d492e49f18c02242c4498bd9098d277622689f08233016c2968119128b02a40794923924604040818e6e92473a2407f8ef28e8f198432f87469237044c9dc4915a9ba1fb246fc047144d21ae41e886b186922ae10c8da7281121464288c3518aa214c62b48838c0e17b2436c063244921464288c3710aa3172428c8512b8921ae62a884d18b1135e30584d6907b366c427885718bd027614a80fd059602749258304902f0dc4a9585c48fe73b444078ecc877f0efc806408f9002200c770808e8fcb222c50747dd8df635223ddc8471a851cfe18a8cbe8daf181c36b402588f203c453880250e7a14fa385c84b19d51b5e3d787ec8d772b8c75f46b99116284a336cd990e7a36d22d7c5fb0be236da2ccc5e71059163e186826e8adf213c5c1456d909e328a298c42f08462df2287c6930dbe1b4ca35873088b7106422d449b80b21af4168967088d31abc9284463849e445a209c84d1769) (ReplayFast.packedGroup 6 0x1a7c8eb895912ba23f443a869d2232011ca8080fb19fa01ec91c805100e23c5a03fd1c5191a01bc94d807f212a424c84886df0d261adc261942f12ae2564122893911fa0c7434e9239211e011c0388f0705b2146c399407184325114116807100ca099c93386f306f20dfc1f9407f80de00c414f9191232e040c2618699285e33f44ac895d2472229c43a88bf047248ec116807104ce0de41da914b2a360d148cf402d8efe0d04016906b224248f488f869f0062447403795010086011c7bd91190982475c4ac88a711fa591424391230b3e58c43da402d84de1dfc1a0925b253601fc849802d1e0e08dc84780471a865402016d09521261a4c03781152a0200b402180471eba423c260942f12ae256412288fd063a24d424392392132167c116807104ce0ed43db407f84de0d0414f919700fe3cd411b9189008e492ca804237898247a203fc699053e0454a808043008e3e848c484c1285e25644ae8b2510ea01fc17d82f1186d08be3bf8341051e0e0c92d8237045e46748c99199212e1a7c4f48103098600c445688af1daa33f443a893b08ce11bc863807b0daa46048b7804f0d6a0dfc123422fa4b60a3c950822f0e624254849904f21221a4c261942f1276231c3c086fa8e63496c14787312322465c261869906fa4ec4a174731851e1a7c4f488af114e24ec46187810e621bee14780a301821bec9054731a186430426191d68df71bec081917b03ea40a211bc28f070601bc3938236870741ac88f9121223a27d434f897913d2203c45791231276475c25a84c12c56446211bc28f0efe0e0c11791991e6e425c1be805101fa00c4456902f10ea04a4936807a845f496c39890951e6a465c11b822f06f91cc692d86df128a424c78386930d6e0b6411b88c51182230c4ad8939127a1b4c39888311299251692d869f13d222bc453893b118608dc799922f23ae12d4260962b1e5d0e0e3bf8341014604541c18e67218e3994032894501de14a481784d1a5124a545cc4383a4b60a3c3bf84d10706465c34c86b706fa22bc49d942f078212d4260919f2c564622268c77f1f763894713925b068248cc846841985ae014a1c1c28f068227a445388c30f020e0c7178e31246d0e0e063828f13d2229c4618781115e24ec34f811500de0d040518219282e01944a280ef0a56099c9538477005612742ce858d09a210642f68383048d1bee183897d0df54a9e08a834100de163408a8065128a14aca0b84b509b650bc2e8902b246645f2950c31d05a622cc12288a711820c14081909113d2464294fc10301fa3cc294dd19d053e425a94cd2891ff54a5674387a8a51307540e18640a4f31c1c3988837060548e691c904ea4db12d42c65269839a3baa92dc7690eba4672925c129205948f60948ffaa4773c5c14f8f34a47342b414f90c4844f447c89091230dbe089a917cf35245e203c79c5237a17a3f4c919c11510ee14a40ea81c307ce0b12917cf3712f23cd2912c6f1244500be0178488a4470a949a647438d8a1bc422e94ab048e0f8c3a15219853e1a7cb2482d312c22594122922d284e0004639452d8d8a1bc4296942325fa0f8c3a5423b8d321af4190895712b20914453823b000246c201ec03d000646c28f9c6e50f0947a6019869704724e84a1751dd915e24ec8eb4a1f89ee287a56ecadd0237157c08d49f793ee2baa8edc2c70d7a1b5449d8278a3b304549f0858c846f03f411b51d78e9e50b256ecadd0aba539256ecaeb0ac62b72723c6a90af122ae3da88aa96df391c1cf8b6ea3a717dc44b51cf812a4ed49c851c98e7a4d528e3c6db0fb146e66948d3f08fe346a8d4c28f0199460e02d803b277215dc9684e938c162542618c73d1d252e663799624969715645744aa1954230c406880db159d2a865508b9901aa2dca1e4cb4f07922d2a39fc73f19d5357e2c18d5e9c23051c2fb9380815b02b41464e018c1e380a603c7cf2c5238025fdc43f086633c2162c2c5295654948dc46fb96022ba437d8afc8dfb1bf46df8e111b191f763ee8d288dfb1bf460386fb17f545d601b8f50a2c700dc816514f80762f3a37ec6fd0e0636222d9c5b31f251bfe8a786fd0dfe34ba8a7cd530e0634aa8a6cc7908fe31da8a2cd1d08fe34aa89ecc810f46350289dd02f05be3f9a883cc1f05ea2afa52bc66314ad439642495290315437e1158eba816b13942ba93ab0169436e2f3895ea16708ac137508b89c253fa30dc5ff0c35386e17a8e1aa10f21245dc507981e203a46108adaa0ef11f48e450738dc6015435f82df20d308ecacd8730a0c30a3c14893311f75415617782fb1565411e42988491b7d41061f1818aa07b0adc137427f84fe036c5d5cbab113d408617796549e3b035478e4285a3d60a12484c04712112e1632392fa91a718d44694b8197022e12419cc8d2785189e1878bee8b9f189c2e747a99cba20ca0dec80503790df6018837c822f045c3d4469d80661a72547c62f151d407e39c87350e7a03c4347411f823e49ea27dc54309f5406e3309696896f10dc25b4285850a0a22439c7d110e5335e2fb8cd6811b0824046500d88364a82803c2d12c4d234e31496608c07180c469414d8d3205321bac6a706e901e631e807897031f7c5c0417f80de05fa7f9c51b05d607425d5c91d12f5228e451897a96ef312c5bb80d517553fc61d2817e9c37))) (q (ReplayFast.packedGroup 6 0x41ac092803100063c5c3bf911d00e2017c85682eb03a208ec28c84b50b0d01c634f88710b1a446425a91dd044500c634f84f10a121c2413e9118800700b40008eb300b6049401d911f224241ac34f88712232088c457893b0efe163425a91d7223900061a08001000601c4712803080e3000c1a08001053e3984018ce2b051e08da001c31d000300b41a08001051e1bec34a81211f760a7c8164001829a1e0c92d802d068209bc00090951d36030401d90970dbe42440018f070202146c7f98aeb15e2413c27b91e500be1c048474003a1220da416b908d022e3eea000c14d0f06496c0168003006200048ce91931e6e01c4090902e80e3040434f8aeb09ee462c8cc940d218e094c8b787e708de2c1476a87ef006a09a47d14001805a0534001826f018200c492d807f000246448628f350d7e0404757400190621b7c34f80dd0f6e01c46398001006a0b3c18288c51182218449c94270e66146c78540dd8d3e20c48608f310d7e0164038822318e6461401a82c480ff00c43c1925b068201fc8c88f3505b208e203fc69f00fe037416982d905ae3ccc79692651e3e0c1c6398221006a0d1477582691e710c1e35b86df115e229c18b893b118625348eb921b1092287418342d384720372167c10124d23be211ccc45156a15242ad8c4923ca30fa06ec69f231e3cc416c875504a645a203fc07f01ba0b64799820d1e5d037634f850b156a088c0808f2e80ff1a7c8c791851e621adc11182d900e100c63c1925b068208640878239006246748c9807f218e03748c5919905a612d411d82cf2302045c81742d3821e00ec24340dd89ee287c57585651b1101fe8c9825301ba45ba018c03b0682043c3c1925b00fe00c416983f3232e431411d84b5090d0b4e16982d7217a045c7e943f38d3e1edc087807118e6000401a82c506d30da462242c5a31e43047cf87f704d21f848ca40318062462411188a711861e048bf8117205900c601882c5217e46141698368858b1a7c11184f70d3a430203fc783191a496c02982d704a60d04051810f2416086401d805b005647c4a1a826f07e61adc20c926513a6076c03f82c4883300ec951813922ce02647cd84b5069e216a1f9d17d022e40aa06ec46f000b2b54695855f1a91000e0a6925b005a3b247668ecf000a39d416c81010a360c1446288c1245a21e4639800100060372002c02d000a04447464005805a496c0a68ec91d9a3b3c0028ea104de1e0c64683411d96083476380a32416019410c80c70056099c1f984191d890fce032821924ca0dfc4e9824702a64e121b4cab50abe3152106c4bb143d001634f86df041a1afc169921900e213dc63982211d8e00040028035284e39fc4598269127a24cc76887990e0d0c863f3916e829b05341a080a306d20a3c71583211c4a08ba190ce2b051e0d04051829f1cc208ba01cc6a500721214a7e832086d30c740a64031806225844b28245245a088c63990bf00020b4ca13414da4b600b40a6919d212e4a6c767869f007604941f98f370efe466437990c706d222cc45384d08de7017c438918b044622bc453893b11861bcc16a91810b1a12d436a86d90d6a1f9c123837f22dd1bce181846f04a645ba1f9c02d029a3b3c0928341253609bc732909724b60fcc863877f0b1a12d4269919923161bcc19043f38efe0fca0a6c02d029a04a40928e8c829b00b41a0814d0df709bca80803b0d2b3a6c14f8ecc829b496c016828f029a425474d86951e0e0b6484986930eaa420c129904f2856401c24d88b3109224f44a64695829a389492d83410efe0fcc37d904e870723b4463414d851e496c01683830efe1cbc418883b1e6a43148cb942b0d2a0534459902d233e12d445381cd2c56591c5e5483b90621edc34f807109a120c616982d91e1513461118c73006a1cc426884d30b191ede35b86bf21851cbe147872f1d9a3cd48cb82d90d321d54129916c8eab1adc3f3846f243649ac181472f8d3e031c147872f044631cc01a84d10e62094c26996a7179d1cc673f81cd1d191cbe36f88a5115e24e418b893b0e0e142c16c8f330d6e50bc90d84b51062161c28c872e8a17229c461807106061adc2378ecb04a645aa268d647039a409a1c1d25b005a0d0410c82390a163b343bf83830df643121c1c05b1cc60a3c1a080a3241603cc8cb85290d3213441c181db0b1a3e8425a84d3006a50bc9d88bca8a1700b43bf834124b6086411c83f30d3e031c147858d096a142c37dc2d300a5142e861850b285e1bce9d882228d3b1afc16980708a1742fc75084d3090f5a9c96843f38146505c905806501e614a426883830c561ea49f588270d8e091a1c1c1b104320b140f083e7133604e211cc83b1ba901fe53387a880e31b7c45288af114e24e418b88c324f100b60168071047213c4835911f2242446c3a986df00fe0a3c7288e53046e0d0218ec0cb04dd08e618e8e25068200b4065823904dd0c7601680cb04de0a7c7308341047338ac11bc0a3045f19541f84071805a142c03884f120d6447c89086df0ea201fc1478e511ca608ba03fc69f282227a2038c02d00e201fc2858e25046e09ba03fc50b00fd08de715822f8682028c1f8407f84de38ac1a080a3053e39841f84071819600b2018c69f0ea900b60378341045e09bc0168c8d238a01fc88d906b223e448488e84c30062) (q (ReplayFast.packedGroup 6 0x2c8c36e41b59bc606d22fac73d2bae17d412696390d3917d6aeb87870e721cf43a6858b006217d403f824b0d3b14b47c84695a60a4a222fac0f10cc2085423787e715ae30e469c8a6f01aa3be411580b71bca07540e192512ad5162eaeb873d01e21ce43308215151e49ec571890116d606c4b3b822b04ca494404785332c661ed4ad2452d8a5a3c3c1638f0a8b0f398c14a8e3c8a9b3ccc7878f351e161b8434991da8a5b0b2c609451b9cea0b2c753450f81fa1cc47638ebd0fe61a84768450b9cc20a5400444d1a4763c1a25bc6530f69040e0818e8c817f02fc00044998116134c0a984de890f4a7c76481011ce9121612f86c52c4510660a68ef886d3453c13340f7a51240b205fc18b06821bc422e94ab100a028c39e86ef0cc206dc29980c1210203dc3da87870a82062c9fc83410de21174a5583e31f221ce439e8369012e1834130852d048e3a0ca8e80bf08fa0bd408b8af515a22be45848aed0bea4c821b4c18b07c60eea07bc8050cc206dc29983e30e72028c37882191d76023c93a88aa800f498c36940018002001c3bf80f7223e44843a887a906d24bda20bc7a90f9e448c3f6880f0c16181c6c88dbf1aa635dc7b88db486d3201440d87df223a1adc287836904b2092c75990ad20e60bac8688b991e2d104651f82399512213c53c40f78efe001c000911d223e44843a880f71d52448c357823929d90b2644c92dc8017002c1f98dbd109e372213ecd8f0591074635f9068800f001c000877f03a2030c13e42d39a822d0c6a98955190109f6169825904960ee432a925b008a032c90e826f12e61ca44c187a925ee1f3caa381a30c7618fc40287ed0a2e48a42ea860b0b16570429f88e704fa44f46a942d3a4b6030c16941d1800e00043bf81d087e7215482341d1a4b6030c065826f03a20fbe90e87ee83a3074417d800a877f059425b43698f9e20041b44383876a11421b4c7f50fde181cafe43658baa175c183c6cb266d0b5e054920a85a7074400582f510a10b3e65c8d1a859334bc69888351a5109e697b87a884eb432485f85a31ed102fe6d98aa11e71001e00380bf0efe496c000825904e902fe003800104b20114ab0877f24b609e411580bf0f520b163f792f70f9e20043d540bf84b20934022956124b602fa13cc26f019a027c0388c3705f62ad205fc1d100160bec3d481d10016206c23782f521ce45bc8b590b90dc61adc7a740078002001c13c80c10efe496c05f826f243a1ca413e8d530dfe467c16291a722790b166a98bf70f3a354213ec2ef20563a34816902706ca3f4a05fc279018202c40948209039a1dfc132826f008a496c90e872929d2136405f81ab076a0bbc4ff40bf84de0eec64e80bf29aa570213cc77f24b6092c13ac0c104de48743f78275039a002ca74846f193a45c213ace6b0dfe35448cb87e722d906ee06088ca801757ac6a44007801600040229561037601c492d877f156a317c3bf807124b630dc17d8837000e03f47878f3720e63c2a0ddc0452ac2027c066828f0376001e92d8ea71d9a3b3c7658ea1000e0b7c34986e10d6e09e418b893b129a212436940f781ee52020e8cb0715fa211c5824103820640a20ddc045013e03341158265051e55840dd81cd0efe08543d4866103a20ee41da87cf0b9e35ac11b84772c62323211bd2f710021f3c92881530d961ee4113c5d50fd907463bf87a924b607440ab9535046d06ee022809f019a08ac3bf82652ac2496c0dd9535144e12643d482270772104411cd3170faa209a0ddc77f24b606ea0d5c1ab1aa508de3da8c9d233643248cf918d21f61a4c37084c123b506ee3d4881b044e0ee486c87b5193a06ea113c1d12a8e4bdc47394ae83a30eeca8788e713c2014a003cea71d9e3a841638303118a23044309241000d06ee86491a120e643ea0d5d1a71a8244f48a2918c829b03f4746413b822e2c2442a8b00822f212475c40ef95b22b5c4238ad281bb3cd47978eeb1e723c7c40786a0813b513461d400b80160002016c1b72401002e022956124b60854125877f005a0374018807f01de09bc06680211066002c2a6872909b1002e9ec800b1e62027487940ef80e21dfc92d828f047203ba06ed25b013e033414780dd1d8245ac8b7916922da439c26181030d260b348eb926b06090376237877f24b6037400280efa4b646448c990f30d260b343aa40dd9d96463c0818ad4805b1dfc022802d019a027c0528dfe805b1dfc12580452ac2496c10a828f016e00b4018807100fe11bc3f38303118a256c93686d880ff3b04792916d013a439a038ccc9059a0b2c79b4031a1ea3b2c8cb809d1e6500b63bf925b00ca01c401880f301de266c43681bb0b3a405c32f846f005a01fc6a8402d88de1f9c016407fac5206ac3fa40318efe496c0188b19147e00ac09d83ef077e33b2038c065039a105c018c77f24b600c48b5916f22da459c87386df05921e041c18274806311bc640802d0fce3544b1487f50fa633042f5839b25de2d0a016d0f523320b3461b4003853e465a000c341014600b40008e531ca23acc001828f045e00ec1a0950102423fea001c00104de000c88d80cb20d6447488f91210ea21a7c35b820d223200c44ac83c123ae448c25a962a8063447c89087510d3e229c49e8c73044e00d41348f7a800700b40008eb30076447c89087510dbe) (ReplayFast.packedGroup 6 0x162e4079122896f1cf440280bf1ff504ee07f8f16815f000c000872303161cf405785cf224600b42c390810e7202bc391873d0b9e448c35792510e6a1e1c7288e53027612dc0658501020a09ba25bc6550196070209dc0ef0e461cf405785cf22461e1c88e8f910b0e04ec25b91110fce1b0406a8f172c72162a360cda51a72213c6cf44b7849609642c5861882771abc25b813a8b9f44747c8911f0fc2203c6d28dc31aae1b042e791171dae108c1f18d0e8d831e1c5f785811af2272c6c945cf9f2203bc06a85ce815f1cf47288e53068206ec22e8805019602bc94c45cf90fa3fea2c3c21504320d02268d02d204e13dc81441bb86821bc472140ad8f5a1ba203fc0af1bc602b2016c6af0375000e001802d018601fa17fc413173d0bf633e86c1256d01fe065826f00fe0bfc17e954c80ff16545378052805b000c000807f005a1342081c0c104dd00b60168103018209bc2e782fd05e6161a2e7c05305de1bfc87b82c7059609ac8628f3519da0f8c97e4587907a30d2081c02d0d42040a0f7cd77109e35ba081d549068100b62c3802d0b9e1654208805305ea29bc6a48d2b0456157c0f7824d0496040a0f7c52d273e43cc16390c082071f3c3fa85cd0ba21764b14821504ca121c08186c503de0754473820b24a2295a2e7d5d70b0d165657e897d15a9161e01683410de21f7c721967f07c6201424283b90416173c7dd902b205a1a7c2c38afb04a63be424d8fd28b0f40ac3e7866104c23a343a1838d00d617b43059629108240a22a6c3e32845134600184d08a17215caf544d1805a002a1c5d14921220d0c7cf4139908a353203fc0030f5100b63b4876f232d000e000807f005a000c06580c30f0e1404284826f08ba165410a850b0e7a03c43309303243a3c34ae091a7020a208c1c58ad1027208ee1059162827304e4268823a87170bec5378c3b182a1e8c6194105a512458a018ca370fdd000e3c385810ae6032c064874d0fbe142400186a104de15f42a0858712e6487434889830fde4bfc7868259049600c408283e907162b4466e854d1fa225547eb410585f60b3c5a4810500ee126c75045f58bea0fa4537809c8beb09bc557884320a9161e065826f0f0e16042b9874d0fbe142400186a10a16161c32a814c89a3119c8bc410585f62d241678dc50b7a01dc082414da4f605340d888fa800709bc1a080030bea509471086972472126c26845bd9a9a32fc63f89551a7d16b64278c948a9b2afc4278ac287172a7c54e883515310b46167847f1b8909d6a448d3c84772b6455e8ac512aa2a5a050c3e91fba3f42016c001014201fc3c3873d01e21f3c39c87350cc208ec10a80450d4209d45f7860b149e2f54357921d076a494405b838b0dde00b42d686bf06d6564213ac23b0d4209d49fc423b8e7a1cd4330834127f61174057967f07c620140db828f018214cc2a68a4f2a2a182c25a873d01ea1d34981951d041627447dd902b1fa63be4168823a8a9b117406093f8864b07340ea94dd2be21e3494442d5a4ba1a3c3f6859b2cf502860508786837f156c99e40a1800201fc16a8045042a1a8419280a10aee182c35281bf04de03342c380a5029a1d2c33986ed0b5a458a0dfc577016e1bbc14786a50c1612d43508045042a5a94115854d0d061bb42de81bf24f6198c35f41bf86d6116458c81bf15422cac79646bfa4f64ee40d8951d0a6654d22dec5ad0cc6178c980820a8b5b070c0ea928913f224522a6c6a50e9a1d2c92e86c50d864c0448a850f01ea082c22c854d16322a82287c6632d350c963508275818204a48b1826e829b19c446540a1800201fc16a92490d4247642c2865f0a4e1cec39b86a5029a09bc8b1826f0a164a24050952d119502860ea81cd293209bc2859289008a033405082150fbe1d344b888070d221abc3f78f0d2692096412580dd0062143c24d827515a1053635282d50d42011410a80b70b7a0dac352821504564974192930108ae05321b5c49d24110536aef8b1907d23be4812814d1656026412c85ac864b0854347925d036e25c40168653279224ac19287ed0bb20daa2dec6a505aa070c0ea80b7008a0854115925d0d1e25c4980859b04164a242de951f1e1a114a352c473150a2a0441b94648d430aac22e4499824a098216ac78706821bc4051821905aa15dc30580f1284a1d2c94686710cfa12622dec49d0405126613084990f710fa6a148ad885ab1a841a0845d018e0304051821907720ed42c293df05aa194c0ea81db07d211641b585d90bd612742de87ec87d32c645a4826d1b8a051c7a342d58d420ed41dc83410de24fec32f93df0a4e0fa42e783e7275e2c6477c902505aa584c5b943e984fa117406380c1036e028c10c81cd04161a94b1b83e907ce369c2998e251be6396c98483431cbe2f84136884f220d1a962ec85eb093a56643f689e50cee1a24af846a186821bc43508bd50aee1b043a546a186821174060869586d248c4242407f80fe032c13780c301de0bc47c845f5a11e0a7c8c440038006424a05fc1d50d2901fe000818b00fe02fa0dac0a903f203e203fc5f500fe04943c3407f8bea3e44060826f05de117431392490e9a06d42968a590a36092c018807f09821f9c68f41b581821174137811122c504ee39e80f10e7219840da40ef827603ba0dad01f24a2023c2cd81b48d3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f404e83410076096c06691f10fde027c07b878305ba392487b84f7029a58ac3568bd5144e27e21a0c09d031609bc0578667013e240406685350086011cb3c83408ccf015c07b96750f060b7434c8ea701fe130c69642218012379416e8e2e82cf1a641108667115e156c0b342e185c23c2c16d8f0e85c30b9c17090a88f3b3a6c76682991d4d1e6679690bd05ba43ba3c1d059209e0b7478340af815e46423c0d19921ea0b947994755a10625248b64743a1de423414c917e8d2b1a541c9473787261cce171869582121a52397cd031b8901f603e804500020ad43be812b019a027cb1795170e5e0924398c39301391cbe0008215049209541c98f9108d31f3c97b87ef09961b2c23447098d6e0df2380d35517324bda37dc53f0b091b7e8f195b5105519a69aa8df880af015c8624625a1260a6487a40dda61203721a0d49d01b90b464f78b7883a307845fa8b7c81ef1ca479a407d80021df409586fb28f258b4b17826f01ee01f416883412606551c11d844f03a2096c3df924683a31f3caa392f710361f7c3be874d0e0216145ea824f0dbe0e4c39480570c4a0164334869303a24662380c63b10362e24a9f84ad24a21a4431286dfa33a43dc7669073218918961c9872900ae01643fb91991d9641cc87a4341813a0e4c12783410c165a941b0d5fb048d0d0604e8393049e1fbc128877d025658ac31280dd0c0e1ebc92e87f485a31df4095947904de027c480952f019a15dc0d880430076011ca4e80dd25ee1c04aa340dd84fa03748cb8ecd23121304168827b99720d0441b8d7481bb053438186de80fb1bec07b80011f221c2403e919d21ee0b9479a407d81ee000437d87091f221df4095839304a2093c077818b28f209bc39480d522c6073403e804701ba1614360848f2baa08ec4178e7b048e19ec3d88ce71292281a06ecb6901ba2224aa7823b25e62e2206ed53f048e18ec363882680fb1bec13780f700021df409580ef0e123e441c9825122c60354068824f0316068c3309479019a02941b0807d0b0a1b0405f80dd154221545d440dd831620147c8882f1d0a47e4123827b10420372394cf0705323c3a06ec671031619840e681f310c64c6c45a837101ba03543608c99108e325a03ec0a523be54fc2ea85e9111208ec03e955e8e13062c7c8877d025651e4b16962f04de027ca9780cd03622224021870905c604248b14709848e19c436393e7104e1c0608492d48df70c2c000437d8d3251f41be46f39d4e3b3c1728e74813b0274a278c591086318a371d1b527711b7e2c983408d7f165c4414695a2763f4a171c69505c6431c16d90f88d2b43bc8c082df21790b8e17482e3215103de07b80008cd714fc56685848b270b4423f8d028b1712b42c240f78efa0a940518a8b23d6162c7308e6301ed162e911867b0ce6086409582a52c5e51e4a8b80430076164c720827d28ee06dc34180a323d62a2c023801304de162c381862504c60ed4197936f08b2198c29987b91eb2365464246258cf6093c12392b12d4616142ea8dca8b2751dc33d80a323d62a2c0c5866103462c8c7cc9289048e4c2c1dd82628b170a94a3b81b724461a0c339812b014647ac5459517008e00ec021801328f209bc480952f290a15dc7438533031609f4381858b04c60ed43dc832f26de3d640848be1204d162e12786248b0f430475080ff1e150e4e1c990c721520b9478543938b0e0e4c16f8f368b0f43e41758f0e829b423c14c90f0815f43cc14c909080af413c14c90a8806b070c8fa80be8007052c7594001815e0004001803500ae1ea40a6911e896f3f0c69544179f8634ac697884b1a51053635090d1223a1d84029814d0182030c13786fd0dfe09ac71981b7273620141f183f7083e495c3f78397082d053688e876100a61a8486887cf1ca216540a68655019609bc13582d7036e59dc40282ff250a03442c942d79a0a38cc676414da23a1a4c3b086a10fbe3944729814d0c161fd4125825905ae4e7c8da898727710536924858d2232162c88d40578002000c05780350d4243440a6873d01e21e1c7288e530b0e015c065850104de232c90e81050cea1fbc78688051046092c5b69117215a30948844341997235ca0a6c6a5006a1a8488f911d0d261e1c3a687df1ca2394c2c380570caa16042b980cb0a0209bc0a682d70d8a1d2c376810480af1e1c88e874d0fbe015c07d8627024a04549248eb31e2e052c88c40578d42447c88e86930f0e1d343ef8e511ca60d04305857700ae0b5c93d93b9151e1afc48081b1236a18ac11589f880af1d343ef911d096a1b644ae88752d4a1b14126824b048e3acc88887ef2562013c13480571ef50d0688f911d0d261e1c3a687df1ca616148ec92490a4e0b5c12587ef0d5e0c947fd42d79e2e42b430c81bb80b21fda01ac341223e06ec22e80c1006a12dcb3f911d0ec2014c17f859501a23c5c16b8afb04c1162e00284f71f8512de3d480358682117406581bb0de2394472984b7068206ec88f8787036e394c22e80cb0146234c88e874d0182031c147906b0d3e1f7c72885cf0b1642b413086bd02321b4c78b895900b2229c3fb91b105ce00d488b8f7b03b60f9a2c5c74d0d3e2daca12825323aa3acc1be88af062e24ec36c86d3098219ac88c87072076162a2e7c6952d4a1212057c003015e447c00587612239) (ReplayFast.packedGroup 6 0x3dc0a6853502961e72002c001005e002c12787ef04a2015cb15807d0f5212dc2ca87cf0fea181c0718d41000a45148c24149a1ce45b414c9082827300bc0008149025616342c483110cbe129c05b80c7054a002cb1496a50f521f3c3fa87ed04b658c423b86ad2a2a245451387ad0f1204e40a7850f037e4c8c2288b6882731ea432f805900a606fc99183928017002c28581391d2e352a09cc85302710526000802f00fa002c3ef8149022602c409180c104de059c0d5d22523d609e20b3c1bb015d0526017807d00161f7c0008311051e0a943d48595096e014c3e781670c161fd412d898709ba052425593b882cf0004017807d00160c4415287a90b2a12dc029823b0f9e198406380b7051e1f7c122882902ce096c0a4810910da105435f849709a10526b3a85870f06189435e837d1d923a9c73a855b0291059e3ef87ef0b9a1fd413181ab2c56181c04c96750f060d040b3834f25963e747d0820d1f3d0916000802f00fa002c3d484b700a608ec3e7866100b2104431b880510460b5c1108415035606fc1da86071982125c21a94c484771a54aa341bf8a1e2b7a0d5c5cd25a2098a0a7c14f109a215c53f414f9472212c52241058356038e7df81bf03dd03662b38c0e80fb01f48c88761231d01f63b3876d232d01665438a75109e28f2025c7ef031500be03e80cb04de02e4061800100b21de4912802f00960944124824f015e1eac02b818b01de1cf407f82e101ed012e017807d000201643bc86b1244a032c137804b042a038c0c586610e72095c26c80d90a0a1234928810481c7095412b8057899659e2025c02f00020164912877900fa032c13780c300ae038c305804b04b64aba071c07d01960004061805900ae1cf4912826f0a6a00bc3bc80ef1f22038c12d963901ee0d0406a87e70d81038e065826f015e1ac4061874d09b2199c24680f5176222340fa808e80af01f4065826f000201649128779005e030c0c5860b0096096c5ea84cb0fde1f3499684d509161ee2025c60b0fbe02bc3a6967903764d8403393b8805f01f400080590ef24894065826f0172030c064874d005e0924128824f015e14d43d584c302f21cf417080e301ee1f7c3f792af01fe181c0a58bf1029900be000807d00b21de491280cb04de030c017825500961cf41f78f9101c643048c790f322d20b6c13582dd0fce45ec798882501ea4b246bd8cee8097032c1f7818a805f000403e80590ef21ac491280cb04de030c064874d015e14d402b86250d7a012c330873d0e6a038c3ef93030f9e1b4c11d92c912ae0914017825b2c7202643f7875501ee006c0279203029e4b841b390e0805f030c065826f0476038c3ef85350172032427887ab04c606ec01784c3076a10545d880f315c623a424e86bf241e4b2c7ac8c8f18ee213c64540e381de021e04385650a9e1b046d088491a69021e3d88d170aa6346a025c00100b2489403e80cb04de14d43bc80af0d6202e406180c90caa062c04e8179098612ec3d5814d04b614143f78bf100961ab42d595fb2d46021c2658655044214e422c84530e9606c434380e282f309ec1674087a5a252f4a9b405980fa01642be877c80b301f4065826f01721954278874d00021df42b985010a1203c402c82170492093c12887ab010e0a24a3b91eb0ce606dc37a80e3031619840d183f0810f14d40a6862509821224481895d0daa1b6435b832080b301f43be85010ae602e406480cb00b2021ca698288810f032c000825501e209bc061808702f23e441c982e301ea07d48b14179842a11a2043c21501e2030c06586550fe6062c04e80f50fde0b8c0d8804903ea078202cc00100fa1df42b980f10a02032c13780b90186032432a874d0fee201cb1c808704b6016410c828928ee47c401587f30ce619ec341859d0cc205e202cc0f70a6a015c1c980590d31201e3fb807d0efa15cc0788509019609bc05c865509e21d343d58263005e0ee410c828928ee062c339867b0d0606dc33081a302f11fde000807d0efa15cc0788501019609bc05c80c301921d343fb80992c12096c00e804f0fe619840d1822f0a6a015c1c986998c4a1a623f9c0b9019619540c5809d07260a24a3b91eb0ce606dc37a80e38fea1fcc2f180e28fef01f43be85090a02032c13780b90caa13c43a687ab04c600bca3b91eb036e1bd43fb86df0cc2068c73947f78172032c14486730186062c04e83b50fe608bc33185e50bc617847188e670416116417483c28fe7177448a402f8a6a015c0a686250d7a130401747b7972e1ec66338855109235ca3d5cdd71baa08bc3ce4799a12e0a6487c44bd875e3c1a170c065123505360a6918881bb03748c384c31d8d0886170879881bb12ec25e8eca80fb0374000824901ba000415a807d244a095418783ef04410d0647f90b884430114066809f04de062c7c886610e6a1cf411041bb80ae14d431280f70cce06ea06ec00100fa4894185830f04de51e429a834104a21b14127824701ba1cd439e83e30eaa1f9c48080f7030608ec55093030d9e312c07740dd83165a8cb52860701b90d06912830b04de14d4312830f0e9a015c1a086610e6a1cf448080f700b21a64110c2e104421e6441180bf22c51a667c887df0fed18963498699212914d6312919686830c2c137922500ae1de4057830f2c5a51e4b17874d0316)) (q (ReplayFast.packedGroup 6 0x3c5c75980510419014e014805304f6099c060826f0d3a0ab2079c0c30e3d02d679982cb21e9014e000803900521b94909818b054a132c60584e501821c7a01cc00100720c84029936700e101861528e4080731ea433080fb0052085c00086e50d8a00e4125825300161f3c1dc83b5000a1d14435824710ca003c00d801f009e01ac03480b50d7e1c74a8387170f964b2c147832f0d4e3d64106806105a615b465640618ede0bdc8c3914d18f900e636286e500160a94a0387450aea13942658538805b17542f39400805300e401480610e7a00b409e8105000100b6000802900c21ddc01c9367025609ec0ad87750dca0984016826f059a285412e80f30e223e44981819a81e71cf416a877514fa1ce43bb86610dca494438f8329038603ca16ac99913da154c4f5402d80520004030877700724d9c095815b0eea29f439c873d0cc21b94389871504ba00b449b92510b3602fc079421f8a92157c69a415b80520184000877726ce0414090827b02b504163bb965080c300e4000802900161f3c03082bb043e0c4408982d480c3002c01c800100521b9418482cf00c20b5c065871906be0a944c0803b07724b42030c0010072002c18482cf0f9e00a437280610a0e032c38c86712802175429c874480c3000401c800b06120b3c030824500521b9438b8e03096e1aa435389810c0e0412184c001060f030c18342d58dca0c2438e87190ce2500418f85d5090109162ca824512fa38fa09ec10f2c71040610580f3a05204047fd40cd827a23a2030c0610ee61db488e4061a2361dbc8c7403980721ea201fc06109a900e6000803905820fbc0008029007200fc0c5877704be0ee402d80010e2a2a3c04e86a503161c4c3ba87770dca027c57d810f286a00ec07981b101325014305899112d2237ca5c82d50d16202cac981f51ff6028417a8caa807f1ddc160826080730fbc00080290eea1ddc7108419007e09bc3a69071142a027c087803b019a17d42788513215a41ac88c84bb00711066000937b000200a43bb826087df00040148777013a4d9c0954393906a29121b3c6070f5a1fb20dcc17103710d960d88aaa860711e423d8fb0855b0484648402980520004156830306ca0004014800b0f9e3e6409f4365860600a4000836501520e0c389818886cb0d9c3c28261024a0d9c000802904321bac181883904c21e141c987130e2a49d4413836524a10e4e051818887070e0c380908087071bac10c92751f324852080c1011df10c0e3d4800100520c0c156c2ad0d5649140c44303800200a4181871506ce1e142c0857d04c2097c0c583b903120d0600c894e8607000418182b100510c0e1b3800100521bac38f830300520d9c1a0826086cf000401486eb24450d9636584cf0b150d060519276864b178c2994321864244843ab911c86431d743b7919884f74dec00040798a6e30342569336805300049bd807900520c84088827a864312643c2430781821c72181c35f05c704943c241118222056e060815a84f3346c2a18d3482b73244137402982b609e497b80010dce00a403c827b05ae143412f8261077200ec96880cb13021c6216bc7cf1c06380471a860b12260d7a13cc029001509ae93a83068053056c03c800100524bdc981878504c2143401d826b25a24edcb1c426b8c761f3c0d18661000204ac41c82d704d6182c941426b81321614030853e84bb2ac4559884f1571066e923871f0d4e293a014c079000200a438a8f9101de29bc135402982b6068c330807900023e44077812b05c609ac12e809f14de21b4387871304c200ecb1c805b0f0a4edc2958099297e066c0c88cb10f6a17b47ac802926e9097603c826b05c6097413c8afa82b71ea403c809d031604ac12f878504c20ee48c1407980f20c3c0ad407980f2056a11bd50d0001089e8f8925882b71cdc4354027802a009c0ad40f7844e1b2a03cc0010ef632341858321013e0c9407b86610346551c3e792f70606042403c862b0c760ed40f080431ad6033448d8711280a08dc399802c81ef03dc190432586421ccc7c8432180021dec646830b07263e44398954726aa4bdc40082d706062db41c192f70c7614ec00086e70c7e1f3c3308c8d03f6073419087110a260c94af78f5913be0d92190c71f0d521a9c36b89811eb2305c60c8c1d2946306a181c7cf04c60a943fa8ddf06c90b5e3e785d90bd25004365802d24a10b3e2868c06859b3894728829100110a9635387ee84f704ac435427983ea279a135d0ad21a20b7c890424990361ea2122cad310962b6211dc111047500f61668303118a23049169241007901c60388e8a847701940fa952e841b41ac759911928ce4464260911c8377146c759413b890e04ec75941ab8a9a4bf20b3c1fd29bd053e0c5967902f105369188a43048d04e614c8138827704ec88d414b88323fea04dc4c10136122209cc8f9114a27a202ec05d130904ae296861881ef1ccc04e40e3914a31ca02cc14f00b100be3059679130e12a2016c68b0d0e27cc4f1884f13d900167168d7d197d000600280cb018600bc1888000800b0014000802f04aa038c005802d0fdd038e0008005056a00bc188407da93a1ee2002c139005e00040058005025658a412787f50f9e1ea2002c02f00161f7c09c8001049e094402b807d0fde58ac00280fb022602c4060826f0356) (q (ReplayFast.packedGroup 6 0xc7e1868c048623191c77041a79012069a184c5d112290c162f189f885c7065c3d342d98772361a055c5e101550b5e51b931a85ab1cb43f142cf8aa6349206fc42701bd0b367c091290b4644e2156c21b043206f450c427b9b0a34fa13cc43717a509769f786688447139411142518caa4a144e7424d889e4a8a11dc64712cd08d62b2855f1a29088e39e820d181a3e62106c73d0b324d020fbc25b0fe907461d68c2c8313062425241bb884a4b620c9c47f0c96064a0d9c2f9186506ae20d826e825b1804096419b9032262c9714193894225fa096c64b028e11fc0968896831b0634b2641898e3633420adc4a10bfe19740b287c1116e493a0a7c163256905360d68cd680a350f4028414b873e058c21087c2827717dc937413184b209341c8401d803a007cb4f401dad3e0d04007801d00b60daa088c0d11de5043e1618516820b3214aff8b4682030ea459940df887e10f45b940b59c1e40541ad8fb680a30144a208cc680cb01946ad409b9746111466240878b2e16ca032cbfb1745014642f805080a736ccaa0405188722e2a020c7c1258100f674e8e810686037a014c3810775000e01b8e948003000401e80410eee000c0148065061e0c2c029818b2a5e222412386710d920142029c03d00820c2c014824f0002000c15284cb00a31dec3bb82e12b4e49c438f404180161ea43e78661005200f4000824f0fea0a942e8804125ee18ac31f82bb1f250106000800b005200f412787ef0576029a01ec0290006019410b803d0082094c005810f0076027c09e8afb031642049db873d00564b440d9820502a20742020c03d0052000c0328217000209ec020805300a2027ca9793b90cc6062c84096770e7a068c444824704ce1e1433886c727ce54cc11d886d03ee116c31581e103260eea038c01300863762029c04104f600f4001802900020444028c9750e26062c0d583828083002c01ec0290006019401e824d04a60534028860b021e0da201ec0410e9a1f7c014800300ca0004082824b07720ed497e82470f0a19c433d867d0d6a1b24363805326ce54bc28693b90cc61c7c2bb828f1c8e04c4038803d0d7e07e4aa3809d02f2120c752403d8fbe1d3409883b507721ee4043805f26aa2db401e8e8d0906026c88e837d20d5026e17a9369182d00f601e84831a4232ec68c8ce518ee16ec59e403d9d963a6c7598ea71d9e1a5c01e408782762b44ac1847f046901c633188e703e2551c35f805f844609f2029c0290006010408283b525fa04543c24051ad460d82020c02900060194020824d04a6053402887a90f7e0da2028c041021e000a020c029000601940008041076a091c338867b0d8e1ea471a80cb0e31010613380290006010403287ef0f5200c43e782470fea181c495838f089e54ba020c7a90f9e000415280c31c6900e60c59081011d000e014800304a2014c01c8f9100e24d9c000403980a6000c0148253049a00e40208071013a1f3c1134041800200a401c800300a2014c41c805f04a6053415282170dd608dc92e804106821fd414681890c0e3e6438a872f013a05e413e847f1e5e462c16c911880a70144001802904a6093401c8001090a1dd402980ef1f22062c39e818326ce040404b8087223643cc1658f3080d702dc8f881cd277d014e0148003049a094c01c85ce80a3002c00080290072000c028825300be05343d4886b0f9e4bdc3df80711f321b9c1a0828c80a3094c12685cf0015013e338809a800700e401482170002000c127806b1072013c0a5874d06161dec7c880ef031602d433081a326ce1bcc7f287e700a651e410686f309b2014426087b11a3d052e005804f80d600a4001824f00020a94162804e82772b84565884f15c9013e001804f00021dec014824f099601ac04e814f26ce285c379878109820142027c0290006093c00082a500d620e410b87a900c219ec027406b800600043bb806b001502d67998ecb01fe463a035c0010dca00a40018777049e0a94027c2bb0e31000e0009367000601c47c8800126ce000c03880390052013c33087cf25ee551c7cc81a30c761b9c190806b0f0a143413c8267076a0974228814b03e6116c2ea860b1c8e19aa035c15b1569013e0009367000601c404e4003800200e4001800b0eea04ec077400380521b14000936700721f7c0cd874d0eea04ec12e80b503764dec66f8267076a091c027806b2cf2285c52c84c100062b2c1779466816b02d488e42798d560b0438f4237854a49745ea4227a6022f541b442238b2605e2106c6a9008e289c113871e833700e400087a9048a056e167813a825727dc57e40dd81e634a204dc67b0e3d014e278851301360146028918a807300e418780c3046d014679782e521e100e601480010072014c095878500a204a49b3826f04963242001c0031e2d014601c8053005204ac3c285830b02094c125874d01f6000414782b11c8e01c406e80508263462c84791870e123b1a095c05300720b8c082c00126f6099a079c2790aae151468b40dd918a2304916924101ba088c8c58f2f075e43c206ed097097a4162029c039184200a410b80010dca1dd4029824b04a604c49b380c104de0b3450a8e1d01e619d435486a70e224e4406e81790e7a02fc2db81d5039a208c40292210f6e0ed45b68b2b1eb245e464440f380021b940794051860a) (ReplayFast.packedGroup 6 0xb74427868b0d0e1a0433c89f308e611dc1de82dd10aa213c5028a8d13920ff423f81ad1fbe1ae223bc47305ba213c5028843109e11dc5128a9107c6284a23bc8551086213c1cc8a25152212e440283fb00b22a344e4965f2caa2992239c2dd1086213c2398477144916063228399029d11de16e884f140a160427d847705ba213c18a8a128b030b742bfc84f2c0111de16e884f108611cc51282dd109e210c239821b08ee0ff40008059083a0c2c0e98ff688ef5a2c16e44738432086c0de8a9085bb086410d8a831472280423984770afe27140de84fb1442283c18a84210002016420e89ed0b020b741b788d525490b764f6821904360c2c9ee90cf05ba3c4c16193df0279160610c821704360bd44d082071f9d15fe53f857f1442201410c821b036e0fe44248a7b13da51fc20d826f05de112c507847708e60164b2f965514c115fe53f884914f62d9c50787e5136215ac5e08a6889f71f6c10b821b089e05dc1ca44b9900a51fa23fc9b5144a11e61d283fd037511de2058a7e88e70e6450783a7074a29ec44589b0888f212c20840b7816e09ba208c411194510c633893da882357cc640430386ee274a11cc3fb097e329a078d691194215042c185810af64d0c6478c951932250423f891109f5005e00b9080803f082c0394017802e1a14344868d0cfe19dc4b6801713b208e200bc41101e20c0c00f8017134a30840678a7120f2030c51d89bf145e111c4ed8557275255ba208c01f002e29c452540f1803e005c5388a4b003e28ec181801f01e2005c4d28a7120f215ec32f847701862754a4b90d908b22834517948d0aae468c22089be8607005c5388ac114aa294a00fc01714e22b0400f8a1b14a5007e0788017134a29c483c8ac10cbe11dc00f830313722734a4b80c304124364217845928f640ca181c01f134a10c4421865b01e2005c7e3872314e241e42bd865f08ee26cc4e3949721b2030c1818a110b6611645358a5b02ca207c2c8847f0be6265c8d1886909720244769401f95ee007a181c7fb1501007e00b89a51842033c5389079150a2734061842f2ade297c6ae89db0aae56b200bc0f1002e11e400f85a30822183430f809908e616a45298a3b00ee15fc9a0857306061ac45428c8d134a1ddc30c457f8b5218342398a3b0822187c529860100ee168c00b801f013203c432f84770d121a3423c867714b618bc3128a850f9e597c80f88051072551c51180cf11ce3a3c23f8a6b14061afc1d281f90afe271a317c4731501189623988371475186617a84311d12239c75a45a9934611ce23985a90c92168c00f84110c3e1834344868d0cfe19dc53e901f0a8220e4aa380cf0e02107c4738aad25ba24fc4a58d5d110255bc42789bf1456599ca2389a5048e279a2d4c9a908221864312860d0bfa187c2d186890d1a19dc5498a47141229742d4901f253a20e44a580cf110255e44d2462581e211e49a08a928c3f03c423b8f2a8c33210c523460d8b4626dc2d18e4d135917d60a38ff08823276420845cf87fe000228dc51b22c5172623680008b6f419c83a83471ead16ce50887c715090c0e0788adb0ae60c0a2d5d0d3215e0b7478c45a99502157c52e45a38c1e11dc86c86770772125a2cdc037205a3f9c8308ffa8b3316645b88c2f086630aa2ccc599085e515a2cccb9508622e42070c20701c1051686c86530b2e19840db8805178a08240a240938412183404994e68b2b20140db866126be39cc1fb45938ca622a491a458b8362298a2c3c16326a1038605d80e08aeb0c541cd88d511c2245c46e836f078e172416f85250c42187a2b6ce7923f5106617684190a59159e6288ad0844715cc111445b88b6317c39e82d088b7159c5538bbd01aa116a2b3c0d10ab727bc39e8b068a9b33acaa28b9c85d7055ca5e42e585d6412c1728f0285d70bac16f8f048a870abc9a643ad875a44ac899875322690eb61d687630eb244da1d6c3ad225914b68d2875f0ed646ba20cc75b0ee246aa06ec41901b914ae14d8f04887310e47a2451b935e0a4c5f64517868a3ee2285c50b053a0a8c802450b9f6a0a847e244d1a8ea0ca403944cf99264b8c69344bd8f5a1f5a25dcb5301b62c5a06cc0d915ba2b845a58afc8237034462340d9823603646b7855b1b1105ce0638172896f2acc3688aee891b12345e244ab8fde1e5c21e44a989ce2e32253cd93177e2c246878b8518c112669c78ca51dc636b21b8c5c506560dc224bcdfd0fe90ea630583a886fb1f445ea422b8ce608ac1be448d82ae123c04491f0877f1ffc3e383be89132884511808e82b7034c0ad4487a4ea4b12241c5f70b5112068468343228d11ee7db83391f7111a6391939c88b71cf45d6443f99324d6c647443dacda47b43ec443986a23cea16cd30105b24bfa186c30d17dd109e06a8966883356fcae443ef8aa634da1d7c9e7243d0eb63a7912e87531f4496943a18bae1f549f143938c0e02b4afd865082e3211c5a340e98c0a2932042c57b01d217a40b8808481d303a46ed8f7887231f1c2219680871f20d46634383872629221bec713295508ee2af823a831b18240c64367861e473a184c5dd061108f6a93823c8327150c0c9404187460102080c3a10201036607d80d8836b018c0da428190120a021b0c62f11a50d7e3e68366815b1f3405643418a26391a190c549163d)))) (q (q (ReplayFast.packedGroup 6 0x15c3f785710e09038614780e088ef0a3c23b4515851e1452185c28f061509be1478594804f0a3c0134145851e05120b9c17304dd08ae115826e8e33437c137430d861a09ba027c28f009d1c5614792e484bb0a3c12e410f821e09ba043c28f010d01ae035826e8dbf0a3c36f46fd851e1bf21b3c28f06cd08be147822e85030a0413740b3816609ba18fc31f04dd1a1e343826e8e270a3c61341c1851e0702387c28f17911c261479476850b0a3c14246778cee09ba380c28f120d0b8e14782e286eb0a3c1ba423f851e08fa053c28f014d1ba6ab3826e8dcf0a3cb2546dd851e5882363c28f151519be14793888b830a3c337445d851e4fba20dc28f1c410fc6147935680930a3c02443eb851e2aa2116c28f04590d7614786dc85870a3c22e42c1851e0faa15ec28f23d50aee160826e845308a413742b5851e25ca159c2b304dd0ac6161826e855f0af413742ab855609ba145c2af04dd0a2615a826e84e70aec1374249856209ba063c0c704dd08ce387826e835f0a3c38e4123851e0a2a071c28f05110306389826e80eb0a3c1f8400d824609bc00680c115f900361248dc100161f3c006930116b100363738bb501f636fc091826f1a9210442058001083634143fe8a7314ee0e9462a8baf084611c447788f111e6235447088cf12ee224c3638cc102c60c548e683c706de0f2c2e087c90f8a09cc13882330c2e06bc0c3800d00ea1e8442c835d01c62062363c2491b82352436396668dcf03ec6df812304de3524208840b0002106c682800b16ce33049188b59175e11e236ac20b203110062008000883b102466841238daa35246df840d0002107472e800b27360f4414786e70dfa1c7462a81d903a61ba409192f916b25464379c24f14a11ba66a4841d1cba002c1478dbf081a00049cd83d10dce1c74aa589ae8dcf030c36a46d9840e26ea36acafd0f5210446a48dbf081a1074147954b18aa0f8c66081890d922ed20c4c429031110766a48d0507fe0a3c20e80008da7109445088ea8d931ea4b3f800a8d8f1b1c68283e31cb91b1e53a83fd000207140eb86c7175e081c17f8dbf0f52002c2b58e6d0fb60ed46d580310dd21b5c30f868c8d8f0ff462a8423074a29d423c8471176a23c4331817707e61b6c6de8dbf0f521f3c971888907b236ac37688010d7e1b5c36185b28d830f8c3d446b98806103c68646b5868e4432358c0090d620a4c1488e248d63394414b8e1e8d4b00dc7e2434f981200dc7e2834f22e9071e0ed81c68d3b4644848829f2235142e285902d1f760a7c7fd40e18dba1dfa00bc01701c1024e00b80928b27005c2c9469b802e5aaa2b6c0170ad9123600b848c82e7005c0b94699802e4f92243c017090d0e4e00b83928d2b005c6af406b802e01aa030c01700c109ae00b826a846f005c11b4079802e01e20dfc017037d1a3e00b93e68a1f005c287436b802e0daa346c0171c811a2600b8b7a8167005c059431f802e0c7a343c0171edd1a1600b95a48d03005c6f7467f802e37d233cc01724b90c1600b83048637005c18d408f802e023a33bc017126d19ae00b88728cd3005c34d449d802e1272333c0172b29023600b808c8cbf005cb1e465b802e4782328c01712e118be00b8be882a7005c0a94625802e4c8a0a8c01702a1187e00b88a88c33005c93a460d802e4942300c01723e117ce00b91fe8b67005c347402b802e00aa2d4c5a921460a5c88045a985460a6c82f45a3993e41aa031c0170bca177c0319267242e00aa06fc0df2b1e2e9221cc4390b460d3c60845a3a0460d6c7dc447b8b46263423d45a39e863d1419b8f3a887310e47a945498d4e4b3a064c0b9019211fe00b849d238111de32a804e88e74e9c1e789d28617005c78887190d0e1b9472042dd868e408a03ec68300fa546a15bc2b705ba45041a3917685bb0adc1a9833922c90ade7d78f8f06763e5a156d55b1dc5097e1a19012837b181ca4e9599099a1afa095c6410dea14cc2ee87f50f69032e0de80cb025615242a98d88825704ac0ded4c1037a15442aa8ae8837b530457385691afd032e6ce89f70abe3602013c2e3047d008e7b982991ec1005610d821905ba11cc4fd8a450c9200544d58023137a01641c184fb037a0ab4505840513c616ec1cd8315000228d420e80270432085c10d82b726f1009e4d58a0b02c6085410b8207039e26749c18a29251e28b4185855f29e20982011c473002a26ac16e8477148227ec01180270c0e008c1c180cb1432076425c40cb84be2912011c15f148a032c4648a350c0e01641c180231432097e5b396a31415008e3e786610c0e1a1c01181b71f32201425c873d0a66106c27780c31551032e10b821b072e0e6c50595212d45005623f847308ee29043078a4513f60b7434580150cf2097c1de840500020e0c20e92970f9e032c3dc8bd529a1097e02c825f08e611dc52082dd143247241c1425f80b211fc23984771482183c52282dd0d1619e412f88b902ae1ee441a92971491097e2398a3108fe11dc5208d470d0e008c10b86810436097c981830f1492479c4f1953715421d2c396893084bf11cc23b8a41042a085c12f447f88e611dc1dc8a4084bf0ee412f447788e60b744238a4488e70b74239884f0d161a1c340867908ee09bc17789f288ef11cc16e884f0d161a1c34086790182269c17a89f288e7) (q (ReplayFast.packedGroup 6 0xbbc0c48b0100c6021c94580e51052194c0ec83a081cb12643da830f224d021e03180d71b8e1b9c00688532516370a031c0e501ae316417783fb008206245808dc70cc20f140db839907a2039c07680631b5e194c303808718123d9401b86f280c703b407380d701ca316417783fb008206245808dc70dce19841cc842b00c62d748e992910839018e62c83c5002a587497c83b90bbe05b40b4815503ba147ca9e815100c6368427480db035e1bf479440ed81ae371c0738c5905de0fec02086e70732597c07640e781ca035c62c82ef07f601040c48b01078a371c1cc842b01ce03b6b2a8da081cf370c1f98041002a1cf42bd8f99181a179c31484ed0a7a039c0768daf2b3a2d74a9e91c281db00540a983a081cb035c62c82ef07f601040c48b011b8e1b9c215865d039e0824442841d1fbe2d746d088ef11e618746ae88932ade474c0678daf01ca370c1f986030e7a127c4af40e5802a181c91a87af0f5a189497b40d798b21f1c020839902ca10ac1fd82ef034a3f7c47786231aba23544c793652b2d018600a865b0789010603080411652039498182108083018463f8367087e035c1e2817b00c203b42ca8c6918fe01045c180e507f62014b2f8c1f2042325a06bc061194e05ec076859518d231fc0208b8301ca0fec0d58c7123fa1ff40dd889b042209e4176897701ae322c9db8a4f192e1e5c0a5956d1925052e3fe806100822e0c63f83fb0c9e171c40c8abf0df22fba06bc17b00c203b42ca8041170631fc1fd81ab18e247f444e8893113e24740dd82ed0e9a057c9398abf27ae031464b8c9312f62a6c06b940e81db01840208b8318fe08441f18c71078a47f444d86db01ca0184b5296a31e1a322c303879719361f6418e8c9281cb0184b44404180c231fc00a83fb19622ca42238abf0832039464b80eb01da307c17a869b18d216540b1842908e223bc47988d5112649cc645814b194a0eec3e0892108be01041b9814300de08c418989d300561c742bb84d9009a098a38ec06118fe052c5f18ca4829701840728c9718fe32c45948447157e1a6c2ca8c6902c60fec60f82f5085211c4479889324e6322c653843f02961b764b1863b2cbd1a6e030821100c231fc65380e5192e052c2b7c73d111114663ef90e485ab0ef41e240e580c2329c0308c7f01ca052e426841081cb018463f843f01ca59fcb4740e580c231fc2238abf01ca0bd460f40e580c231c428c82d5087e329c3fe83c518d231fc2108cb11652058c2ca8419019e111c55f83fb029611c464588ef11e223cc48b86db12ee224c2b78ca5149e1e5c7a5869b193617dc32681870b4a2064037847d0df21364566877f0a82127c072469b888e106430587cf0b2e25449dc456f80c25a1a16ac0612d121f4c0308c7f19622ca42238abf076a0f6460f8ca905ea0b54b50441980c2106463481772c6e113c1084419887e1a6c030856f18e231fc6588b290832111c55f83fb183e0bd40a58c8b1dba325c06a8f4b0d77074c779469b878a15be0308c7f194e20dc7418ca888e73e9463f41b9840e06e434d4447840e10fc4dd86dc83272a6c0c98919101e471a21fc061042110660308c7f06cf3e94208423987c630542528c6480c310fc20c806106ce2af411c8c850356211c643884b0dce320c9cd841125ee597c20f8723162631ea21fc23900c232144238c872cfe320a1b3c061190a321c11c806103563214373844708e610644238c832cbe0f8c9aa8c7b182a319439180db0da220742a58c770c1629348fc83668623154c2b2843e8473018411c82b98ade320a11cc061190a321c030823926062c8211cc061182a0c4411c94f71aba24fc0308c85078a192442592dd0822150435d8c7b0e7a1df415c87848d77154c2a58545157a31dc3988c7886230f140818310888f0184af64311847201841e28c85088e018464287fd0c9232c45908abd07f630541888c7704da293c3cb8f4b276e31ec2a980d525ba24fc4a0891712ee206437c877f0f0e1c8c2be939d18f10c460308cb1157a0c440308c8508320ed464383d99112060c1ec92d70e7a1aea188c061190a19244a9893f122e15945908c6502c64e0c1cb8f4b182a09b438c82c50e461cf49a28c7a847331bc030c84f0e3a308c11c8419165a1c7c63a81ad078a057c38d83fb1ba2215c20880610da60bb417a8ac327ae326418888cd192a323c398cf850c4d018642b84111ba21f3c00a839717aa3d2c0188c8f119a326439e80610efd1c7e38d823908320fec0d582ef1ba2215c1f18805082231b4b2f839f2caa326238ec71b260637422dec84f184512fe0e98bdc847312fc38d8dd10b7a59fc4278cb118da308c6508b2d078a10a41cf823902062b0a11cc84f05ea08e42af831d192912fe38d8dd10b7a215c208967f109e0fec227920d158622241ec8c23194231d439e82f508463f2c64c8ebf0aa64b5c1cb84be8e37215477e45bd90aa3bf46e880150f9e181cafa967f0dae0f14af787ad203e3d2c158877e8adf211c642449382b2124a296c79728a62e0220ccb7f0ade2e1a0b0c69302c109de3558276838316f45a041a7834e07021d6c3ad08321d9429647058cf21afa34bc6971ab111ce10381d9002a1a6c23986dd878a040a108c211194d16565b78c7e810b081c04245718dba59da147c00d16c22d0a02bc0972602) (ReplayFast.packedGroup 6 0x21c0878dc30ffa07140eb80e7035a10940f1804107f62d6c10591fd037615ac07d800b109a226c44f82ed1b5a238c48e8597079a09c4a0782cb27ae367c0a5864109c2149424f84a101d21ec20a5c0870316078c105804116b6043c00580e707f606ec1768c5727ae367c2b58dad039e075c0d68801018a4f8c6c5860504fe35c2087c2d5010d039e0318cd900820e945ad8397010e06b421283bd03c60fec62b846f078a02346e1800b0ffa3d2c073810f04122bfc99980d11136238c1e5831306722f5c773817d27be03d2087d27f2aed039e0e781572aed02363cb94530931021e04680e707c6062c043923101cf039c0769303010d03b60318cdc81cf018c07383b119b5039e031884f01af2154670408d81ae021c98180e7011a215468740e7909e023206bc08d01ae213c68940d790860236684808d106e342a046c063196a021c98190e51a0d021e0318041010e023459c8cb502be342442493cb1a0e2f0467f408d909e2154043806303c6010459d8cb71a1e0744b518f0d0c0e1e5c4938d00810f018c04680d710aa213c0438cdd01cb2f040c5408787c600140438ce081af023403180d707c6336c00280870761035e0318cdd03162f04046c04101ca035c1f1808d086620dc397818b16ba249c3cb8f0c81cb018c4218855109e215c07280e71982018c0208cdd166a561c67088052cbe474c6148ccf2ba6223a073c0631086213c072885500820f8c5b283a525021e5c7868dce81cb33541f18dba81af018c0208b3119a6057c9e58cda811b01045af8db102be4f2c6e340878ca606dc07681aa80c7039c07280d7011a2154043806303560d8c0f18041109e343c59d87cf0bfa5644315863b004a340432291d3028e582c44888930f2e1b6c4a18a4f0b4e4b7423e95510a82043a012c0150f9e1b5c01240e781ae023442a808700c606ac42793031a1d039606b808d00c606ac71940d7810e018c0d5804102ca10ac1b181e307f60c540d692111136227447188d9079647343fc87bd2b210236020839902ca0fec072808d16ce1b4c58082f518b1023604680e50082035c073800d02962d9c5ae414b81ca01041cc83fb16ce06ec08bc2f718b10236072804116ce0232073c0630b1e03940d68041062a035c04381ab08560d8c0f183fb0f9e56443fc83cb11ca4f5c44a91fd0976586a072c0630356010468480d716720e640b288c919fe2124683808706c6078c07287cf03561b5c228848881af021c03181ab01ae342442493031a0d035e0208b67008202349818086811b472c6e1408780c606ac020839907f6021c1df8843106e3422043c063035601040438d0b16ce371a043c063035601041cc816508560fec4278d13062a1b4c5f5889b113a238c46c83c706de0b1c6314063810e035c3e7930100c5021e03180410732035c043842b03c608241b1845907724062031c3fb00820e64031884301ae021c215836301ce17f4046884f10ae167c3228cd723a6051cb058621111e22444498797122e1b6c47985a719a20bbc08b8dcd14da030c02f41178dce4bdc39189ff2cbe293c626851d1885039e06b806300820e641fd80e70dce213c42b92f7051e1cf458d902116a9039e0318843171d02361e280d700c601041cc801507f6210c427885701ce02346e686e70f9e4a2c97b83cf107a408436b8da30c4a1eb43ca408d81ae018c4278843078a021c215836303c606dc32980ed08b2023463140ed8c0e005433086e725ee57bc39c861e81cf018c42b884f01ae01041cc83fb0e5e1b9c97b8c53204219b206bc0d700c621548de40d787f6018c42a80410732213c06b8f9105de59546d240d780161b9c04383fb0856010439e857b104e179c4af80cf2b2e35744778cd105da1e12043c3fb00c62154020842b010e10747ef88ef11ea185c6ae89472b2e039c06b88570312254c0768c5d019e312c76e8c4081db078c0318041010e10ac20e88ef1aba565c07386e710ae4bdc427845a81af035c073c06310862f34073806308560104043841d11de23d44a383fb1fbe185c421961512a6045c0768e5c822f213c6d440ed9eea05e2073c06308560104043841d11de3574acb88f5128e23cc44983fb1fbe185c42180e71fba06240768b1c81cf018c2158041010e10744778d5d2b2e23d44a388f311260fec7ef861703c6035c42b818901ce0a3c076c5fd25ba03fc8db40e78dce3e44b2f884f05a1035e373806308560104043841d11de3574acb80d7109e03bc3a6855b25ed035e4be8062810f018c427957e80c7039c373808701ae018c215804107f62134006965f01da3574477905519a103b6acb811b096d039e043806300820fec41b8b0305f6062462d4087810e039c031842b06c6078c22c883718b6023617781d3061e3ff2043c0e7011a035c1e281b7002a198437387cf25164d54b2f83d10e6a1ce404381df018602c437786f50ca257bca0086af061e2f72043c0d700c60f140db842b008200540eb81cf022e052c076804107f62c5c0438b52829701041fd8c4f010e365a08bc6070c3e48d2076c7a3124d039e03180e5909a0032046c0d7002a0ee404640d780c62124a2f8063078a0104424839908560fec426800d18ae0bbc0c4841d2caa045c4778d9f1aba1cf4acb8f99019e436a043c2ef1109018e06b804108560fec6e38c590dce))) (q (ReplayFast.packedGroup 6 0x7ac61144ad8b061e120f5c4e30a8a10bc06d831903d6184c2e595e4894f11ac00043ed90060fb207bc7d101ed1266339807c855b167c156422b9e9608aa247cf4b0e310e863e783a082b7153c0ad4071808a01c2244c8550a3111e69fd8c6a88df00cc34b40578772015a013c0270561117e103856c88b713ec33f42e385c60ac2140c23305010bae32982ea888f1704158437586ea0ac211fc23f056110fe10d878f0b6509463a38250806b075401a406b818e01aa03cc0790d1d10ce06d842d975655ba20ecb7715e62a9406d8ab68013002420e82930536395a20ece51052a398217dc2fb251d0b4607d841d05a11096206840f190510764f79482883301b401541498292106482b82a321d5106614b829b21110a7e14f8e1f1c520a84712429f853e0a741518e56853f398414f8e5085331e6c0048e610532389207ec92320023bec07e8e9082230bd40884371a002401427b8ffe809301248964327902e0dc419385c480930a8c83740118cde004410980490d5e01f407143618f0e0d843bf441399de33ac2738b9086a3149c37743378b8a16d40e7833708260cdc2e285b5039e3f2219bc5c50b6a073c1a883372029104e19d8fb687f30f141ef851e8633357449f889f123a0c642df8bc687e7403c7de83431e910fbe182877e87db19848fa92f6879b1d249f543cb87721fc2066c17701990f264278d68878f18647cc41918776064413043bf9ed60d0c85a43bd877a0efc1c7ccc5071e32fa1dfc435088633ca1dec42919b903b60768eec842308447e041e98b6e07a47bb83451f0507a61a18d6083a307a40e840ab836258dc2f680ab2a3e1834361868e81bf037c2cc40b5816a523c7a943998aea23ba1b7c5d1032e1fb21b3c28f162a2a5a1a4c5591a350cd6020820b08710c36811851720150bee05c815285ef19145a38d210ac60b520cdc04107f61e8c326819a85ab4b7492f8586857f1e3caf8427f8cc652a213cc3cf08a9067e2e985e5033d09c600a8619104e0b1498b42638be60fe2113d06f221a0d0c7bf42119e9a0d0c80841e983d242741a3907a83d30d6c1a1915483a33e247af83451f4d07160e290a120fa0d1c7b041c5838a457c1a18faa834b06946a641c5868a0d6c7c541bb8c6e57dc1fc41a5808233ac5a08cbf0b7634fa0c4c0c10cc606c400a8597091e199c299849d0f1a4c5c1d4867682fb05f45698561001905f62af855d15a905ee0aa83ef15a905b632c933882ab055469a855515a505562b48551159d052e00694ef1a5504c60128412822f2ea40128d3481db3b941a18ef481d30afc6fb8de906863812073caa3004a2b4a031d03d006e039c0318255076a03b41e28041021e0f7c07481cb03be005481e92230d8e19cc33d86830a661a243dc8df71bd20d6c70c410f9bf637ac1a18e0681db0f5c3874063a07a00dc0738063207a45843f740e781ce03a61e883ec81cf028c0ef903d050a0af4414818a81af4c2c1dd4087804a10b2040d0531eaa0d1c8264063a07a010401b847b07ae0fb2012c02510aa020404381ad084a0ef402083fb078a039c0318c6116c60e9470d80e880c7021c1de83c501ae018c076810f0e7a045c7a5877e822f597c400873d2a8e1f6c00a80c10cee0b14256837f0d95043e03196a501ce02040128087035a0104087847916362d544668b4c821f018c78682ed010e0ef41e280d700c6043c3f58117055e099a08bc6070bb21f6c08b892b0261045e3f582ed078a040c113410fad46018a076c0e7004a215c03180d70fb6020404381ad084a010400a828f107a0e942b592531b6a050c3039235076a5a94afd86d70f5a35dc3468625119a368a073c0632462021c1de83c5004a215404081e318c2002c08180ef05ea03447a580e701ea1aea073c31d1eea0d2425340d7810e018c040804101ae062c3e980e726022d92073c56b178236ea06bc8430049018e0128063066a078c04383bd08a2020401281ad084a018c00a80ed078a30a406b9547011e1c8c39e80c1199e23345898ccb061a2b1a046c35322e902064278025810e0104012800d010211e442681168103009400680e71c71009604383bd078a023401280e70082020423c8b5d021e2f045ab410f81ce01040438479106e2d7c58b81ad084a0fec2c8864d021e11c42d08e1b11de033c25d8a9921164c7a087c64d00821e8c2cf808d004a021c3e980e7084a0e5c5ea937f0996043c49285a5063a0f22087c64d0b222c5c0d68d5d263e4ccc0f484e1153256ac25d408181ce021c020810f029615ac6e9808701ce0104087814b0ad62d743fe82ed035a0ef458b82f515324f5c5a980812ada2d3a0a5c2ed004a039c0468087035a10941de83fb16ae36bc8fe87fd0e5e226c44f88e30db6247462783cd05ea0b2c56893d72d4a365c6b6897b2ada133a087c08d0c0e5a8c012c0e7011a021c1de806303c60104598856b19a600140128cdc81cf02341dc808d0c1e4abc0769231011b02344248c590082021c212808d1092043c1fd81ad074e386c0818b00811b021c1fd80e7011a2d6c0dd814b05de315a0a5c087011a2d6c07383fb0376315c17a80e9820603ba046c01500c633640a593fd01d2039c04687b52ab9052e0738087035a10941fd8aff1c36315a074c0e7010e06b421283fb18ae03a41048e1b15fd03a662b818b0cc2) (q (ReplayFast.packedGroup 6 0xa76150829d213d15aeafd85b28acf0c643684159a3c620a43728618801f194c00781590a551236a2990d9091a58aa295c1e1274a1802188c0450e2909b6136852b05360a8c83142978f3a0c4415182971d59156e23080008137026c6ad45598826101c2aacba31aae139c6a644a98952338229ed05105464332206c3ff081a289229bc0850a6b1024276453182921dec8b49085052e43a2295c79904d9149e68488431a2508d611a948a8a4b15942a9817926c209d2291cf870aca571a28fc6e7105514761e783c48a3319d4a7c414d9a8a33c40a68ba28a2f1d843ab8c0089f733a46788955196513b620795bc89d320b47cc845089c309543fa44db89b637c41aa8e2289b70cfc19e8dec899f102c26744d589aa34842028ce489ab102c1fe8cf4899f0ff459d44cb88f212ee37886e518d512de168840b154112ae2558b0a80b7016c01544ab8956210c79f44ab90360fa2234c1d300c510ae35794dc83672b442b381b31a811066ac08ad92cca354a092c4190b2e049418e9534874733141d18b468833084c0924337816e00aa12bc2590fe904962ed85d1024a095c26d41258bb6174426d83370bb6174426a812508320854022859d016e54740154419abae10ac2674337842a16742e880452a3a1062186c3370619118e50a876d20e110be11e8668885b3d64042442b83a601ca100c663201a0fc40eb8200831306242cd4419817200aa200ce151bee0a8c705411b82362dd406a8ba885a30b444f78aa687b3177c2ed859d08310e7e2ea85d900d9061e0c38742857f3c2439482a3057d02be057839f05360a8c82e439fa1fe0a5c84f402380463ea2188ce9905363a7a15fc52b1e110ae67fa82971f9109b6881919d052e429212ed4d705360a8c83242398b5214d2110c40f010906e601080132351062628d8189053a0a4c9bd8fb283133f8414b937b1f69061e0c3829b052e426a0c3d05b054643f20c0c6a70a260afa042c189010a01041108c7f04da2c842fe823916fe06c412e87cf0572250c44981b918ee01dc1888c7b0e7a597c2b7882d0c5631940b1818703020e5c0a184cb03c207d46184311810a09b45908189037231dc12e82b91296220425d80d52d3906e612e82b9127e245c110808504722dfc1368b2118fe12ec0c486dd18f6154c06a81b90b96058c2918c650e4622220dcc085044208e45bf825d2cfe31bc63f8c850082000420388130976062436e8c7b01aa154c3e78bd5072e182c15c894311262504488893f122e19241368b210bfa061c037831d18f2138c0dc901b08fa4eb2162c397095508e60428c7f2bd202141368b210976062415c893f1aba53dc11c8c6e8573021463f8221190a19241368b210312254c96e8c770aa61b7463d426d84424c0c12ec08504d908860428c7f010a0ae20c4c085190a08845bf81890082005422f80c3196231fc0008c7d18f213a46434221810a31fc15c808518fe062400a822118f615ec03c95e88443021412e822118f1097606181888443021463f8c85190e1f3c0208001102a062400a84e30a8a088463e93fd1642138425d4221810a31fc64384ed031106e62a292cc8313021455e41118c164d82042c111010a5a4a088cdd1010b0444042968e822302146538041094e021408883e3031104469818085022206e40618c92837304440428015096e325c162822118d22e0c2158b29037210b43058c8a8373021400a8111096e325c27187cf058a06247cc872318d22e0c2158b29037210b4ab78c8b113e247473741b9810a005425b8c97019e06e4110c08504422e0a088c08502222afa110c0db0975044608884ba831301040c44111858a021417a8221100a597c07a8b8318d2082c64b81112caa10347a54221808214c422895470e7a03d436a8015011e08ac12e840d08c60882162c085008259fc0c4c40118e10216427842f19620b141cf83bb00820214b3f83d904560c247a584bb072e00545618b2d18da0c440b181892d224b749c1893f191e245c52786dd0f72326433e80d5063a1a342348c94831332c459687cf002a0d7c80f92f70efe18ec18e93d12706323c74980b703110f661cf842f19620b141dd967f0082213c2e78c74874310341ff8c74873f0b141da871a858b213c217808507b232c4596808515860c441d08c7518da0e7c21084fb22e60b143bc91d1097513ee6588b2d010a2b0c25d82f5058a1c8c39e882519321f8c6478bd52d090b166588b2d0bfa0214561831109f64a749a18c95194221546578983058913ee0428ac309760bd46588b2d074231d4210839f0082252c47b847110aa0ffc11582c5195d0e86217967f0e3503c63ea91b3074102160208015085e117c04280c30b59021602080010b92213c2178207010a26ec63a8c9907fe15142c780f1200113b66588041000213a632584bb002a2c84642884719061f3c25b8c7b09c615142708b7f2cfe31bc203810289c3057c06d896f257e201463744bb8976307a267c6b126f6002225dc5bd182910be4278b87085e326425d968486230c442af8c9489771cf400a86dd26aa323c63a85f9096e2b0c03c8573192a2e146114079acbe18ec39e877d00f214da25bd65f0c761cf42bd95ab0efa01e60168078885f12dc64a8c23085e030c561442f885e036c2a982f51b72217443d810b1942323c037812e896f) (ReplayFast.packedGroup 6 0x7b40b684e3018a105a08bc00d1aa6192469b80592546005c0bb828f048a055400280d525ba10d42ba893e819b02ac0068d850f2e02ac006939b014e033429c884f00020f14098831d2546105c5b085812c0e38b42af920d160d033605580a725161e5c3fc87cf273633b46a982b700020f1418e8417019a2e7c980800d0c8a164414792e30336581c49284f3263d03366a9800d25460a3c97185bb0db635f44a0920d2c760912055c02d2516551c066884b10ae045c0d2879703662e8c9518b47015636140e286af08ba0cec18e84170aba581a0e2cd851096215c9518b470bfa1e5c02c88010c4a368c2a8886b0c8a18ac95981430b16091420c84268157033442b884b03662e8c0d2811700024e6c67880592516200431b862b2a8e1bb43e786610dae181c00b8625067621ac7e5824501560cc40bb8005062a10d426081f1138106ceaa3928b100201649cd80cd10ae212c678863f0c6e18ac39187cf0cc206b40d986d70c0e18944358da32b8610ec2a880db02ba20740f641b3819a36140d2802d038a06cc3b3876d0ad21dcc8999045024e09120e2c0cd1096215c6c281c51a420ee43df41c5834a03343e78563260206ce3cb885710962d1cb03833a834b4e6c0668857109633c4945863f0f9e05ec6c287ef149e1fb41cb8d210c1e158c5a381a5174606b40af935d086e0ed466241a58ac617643228e450406081c0679343048a250c4a5938300ee242c44085c30ede511a0bdc7cf1eb505663e78e450fd9045e9cd83c5019a215c4258cf100b24a2c4009547022e105c0e980c7016e040c23f82451746016439187cf10d62e1421d85f11626361469d86d70c49045e9cd956c819b4e6c2bc83c5063a161c2bc939b078a00b494588010ff21f3c08b80cd1eb6293c3f6838b0bb22c9c8fb962901b22db402081c50566056489886b51efd056615981b30081045e9cd802d24624a8c3c88005026233ac6a68b9d02f61f7421b9152819b161c3f584170af24e6c02080592516200431f86370c561f3caa38661019a09a4356860d0c4a1ee443586c32b8605741bd83bf02b2005c098854d022e33ac95d8b9c82b31fac122858901960be4b3c825704b6089a066c5870fd615e406681d9293503362c387eb0af24e6c1e2928b0ff218dc3e795470cc20e2c0818245019a2f941da8041034a1e4400282730602108412d831522150336020858d01b205640668177034a00148a8827282b305642f645878af24e6c1e2928b0ff21f3c3d285cd0fea0c741c581d31c890e2e098838b1a9a34fc3ee819a8af34e6c00084730a7211846a6453987fa09ca296c27304ef0ff405342739c6638ea016c277057609dc139802c898311846a68cf11b460c5421a80d51e411186202870a856f33b409fcd53080a029a016c277056e4a2c31d95470dda04fc18380c70e2e380c6b39629054a00b44c0860f0e8a14e49688261076a4bf215bc27725162004aa3801508c109de9cd928b0dce000429b928b2a8e1bb413b82b688c71c4404744618e7219da22ed54727361174000939b030e11841a9c4ed18de101c642433b990a212c63f43399432101c52242b7835e04fe3d4928b063a1b9c00087a9273604fc28680c3056e04dc23142b78d72029a150d0d70536446a149c2932b820adc89c4293ab820a841499104856f0a6c86e4225a08a40fc74a82251fb501ee03d82b6811b00dc0468c08841f083c19d8f530672405219dc33b06a63d0a23dc5430ce64812237c5f30d86275a234c2c71ddd10e67a4835b2071097e12f8f5083030f14020847b0872077c1eb858f28ea0604013406388de0104187806308d2097c8ba446f8082458412a8063056d11a610586a487d701040ec81d300c601521dfc1d90af2527210fc21f1a510d9e3058edf0dc506ce20c81b30f463eb40a38a9506cd05ee39f804082ab05ec0aa800c8693181c3618592837718e40dd43478f2e514c1df42dd9742211c5ce429582ae18249fe83ea852315741a4420fa0160b747a2407b85220a545ec405580aa01ec8b283431f5d01ee1ad83451f1d01568538f63068e41fa019c055098200cc237807b05e6083c437419f833e0964a39408d811a4122208c52f2b8506760e581df016e104209ec13d0339104618e956a87a7010415781d903a611ea186c04103b202d20e7c5b5039e0c321dfc52d004a36ca0b8cb4502e22d021c5cb41004a2c3219ac10306690dd62ee81a68523161c6cd4159882a58da053c085082100f63678855210d008e0118159004607142cc838b100a19849cd878707a6065c1948026804707142cc838b007a4d549cd80a707a2456c0118343052100f62cc838b038a005401e83bf06ea029c3868711078d0efe14883430b36008a148c469213d05667ca83e3038a0eec11380150f6a3e449fe82f101dd00f640d874d0b320e2c0e28f9502b2096c01e859b049e0a441df459b802a0f44962808f0bae14643da4291a1c6456c83980a722b9056683e88050b320e2c0e28015044e1e1c14883750e2205641e890e28b3316647c5835520f9166619f833d1ec10efe1df90508b2b19142f882d5168d163e1e283d7097d161e2c383530672443a2c3cf8306763dda223c2e3088d047608e88e68adf075c05a41a787a20f5c1ee81a688d30764234456d802a1eb43d78705096216ca024c69d0092))))) (q (q (q (ReplayFast.packedGroup 6 0x20a459792a30e7a1cd433a85d70bd60cbc1a380cb08c6077c05e40cb80224fc4031c1d3034100760088063019612fc00e40cb803a0f1400b87cf0cc20dbc0658133004d032e3e7801d002e1b9c97b836f036e19843f6813303be1bd439091bb2cbe1bba00ec2b100c6072c0e980e7161e031c05b8015093a0dac0ec81df063a040c0d587cf019a198407483670196007434c89d31a220982073c1d903a6072c05b80c7020606ac00b80e901ce1142065c3ed00c6005c330801b008213bc3208801104604d43bf858901960842073c01b002e1f3c330801500820e041bb8141061a00ac3f585ed00ce12bc07380ec80c7043c0318f4a81cf2a84168884f0236039a031c10f0036005c37392f70eee0334008818114660f14b3f830f041607640314181821e005c37392f70eee04ac1e2410f802e40f409b810f078a1c04095c3cf07d5043e00d903d002e19842238a3303a602b60088041006e1a940ec825e8103198400a832d11d219d433e86830f26197c05e401b80361fbc04082b10206002c0c58f4b0efe121418e81d303b2599c9fc91ef0669006e04081030102006c15880ad021e002c3da8f4b0c124364329878704ce1464284823c815b020400d82b100161ed47a5878704ce0da426981d909bd02ae2b0855f0019006e040903d290e072c0ef801b0c6a18dc095401b8102031c08181ab019a02ac251801b2a3e1efc5e740ab839607640ef831d002a527405687af2c560df42d983ed00b9006e04082b10396077c09580b7063a031c08181ab019a005425183d309de587c90181730fa6006c76f809906c202ac1c2826082d7004425f4081810207640e98180810302040e981d900220d3c02040818102002c3d482a5061502061e28015061e1dec3bb816b0d4e0b5c2f981cf0316521c050818b019a069c0cb81b7002a010401382e3010219549428393046e1cbc0bc807703a23b0c92a8f9483a3010403b85230a9e15941d294db1b41073e353866105c609c20b5c777078a1fbc0c591e3079e073c020402982d600a2040c2e30d4e0202046c1d903a6023202dc03b013e016a040d3cd01024b3a098c0ab0015006609882d280230a2c1e280110031043e0ab80cd0f69004600886c7078a0f7c1ee810f0a66128c2a1410f878a0f5c02081d903a6043a0e4c041019a1cbc0a381a7969205666718b8e82ab19142f882d481c30b0c3bf40d78a020d42040c015015a181c2b5401981021fbc06b83b50031035e23d81aa81030f5c06b804101020384107408183ba020410e83df07a2055206bc081043a0f7c1e880d703ba05560c5866106ea4b1206bc08104b203841e8818b07c6035c96240e1810208741ef83d10316198496285dd03ae069a040d041003300640ac40558de2121a01cc0150072002a00cc3d1273607b40d583d707be4c3c066801500820064184809d01020fc410086f10cf216cc3f68f5b1cee4e1c32a847703a2015413e84290e060552040c3d103560f5c1ef930f01561fbc00c86c706124e6c0f6804101c20a0c375877f049e02042f1828507f215ba040c3d1273602740d586c707ae01043f68f5b0ba6182c1fc822f03a2020424a805f06da0ba48ab40e18fde005433c85b301c61fb407b8e77049e11dc0704019839219cc33883d1273607b40d580cd07be0f741eb80410d8e027407180190152091c0f89387064a3d6a0f8c1d101020db417382e91e45072634886730ce21e2c1e880ab03564e6c0e487790e261d2a0e4c3d10356106c1ae80ab0e9a4e6c0f680cd0fbe0f5c02081d911ae07440f480810e5e119c1b68b49028e3e3424d8ee882b306ac1e8818b0586147a072c195077501761588597002a1ea40c5835f0c0e194c0d5805d0fda235c2f18f4b03921e1c3bf91f5060a202c4c1853323760d4202ec7a91e96062c3d782b10f5206ac0728453013a0ef402e81590efd07162f081c482b3194c303801503b2072c0e98159060a0f0a02ec2b10f5200540c5835f0c0e17942f58f4b0efe017415781d903960984362859283db33741c7405d8356194c3038597002a262402e86010c3e47d439d880b03390716361861e80a3014422a8f488367175c98a40a7814e06b619d885708e506961698cc08337103c2048d5282f710242078d4482a702dc0a9852a82db107c9628b2a81d303a402041598bc20d22040c08102b20d6c1a190b682b33db41a28f6682ab356c2228ba2822f10e47de40cda60207641dc81d317e902ae00b87a8805b34ec6978d4d1396348200bd28b1002005c055801527360f14020802d207a074c0ec8103055e031c05b831d08fe4fe43df860b2d462db459583f28157551c00b802d01564e6c0668f4b099503369cd82150456023a055c001002e4e6c29b4017815600349cd801702f636140668ced1aa6045c1548791000a029c18a92a30f46455421b8b9e822f02ac0668d53273633b4006801702f6361414787ef014e0ed42dd8004819b02ac9cd80cd0262045a066c0ab2736033408bc52d0001033600b81d302b1005e02c80ab001a4a2c400863f0ff218dc31595470e461f3c9cd8661019a1b5c30387a50c4a570c053839710d6045c1398539109e108c0008da302624a8c00b817716c2091420c800501aa0e64238411782ba029c0068ced1aa60adc69b864900020f1408b8b9f035a10ec58980db15aa) (ReplayFast.packedGroup 6 0x9b411c86b70fc20f046ab8959094e156c20488a7111a14c40c386a3049e0424172404b8006096c0a4823908d61f9c6ab404380060004012881101fe223415f8109030e156c11c87e11aad0106051807480732a841688849083900de55d8d72804b000c12e401980321e1c01287ee8067255465d40258006021400c877d244a02bc0008409081e00943058d4d15b21594690402580060214000840f08121fb43e7825b1a9a14941f440198006009404280150ef200643f6928d2bde17742f180330a12195405c85010ae61acc03a867904da1bdc00085f3081e100c6168d130e5a33ea019c0030fda1f3404287d300e23cf43c591a92a2e06e438a80a509920afc29f8001085a103c0e6920905a10066012878b0ef2182c00c80b9013e029437d40198c0e182cabe86b30ba6174400c80030c5a070c03a888c8033000c30585d70ba6174401287ef010a3cf43c587790a8200cc4138e71235206e42c28043085a00dc91186c70032372c9448166806f000c307860700021024207853507ea0ddc39781ed0b2a3532019c003010a000420484ed004a1fbc00a87790be6093c07b40258006038463540238006142a00ec0030001006e001888c80330ddc1f083330d06048a008c07503aa142a001c0030f520094011801d0036458410980030022074c1e286c900161b04066886b234e001400c82f3135d008e001801b05621aac011400380364dec00140298a960b52013d0bb222a0b1c876400380060096157801a8007000c00e801103a601cc013801d004a1dfc3c380b10af6045401483bb20820f12014c01b240a19d433986710496011412c9161002a3cf43c5806d063604d400b874a804f07640ef81cb03a6000c00d92050ce600941258045003a1e1c12c8015033e533c1d99293004e02c42bd81150c5e4dcca65831b07b60b02013c1d3003a00440394003804a006c125825909e2074c00d8213003a004401b89af208a000c81f8fdb044a0bc40194025804a006c8b0804a804b007400d91610022010433086e703b201ec90281cb0f0e1dfc339873d03be0f141f183cf037639c49b940238616002a00ec01b26f6006c1598255002201048b0808c803700940118103002212fc01180bb03be030c0ec801d00360c1c0c58027005215243f580510b065662014c01d0046062c0ef810303a607649108038804f074c186801d0046030c0c583070206145405d81df03b2006c01395f90fd617845269598804b008c00e830f0f51008e01180cd03a6076400e804100b60ac40d587a9034e013c0e581df063a02dc074802500ba0d8439795a9028e37ac320402580460334014805b003a0ac4027831d04fa069c0d581d303b2006c1cb804107f6235c031872f062600942fb81470c96045c7a88f4111a2203c23380648053016c02780b7018e06ac0e9801508fe00a400e801b04c20dfc229404f803a013c02dc3c500fa016c01181d30052007400881b70f520284040808700e61954286851300c203d407e408783a6005433191c10bb217ac3f680c9004d020600e87a9036e01f402d802303a6006c0088015049e0ed43bb8081238217642f485eb1e7a0dec365940104c5020600e809d03a600440408fe91faa0b7c81b4081813a07b4043809b0882512203ec05b03a6007400d801102d6093c04e8037206a3f6c16d8bec80b7008c0e9801b00fa016c0408a330159020600d83b502560074229405b8036008c02d851d003a0ed41b281d303b201041e283d508b2198c1948027016901f60e9801102d614740318197078a06dc1ea84d080c7074c186405b8bba0dba027cf4b0f5100a60ec801d0316006c01480cd0f2e01bc00e83970082013c18e805d034e09f4397814725523842027c01b04b6074c0088bdd009e006c12d81cb03be074c0148011002a1a9c2838513078a1264af8867d28ea1942027c01b04b6077c01487eb003a005402d86a7047e145402787a9085e01f202dc01b04b605aa028c30723e608fa014c01d0316074c00e801b0082033446b805b035600a40d3872f028e0ed4028405b8036096c0e9802311ae00e600e801103922ffc79d40298356006c01c81b100b607fc0fd8f3d0051016e00e801500b6114c9d34039802a05dc0d8920903fa0c0c02d4025803a006c1bb82788047062c00ec01d004600947a5800a804b076400880230562007400d80390356077c0e981cb018e0c7405b800b004a018c3ed96671f2202041bb8379105220b475f873d17f22a84044cef308d23bc2040c023003a006c1588039035600440ef81d30396031c18e80b700c63e4400a81730fb6002c3308141005609040748395075e208c39e819c80c7002c00a83bb01025334015808927f100960118039003a03bc00580b7063a031c0e581d303be06ac00d80150082009401e8b0f093a0eec04094c31f22534417a87b503d100e608180238dce0074330801b002a0f140db83e30776008c14a87b4804700741e2800b1f22006c1f183bb0dce07640088015008200e41e7844d249a0d1c03188270e7a1ce405e93f103d21a043ba82f105de008c0778bfd012603ca05ec77707d5018e00d801d078a0f8c1dd81d90bae17ac031801b003a0f141f183bb00720f3c7c881d9008207a40e982f1238603ba01cc01b003a0f141f183bb001606dc37381d90cc2004400a851f0072)) (q (ReplayFast.packedGroup 6 0x34ec059c741014e027e96e8943112617f416a89051b0a050c2c940458106015c3d4800b01b2380c3e78131003a204c4258045089a21ac7cc8b9d014e047c03ec40f0205011602b80b3003900d6024801c80071ea400580d91c061f3c00e800325ee3e6440087f52d462db400280a70a72015c1d6846109c233c4091831522b1000e06c87a900161f3c001803504961fd201ac00b0f521f3c06c800300fa00d4087804480fb093c3fa40038f52002c06c8e030f9e007400190cd102604d485884e103ee14f403e90511d4642ac34f94130dc222bc18b87070ec2432a001c7a90262208c00580d91c061f3c3308059000601f4057806d1fd607dc04181490272027c4368e1306ce0eaa09cd0431f823a447f681391df505261058109018e02dc0ea81c303e60f6428784110c8101f601a86f1244a0112024c539014d01163d4800b01b2380c0988049010601f422681030416400201ac7a900160364701801d01be0a7402b886b02060be412240038f5204c4411800b01b2380c3e7866100b2138404186a1008a0524001814b10d5000e0ea912d1caa000c94480352376040c297850f041505263d4800b01b2380c0a4414b8f52002c06c8e03058e04d487f4149a086400409ac0df0ed2015a03fc6f100fe481c32982fc81b31ea420b813507c60014053800b0c0e182c30785ef003a03647df840b027e051c48288910db605d46b9885703dd04fe5b08b5c826b029c00586070c16007429c82b708c2135413d800f1a99036600586070c16183c2f780d900ad047e122820b01a20be48219005023e3bfa059c4610359020e3d4800b0f9e04d42e640578f52002c3e784170262015c0418823016633b41f1844d10d633045cf8165029102ce09f801c810700743d4800b0f9e020a02bc7a900161f3c00e805701073e6415b4057803a105c3d481311046020c0be8057056d020e3d481311046003420b800b0106015c2ab88651a39020e15b801c80af00746a98813082e00343238131083e11345cf8057051e4b7449f89411aba24445ef862109f9015e20b800b25ee30dc1f18cc1026211345cf8057048a052c02c801d0c1e0ee4b0e808302d2029c0cd80b280af0034005883f0bf217f468e8057051d052e1f18cc1186e1d045cf800d00160164330814b048a082c9e981b70c1e35040ab859282970074005805907c633043a08d53102620443e78661036e082416985970c0e194c3c48e030c3e46b20a4cd3702964d62007c43d06b22f42000c00b00021fac0a48d85026a0074005835f0f5e053c2cb87cf0cc20054329800f081214e418e88051f3206dc0a6400f802a003c329800b0f5e0d7c2cb801d02a60d4c05b812b009e18940b58da2809f1f3c330804f0d1905ae6a98653028a165c00587cf0262107c43581670362071428741678bfa2e8c0af872a82a7354c0a285fd00161f3c098841f13763e641f1886b17461894ac3872b1b45053e2cb87cf0cc20054207840b10960adc0db8653063a20147cc814d87da18949b9414980160ee400086450f2e0e5c0a2859f0262107c00e814f000a112cb338539056e11840a64145851e212c5b08b46826b0ee40054133830a120a000c00100161f3c3f6860f0bde3d6c5278131014e01d41bb8005014e007409981a5033600341478fbf063a040c3228add05a904ce00e80d908123efc4268857063a040c5808b5d1ae622c46c640d984f6036442589551681036617b8d4c8003002c52787cf1eb648fc9bd824b00020a2418e81030556105c2c680d910d60dc47ec82c71fd9000e00182a08257000c0a9400f8006003a094c0030ab5048e00185168237000c265411780060a7a08ac0030859043e00184ba81ff000c24640fd800614aa07bc003094d03ce001840081db000c14c40e980060a5a073c003064d038e0018238815f000c05740e18006061a024c0030091037e00185c8819b000c25c40cb800609ba064c0030b4502f600181448177000c22f40b580060baa058c003045502b600189dc8143000cb3b409b80063552049c003297902360018e0c810f000c7274081800638aa03ec00308f101ee001939280eb000c9b4407380064d7a038c0031f7501b60018c6a80d3000c7a3406580060782031c0032061018600183f680bb221c77b405b80060622028c00300a212047cd405180a23d7c19f907a80a30d549cc404f896217b403486ca8097000c63584cb01464faa021c777104d00960018570803f1dd4a1085848033000c2ad80de8013000c02282b50ce6062405180e28003000c00087a90012201400c4009801600243d487cf0049002600180010012006602183528013000c3d4800b2cfe012c0048c6b0f9e209c90283cb0ce200640db8251003d012e00587a90f9e209c00c81368087000c00083ff04e5009616188268033000c0058019024e0c8c44640198006030c20b87a90262002c4118661000231ac0048293102200640948121039a4a2401a94e90a5e54d426b80251f7e11b4166829b054213dc86a402580061bfc6a9829127b10066001851a8023000c00c8c6b01460a7c71580108033000c01292250032012c734818b0006028c15e86c700861c22025c003004a028c15e86c70e12489400c818b2872010e0d186df038e0f842164025800600643a68f9101de0004012881100960a5c02180af0ef2) (q (ReplayFast.packedGroup 6 0x76c01a800904aa000418780108047002432a802302260c42011c0230012195400d81132a2e076c1168047026e126400840238012195432981af0a2a4dec15380852bf200740ed896902f60ae41ab95d88013016c004802280b74d9c02d408d8bf2191c921407fa03a45cc0848f26809f013c690808d1a4620d403f408d80fe01e468f88471a41020e45e8b11012603ac0a8404f82f201fc00e8001009e020cb3f87b08107215442780831086215c046404f80fe21544218857109e000400e804f0106023613b8cf6810700146bc404f80fe213c0bc8ba700fe21544278001100a35e462192f72cbe1f3c391804f17ce07ac57280c31ac501fe03f87b11a3501fe0bc8079800a000203ac0c7066d013e6b283c91a2d00ce37c84fe805b1e4c3c68114803f3e0c2a48f76802f069c13e85b90e5d001600287cf0fda5a8c00b8661003e1ce439e802d2cfe201496281b7006601840279415036a02a4a0c80f904c2019c21585ec809f19843e78005002e4c0cb51801f0e721cf4016967f010a1fb49628033036e201403095490416007425b8ef5067a1a847764033836e00549b88593006500b600f873d0e6a1ce400287cf2d460054330802d0162023c184860d08a2040c02781f90bda1b8c20a404f8362031c05b831d26e607541b5401f800a1f3c3f696a32606005c00a866126aa551c97b81a30efe1e14228880110065004afc85b3009e00b405d863b0c560c7409588e703e60ea400f405987c600b2019c3e112561524036402d8a6e007200bc017000a5a8a014c21f0abe0b3a00bc7cf010a3d2c187801d08120d4c2078ad92cfe20147cc8d4d174605b4b2f8723162634ea002c005010a00cc0168017000a182c3078607010a00a439180551b1a35cc5ae8daf08ca3682014c017000a02149aa8028805b005c00280852cbe2014014c01d081655c200bc0050c16181c2ea8085002e597c9a088050051005e00b967f000a182c3038085005200140198084802f00143058607010a005c402802d00670074204831c805b0214014c01d08160ff40148d00802f00143038085002e00b4693801d0816314c5d981eb1b3100b600b8607010a00740bd831c802f00143078085002e00742058409018a082c07a82d101be3d2c7794017a5ee1c8c002860b0c1e17bc042801707c60074014c4d508160ff40078cf8802f007420580170052358c6218d6903d62e9a014c645001e2d440148d82802f333c66689cb19950016305860f0c0e17bc3e78085000a0f8cb3f88052cbe00b400e81c1002e346469080331679005e00b880500b234cc6198e4b173501660078059063a2cfa02cc7a312aa581c2a58cbc802f2d1c6a680171a8900b600288052cbe0f8c305860f0c0e17bc042801d02f6103c5a38d211a9a005e69d8cc50c8a00a2002c00506a60072002c31d02060014303805909461fac03a802d0ef24bdc400801680eb03043ba827080b30054305860f0baa1f3c04287ef1e9600b40608f852a661dd4119808f0c1a09ac31d801f04962f0c4738074805b182c18e93f8802f181c05887b8800b040c3038f4b010a17542f7860f0c16005c002801500f20374016844f154203d41058efa805b182c04285d50bde183c00b8005002a01e400e87850e4600b420284fb166d001620f801d09aa102c1fe84cf000a3404684864517a233e49a080c519f62b246dc855317260b542278cb680af33a42028d4480ab102c00e4049824e0232022c31d1b1900de3ef803708160ff4022403789e2102c02483a700aa35cc01b8b5d08da057c27a80d118b1015620588550093370c5b18d790c8e0e9423a404589e252fc6d78dc31ae60ab409484890fb2316466d892501a23574b1f400d89e2078c273820b1af252fc0078db6801703ec6d0846d01a603d478d400588160ff46808147099d0006005800d0f521f3c000801d014e1024276840f0d923e646a68ba3000a124409b82c300b500d604d80a6801b0c74000400581860002001ce87089a015405040018016105c00080ab048a000c002805710ca0a42002c0a7003a10240814003814e03643d4800b0f9e19840988059003a000c29c88051f3238dc21887ed036e1ee4a6e8653038a1afc03f838700c1000e000841700ae53bc2a34001810600043d48131003a000c22680488007000c01a80008007105c06c8001008a00344268bb9027e21ac002889d113e224c48e94e11b42000c7df91d3014d00163d483e3000a21ac20b80d900160004022800d109a2ee409f86d1094a368412280a700063efc09688651ae5000e3d4800b0f9e165c3298789000501163d4800b0f9e1984098841f00b2191c4278857028a0bfc96e815f127e35740f3946d035209cc1f1886b1f3200140f580b31b450006098841f082e020c0228d4d168e191c0878cf100020b245d14001814e011420b8d4d0c8e020c5a387a900160364330813100b2113c0d88005020a0004afd809e800304143d48131089e00140d880a7082e01146a6864701062d1c06c8661001601640008003040e544404f4105814e01140878cf10f5204c42278005062a020c0828d4d00ae002c06c8e0325ee18ec400832d023e0004001811d040e37fa08fd1410ea2450a087c417008a35343238083168e015c06c87a900161f3c3308131083e01641f1844d10d63e640db800502ce) (ReplayFast.packedGroup 6 0x4ff486c8043002607b441f804904f9004e32983b702de49fcb4a84b30319003e00581a70e5e062c307809d25fe4c04b5187970bd607b49598143260e270c02193d3040a00365dd879e801717e425a8017003a000401b801f00ee010c005872f001a030c13e400d801e0212005c0010316181c32980bb2d460214002879f08b207b400689050286526491a800b2b324924009922b00a100de2fc80170cae02740c58001111e224c6ae898f1286199404693430c2e1854308864904fa1cbc2cb860713065a8c249800503da356c0b191bf08861f1c1c8879f125e207c13a86630176127c39185730cd62edc0df92f0803f17e401b872f003e1cbc9a18943096a062c13e805f058a27c201bc18b0002181cb518085236e07b200fc09d2686252c44080c3063a010c178810c802f15fc1c14011816e031c24e86630022182c74983a90fda10fc0354011839a069c027834100ee527400b400d88824e2c61e400b80220312003c0a501ad001600e8001010a10247a5801f01be04a407b800b2226001c00e8001010a102c2048015007600140c58cdd08b202740fa81f3040e081478a804302b203540b18037108636a418e828104fa00343239383009d00de0ac8043003a10240c58087081603dc06f80011b420c74140800d009e01dc00b8eb10c0e194c4c480990ada1fba006c577046e1e1a002c03b01be04a407b800b2226001c00e8001010a102c2048015000a11347c8803d001a00dc9db8da101b63c540818876806f007400080850816001400a800700763e4406f812901ee002c889844d007a00346e18409008a013c2058409006e010c104831f16ba10cc6d0400d8816102442a84911b2607ac6d293b7063e003201dc01d000202141fe840b1a1221544218d0f000a344a00fc01d000202141fe840b003e149c00f8001010a062c3e980df025203dc005911308922eec02d803b0dae48c43f7872f2cba056202dc01f01be04a407b800b222611245dd8001010a062c3e987d7097a1e5c39789272602069a01dcbc10f723c3200fc01d000202141fe840b000a00ea005c01d000202141fe840b003e0014005803b87c61224687400b8002007c0028661000e00740428409002a0eec0cc818f04120814021800b0b2e514ca7c85192636546c3c6865f063a02fa005c001000a001c00e808508121ed418e803d003a102c000800b10aa16bc2548d93107e3182005c40b1b8636346d782ad006e4edc005401f800e07340c583b9007601c400f824b003a00040428409045242cc003812901be0054184806d0cc60aec02d406d8812040c105405b813a00040d8831d03aa02dc24e836103620c7410387870efe0c1432082ab00b616ac9ef83670b09016e473845307ca11bc1cf806a803f0ee4000803b00e2001c00e8085081204a407b80df04c2056466e816300b601ec040801f28de1dfc3c3806d016e198c06b8da709b60f9a00fc00104c20ee4042801d002a08cc34380c10612031c08180b70086082c24e8663011639f47ab807706ae0cf4027801f23f2218a045c01d06aa051c064872f0fd615b49e24081a0da0d547be407b88a63444028405b803a190c329872f028e020495a403b80e2001c0008085002a03940ca825900de007420480df0002048401d820b0386075418e80b70cc612740ac827d00f61a1c0de872f00b6051c040c3571ead01ee33183610efe1e1c036811b023249841f383e109b501c61da818a80b7384445d85f4800f001c00e8001010a102c204874d025203dc06f8f4b00b501a67f48fb306ee0cf47f1405b86c63fe47fe837706fe3fdc7e6833d1f6a0aac9bd825920063f848028e890dc21a4c3668bdb0e0d001e00e8001010a102c204874d01ee037c02d8f4b1ff2096412590031f9a001c1dd82ab26f63f8480287870dc21a4c383896512b6058425a89092779018e000801500820062003c0df003a000404284091e96016c07b8ff904963f3480186bd08161d343ef82ab26f63f8480286e10d26001c383405b803a0004042840901be3d2c02acfb506ae0d5419e90091e824dc47fb400980120192023c3530a6a0e82021c05b0086011c02a8abe808f011c02dc0ef00f20fa2024c0110639011e4278043895601e407740418ca6055c304931101f900d667889fd187500b67a58786803300143da40118426144c00d80110c7e18f431986390c5a09fc02081b708ae0064070401b8036004400e81b70055006e01680110c7e006c354870d0c32010a00dc0350022070c109801a806b004431986390c5a0102016c5090a261e1a015c40d0671004606182130a260044356802b0a1200d42d8802c806b144c008802b0d5a1e343dc402b8a26141428480470a221bd401a85db0b3a165c02d80ed00920864051801100562fcc04584dc809300d4024805b8b2e049491f40498a26045c09380f2806b144c2828511250a190410980810092084c042866301ea00742048aa11bce0a8c6f0402d805a18c432a94dd002a1ecc3dc8607251e1e1c01a83050ef900d602780b9045e038c05784c303ee03a2011c65303b64dec053807b0a92008c031807106b601a2011c0231f920d6479d402386ae0d547a940098caa194c3148009004600d437c81af0eee1dec042853b003a1024207817b1a9a34bc9b68d3a806b0024329803509464584911801a806b)))) (q (q (ReplayFast.packedGroup 6 0x3e4422087c1003e010c252889d11b20dcc18981b700c201cc44d86db0cc2007402a8085067e49f469f8597297e194c7ba8de280ab002c01783e3001e0eea028c00f000a352a017c005005e003c005801d0002011c02883bb0162116a028c01d008e0004005800f005e01440428d4d1aae291400f8009049a081445e80b5063a018c0588057002e0154102831d016a22f452280b7018e22d402c8b1101060544315930c80b334ec9dc84c500ce52b402740558e7a1a1457188e880a3003c022404b801e0b745d14049801e00040428005008a355c5d18cc5239633c2022c0050002021400e840519d600f64238cee805f002c00e8001005e114400a8047007500be000802f016e3d2c01e403f801e00740008085000a00fa01ec00b079a003c7c8801f003a00040428005007a00fe20984050aa900f600a803906fe00ee058808e80730ebc39e80f50072022201bc00f02e100be023801c803f00140078001001600bc0618017003a0f8c0098f91241a007c01185450c8e021401b8847080a33ba01bccf1174625bc1d98b46805f040c00e802f008d00ce67784071aad00c64248d9e805f0014000800b001e1b640098f91003e008c0068cc317421b4406180db0632005a006c00f00161b64000801d001a004c0118f91108e17ec6628ba301861f040b2844101b6005c015804f0d2a2d1c18c956e8057128445140239a76211c69c401f800200746a682210205004e18793d6801300240058013003a0f8c02381028027003c0098008802f2ff400b8d8d1092362a00bc8551fdd004e04883ba802307544028e8714ce1134adb40098022094c12c825b001e00740008085077603940c88097002614d40db80088027002c0098001063a1ba401193f88027013c0028001010a0054021800f0016007418e804117fa4fe46d9803300ad0046129825904b6003c005801d00020f8c1d9804b1f22016400a80850182092405b808f08b654dc20f820b002201a4165808880233bcc780873d0071003e03c800a801b03340158102801700140068013003a002c6a68813031600440f687d3001e010c0009231034e0444027801700ee1fbc3fa8607005e08d48dc93191db63b643bd801f1d6d00be0058d4d003a00c4000400d802207b40c583b5031600440f687d317aa00bc494887f001e01bc0058d4d001a010c00e8001046a00c6110831c801b000400881ed001635340078043013a007400f810b019e0344006928719d61014042402f8316000400881ed2d46181c39787d32602069c0058d4d25c6021200fc18b000200440f696a30c0e1cbc3e99301034e17bc027801d00163534408800f00860274178831d04fa46e43ec8929125a243443384c70b9604ec0424017831600441da81ec802700440f6818b076a02740078043001634d406a8d4f031600440f687d317aa013c2918e17123e22040099301034e01dc083831c8027062c00881ed0fa62f54027827d00262f043974011800200740088f4b001600141108d4c8023002c002801d000202146a6840519d606dc207880d1a9e0d8c0078043150602740c58017072e0ee40d381630022007c017888f121e00c401d8037028600f49b1804e807b00740058d4d101a353c0078043013a0004a82812f1a6a00a413e80d50e5a26541c840378002021400e800b000a3534329840f102a003c021818b29320c7423e924904fa555ca828d348063194c303859707720e5c4c4817f0286526491a831d00ca40ec3f480b704161334287402f88861f1c95e40118316005c1dc81a702c60e5c000809d001600146a78443003a35344088815010a0d8c01b80110e5e17dc9718147124a04cc46a806f0e4e572a008c363001600146a7809d0886005c0c583b9006e000400e80851a9a1014675840f1022204c54186070ca60d7c01d8989002200bc33b87af227100460008085003a002c0028d4d0316181c2cb840519d606dc2078813150619c433d87d1251a00c402a801d0002021400580051a9a103c7c28397001e010c541818b0022082a01dc18b0002007400580051a9a181c00b83b9034e058c1cb809d1a9e110c406800f0086098411895cb11b623641c48993072234d49b09273009d00de0c583b90002002c002801d010a35342028ceb036e103c4098a83045242cc184801f0c0e0d7c01787d1251a4dec018c6530c0e1dfc89281c508b202dc287402f836e17cc33b8e590efe1e1c0038532803f002c00281c0802f062c000800b000a00740428d4d080a33ac0db840f06c62a0c2478031002e181c329835f0fea19dc1f74017801600141b1818b092e183c0e04013801602746a68d4f1a6a1cb40c9400f8002021400e800b000a01f46a6400b83160004005804f001e0c3c5f784ad0b061b9404a802e801f001402180010316002c027860b010a004c9b0899100de5a940f6804904fa191c2af800f07364b1a009c18b0016013c13a80132d4a07b2009c09d0086035400080850316002c027860b002e004c397801f034e0e6c0b1803704fa04bc2be848b007e0bea01bc0430aa6191cb1d8503127e2504037891712220c8200fc09d01aa002c02780b52ae6003413e83190949004e021855300020214005804f03160554007c2d9034d002e00585570aca09f40618042801717e425a8017013a062c000800b034e003c00280b5001a) (q (ReplayFast.packedGroup 5 0x1d43068ddd1df60e140a0954f000e071a00ac0050032007c081831d0006003c00b80430abe012c7c880d10012002c330801d000200540428049100a06dc010810106960d3407f92b30f75008677b901d00a603d42948532803300140078f9100160004014802b0042009c33a867d0d161a0c40087d5249a197c413800900164b5c0d8800f0cc200040428045003233c46ab8cc51a7602eca5c8315073a3c7402140278012002c01092d70002007c015848f000a003c0048001010a01143d98cf11aae331418a913e8043002c0008009003e00ac016844f005200140078f91010a011468888e90656587c1968d57198a008407394e90d060e741468db3004d00b610d803a80573a1c74180ad25921b6439e8ae326e900a618e801f8016007400f8025008d007e00e800b000a003c7c880030002007c06180170026008c023800d8096036c001800f00160f8c00685671985007e00f80050096000c021800f1f220bc4068800b003a03d477984e70ab2079469c83e3002e0c642528cc2803f001402580030086003c7c882f101a2002c000873d276e013c2fc823b002e006e27285730172580a001c00f000600140228d4c8007001400d800b07c600040048a390096009424780028037003c00580011f220f8c40280090cc2007c017844102ca006c18780051a96004c3e0802d0da200ac39187390c36013c06180950c4e4e4439295cf04ca0134ad1838d2a46091a00dc005001e002c1f1801f005e3e4402184a5113624440688165003a205440981e3100a00246a5803101ea00b40ad804f00ba082c04b801b002e00a427192bf20ee13e2018c00f1a9628e400583e3003e00bc0008f910086129444e889311361b6c00e881103c61cf411184e9002e175c0188d3f00160f8c000873d09d21f542eb8805001219840db853309d601041e3820b017a123a020c653001e01049f18287006d00c64cf9565009e11f44c8402b801e002c0008f9101b6078c1f184e90e4a013c2ff802b0186005a017c3b1197d00b60188d34801300b4004801f800a3532004c005005a003c0058001005e3e441f18805003e010c00480511aae331406885fb107e005c1118d3b02b6154c02792eb0afa06ca016c00f003a00b44238425003e010c016884f00a2007440a800f001600040178f9107c6211c66184a51aba24fc4a9804f01a23d2c18e93b7002e0c6469c402d805a0014028c00b000200bc00f804b1d0e02b422692c90e7a3f2c9ba402d801600bc0288849003e010c004805500370f8c65f8001044634d40ad804f0afa136400d8f8500590156005802f100a0f8c0288849197e05941cb800f0002) (ReplayFast.packedGroup 4 0xe8c0b18013002e007c027857d00fe10d40088cf0803f49cc91394468027000c42a800f0002001c00c830f0086211c69d8f9101aa17ec00940158006215400780090002001c0068019061e010c4238d3b0aa6002c00d80371f220354b338cc507461f040b18e09203a148402780150afa005a00dc855040a02d445e87bb027a050cae692b28033000c423885500160034000873d111233142fd8007001e006410280370746006c00b934b0212083200dc1630002001c187804305da000c00586472706013c76e80cf04750066006800b00021cf4743888900062154423800f000e0c3c021801d0032005c3238015019e22f476e9209006e0e8c027815d27050066023831c802b000c2fd8001000e0c3c021801385da08ea006c0030bf62154423800f0002001c7c8830f00860024005855500960344006873d0036005c5c2883f2bba33c2006c30f01ea0172003c005001e3e44001800b0002007c00c804b000e139c006804301a2004c1f1831d1986005c41f84a50bf20c6402793b71a71004e0038019007d0036025800f1f22000c00580010186004c0118017001a036c18c9335007a00d2003c0050032012c00f800f1f22000c005866100020c7408180b7018e005c02180d10abe00541f183cd016200e410b82410486300c04781730c02))) (q (ReplayFast.packedGroup 2 0x114002400d8002002c39e8003000a213c004800f000e3e44187804305da00747a580331d0e478c111804b083e005c068896a800b002400780051aad002600380090016003400c80111d560b840c14011802a000c42a800f00120004003800d00320c3c02188471a76154c005801b006e3e4406a82ed198a) (q (ReplayFast.packedGroup 1 0x240068d390aa63e4406a800b07c6330c22084a527a62c4c18c87bb0e46005c2cb86531f320c7407880ca80230004003800b002200947a54011801e) (ReplayFast.packedGroup 0 0x1e00140228003000a213c008804b0002001c1878043001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37266 : (runProg 6 (evenMask 217) (s37266,get4 s37266 0) p37266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3143 109),(R Z7337 u16 16),(R u1 Z3 1)⟩,⟨Z775,(R (R Z4450 u90 90) u112 112),Z775,Z775⟩,⟨Z1523,(R Z5492 u126 126),Z1523,Z1523⟩,⟨(R u43 Z2251 43),(R Z6246 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z167 u20 20),Z3399,Z7442,(R Z167 u20 20)⟩,⟨Z1077,(R (R Z4704 u112 112) u126 126),Z1077,Z1077⟩,⟨Z1748,(R (R Z5613 u90 90) u96 96),Z1748,Z1748⟩,⟨(R u113 Z2514 113),Z6758,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z363,Z3637,(R Z7623 u116 116),Z363⟩,⟨Z1221,(R (R Z4896 u112 112) u126 126),Z1221,Z1221⟩,⟨(R u70 Z1973 70),(R Z5741 u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2753,(R Z7065 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R Z587 u16 16),Z3861,Z7773,(R Z587 u16 16)⟩,⟨Z1392,(R Z5241 u90 90),Z1392,Z1392⟩,⟨Z2091,Z5819,Z2091,Z2091⟩,⟨(R Z2889 u116 116),Z7234,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3250,(R Z7358 u16 16),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),(R Z4534 u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1573,(R (R Z5517 u87 87) u90 90),Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z6304,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3465,Z7477,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1110,(R Z4774 u96 96),Z1110,Z1110⟩,⟨(R u43 Z1789 43),(R (R Z5641 u90 90) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3691,Z7657,(R u70 Z390 70)⟩,⟨Z1278,(R (R Z4981 u90 90) u96 96),Z1278,Z1278⟩,⟨Z2020,(R (R Z5759 u96 96) u126 126),Z2020,Z2020⟩,⟨(R Z2786 u126 126),Z7120,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z614,(R Z4030 u112 112),Z7794,Z614⟩,⟨Z1420,(R Z5274 u96 96),Z1420,Z1420⟩,⟨Z2170,(R (R Z5845 u112 112) u126 126),Z2170,Z2170⟩,⟨Z2964,Z7261,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3273 64),(R Z7381 u16 16),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),(R Z4578 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1589,(R Z5556 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z6422,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3545,Z7533,(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1140 70),(R Z4835 u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1853,(R Z5668 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3759,Z7693,Z455⟩,⟨Z1314,(R (R Z5016 u96 96) u112 112),Z1314,Z1314⟩,⟨Z2049,(R Z5775 u96 96),Z2049,Z2049⟩,⟨Z2830,(R Z7176 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z664 109),Z4220,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,(R Z5312 u126 126),Z1468,Z1468⟩,⟨(R u43 Z2213 43),(R Z5865 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3009 43),(R Z7301 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,Z7419,(R u65 Z118 65)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z4654 u112 112),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u64 Z1629 64),(R (R Z5584 u87 87) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6586,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z328,Z3589,Z7579,Z328⟩,⟨Z1162,(R Z4871 u112 112),Z1162,Z1162⟩,⟨Z1890,(R Z5705 u126 126),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6871,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3810,(R Z7725 u116 116),(R u43 Z521 43)⟩,⟨Z1333,(R Z5052 u126 126),Z1333,Z1333⟩,⟨Z2065,Z5792,Z2065,Z2065⟩,⟨(R u64 Z2851 64),Z7196,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4376 u87 87),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1503,(R Z5459 u112 112),Z1503,Z1503⟩,⟨(R u107 Z2235 107),Z6112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3063 64),(R Z7320 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3151 109),(R Z7341 u16 16),(R u1 Z9 1)⟩,⟨(R u78 Z814 78),(R Z4468 u90 90),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1530,(R Z5500 u112 112),Z1530,Z1530⟩,⟨(R u107 Z2272 107),(R Z6253 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z176,Z3417,Z7449,Z176⟩,⟨(R Z1091 u87 87),(R Z4716 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1756,(R Z5619 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6767 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3652,Z7634,(R (R Z377 u6 6) u16 16)⟩,⟨(R u84 Z1239 84),(R Z4901 u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u70 Z1982 70),(R (R Z5745 u112 112) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2757,Z7078,Z2757,Z2757⟩⟩,⟨⟨(R Z591 u16 16),Z3875,Z7778,(R Z591 u16 16)⟩,⟨Z1400,Z5247,Z1400,Z1400⟩,⟨(R Z2099 u112 112),(R Z5828 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u49 Z2895 49),Z7240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3260 u128 128),(R Z7364 u16 16),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),(R Z4554 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1577,(R (R Z5530 u87 87) u126 126),Z1577,Z1577⟩,⟨(R u109 Z2315 109),Z6334,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3491,Z7492,(R u65 Z232 65)⟩,⟨Z1126,(R Z4803 u96 96),Z1126,Z1126⟩,⟨(R u107 Z1818 107),(R (R Z5646 u90 90) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6810,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3712,Z7669,(R u70 Z394 70)⟩,⟨Z1299,(R (R Z4986 u90 90) u112 112),Z1299,Z1299⟩,⟨Z2026,(R (R Z5763 u96 96) u112 112),Z2026,Z2026⟩,⟨Z2795,Z7133,Z2795,Z2795⟩⟩,⟨⟨Z618,(R Z4044 u126 126),(R Z7835 u116 116),Z618⟩,⟨Z1429,(R Z5293 u112 112),Z1429,Z1429⟩,⟨Z2178,(R Z5852 u126 126),Z2178,Z2178⟩,⟨Z2971,Z7279,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3277 64),(R Z7393 u16 16),(R u65 Z69 65)⟩,⟨(R u84 Z1016 84),(R Z4586 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1610,(R Z5568 u87 87),Z1610,Z1610⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3553,Z7537,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1150,(R Z4857 u126 126),Z1150,Z1150⟩,⟨Z1862,(R Z5675 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3763,Z7699,(R Z480 u14 14)⟩,⟨Z1318,(R Z5020 u96 96),Z1318,Z1318⟩,⟨Z2053,(R (R Z5779 u96 96) u112 112),Z2053,Z2053⟩,⟨(R Z2838 u87 87),(R Z7180 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4246 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1488,(R (R Z5426 u87 87) u112 112),Z1488,Z1488⟩,⟨(R u43 Z2222 43),(R Z5869 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3019 43),(R Z7305 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,Z7424,(R u65 Z128 65)⟩,⟨Z1042,(R Z4674 u112 112),Z1042,Z1042⟩,⟨Z1636,(R (R Z5593 u90 90) u112 112),Z1636,Z1636⟩,⟨(R u49 Z2491 49),Z6596,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z335,Z3601,Z7591,Z335⟩,⟨Z1166,(R Z4878 u112 112),Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R Z5711 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z7042,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3817,Z7735,(R u107 Z542 107)⟩,⟨Z1365,(R Z5212 u96 96),Z1365,Z1365⟩,⟨Z2069,(R Z5800 u126 126),Z2069,Z2069⟩,⟨(R u64 Z2855 64),Z7206,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4392 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(R Z5466 u96 96),Z1507,Z1507⟩,⟨(R u107 Z2239 107),(R Z6170 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3082,(R Z7324 u16 16),Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3171 64),(R Z7347 u16 16),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4496 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1540 u14 14),(R Z5506 u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2298 45),(R Z6264 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3433,Z7455,(R u84 Z184 84)⟩,⟨Z1096,(R Z4730 u126 126),Z1096,Z1096⟩,⟨Z1774,(R Z5626 u90 90),Z1774,Z1774⟩,⟨Z2522,(R Z6773 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u70 Z381 70),Z3672,Z7643,(R u70 Z381 70)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z4961 u112 112),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u70 Z1987 70),Z5751,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2772,Z7103,Z2772,Z2772⟩⟩,⟨⟨Z605,Z3881,Z7783,Z605⟩,⟨Z1410,(R Z5258 u96 96),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5833 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z7246,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3265 64),(R Z7368 u16 16),(R u1 Z38 1)⟩,⟨Z936,(R Z4562 u96 96),Z936,Z936⟩,⟨Z1581,(R (R Z5544 u87 87) u96 96),Z1581,Z1581⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3498,Z7506,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1131 70),(R (R Z4816 u87 87) u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1830 107),(R (R Z5652 u90 90) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z6819,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z404,Z3719,Z7676,Z404⟩,⟨(R Z1305 u90 90),(R Z4997 u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2035,(R Z5767 u96 96),Z2035,Z2035⟩,⟨Z2809,Z7139,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4102 u112 112),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1439 u20 20),Z5300,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2201,(R Z5856 u112 112),Z2201,Z2201⟩,⟨(R Z2993 u126 126),(R Z7293 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3281 64),Z7405,(R u1 Z89 1)⟩,⟨(R u84 Z1021 84),Z4600,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5573 u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 Z2360 109),Z6458,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z308,Z3569,Z7569,Z308⟩,⟨Z1154,(R Z4862 u96 96),Z1154,Z1154⟩,⟨Z1874,Z5692,Z1874,Z1874⟩,⟨Z2649,Z6854,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z486 78),Z3771,Z7706,(R u78 Z486 78)⟩,⟨Z1322,(R Z5034 u126 126),Z1322,Z1322⟩,⟨Z2057,(R Z5783 u96 96),Z2057,Z2057⟩,⟨(R u64 Z2842 64),(R Z7184 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4330 u96 96),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1494,(R Z5434 u90 90),Z1494,Z1494⟩,⟨(R u107 Z2226 107),Z5903,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),(R Z7310 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z146,Z3352,(R Z7429 u116 116),Z146⟩,⟨Z1056,Z4692,Z1056,Z1056⟩,⟨(R Z1646 u16 16),(R (R Z5603 u90 90) u112 112),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2506 113),Z6735,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z348,Z3615,Z7598,Z348⟩,⟨Z1204,Z4885,Z1204,Z1204⟩,⟨Z1943,(R (R Z5715 u96 96) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z7055 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3830,Z7739,(R u107 Z551 107)⟩,⟨Z1382,(R Z5224 u87 87),Z1382,Z1382⟩,⟨Z2076,(R Z5808 u112 112),Z2076,Z2076⟩,⟨Z2859,Z7217,Z2859,Z2859⟩⟩,⟨⟨Z755,(R Z4408 u87 87),Z755,Z755⟩,⟨Z1514,(R Z5470 u96 96),Z1514,Z1514⟩,⟨(R u43 Z2243 43),Z6190,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3101 u128 128),(R Z7328 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,(R Z7354 u16 16),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4514 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1545 u14 14),(R (R Z5513 u87 87) u90 90),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 Z2305 45),(R Z6286 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z189,Z3460,Z7459,Z189⟩,⟨Z1102,(R Z4746 u112 112),Z1102,Z1102⟩,⟨Z1780,(R (R Z5636 u90 90) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z6780,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3682,Z7653,Z386⟩,⟨Z1261,(R Z4975 u87 87),Z1261,Z1261⟩,⟨Z1996,(R Z5755 u96 96),Z1996,Z1996⟩,⟨(R Z2782 u126 126),Z7110,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z610,(R Z3994 u87 87),(R Z7788 u116 116),Z610⟩,⟨Z1414,(R Z5270 u96 96),Z1414,Z1414⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5841 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2953,Z7255,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3269 64),(R Z7375 u16 16),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),(R (R Z4570 u96 96) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1585,(R (R Z5548 u87 87) u96 96),Z1585,Z1585⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3517,Z7522,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1136,(R (R Z4824 u87 87) u126 126),Z1136,Z1136⟩,⟨Z1844,Z5662,Z1844,Z1844⟩,⟨(R u49 Z2577 49),Z6823,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,Z7683,(R u65 Z434 65)⟩,⟨Z1310,(R Z5007 u112 112),Z1310,Z1310⟩,⟨Z2044,(R Z5771 u96 96),Z2044,Z2044⟩,⟨Z2818,Z7143,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z657 109),Z4120,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1459 84),(R (R Z5305 u112 112) u126 126),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨Z2205,Z5861,Z2205,Z2205⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7297 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,Z7414,(R u1 Z100 1)⟩,⟨(R u84 Z1029 84),Z4624,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R Z5579 u87 87) u112 112) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6480,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z318,Z3575,(R Z7573 u116 116),Z318⟩,⟨Z1158,(R (R Z4866 u96 96) u126 126),Z1158,Z1158⟩,⟨(R Z1886 u116 116),(R Z5699 u112 112),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R Z2653 u20 20),Z6863,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u78 Z503 78),Z3794,(R Z7718 u116 116),(R u78 Z503 78)⟩,⟨Z1326,(R Z5047 u112 112),Z1326,Z1326⟩,⟨Z2061,(R Z5787 u96 96),Z2061,Z2061⟩,⟨Z2846,Z7191,Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4352 u112 112),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1498,(R Z5444 u96 96),Z1498,Z1498⟩,⟨(R u107 Z2230 107),Z6006,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R Z7314 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3382,Z7435,(R Z162 u20 20)⟩,⟨Z1065,(R Z4696 u112 112),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5609 u90 90) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6742,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3620,Z7602,(R Z352 u87 87)⟩,⟨Z1211,Z4891,Z1211,Z1211⟩,⟨Z1964,(R Z5730 u126 126),Z1964,Z1964⟩,⟨Z2734,(R Z7059 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z558 107),Z3848,Z7769,(R u107 Z558 107)⟩,⟨Z1388,(R (R Z5233 u87 87) u126 126),Z1388,Z1388⟩,⟨Z2082,(R Z5814 u126 126),Z2082,Z2082⟩,⟨Z2876,Z7228,Z2876,Z2876⟩⟩,⟨⟨Z767,(R Z4422 u90 90),Z767,Z767⟩,⟨Z1518,(R Z5479 u126 126),Z1518,Z1518⟩,⟨(R u43 Z2247 43),(R Z6235 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,(R Z7333 u16 16),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3145 109),(R (R Z7338 u16 16) u116 116),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4452 u90 90) u112 112),Z776,Z776⟩,⟨Z1524,(R Z5494 u112 112),Z1524,Z1524⟩,⟨(R u43 Z2252 43),(R Z6248 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z172,Z3401,Z7444,Z172⟩,⟨Z1088,(R Z4706 u112 112),Z1088,Z1088⟩,⟨Z1749,(R (R Z5614 u90 90) u96 96),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z372,Z3639,Z7627,Z372⟩,⟨(R Z1223 u20 20),(R Z4897 u112 112),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨Z2754,Z7068,Z2754,Z2754⟩⟩,⟨⟨(R Z588 u16 16),Z3866,Z7774,(R Z588 u16 16)⟩,⟨Z1395,(R (R Z5242 u90 90) u112 112),Z1395,Z1395⟩,⟨Z2094,(R Z5821 u126 126),Z2094,Z2094⟩,⟨(R Z2890 u128 128),Z7236,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3252,(R Z7360 u16 16),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R Z4536 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1574,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1574,Z1574⟩,⟨(R u45 Z2311 45),Z6306,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3467,(R Z7479 u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1113,(R Z4779 u112 112),Z1113,Z1113⟩,⟨(R u43 Z1804 43),(R (R Z5643 u90 90) u112 112),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3694,Z7658,(R u70 Z391 70)⟩,⟨Z1279,(R Z4982 u90 90),Z1279,Z1279⟩,⟨Z2021,(R Z5760 u96 96),Z2021,Z2021⟩,⟨Z2787,Z7125,Z2787,Z2787⟩⟩,⟨⟨Z615,(R Z4032 u112 112),Z7797,Z615⟩,⟨Z1423,(R (R Z5275 u96 96) u126 126),Z1423,Z1423⟩,⟨Z2175,(R Z5848 u126 126),Z2175,Z2175⟩,⟨Z2965,Z7262,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3274 64),(R Z7384 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z971 84),(R Z4580 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1590,(R (R Z5557 u87 87) u126 126),Z1590,Z1590⟩,⟨Z2329,Z6426,Z2329,Z2329⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3546,(R Z7534 u116 116),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1141 70),(R (R Z4836 u90 90) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1856,(R Z5669 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6842,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3760,Z7694,Z459⟩,⟨Z1315,(R Z5017 u96 96),Z1315,Z1315⟩,⟨Z2050,(R Z5776 u96 96),Z2050,Z2050⟩,⟨(R Z2835 u87 87),(R Z7177 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4224,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1471,(R (R Z5418 u87 87) u90 90),Z1471,Z1471⟩,⟨(R u43 Z2214 43),(R (R Z5866 u112 112) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),(R (R Z7302 u16 16) u116 116),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3324,Z7420,(R u65 Z125 65)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z4656 u112 112),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1630,(R (R Z5586 u87 87) u126 126),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6588,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z330,Z3591,Z7582,Z330⟩,⟨Z1163,Z4872,Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R Z5707 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6872,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3811,Z7727,(R u43 Z522 43)⟩,⟨Z1360,(R Z5054 u126 126),Z1360,Z1360⟩,⟨Z2066,(R Z5794 u126 126),Z2066,Z2066⟩,⟨Z2852,Z7198,Z2852,Z2852⟩⟩,⟨⟨Z724,(R (R Z4382 u87 87) u96 96),Z724,Z724⟩,⟨Z1504,(R Z5462 u126 126),Z1504,Z1504⟩,⟨(R u107 Z2236 107),Z6118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3065 64),(R Z7321 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3153 u126 126),(R Z7343 u16 16),(R u1 Z11 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4474 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1532,(R (R Z5501 u112 112) u126 126),Z1532,Z1532⟩,⟨(R u107 Z2276 107),(R Z6258 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u84 Z177 84),Z3418,Z7451,(R u84 Z177 84)⟩,⟨Z1093,Z4720,Z1093,Z1093⟩,⟨Z1768,(R (R Z5620 u90 90) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2519 113),(R Z6769 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3654,Z7635,(R Z378 u16 16)⟩,⟨(R u84 Z1240 84),(R Z4903 u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u70 Z1984 70),(R Z5746 u112 112),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2759,Z7086,Z2759,Z2759⟩⟩,⟨⟨Z597,Z3878,Z7779,Z597⟩,⟨Z1401,(R Z5248 u96 96),Z1401,Z1401⟩,⟨(R Z2100 u112 112),(R Z5829 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u49 Z2902 49),Z7242,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3261 u128 128),(R (R Z7365 u16 16) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),(R Z4556 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1578,(R (R Z5532 u87 87) u96 96),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6336,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3493,Z7495,(R u65 Z233 65)⟩,⟨(R u70 Z1127 70),(R Z4808 u112 112),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1819 107),(R Z5647 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3713,(R Z7673 u116 116),(R u70 Z395 70)⟩,⟨(R Z1301 u90 90),(R Z4988 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2029,(R Z5764 u96 96),Z2029,Z2029⟩,⟨Z2797,Z7134,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z631 45),(R Z4082 u96 96),Z7837,(R u45 Z631 45)⟩,⟨Z1432,Z5295,Z1432,Z1432⟩,⟨Z2195,(R Z5853 u112 112),Z2195,Z2195⟩,⟨Z2972,Z7281,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3278 64),Z7398,(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),(R Z4588 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1611,(R Z5569 u87 87),Z1611,Z1611⟩,⟨(R u45 Z2334 45),Z6438,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3555,(R Z7552 u116 116),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1151,(R Z4859 u96 96),Z1151,Z1151⟩,⟨Z1864,(R Z5678 u126 126),Z1864,Z1864⟩,⟨(R Z2626 u116 116),(R Z6851 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z481 u14 14),Z3764,Z7701,(R Z481 u14 14)⟩,⟨Z1319,(R Z5024 u112 112),Z1319,Z1319⟩,⟨Z2054,(R (R Z5780 u96 96) u112 112),Z2054,Z2054⟩,⟨(R Z2839 u87 87),(R Z7181 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4248 u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1489,(R (R Z5429 u87 87) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z5870,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3021,(R Z7307 u16 16),Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,Z7425,(R u65 Z130 65)⟩,⟨Z1044,(R Z4676 u112 112),Z1044,Z1044⟩,⟨(R u64 Z1638 64),(R Z5595 u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2495 49),(R Z6654 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z341,Z3602,Z7593,Z341⟩,⟨Z1167,Z4879,Z1167,Z1167⟩,⟨(R u109 Z1930 109),(R (R Z5712 u96 96) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7044,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3818,(R Z7736 u116 116),(R u107 Z545 107)⟩,⟨Z1367,(R Z5217 u112 112),Z1367,Z1367⟩,⟨Z2070,Z5801,Z2070,Z2070⟩,⟨Z2856,Z7209,Z2856,Z2856⟩⟩,⟨⟨(R Z749 u16 16),(R Z4394 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,(R Z5467 u96 96),Z1509,Z1509⟩,⟨(R u107 Z2240 107),(R Z6172 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3094,(R Z7325 u16 16),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3173 64),(R Z7349 u16 16),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4506 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1541,(R Z5508 u126 126),Z1541,Z1541⟩,⟨(R u45 Z2299 45),(R Z6270 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3434,(R Z7456 u116 116),Z185⟩,⟨Z1097,(R Z4732 u126 126),Z1097,Z1097⟩,⟨Z1775,(R (R Z5627 u90 90) u112 112),Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R (R Z6774 u16 16) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3674,Z7644,(R u70 Z382 70)⟩,⟨Z1254,(R Z4964 u126 126),Z1254,Z1254⟩,⟨(R u70 Z1988 70),(R Z5752 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2773,Z7107,Z2773,Z2773⟩⟩,⟨⟨Z607,Z3883,Z7784,Z607⟩,⟨Z1411,(R Z5266 u126 126),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5835 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),Z7248,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3266 64),(R Z7370 u16 16),(R u1 Z39 1)⟩,⟨Z953,(R Z4564 u96 96),Z953,Z953⟩,⟨Z1582,(R (R Z5545 u87 87) u96 96),Z1582,Z1582⟩,⟨(R u109 Z2321 109),Z6402,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3500,Z7513,(R u70 Z276 70)⟩,⟨Z1132,(R (R Z4821 u87 87) u112 112),Z1132,Z1132⟩,⟨Z1833,(R Z5653 u96 96),Z1833,Z1833⟩,⟨(R Z2574 u116 116),Z6820,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z406,Z3721,(R Z7678 u116 116),Z406⟩,⟨Z1306,Z4999,Z1306,Z1306⟩,⟨Z2038,(R Z5768 u96 96),Z2038,Z2038⟩,⟨Z2810,(R Z7140 u116 116),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4104 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u84 Z1447 84),(R Z5301 u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2202,Z5857,Z2202,Z2202⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7294 u16 16),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3282 64),Z7409,(R u1 Z90 1)⟩,⟨(R u84 Z1023 84),(R Z4604 u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5575 u87 87) u126 126),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6460,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z309,Z3570,Z7570,Z309⟩,⟨Z1155,(R (R Z4863 u96 96) u112 112),Z1155,Z1155⟩,⟨Z1876,(R Z5693 u112 112),Z1876,Z1876⟩,⟨(R Z2650 u20 20),Z6856,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z492 78),Z3773,Z7708,(R u78 Z492 78)⟩,⟨Z1323,(R Z5037 u112 112),Z1323,Z1323⟩,⟨Z2058,(R (R Z5784 u96 96) u126 126),Z2058,Z2058⟩,⟨Z2843,(R Z7186 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z4331 u96 96),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1495,(R (R Z5438 u90 90) u112 112),Z1495,Z1495⟩,⟨(R u107 Z2227 107),Z5978,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),(R Z7311 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z148,Z3353,Z7430,Z148⟩,⟨Z1057,(R Z4693 u112 112),Z1057,Z1057⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5604 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6736,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3616,Z7599,(R Z349 u87 87)⟩,⟨Z1205,Z4886,Z1205,Z1205⟩,⟨Z1946,(R Z5716 u96 96),Z1946,Z1946⟩,⟨(R u113 Z2725 113),(R Z7056 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3842,Z7742,(R u107 Z554 107)⟩,⟨Z1383,(R (R Z5225 u87 87) u96 96),Z1383,Z1383⟩,⟨Z2078,(R (R Z5809 u112 112) u126 126),Z2078,Z2078⟩,⟨(R u64 Z2860 64),Z7221,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z756,(R (R Z4414 u87 87) u126 126),Z756,Z756⟩,⟨Z1515,(R (R Z5471 u96 96) u126 126),Z1515,Z1515⟩,⟨(R u43 Z2244 43),Z6198,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3102 u116 116),(R Z7329 u16 16),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R Z7355 u16 16),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4516 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1553 78),(R (R Z5514 u87 87) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2306 45),Z6298,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z194,Z3462,Z7464,Z194⟩,⟨Z1104,Z4747,Z1104,Z1104⟩,⟨Z1781,(R (R Z5638 u90 90) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z6784,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z387,Z3683,Z7654,Z387⟩,⟨Z1270,(R (R Z4977 u87 87) u126 126),Z1270,Z1270⟩,⟨Z2006,(R (R Z5756 u96 96) u112 112),Z2006,Z2006⟩,⟨Z2783,Z7116,Z2783,Z2783⟩⟩,⟨⟨Z611,(R Z3996 u87 87),(R Z7789 u116 116),Z611⟩,⟨Z1416,(R Z5271 u96 96),Z1416,Z1416⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5842,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,Z7257,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3270 64),(R Z7377 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z959 u20 20),(R (R Z4572 u96 96) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1586,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3519,Z7529,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1137 70),(R Z4825 u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1849,(R Z5663 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z6826,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7688,(R u65 Z440 65)⟩,⟨Z1311,(R Z5010 u126 126),Z1311,Z1311⟩,⟨Z2046,(R (R Z5772 u96 96) u126 126),Z2046,Z2046⟩,⟨Z2819,(R Z7173 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z659 109),(R Z4200 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z5306 u112 112),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2206,(R Z5862 u126 126),Z2206,Z2206⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7298 u16 16),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,Z7415,(R u65 Z115 65)⟩,⟨(R u84 Z1032 84),(R Z4632 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1624 u87 87),(R (R Z5580 u87 87) u112 112),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6498,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z320,Z3578,Z7574,Z320⟩,⟨Z1159,(R Z4867 u96 96),Z1159,Z1159⟩,⟨(R Z1887 u116 116),(R (R Z5700 u112 112) u126 126),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R Z2654 u20 20),Z6865,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z509 u90 90),Z3795,Z7719,(R Z509 u90 90)⟩,⟨Z1327,(R Z5048 u112 112),Z1327,Z1327⟩,⟨Z2062,(R (R Z5788 u96 96) u126 126),Z2062,Z2062⟩,⟨Z2847,Z7192,Z2847,Z2847⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4362 u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1499,(R Z5449 u112 112),Z1499,Z1499⟩,⟨(R u107 Z2232 107),Z6008,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R Z7316 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3392,Z7436,(R Z164 u20 20)⟩,⟨Z1067,(R Z4698 u112 112),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5610 u90 90) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6748 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3632,Z7603,Z353⟩,⟨Z1215,(R Z4892 u126 126),Z1215,Z1215⟩,⟨(R Z1965 u6 6),(R Z5736 u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2748,(R Z7062 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z565,Z3849,Z7770,Z565⟩,⟨Z1389,(R Z5234 u87 87),Z1389,Z1389⟩,⟨Z2085,Z5815,Z2085,Z2085⟩,⟨Z2882,Z7229,Z2882,Z2882⟩⟩,⟨⟨Z772,(R (R Z4430 u90 90) u96 96),Z772,Z772⟩,⟨Z1519,(R Z5483 u112 112),Z1519,Z1519⟩,⟨(R u43 Z2248 43),(R Z6236 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3108 45),(R Z7334 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3147 109),(R Z7339 u16 16),(R u1 Z7 1)⟩,⟨(R u78 Z804 78),(R (R Z4462 u90 90) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1526,(R Z5497 u126 126),Z1526,Z1526⟩,⟨(R u107 Z2270 107),(R Z6250 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u84 Z173 84),Z3412,Z7447,(R u84 Z173 84)⟩,⟨(R Z1089 u87 87),(R Z4708 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1754,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z6765 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3641,Z7628,(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1224 u20 20),Z4898,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u70 Z1976 70),(R Z5743 u112 112),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2755,Z7069,Z2755,Z2755⟩⟩,⟨⟨Z589,Z3868,Z7776,Z589⟩,⟨Z1397,(R Z5244 u90 90),Z1397,Z1397⟩,⟨(R Z2097 u112 112),(R Z5823 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2891 u116 116) u128 128),Z7238,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3255,(R Z7362 u16 16),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),(R Z4546 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1575,(R Z5521 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z6314,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3488,Z7483,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1124 70),Z4781,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1807,(R (R Z5644 u90 90) u112 112),Z1807,Z1807⟩,⟨(R u49 Z2532 49),Z6806,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3707,Z7663,(R u70 Z392 70)⟩,⟨Z1293,(R Z4983 u90 90),Z1293,Z1293⟩,⟨Z2022,(R Z5761 u96 96),Z2022,Z2022⟩,⟨Z2790,Z7128,Z2790,Z2790⟩⟩,⟨⟨Z616,Z4036,(R Z7833 u116 116),Z616⟩,⟨Z1425,(R Z5276 u96 96),Z1425,Z1425⟩,⟨Z2176,(R Z5850 u126 126),Z2176,Z2176⟩,⟨Z2968,Z7263,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3275 64),(R (R Z7388 u16 16) u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z982,(R (R Z4582 u96 96) u126 126),Z982,Z982⟩,⟨Z1591,(R Z5562 u87 87),Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z6430 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u70 Z289 70),Z3547,Z7535,(R u70 Z289 70)⟩,⟨Z1143,(R Z4839 u96 96),Z1143,Z1143⟩,⟨Z1858,(R (R Z5670 u96 96) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6848,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z463,Z3761,Z7695,Z463⟩,⟨Z1316,(R Z5018 u96 96),Z1316,Z1316⟩,⟨Z2051,(R (R Z5777 u96 96) u126 126),Z2051,Z2051⟩,⟨(R Z2836 u87 87),(R Z7178 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4234 u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1477,(R Z5419 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2216 43),(R Z5867 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3015 43),(R Z7303 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,Z7421,(R u65 Z126 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z4666 u126 126),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u64 Z1632 64),(R (R Z5588 u90 90) u96 96),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2457 u16 16),Z6590,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z331,Z3595,Z7586,Z331⟩,⟨Z1164,(R Z4874 u126 126),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z5708 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R Z7037 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3813,Z7728,(R u43 Z531 43)⟩,⟨Z1361,(R Z5056 u126 126),Z1361,Z1361⟩,⟨Z2067,(R Z5797 u112 112),Z2067,Z2067⟩,⟨Z2853,Z7200,Z2853,Z2853⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4384 u87 87) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1505,(R Z5464 u96 96),Z1505,Z1505⟩,⟨(R u107 Z2237 107),Z6134,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3067,(R Z7322 u16 16),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3162 64),(R Z7344 u16 16),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4476 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1534,(R Z5502 u112 112),Z1534,Z1534⟩,⟨(R u107 Z2277 107),(R Z6260 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3420,Z7453,Z178⟩,⟨(R Z1094 u87 87),(R Z4722 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1769,(R Z5622 u90 90),Z1769,Z1769⟩,⟨(R u113 Z2520 113),(R Z6770 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3656,Z7637,(R (R Z379 u6 6) u16 16)⟩,⟨Z1243,(R Z4932 u112 112),Z1243,Z1243⟩,⟨(R u70 Z1985 70),(R Z5748 u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2763,Z7092,Z2763,Z2763⟩⟩,⟨⟨Z602,Z3879,Z7780,Z602⟩,⟨Z1403,(R Z5256 u126 126),Z1403,Z1403⟩,⟨(R Z2101 u112 112),(R (R Z5830 u112 112) u126 126),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2924 113),(R Z7243 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z35,(R Z3262 u128 128),(R Z7366 u16 16),Z35⟩,⟨(R u84 Z925 84),(R Z4558 u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1579,(R (R Z5540 u87 87) u126 126),Z1579,Z1579⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3495,Z7503,(R u65 Z237 65)⟩,⟨Z1128,(R Z4811 u126 126),Z1128,Z1128⟩,⟨(R u107 Z1827 107),(R (R Z5648 u90 90) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6814,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z397,Z3715,Z7674,Z397⟩,⟨(R Z1302 u90 90),(R (R Z4989 u90 90) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2032,(R Z5765 u96 96),Z2032,Z2032⟩,⟨Z2807,Z7137,Z2807,Z2807⟩⟩,⟨⟨(R u45 Z634 45),(R Z4084 u96 96),Z7838,(R u45 Z634 45)⟩,⟨(R Z1434 u20 20),(R Z5296 u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2197,(R Z5854 u112 112),Z2197,Z2197⟩,⟨Z2975,(R Z7285 u116 116),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3279 64),Z7400,(R u65 Z71 65)⟩,⟨(R u84 Z1018 84),Z4592,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1614,(R (R Z5570 u87 87) u126 126),Z1614,Z1614⟩,⟨(R u45 Z2335 45),Z6442,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u70 Z296 70),Z3563,Z7553,(R u70 Z296 70)⟩,⟨Z1152,(R Z4860 u96 96),Z1152,Z1152⟩,⟨Z1867,(R Z5685 u126 126),Z1867,Z1867⟩,⟨Z2636,Z6852,Z2636,Z2636⟩⟩,⟨⟨(R Z484 u14 14),Z3765,Z7702,(R Z484 u14 14)⟩,⟨Z1320,(R Z5027 u126 126),Z1320,Z1320⟩,⟨Z2055,(R (R (R Z5781 u96 96) u112 112) u126 126),Z2055,Z2055⟩,⟨Z2840,(R Z7182 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4252,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1490,(R Z5430 u87 87),Z1490,Z1490⟩,⟨(R u43 Z2224 43),(R Z5871 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),(R Z7308 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z139,Z3339,Z7426,Z139⟩,⟨Z1045,Z4680,Z1045,Z1045⟩,⟨(R u64 Z1640 64),(R (R Z5596 u90 90) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2496 49),Z6696,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z344,Z3613,Z7595,Z344⟩,⟨Z1201,(R Z4881 u126 126),Z1201,Z1201⟩,⟨(R u109 Z1931 109),(R Z5713 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z7053 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3823,Z7737,(R u107 Z547 107)⟩,⟨Z1371,(R Z5220 u126 126),Z1371,Z1371⟩,⟨Z2074,(R Z5802 u112 112),Z2074,Z2074⟩,⟨(R u64 Z2857 64),Z7213,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z750,(R (R Z4402 u87 87) u112 112),Z750,Z750⟩,⟨Z1510,(R (R Z5468 u96 96) u112 112),Z1510,Z1510⟩,⟨(R u107 Z2241 107),Z6174,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7326 u16 16),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3174 64),(R Z7351 u16 16),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1543 u14 14),(R (R (R Z5511 u87 87) u90 90) u96 96),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2300 45),(R Z6278 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3437,Z7457,(R u84 Z186 84)⟩,⟨Z1099,(R Z4737 u87 87),Z1099,Z1099⟩,⟨Z1778,(R (R Z5630 u90 90) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R Z6775 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3675,Z7650,(R u70 Z383 70)⟩,⟨Z1255,(R (R Z4969 u87 87) u96 96),Z1255,Z1255⟩,⟨(R u70 Z1989 70),(R Z5753 u96 96),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2776,Z7108,Z2776,Z2776⟩⟩,⟨⟨Z608,Z3884,Z7785,Z608⟩,⟨Z1412,Z5267,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5837 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,Z7251,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3267 64),(R Z7373 u16 16),(R u1 Z43 1)⟩,⟨Z956,(R Z4566 u96 96),Z956,Z956⟩,⟨Z1583,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2322 109),Z6404,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u70 Z277 70),Z3501,Z7516,(R u70 Z277 70)⟩,⟨(R u70 Z1133 70),(R Z4822 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1837,(R Z5658 u112 112),Z1837,Z1837⟩,⟨Z2575,Z6821,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z414 1),Z3722,(R Z7679 u116 116),(R u1 Z414 1)⟩,⟨Z1308,(R Z5000 u126 126),Z1308,Z1308⟩,⟨Z2041,(R (R Z5769 u96 96) u112 112),Z2041,Z2041⟩,⟨Z2815,Z7141,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4114 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1448 84),(R Z5303 u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2203,(R Z5858 u126 126),Z2203,Z2203⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7295 u16 16),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3283 64),Z7411,(R u1 Z91 1)⟩,⟨(R u84 Z1026 84),(R Z4616 u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1621 u96 96),(R (R Z5577 u87 87) u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6470,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z310,Z3572,Z7571,Z310⟩,⟨Z1156,(R Z4864 u96 96),Z1156,Z1156⟩,⟨(R Z1884 u116 116),(R Z5696 u126 126),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R Z2651 u20 20),Z6857,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z496 78),Z3774,Z7710,(R u78 Z496 78)⟩,⟨Z1324,(R Z5040 u126 126),Z1324,Z1324⟩,⟨Z2059,(R Z5785 u96 96),Z2059,Z2059⟩,⟨Z2844,Z7188,Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4332 u96 96),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1496,(R Z5439 u90 90),Z1496,Z1496⟩,⟨(R u107 Z2228 107),Z5994,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z7312 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z152,Z3357,Z7432,Z152⟩,⟨Z1063,(R Z4694 u112 112),Z1063,Z1063⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5606 u90 90) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z6739,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3618,(R Z7600 u116 116),(R Z350 u87 87)⟩,⟨Z1209,(R Z4887 u126 126),Z1209,Z1209⟩,⟨Z1949,(R Z5723 u126 126),Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z7057 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3843,(R Z7754 u116 116),(R u107 Z556 107)⟩,⟨Z1385,(R (R Z5230 u87 87) u112 112),Z1385,Z1385⟩,⟨Z2079,(R Z5810 u112 112),Z2079,Z2079⟩,⟨Z2869,Z7225,Z2869,Z2869⟩⟩,⟨⟨Z758,(R (R Z4416 u87 87) u126 126),Z758,Z758⟩,⟨Z1516,(R Z5472 u96 96),Z1516,Z1516⟩,⟨(R u43 Z2245 43),(R Z6233 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3103 u116 116) u128 128),(R Z7330 u16 16),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3220 64),(R Z7356 u16 16),(R u65 Z26 65)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5515 u87 87) u90 90),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 Z2308 45),Z6300,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,Z7466,(R u1 Z206 1)⟩,⟨Z1106,(R Z4749 u126 126),Z1106,Z1106⟩,⟨Z1782,(R Z5639 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6787,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z388,Z3684,(R Z7655 u116 116),Z388⟩,⟨Z1275,(R Z4978 u87 87),Z1275,Z1275⟩,⟨Z2017,(R Z5757 u96 96),Z2017,Z2017⟩,⟨(R Z2784 u126 126),Z7118,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z612,(R Z4010 u96 96),Z7791,Z612⟩,⟨Z1417,(R (R Z5272 u96 96) u112 112),Z1417,Z1417⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5843 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2959,Z7258,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3271 64),(R (R Z7378 u16 16) u116 116),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),(R Z4574 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1587,(R (R Z5550 u87 87) u96 96),Z1587,Z1587⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 Z285 70),Z3521,Z7531,(R u70 Z285 70)⟩,⟨(R u70 Z1138 70),(R (R Z4828 u90 90) u96 96),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1850,(R Z5665 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6830,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7691,(R u65 Z446 65)⟩,⟨Z1312,(R Z5012 u96 96),Z1312,Z1312⟩,⟨Z2047,(R Z5773 u96 96),Z2047,Z2047⟩,⟨Z2821,(R Z7174 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z660 109),(R Z4214 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R Z5308 u126 126),Z1466,Z1466⟩,⟨(R u43 Z2210 43),(R Z5863 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2999,(R Z7299 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7417,(R u65 Z116 65)⟩,⟨(R u84 Z1036 84),(R Z4644 u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1626,(R Z5581 u87 87),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6536,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z323,Z3582,Z7576,Z323⟩,⟨Z1160,Z4868,Z1160,Z1160⟩,⟨(R Z1888 u116 116),(R Z5701 u112 112),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2681,(R Z6869 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z512,Z3799,Z7720,Z512⟩,⟨Z1329,(R (R Z5049 u112 112) u126 126),Z1329,Z1329⟩,⟨Z2063,Z5789,Z2063,Z2063⟩,⟨(R u64 Z2849 64),Z7193,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4364 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1500,(R Z5452 u126 126),Z1500,Z1500⟩,⟨(R u107 Z2233 107),(R Z6106 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R Z7317 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3394,Z7438,(R Z165 u20 20)⟩,⟨Z1068,(R Z4700 u112 112),Z1068,Z1068⟩,⟨Z1731,(R (R Z5611 u90 90) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6752,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3633,Z7608,Z359⟩,⟨Z1216,(R Z4894 u112 112),Z1216,Z1216⟩,⟨(R Z1967 u6 6),Z5737,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2749,(R (R Z7063 u16 16) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z579,Z3854,(R Z7771 u116 116),Z579⟩,⟨Z1390,(R Z5236 u90 90),Z1390,Z1390⟩,⟨Z2087,(R Z5816 u126 126),Z2087,Z2087⟩,⟨(R (R Z2887 u116 116) u128 128),Z7230,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z773,(R (R Z4432 u90 90) u96 96),Z773,Z773⟩,⟨Z1520,(R Z5486 u126 126),Z1520,Z1520⟩,⟨(R u43 Z2249 43),(R Z6242 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3115 45),(R Z7335 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3150 109),(R Z7340 u16 16),(R u1 Z8 1)⟩,⟨(R u78 Z805 78),(R (R Z4464 u90 90) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1528,(R Z5499 u112 112),Z1528,Z1528⟩,⟨(R u107 Z2271 107),(R Z6252 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u84 Z175 84),Z3413,(R Z7448 u116 116),(R u84 Z175 84)⟩,⟨(R Z1090 u87 87),(R Z4714 u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1755,(R (R Z5616 u90 90) u96 96),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6766 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3649,Z7633,(R Z376 u6 6)⟩,⟨(R Z1227 u20 20),(R Z4899 u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u70 Z1979 70),(R Z5744 u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2756,Z7073,Z2756,Z2756⟩⟩,⟨⟨(R Z590 u16 16),Z3874,(R Z7777 u116 116),(R Z590 u16 16)⟩,⟨Z1398,(R (R Z5245 u90 90) u126 126),Z1398,Z1398⟩,⟨Z2098,(R Z5826 u126 126),Z2098,Z2098⟩,⟨(R (R Z2892 u116 116) u128 128),Z7239,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u128 128),(R Z7363 u16 16),(R u65 Z31 65)⟩,⟨Z908,(R Z4548 u126 126),Z908,Z908⟩,⟨Z1576,(R (R Z5522 u87 87) u96 96),Z1576,Z1576⟩,⟨(R u109 Z2314 109),Z6316,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3489,Z7484,(R u65 Z231 65)⟩,⟨Z1125,(R Z4782 u126 126),Z1125,Z1125⟩,⟨(R u107 Z1815 107),(R (R (R Z5645 u90 90) u112 112) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3708,Z7665,(R u70 Z393 70)⟩,⟨Z1296,(R Z4985 u90 90),Z1296,Z1296⟩,⟨Z2025,(R Z5762 u96 96),Z2025,Z2025⟩,⟨Z2793,Z7131,Z2793,Z2793⟩⟩,⟨⟨Z617,(R Z4042 u126 126),(R Z7834 u116 116),Z617⟩,⟨Z1426,(R Z5283 u126 126),Z1426,Z1426⟩,⟨Z2177,Z5851,Z2177,Z2177⟩,⟨Z2970,Z7270,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3276 64),(R (R Z7390 u16 16) u116 116),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z988 u87 87),(R (R Z4584 u96 96) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1592,(R (R Z5567 u87 87) u112 112),Z1592,Z1592⟩,⟨(R u45 Z2331 45),Z6434,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3551,Z7536,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1149,(R Z4847 u126 126),Z1149,Z1149⟩,⟨Z1859,(R Z5671 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,Z3762,Z7697,Z475⟩,⟨Z1317,(R (R Z5019 u96 96) u126 126),Z1317,Z1317⟩,⟨Z2052,(R Z5778 u96 96),Z2052,Z2052⟩,⟨(R Z2837 u87 87),(R Z7179 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4236 u112 112),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1487,(R (R Z5421 u87 87) u96 96),Z1487,Z1487⟩,⟨(R u43 Z2218 43),(R (R Z5868 u112 112) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3018 43),(R Z7304 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3326,Z7423,(R u65 Z127 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z4668 u126 126),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u64 Z1634 64),(R Z5592 u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2490 49),Z6592,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z333,Z3599,Z7588,Z333⟩,⟨Z1165,Z4876,Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R Z5710 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),Z7041,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3816,Z7733,(R u43 Z532 43)⟩,⟨Z1362,(R Z5208 u87 87),Z1362,Z1362⟩,⟨Z2068,Z5798,Z2068,Z2068⟩,⟨(R u64 Z2854 64),Z7204,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4388 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R Z5465 u96 96),Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z6156,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3070 64),(R Z7323 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3169 64),(R Z7345 u16 16),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4494 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1537,(R Z5504 u126 126),Z1537,Z1537⟩,⟨(R u107 Z2278 107),(R Z6262 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u84 Z179 84),Z3432,Z7454,(R u84 Z179 84)⟩,⟨Z1095,(R Z4724 u126 126),Z1095,Z1095⟩,⟨Z1772,(R (R Z5623 u90 90) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z6772 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3671,Z7641,(R u70 Z380 70)⟩,⟨(R u84 Z1246 84),(R Z4956 u96 96),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1986,(R Z5750 u126 126),Z1986,Z1986⟩,⟨Z2764,Z7098,Z2764,Z2764⟩⟩,⟨⟨Z603,Z3880,(R Z7782 u116 116),Z603⟩,⟨Z1409,Z5257,Z1409,Z1409⟩,⟨Z2102,(R Z5831 u112 112),Z2102,Z2102⟩,⟨(R u113 Z2928 113),Z7244,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R Z7367 u16 16),(R u1 Z37 1)⟩,⟨(R Z934 u90 90),(R Z4560 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1580,(R Z5541 u87 87),Z1580,Z1580⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3496,Z7504,(R u65 Z239 65)⟩,⟨(R u70 Z1129 70),Z4812,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u107 Z1828 107),(R (R Z5650 u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6815,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z399,Z3716,Z7675,Z399⟩,⟨(R Z1304 u90 90),(R Z4992 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2034,(R (R Z5766 u96 96) u126 126),Z2034,Z2034⟩,⟨Z2808,Z7138,Z2808,Z2808⟩⟩,⟨⟨(R u45 Z637 45),Z4088,(R Z7843 u116 116),(R u45 Z637 45)⟩,⟨(R Z1435 u20 20),(R Z5298 u112 112),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2200,(R (R Z5855 u112 112) u126 126),Z2200,Z2200⟩,⟨Z2986,Z7288,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3280 64),Z7402,Z88⟩,⟨(R u84 Z1020 84),Z4596,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1617,(R (R Z5572 u87 87) u112 112),Z1617,Z1617⟩,⟨(R u45 Z2337 45),Z6456,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z300,Z3564,Z7567,Z300⟩,⟨Z1153,(R Z4861 u96 96),Z1153,Z1153⟩,⟨Z1870,(R Z5691 u126 126),Z1870,Z1870⟩,⟨Z2645,Z6853,Z2645,Z2645⟩⟩,⟨⟨(R Z485 u14 14),Z3767,Z7703,(R Z485 u14 14)⟩,⟨Z1321,(R Z5031 u112 112),Z1321,Z1321⟩,⟨Z2056,(R (R Z5782 u96 96) u112 112),Z2056,Z2056⟩,⟨Z2841,(R (R Z7183 u16 16) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z709 78),(R Z4329 u96 96),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1493,(R (R Z5433 u90 90) u96 96),Z1493,Z1493⟩,⟨(R u43 Z2225 43),(R Z5872 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3031 107),(R Z7309 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z141,Z3351,Z7428,Z141⟩,⟨Z1051,(R Z4688 u126 126),Z1051,Z1051⟩,⟨(R u64 Z1643 64),(R (R Z5598 u90 90) u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2505 49),(R Z6732 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3614,Z7597,(R Z347 u87 87)⟩,⟨Z1203,(R Z4884 u112 112),Z1203,Z1203⟩,⟨Z1939,(R Z5714 u96 96),Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R Z7054 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3825,Z7738,(R u107 Z548 107)⟩,⟨Z1381,(R Z5223 u87 87),Z1381,Z1381⟩,⟨Z2075,(R Z5807 u112 112),Z2075,Z2075⟩,⟨(R u64 Z2858 64),Z7216,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z752,(R (R Z4404 u87 87) u112 112),Z752,Z752⟩,⟨Z1513,(R Z5469 u96 96),Z1513,Z1513⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7327 u16 16) u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3176,(R Z7353 u16 16),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4512,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1544 u14 14),(R (R Z5512 u87 87) u90 90),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 Z2301 45),(R Z6280 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3439,Z7458,(R u84 Z187 84)⟩,⟨Z1100,(R Z4741 u96 96),Z1100,Z1100⟩,⟨Z1779,(R (R Z5633 u90 90) u112 112),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z6777 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z384,Z3680,Z7652,Z384⟩,⟨Z1258,(R (R Z4974 u87 87) u112 112),Z1258,Z1258⟩,⟨Z1990,(R Z5754 u96 96),Z1990,Z1990⟩,⟨(R Z2781 u126 126),Z7109,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z609,Z3885,(R Z7787 u116 116),Z609⟩,⟨Z1413,(R Z5268 u96 96),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5838 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7253,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3268 64),(R Z7374 u16 16),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R Z4568 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1584,(R (R Z5547 u87 87) u96 96),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z6406,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3506,Z7520,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1135 70),(R Z4823 u87 87),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1840,(R Z5661 u126 126),Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6822,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z3724,Z7682,Z429⟩,⟨Z1309,(R Z5002 u96 96),Z1309,Z1309⟩,⟨Z2043,(R Z5770 u96 96),Z2043,Z2043⟩,⟨Z2816,Z7142,Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4116 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1449,(R Z5304 u112 112),Z1449,Z1449⟩,⟨Z2204,(R Z5860 u126 126),Z2204,Z2204⟩,⟨(R Z2996 u90 90),(R Z7296 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3284 64),Z7413,(R u1 Z92 1)⟩,⟨(R u84 Z1027 84),Z4620,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5578 u87 87) u112 112),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6478,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z315,Z3574,Z7572,Z315⟩,⟨Z1157,(R Z4865 u96 96),Z1157,Z1157⟩,⟨Z1885,(R Z5698 u112 112),Z1885,Z1885⟩,⟨(R Z2652 u20 20),Z6860,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u78 Z498 78),Z3793,Z7715,(R u78 Z498 78)⟩,⟨Z1325,(R Z5042 u112 112),Z1325,Z1325⟩,⟨Z2060,(R (R Z5786 u96 96) u126 126),Z2060,Z2060⟩,⟨(R u64 Z2845 64),Z7190,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4350 u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1497,(R (R Z5441 u90 90) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2229 107),Z5996,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7313 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z159,Z3359,Z7434,Z159⟩,⟨Z1064,(R Z4695 u112 112),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5608 u90 90) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3619,Z7601,(R Z351 u87 87)⟩,⟨Z1210,(R Z4889 u112 112),Z1210,Z1210⟩,⟨Z1955,Z5724,Z1955,Z1955⟩,⟨Z2731,(R Z7058 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z557 107),Z3847,Z7764,(R u107 Z557 107)⟩,⟨Z1387,(R Z5232 u87 87),Z1387,Z1387⟩,⟨Z2081,(R Z5812 u126 126),Z2081,Z2081⟩,⟨Z2870,Z7227,Z2870,Z2870⟩⟩,⟨⟨Z764,(R Z4420 u87 87),Z764,Z764⟩,⟨Z1517,(R Z5476 u112 112),Z1517,Z1517⟩,⟨(R u43 Z2246 43),(R Z6234 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z7332 u16 16),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3237,(R (R Z7357 u16 16) u116 116),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),Z4524,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1572,(R (R (R Z5516 u87 87) u90 90) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6302,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3464,Z7475,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1108,Z4750,Z1108,Z1108⟩,⟨Z1784,(R Z5640 u90 90),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z6789,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z3688,Z7656,Z389⟩,⟨Z1276,(R Z4979 u90 90),Z1276,Z1276⟩,⟨Z2018,(R Z5758 u96 96),Z2018,Z2018⟩,⟨(R Z2785 u126 126),Z7119,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z613,(R Z4012 u96 96),Z7792,Z613⟩,⟨Z1419,(R Z5273 u96 96),Z1419,Z1419⟩,⟨Z2155,(R Z5844 u112 112),Z2155,Z2155⟩,⟨Z2962,Z7259,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3272 64),(R Z7379 u16 16),(R u65 Z64 65)⟩,⟨Z962,(R Z4576 u96 96),Z962,Z962⟩,⟨Z1588,(R Z5555 u87 87),Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z6418,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 Z286 70),Z3525,Z7532,(R u70 Z286 70)⟩,⟨Z1139,(R (R Z4833 u90 90) u112 112),Z1139,Z1139⟩,⟨Z1851,(R (R Z5667 u96 96) u112 112),Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6833,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3758,(R Z7692 u116 116),(R u65 Z449 65)⟩,⟨Z1313,(R Z5013 u96 96),Z1313,Z1313⟩,⟨Z2048,(R (R Z5774 u96 96) u112 112),Z2048,Z2048⟩,⟨Z2827,(R Z7175 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z663 109),(R Z4216 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,(R Z5310 u126 126),Z1467,Z1467⟩,⟨(R u43 Z2212 43),(R (R Z5864 u112 112) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3002 43),(R Z7300 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R Z7418 u116 116),(R u65 Z117 65)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4648,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1627,(R (R Z5582 u87 87) u126 126),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6574,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z326,Z3585,Z7578,Z326⟩,⟨Z1161,Z4869,Z1161,Z1161⟩,⟨(R Z1889 u116 116),(R Z5703 u126 126),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u49 Z2682 49),Z6870,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3800,Z7721,(R u43 Z519 43)⟩,⟨Z1330,(R Z5050 u112 112),Z1330,Z1330⟩,⟨Z2064,(R Z5791 u112 112),Z2064,Z2064⟩,⟨Z2850,Z7194,Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4370 u87 87) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1501,(R Z5454 u96 96),Z1501,Z1501⟩,⟨(R u107 Z2234 107),(R Z6108 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3052,(R Z7318 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3395,Z7440,(R Z166 u20 20)⟩,⟨Z1076,(R (R Z4702 u112 112) u126 126),Z1076,Z1076⟩,⟨Z1742,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6755,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3635,Z7619,Z360⟩,⟨Z1217,(R Z4895 u112 112),Z1217,Z1217⟩,⟨(R Z1969 u6 6),(R Z5738 u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2750,(R Z7064 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R Z586 u16 16),Z3855,Z7772,(R Z586 u16 16)⟩,⟨Z1391,(R (R Z5237 u90 90) u96 96),Z1391,Z1391⟩,⟨Z2088,(R Z5818 u112 112),Z2088,Z2088⟩,⟨(R (R Z2888 u116 116) u128 128),Z7232,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z774,(R Z4436 u90 90),Z774,Z774⟩,⟨Z1521,(R Z5489 u112 112),Z1521,Z1521⟩,⟨(R u43 Z2250 43),(R Z6244 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),(R Z7336 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37266 ok37266)
