import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s27024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 4093992973) (lf 123158187999296) (lf 4093992973) (lf 4093992973)) (node (lf 121510062301325) (lf 9150593976835685220424) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789159081) (lf 765702100633337892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443138197) (lf 9150422813661565763608) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632900) (lf 950352990869733412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 8707746005082144538672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 9298275992726942973982) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 134154579509308) (lf 2056413) (lf 2056413)) (lf 17114783987)) (node (node (lf 100616656707719) (lf 139648178307096) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 1144052852273938478) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 738667308729532428) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 138552156323916) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 9372081019704308629600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 8707800041680603316260) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 13087752250) (lf 10403045515) (lf 10403045515)) (node (lf 93696104703966975552176150) (lf 9372062965723380514840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 116009617293350) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074417) (lf 7674728341350577111096) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822186296669536392) (lf 1116999922454822970) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523358267) (lf 8264979106917989695528) (lf 8523358267) (lf 8523358267)) (node (lf 6241820749) (lf 15839420524) (lf 6241820749) (lf 6241820749)) (lf 136905641238713)) (node (node (lf 57727649128487) (lf 100066832859176) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 8265096208204882935862) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 9002803818478277361676) (lf 15906676901) (lf 15906676901)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 3288719401) (lf 139653010145376) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434573) (lf 950350790235832332) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 129753513033766) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955783) (lf 17047249022) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279136297) (lf 927828389891784734) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 116010288382000) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 15838576700) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960965571011592206) (lf 954873085252239432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523210783) (lf 9372080988917983051816) (lf 8523210783) (lf 8523210783)) (node (lf 778271) (lf 738665109706276872) (lf 778271) (lf 778271)) (lf 16980599019)) (node (node (lf 128104447402149) (lf 13690830894) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 9298023806540972556346) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 9003074034455920082956) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 11289668611578869858322) (lf 819738698689396760) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178579145) (lf 14966423564) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 7674728333653995716650) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295441557) (lf 837761900606865448) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 8264979101420431556638) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272217) (lf 122607895019576) (lf 15101272217) (lf 15101272217)) (lf 16980582645)) (node (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 954868679756480558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 101164197019656) (lf 1892581) (lf 1892581)) (lf 139104664527069)) (node (node (lf 8560118009301034123400) (lf 138550679928886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 1062930883168141332) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 3288637453) (lf 139650862661696) (lf 3288637453) (lf 3288637453)) (node (lf 130305886822541) (lf 9371900864724097204300) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 93469494558756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16443023509) (lf 7822284261949826400280) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406084) (lf 1004403882979688484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 127555160834096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759285257) (lf 1116999922186387510) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504287898) (lf 954855485616799784) (lf 137451504287898) (lf 137451504287898)) (node (lf 1826971) (lf 1826876) (lf 1826971) (lf 1826971)) (lf 16577781943)) (node (node (lf 819747502366670982) (lf 102265185058846) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259987013) (lf 9150422830154240180278) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 91268860657676) (lf 7852630117) (lf 7852630117)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 131955220676686) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967755) (lf 1004392885984198664) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 129753378816036) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 6862945487022662680606) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 1004403883382341674) (lf 2023641) (lf 2023641)) (node (lf 132507057660081) (lf 127555697705016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 918841539252813888) (lf 1269899) (lf 1269899)) (node (lf 4362461215) (lf 9371810772940340330536) (lf 4362461215) (lf 4362461215)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (lf 1121531563521802424)) (node (node (lf 26940786647049) (lf 112161460944936) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 9298167919530025418806) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 8781478918390379118604) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 4362477609) (lf 138555109113976) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 950357387305697292) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399416036) (lf 792726996932493354) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113260302033030) (lf 107212987285534) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524816023577) (lf 1134993975837835294) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 1004417077924724784) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 129755526299716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1581215) (lf 1008918479804039244) (lf 1581215) (lf 1581215)) (node (lf 35738222010417) (lf 1116992771199516718) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826975) (lf 6494001586253917896712) (lf 1826975) (lf 1826975)) (lf 17114816699)) (node (node (lf 128104447402121) (lf 16643981358) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996939) (lf 9371873833230728282170) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 765690006005432334) (lf 66528037642343) (lf 66528037642343)) (lf 3162407))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 1116976278525034520) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360118984) (lf 1004396184921784334) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203907735759) (lf 8707908131370195288106) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 107214597963822) (lf 14295408773) (lf 14295408773)) (node (lf 12416524441) (lf 9371810767442782191646) (lf 12416524441) (lf 12416524441)) (node (lf 9150593986187708924056) (lf 14161477688) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16980549845)) (node (node (lf 10773348921001831055364) (lf 10200924184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 1144019866924613678) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 127552476479496) (lf 1876131) (lf 1876131)) (lf 139105000063196)) (node (node (lf 102266058326154) (lf 112162668904506) (lf 102266058326154) (lf 102266058326154)) (node (lf 100344827885064449117683724) (lf 9298077853035035983936) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 114359142055956) (lf 132506789404841) (lf 132506789404841)) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 7315267597) (lf 131954818023496) (lf 7315267597) (lf 7315267597)) (node (lf 8707800064226900869260) (lf 9150593983432754987092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 96768029491236) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (node (lf 1098979476094877844) (lf 8265096191712208519192) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9003002017000365523092) (lf 1004417077119418404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 134152230699056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560988168) (lf 878307492936286266) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575931) (lf 6863008542915004121128) (lf 4362575931) (lf 4362575931)) (node (lf 2056395) (lf 1071972723750453328) (lf 2056395) (lf 2056395)) (lf 66528440393785)) (node (node (lf 1035927981061849222) (lf 113260301500446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 765688906493804556) (lf 7852564517) (lf 7852564517)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 3154468879) (lf 123159530176596) (lf 3154468879) (lf 3154468879)) (node (lf 8781650092566125297862) (lf 116007604027400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 93469628776486) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758472325) (lf 14228414548) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 8855193846986918133790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 1044957720505810986) (lf 1728663) (lf 1728663)) (node (lf 8892402629997261095088) (lf 936856480001851452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627467) (lf 1008913531800387648) (lf 12550627467) (lf 12550627467)) (node (lf 3959873567) (lf 9298086847040151207976) (lf 3959873567) (lf 3959873567)) (node (lf 16980353237) (lf 6789032397843495747592) (lf 16980353237) (lf 16980353237)) (lf 2056315)) (node (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 9298276005921082507318) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 1062926485121630220) (lf 7449927719) (lf 7449927719)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607913) (lf 8264852997332330070040) (lf 132504104607913) (lf 132504104607913)) (node (lf 12396716465226540220488) (lf 122604942229516) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135039063399366860) (lf 97867943788586) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1220629) (lf 878304192522305566) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 1071972721602969648) (lf 5973286937) (lf 5973286937)) (node (lf 13724936103172250681444) (lf 134154378182736) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1843353) (lf 1080980471888609364) (lf 1843353) (lf 1843353)) (node (lf 565315) (lf 900822184887795758) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 6494019600652427411464) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072701)) (node (node (lf 101716168319113) (lf 105565330604086) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 9150593969139103825978) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 91269397528596) (lf 66528037642313) (lf 66528037642313)) (lf 3309863))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308986035) (lf 7822239225953552613400) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 1044957718626762766) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 134151828045866) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080563219) (lf 123158389325870) (lf 2080563219) (lf 2080563219)) (node (lf 136901614182553) (lf 7822347315643144585246) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007699) (lf 116012436029500) (lf 1007699) (lf 1007699)) (lf 8121147507)) (node (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1144030862041055278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 6493920523659648335884) (lf 1892515) (lf 1892515)) (lf 14093884496544902529118)) (node (node (lf 1053944578863022218) (lf 131953878499386) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323595) (lf 9371900858127027437632) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803301) (lf 6272640672762163413028) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 7315365901) (lf 113263388508236) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 101166076067876) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 1597486) (lf 9597722763) (lf 9597722763)) (node (lf 3825655859) (lf 9150593950447406153752) (lf 3825655859) (lf 3825655859)) (node (lf 974931) (lf 1071979317867429924) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 129754318340146) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876937) (lf 1008913531397734458) (lf 10268876937) (lf 10268876937)) (node (lf 1423205656265465914) (lf 9150404808059149271080) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810525) (lf 15570985064) (lf 1810525) (lf 1810525)) (lf 13872496543863466033208)) (node (node (lf 22542605918217) (lf 136350046027806) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9298059833138968330294) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 6789194529629104635916) (lf 15638241477) (lf 15638241477)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092016033906830) (lf 14161084424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 8707691956389057855526) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448981879698046982) (lf 16644595832) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737953558569) (lf 819741997224280094) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 14161362986) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 1098992666072973372) (lf 7852679219) (lf 7852679219))) (node (node (lf 1810581) (lf 1135014321366990912) (lf 1810581) (lf 1810581)) (node (lf 8523309087) (lf 9150593959243499175976) (lf 8523309087) (lf 8523309087)) (node (lf 2072797) (lf 81372987424776) (lf 2072797) (lf 2072797)) (lf 8389615675)) (node (node (lf 57728185999369) (lf 12214255662) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 7527136375461634375738) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 107761535320076) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 16107700401) (lf 6715371531134182948888) (lf 16107700401) (lf 16107700401)) (node (lf 123709085573321) (lf 1044957718492545036) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438094895) (lf 936842186350624810) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1243039678253408260) (lf 1080971123556745246) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115288719529) (lf 7084387480700872769566) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711885013) (lf 116010422599730) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 130857722298476) (lf 16712114419) (lf 16712114419))) (node (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1080966172666970158) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 93467615510536) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14020088513050675216444)) (node (node (lf 128105521225897) (lf 116560447045686) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162635) (lf 9372026955618059157562) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820872) (lf 8560081965106489327636) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162419))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416606373) (lf 7084387477402337886232) (lf 12416606373) (lf 12416606373)) (node (lf 1990867) (lf 116008409333780) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 1071953475719888944) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893319) (lf 138551552344110) (lf 10268893319) (lf 10268893319)) (node (lf 4094124075) (lf 9371954882630858309662) (lf 4094124075) (lf 4094124075)) (node (lf 104576584825608356753915930) (lf 129756532932668) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16712130803)) (node (node (lf 88859811120685952419553314) (lf 123155503644696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302198343) (lf 1135039055815114798) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851)) (lf 140204243271902)) (node (node (lf 7315267627) (lf 109964048269376) (lf 7315267627) (lf 7315267627)) (node (lf 130305886871693) (lf 9372081002112122585152) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899561) (lf 8707610890496253411364) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 7315365931) (lf 131954281152576) (lf 7315365931) (lf 7315365931)) (node (lf 130306155323533) (lf 9298167929425630068808) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835670185) (lf 7674611236765148987428) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416491669) (lf 9297996766251510611992) (lf 12416491669) (lf 12416491669)) (node (lf 102762089264516544363790356) (lf 1004396186398179364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 107763951239216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 954870335600754742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001260109995) (lf 9372080983420424912926) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 679996) (lf 1810587) (lf 1810587)) (lf 16577880247)) (node (node (lf 127005875314855) (lf 92369580261406) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 7084387493895012302902) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 7674584201973245181964) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 9372081028500401651824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 114360215797796) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 12885426211) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 9372080980121890029592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 1062965521677123622) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 107764488110136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 1135014320964337722) (lf 3959676955) (lf 3959676955)) (node (lf 4362526767) (lf 9371783751342576058408) (lf 4362526767) (lf 4362526767)) (node (lf 8389369941) (lf 15839518828) (lf 8389369941) (lf 8389369941)) (lf 136904835801273)) (node (node (lf 31338833174537) (lf 102265856147496) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 9298113876334496874550) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 96766418878476) (lf 16443547845) (lf 16443547845)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 136355548954736) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412361) (lf 1004393985764278284) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 130853024677926) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86871016292486) (lf 878288798956634136) (lf 86871016292486) (lf 86871016292486)) (node (lf 66524279136281) (lf 1008893184392413214) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 122607358148656) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 15972810812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579279) (lf 1117002671837872200) (lf 10671579279) (lf 10671579279)) (node (lf 1581121) (lf 837769590141796398) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 8560027915313891016712) (lf 1843423) (lf 1843423)) (lf 16980598971)) (node (node (lf 101716705222823) (lf 14227767342) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663051) (lf 9371810782835944980538) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357227327522) (lf 864774695634190360) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353741) (lf 950349690858405902) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 107763548586026) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 878304193193394216) (lf 10268876933) (lf 10268876933)) (node (lf 12953526441) (lf 8855274911780210950174) (lf 12953526441) (lf 12953526441)) (node (lf 16711885001) (lf 882806688410271800) (lf 16711885001) (lf 16711885001)) (lf 16712114405)) (node (node (lf 1400995) (lf 1144052856904466556) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1008911876090232878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9127297032) (lf 1925349) (lf 1925349)) (lf 1139548161054703836)) (node (node (lf 8560118009301034107016) (lf 139650191573046) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 9932603412) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 7315267621) (lf 112163608428616) (lf 7315267621) (lf 7315267621)) (node (lf 130306960629901) (lf 8855446073854818779212) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150634525732254580904) (lf 792723698397610020) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793297612932) (lf 10200834072) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101167016476820) (lf 9150449835259330035736) (lf 101167016476820) (lf 101167016476820)) (node (lf 8117540287063797563540) (lf 116009483075620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 9003074054247129382960) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330428896601853558792) (lf 1135014320695902262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451504222362) (lf 1008898681950552104) (lf 137451504222362) (lf 137451504222362)) (node (lf 1728715) (lf 1062965523690389572) (lf 1728715) (lf 1728715)) (lf 9372063017957968363702)) (node (node (lf 1035927981128999074) (lf 105563719991326) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 40136939708425) (lf 9371783759039157452854) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 6494019602851450667020) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 136353267253326) (lf 3154468903) (lf 3154468903)) (node (lf 131405666967695) (lf 1004396184519131144) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 134151425392676) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 13691543628) (lf 1155085) (lf 1155085)) (node (lf 828762948696850582) (lf 7379454321087469649950) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777815) (lf 122606955495466) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 129754720993336) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1532059) (lf 954868685058244672) (lf 1532059) (lf 1532059)) (node (lf 8523358255) (lf 7527172394363048755240) (lf 8523358255) (lf 8523358255)) (node (lf 16980386013) (lf 6272523563778688778248) (lf 16980386013) (lf 16980386013)) (lf 9187586568371679461560)) (node (node (lf 57727649128485) (lf 113260972589096) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 9371954895824997842998) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 101164465455116) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703081) (lf 139654620758136) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 950360685840629772) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 8707655929791062081578) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3422724115) (lf 819744752982736926) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 1144001175226794014) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 1044951123838697520) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 134153572876356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1843359) (lf 1080976073842098252) (lf 1843359) (lf 1843359)) (node (lf 1441187618913452080) (lf 1135007169977434158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 747672308961034248) (lf 1843297) (lf 1843297)) (lf 16846315707)) (node (node (lf 101716705222821) (lf 16912449582) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 8855392020763685584954) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 792711603769704462) (lf 66527500755017) (lf 66527500755017)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1134990677302951960) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898670284) (lf 950356287928270862) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773485263) (lf 127554758180906) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1745045) (lf 107214866432046) (lf 1745045) (lf 1745045)) (node (lf 16711622825) (lf 8855337962174994251806) (lf 16711622825) (lf 16711622825)) (node (lf 761931) (lf 14966784056) (lf 761931) (lf 761931)) (lf 16443547861)) (node (node (lf 11342749829) (lf 100065759117336) (lf 11342749829) (lf 11342749829)) (node (lf 125908377247941) (lf 1144024264971190318) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 129751499767816) (lf 1925351) (lf 1925351)) (lf 1139548161054703836)) (node (node (lf 128655344099490) (lf 113262180548666) (lf 128655344099490) (lf 128655344099490)) (node (lf 100344827939109294114947084) (lf 9371864829330008408128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 127553281785876) (lf 136904835915977) (lf 136904835915977)) (lf 3244349)))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 4093943821) (lf 136352864600136) (lf 4093943821) (lf 4093943821)) (node (lf 8707854109071898132620) (lf 9372026969911710318676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 801730897652367396) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (node (lf 134152365310100) (lf 9150539907251877609496) (lf 134152365310100) (lf 134152365310100)) (node (lf 974937) (lf 1044957720103157796) (lf 974937) (lf 974937)) (node (lf 13577312605488510795824) (lf 936846584397135922) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560971784) (lf 900827140340645946) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723839311931) (lf 7084369471799921393704) (lf 68723839311931) (lf 68723839311931)) (node (lf 1663131) (lf 1062977069569114216) (lf 1663131) (lf 1663131)) (lf 66528306077753)) (node (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9298023804341949300790) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 8707628891700623392780) (lf 6778560549) (lf 6778560549)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (node (lf 8191291231262545068174) (lf 122604673794056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 792724797909237798) (lf 7584194637) (lf 7584194637))) (node (node (lf 112159649513604) (lf 14228676692) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107986675685179542) (lf 9150341752166807830558) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827015) (lf 1062965521945559082) (lf 1827015) (lf 1827015)) (node (lf 1085498367919390896) (lf 1062957271447273532) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269909) (lf 1080971125838446656) (lf 1269909) (lf 1269909)) (node (lf 8523309111) (lf 8855392010868080934952) (lf 8523309111) (lf 8523309111)) (node (lf 1810645) (lf 8781280757807751200776) (lf 1810645) (lf 1810645)) (lf 8523849851)) (node (node (lf 31339370061833) (lf 136350717116456) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 9372062982216054931510) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1098955282677465100) (lf 6912794663) (lf 6912794663)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 12886352040) (lf 8855148807692109463576) (lf 12886352040) (lf 12886352040)) (node (lf 114912858317001) (lf 950367282910494732) (lf 114912858317001) (lf 114912858317001)) (node (lf 1957999) (lf 828755793951522858) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 878307491057238046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639145) (lf 8855256897381701435422) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1098994319367241776) (lf 8120901657) (lf 8120901657)) (node (lf 13724936101522781798484) (lf 129757942218856) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1843393) (lf 1117009268907638868) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 918836583665713198) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 6567806576947399835656) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 68727329366077)) (node (node (lf 128105521160357) (lf 109963377180726) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 9298167921729048674362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 6494019607249497178132) (lf 66528037642281) (lf 66528037642281)) (lf 3326247))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102816619585683) (lf 8264961083723387158552) (lf 102816619585683) (lf 102816619585683)) (node (lf 942163) (lf 1062965520066510862) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 101166881374256) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691241495) (lf 131954482479150) (lf 3691241495) (lf 3691241495)) (node (lf 9150449853405433495704) (lf 8855392005370522796062) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1007691) (lf 122609505796156) (lf 1007691) (lf 1007691)) (lf 8523817079)) (node (node (lf 30239724216359) (lf 112160387203096) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 1117015860944044078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 666609714691473420) (lf 1990891) (lf 1990891)) (lf 1148555360443678942)) (node (node (lf 3288686629) (lf 136351925076026) (lf 3288686629) (lf 3288686629)) (node (lf 114912724082829) (lf 9150593972437638709312) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 6494001601647080685604) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 11068532859376584917004) (lf 116561923440716) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 61028331806735) (lf 9298240000213807661152) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 936838887815741476) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 9298167903037351002136) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 14161313828) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 1062950674377441336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094446217) (lf 1080966176089964602) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362559543) (lf 9297978760649094119464) (lf 4362559543) (lf 4362559543)) (node (lf 6510321749) (lf 15571083368) (lf 6510321749) (lf 6510321749)) (lf 13872496543862660726840)) (node (node (lf 57727112241189) (lf 138549069316126) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 8265060179407863906358) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 792710504258076684) (lf 15638241445) (lf 15638241445)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 131956428636256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 950337596096102412) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 101166210285606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961593105863866925062) (lf 16912769148) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737953558553) (lf 837756396002197534) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 14966669354) (lf 1630359) (lf 1630359)) (node (lf 111830139851395719213236274) (lf 13959299132) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1810573) (lf 1144019869408149568) (lf 1810573) (lf 1810573)) (node (lf 3691372575) (lf 9371954888128416448552) (lf 3691372575) (lf 3691372575)) (node (lf 794719) (lf 6125057697579801018376) (lf 794719) (lf 794719)) (lf 8523833403)) (node (node (lf 97318121824421) (lf 12482723886) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 7822284280641524072506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8707800028486463782924) (lf 15638257831) (lf 15638257831)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685160) (lf 7084306412609045069848) (lf 131954281685160) (lf 131954281685160)) (node (lf 132505178595529) (lf 1062965519932293132) (lf 132505178595529) (lf 132505178595529)) (node (lf 110621361578709332567834702) (lf 1062942977796046890) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268876947) (lf 1134996726899245086) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 7379535385880762466334) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368537) (lf 1062965522482430002) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 134156257230956) (lf 16980549875) (lf 16980549875))) (node (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1116994970222805038) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 8560081958509419560968) (lf 843877) (lf 843877)) (lf 14020088513050138345532)) (node (node (lf 128104984289417) (lf 123157516910646) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 7822320312737077985344) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 8707655917696434176020) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227955))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443187379) (lf 7379535382582227583000) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 1062965520469164052) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 1098975073886765104) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 837769597188259894) (lf 12282175639) (lf 12282175639)) (node (lf 4094124059) (lf 9150666011339979096094) (lf 4094124059) (lf 4094124059)) (node (lf 1827037) (lf 129757338239036) (lf 1827037) (lf 1827037)) (lf 17114800375)) (node (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 1144046255204073518) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 6272631652368769122316) (lf 1597603) (lf 1597603)) (lf 1148555360443678942)) (node (node (lf 4093992997) (lf 112163071557696) (lf 4093992997) (lf 4093992997)) (node (lf 130306155323589) (lf 8855355999663247949896) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 6494019616045590200356) (lf 128108474212521) (lf 128108474212521)) (lf 3293509))))) (node (node (node (node (node (lf 286739) (lf 3539273) (lf 286739) (lf 286739)) (node (lf 7315218445) (lf 136352327729216) (lf 7315218445) (lf 7315218445)) (node (lf 130306960629957) (lf 9372081006510169096264) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 8560054952304818077732) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16443187365) (lf 9371783742546483036184) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632852) (lf 950356289404665892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 114361021104176) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 1008913531129298998) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 819747494782418984) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827019) (lf 1728572) (lf 1827019) (lf 1827019)) (lf 17114783975)) (node (node (lf 127004935774343) (lf 10603577374) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486430125394151096454) (lf 8264979114614571089974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 116562057658446) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 1004379691844468744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 8707908128071660404772) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 756691601904173086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827033) (lf 1071979318001647654) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 8560226100085774745656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 900825489529700416) (lf 1302683) (lf 1302683)) (node (lf 4362526751) (lf 9150449844055423057960) (lf 4362526751) (lf 4362526751)) (node (lf 8389369933) (lf 16376291444) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933528)) (node (node (lf 57728185999399) (lf 105564391079976) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 9371900852629469298742) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 801717703512834060) (lf 16443547813) (lf 16443547813)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 7583703087) (lf 138554572243056) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 950356287794053132) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 6567833617236861780010) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113259295359110) (lf 878301993096364056) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953443865) (lf 1080950779504082974) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 950367285326413872) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 16375513148) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 1135017070347386952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575929) (lf 864791188308672558) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 8707601867903835865096) (lf 1827023) (lf 1827023)) (lf 17114816755)) (node (node (lf 97318121824393) (lf 15033172014) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302231115) (lf 8265060181606887161914) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 134149814779916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 954846689523777560) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353737) (lf 1004392886386851854) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 8707800044979138199594) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 878307491728326696) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 9371783745845017919518) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 1044957721445335096) (lf 14564270233) (lf 14564270233)) (lf 16712114389)) (node (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1116998268757737518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885)) (lf 139105000128748)) (node (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 107762072190996) (lf 136905372803303) (lf 136905372803303)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 4094042125) (lf 113263120072776) (lf 4094042125) (lf 4094042125)) (node (lf 8707854109071898132676) (lf 9298167931624653324364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 8560081973902582349860) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900812294652502150) (lf 10939990040) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134152768077988) (lf 9298023787849274884120) (lf 134152768077988) (lf 134152768077988)) (node (lf 9003002018649834406036) (lf 122606552842276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 129754184122416) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573011789929414664) (lf 1144021519950659638) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 1134999473395974184) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 14161576004) (lf 2056403) (lf 2056403)) (lf 2039929)) (node (node (lf 1035920284480454790) (lf 109961766567966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 6567806579146423091212) (lf 7315693605) (lf 7315693605)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 138552290541646) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 950356287525617672) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501035) (lf 6494019617145101828134) (lf 8389501035) (lf 8389501035))) (node (node (lf 1207006482449645572) (lf 13691805772) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1107986675685277862) (lf 7822176178857304195102) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728711) (lf 950373881993625642) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587536) (lf 130854232637496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12550660251) (lf 954870336271843392) (lf 12550660251) (lf 12550660251)) (node (lf 8523358239) (lf 9298059825442386935848) (lf 8523358239) (lf 8523358239)) (node (lf 1843421) (lf 6493884492663606050824) (lf 1843421) (lf 1843421)) (lf 1121531562716496056)) (node (node (lf 31338833158153) (lf 116559507521576) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 9298239977124063477814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 882782497342455820) (lf 7047274567) (lf 7047274567)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 7583834161) (lf 139654889193596) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1004403881369075724) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135039063399416012) (lf 96768432144426) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617518104) (lf 6863008537417445982238) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288921) (lf 1062965522348212272) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867093) (lf 127557308317776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12953313433) (lf 1117004870861127756) (lf 12953313433) (lf 12953313433)) (node (lf 12953526449) (lf 1144014369366392878) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846250171)) (node (node (lf 97318121808009) (lf 17046683694) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 9150539925943575281722) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 1071934784022216718) (lf 66528037642341) (lf 66528037642341)) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308953267) (lf 6863008534118911098904) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670280) (lf 1004403881503293454) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773452495) (lf 9003074050948594499626) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080579607) (lf 107215269134382) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 9150485867354883948574) (lf 16711622809) (lf 16711622809)) (node (lf 1007709) (lf 116011630624828) (lf 1007709) (lf 1007709)) (lf 9298276040563618513108)) (node (node (lf 15369314469) (lf 102264782405656) (lf 15369314469) (lf 15369314469)) (node (lf 117111747289221) (lf 1008918473160097838) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 134149546344456) (lf 1990887) (lf 1990887)) (lf 139104597410012)) (node (node (lf 128654337392778) (lf 116560715481146) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939107644646129676) (lf 8855392024062220468288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915945) (lf 129752305074196) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 7315365925) (lf 138551887888456) (lf 7315365925) (lf 7315365925)) (node (lf 8707854107422429315212) (lf 9298276022413756923988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 828752495416639524) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 13087522846) (lf 2885787659) (lf 2885787659)) (node (lf 134152767963284) (lf 9298113859841822457880) (lf 134152767963284) (lf 134152767963284)) (node (lf 729111) (lf 1062965521542905892) (lf 729111) (lf 729111)) (node (lf 13577312605488242360368) (lf 11945869362) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893333) (lf 918841538850160698) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 7822239234749645635624) (lf 8389107771) (lf 8389107771)) (node (lf 2056347) (lf 1062977070374420584) (lf 2056347) (lf 2056347)) (lf 13872496543863466164312)) (node (node (lf 26940786663461) (lf 123155906297886) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 9371810780636921724982) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 93467883945996) (lf 15906709733) (lf 15906709733)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 136353669906516) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 1044957718224109576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501005) (lf 8560081975002093977638) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 9297915704756752678942) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023647) (lf 1062972119015325738) (lf 2023647) (lf 2023647)) (node (lf 1085498367650955440) (lf 13153894460) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1269901) (lf 1116999922857476160) (lf 1269901) (lf 1269901)) (node (lf 3959808031) (lf 9298113868637915480104) (lf 3959808031) (lf 3959808031)) (node (lf 16980353229) (lf 76974940848136) (lf 16980353229) (lf 16980353229)) (lf 8389615731)) (node (node (lf 57728186064937) (lf 138549740404776) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906121) (lf 9372080996614564446262) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 9395732492) (lf 16040927463) (lf 16040927463)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 131954281685160) (lf 9150296712871999160344) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573325) (lf 950373879980359692) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 8707691958588081111082) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039678253408274) (lf 954870333990141982) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 12416639129) (lf 9297978755151535980574) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 14161412144) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250566740) (lf 130857453863016) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 123158188507288) (lf 1135023667417153620) (lf 123158188507288) (lf 123158188507288)) (node (lf 1614019) (lf 927843783054671918) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 6789167505832317108232) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675347548)) (node (node (lf 128104447385737) (lf 112162400469046) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 93468420816916) (lf 62129453998121) (lf 62129453998121)) (lf 3391789))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133603213631667) (lf 9150404799263056248856) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 1071979316391034894) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 882802288551755824) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10268893331) (lf 136352529055790) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 8855446048566051340318) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 127557509644348) (lf 614427) (lf 614427)) (lf 8121147495)) (node (node (lf 56628540203047) (lf 113259898847256) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1135030259721961518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315)) (lf 140204511772894)) (node (node (lf 4094042155) (lf 138550948364346) (lf 4094042155) (lf 4094042155)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388457) (lf 747687702123823140) (lf 132506789388457) (lf 132506789388457)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 123158993305676) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 9298276029010826690656) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1062939679261163556) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 3825655847) (lf 9371954879332323426328) (lf 3825655847) (lf 3825655847)) (node (lf 581655) (lf 14966620196) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 1071957873766400056) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393353) (lf 1080971125435793466) (lf 12416393353) (lf 12416393353)) (node (lf 4362559535) (lf 9371765736944066543656) (lf 4362559535) (lf 4362559535)) (node (lf 6510321741) (lf 1071986467847127148) (lf 6510321741) (lf 6510321741)) (lf 13872496542763149099064)) (node (node (lf 31339370061863) (lf 139648580960286) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 9298077847537477845046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 7231916387398939181068) (lf 16443613413) (lf 16443613413)) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 136354475212896) (lf 7449468943) (lf 7449468943)) (node (lf 44535523156041) (lf 1004380791624548364) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 11140562982) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723245044522893318) (lf 16913031292) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 66524816023607) (lf 864777994169073694) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 950357389721616432) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 15570108476) (lf 16846332147) (lf 16846332147))) (node (node (lf 120956615032972) (lf 1144021520621748288) (lf 120956615032972) (lf 120956615032972)) (node (lf 8523276335) (lf 9150666016837537234984) (lf 8523276335) (lf 8523276335)) (node (lf 778319) (lf 6272631650169745866760) (lf 778319) (lf 778319)) (lf 17114833147)) (node (node (lf 101716168335525) (lf 12885426222) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 8855301948771138011194) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 114358605185036) (lf 16577847527) (lf 16577847527)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685160) (lf 8264898033328603856920) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353743) (lf 1098994316951322636) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567834670) (lf 1071950177185005610) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220755) (lf 1135014319085289502) (lf 1220755) (lf 1220755)) (node (lf 101717107875993) (lf 7527109338470707314718) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 14161428530) (lf 15101272265) (lf 15101272265)) (node (lf 16443662549) (lf 134156391448686) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1135009369000722478) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 828737102253850632) (lf 942183) (lf 942183)) (lf 14020088509751603462204)) (node (node (lf 8560081976655523119240) (lf 131953610063926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 8855337980866691924032) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 96766955749396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277107))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 12013838485) (lf 7822257240352062128152) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 14161182740) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 11811651632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9298239963929923944478) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810643) (lf 130856044576828) (lf 1810643) (lf 1810643)) (lf 16712130791)) (node (node (lf 88859811120682653817520134) (lf 136349643374616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1135043453861691438) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 6493992581253686394892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139)) (node (node (lf 2885984269) (lf 113262583201856) (lf 2885984269) (lf 2885984269)) (node (lf 114912724033677) (lf 9298077857433082495048) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 6567806592340562624548) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042149) (lf 138551351017536) (lf 4094042149) (lf 4094042149)) (node (lf 121509793800333) (lf 9298113888429124780108) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063144) (lf 8707628904894762926116) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443187349) (lf 7527136356769936703512) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 1004399484933111844) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 9003056039848619868208) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451504287914) (lf 837761893560336424) (lf 137451504287914) (lf 137451504287914)) (node (lf 2056415) (lf 778300) (lf 2056415) (lf 2056415)) (lf 17114783927)) (node (node (lf 127005875298439) (lf 100066161770526) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 8855274924974350483510) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 3288719375) (lf 123159127523406) (lf 3288719375) (lf 3288719375)) (node (lf 100949364644900102929432590) (lf 1004380791356112904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 127554355527716) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 13087801408) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 6715371534432717832222) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777863) (lf 1004399485335765034) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 114361557975096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 900827140743299136) (lf 1269907) (lf 1269907)) (node (lf 8523358263) (lf 9298023796645367906344) (lf 8523358263) (lf 8523358263)) (node (lf 15101305045) (lf 16376389748) (lf 15101305045) (lf 15101305045)) (lf 1121531563521933496)) (node (node (lf 57727112241161) (lf 109962437656616) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9150593966940080570422) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 97865930522636) (lf 15369543845) (lf 15369543845)) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446959) (lf 139654083887216) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 1004399483322499084) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 6789194546121779052586) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113260302033034) (lf 1134990677303123992) (lf 113260302033034) (lf 113260302033034)) (node (lf 66524816023593) (lf 1116979577059917854) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 950373882396278832) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 114362363281476) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302681) (lf 1144024269602144328) (lf 1302681) (lf 1302681)) (node (lf 4362543153) (lf 1008906378532012078) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 90169080578056) (lf 2089183) (lf 2089183)) (lf 17114816747)) (node (node (lf 128104984289447) (lf 16107044910) (lf 128104984289447) (lf 128104984289447)) (node (lf 7181279307) (lf 9371864826031473524794) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 1008889885857529880) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322191048) (lf 1004393985898496014) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192058063) (lf 114360618450986) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220741) (lf 100066497314862) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 8265006123018195828766) (lf 16711688377) (lf 16711688377)) (node (lf 16711884953) (lf 1062965522885083192) (lf 16711884953) (lf 16711884953)) (lf 16980549861)) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1135012667535654958) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 114358336749576) (lf 1876163) (lf 1876163)) (lf 139105000128732)) (node (node (lf 3959808043) (lf 109963645616186) (lf 3959808043) (lf 3959808043)) (node (lf 100344237589254090412032012) (lf 8855355995265201438784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 8560226080294565445652) (lf 132506789404873) (lf 132506789404873)) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 7315365937) (lf 123158724870216) (lf 7315365937) (lf 7315365937)) (node (lf 8117504253868195217548) (lf 9371954907919625748556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 8707655926492527198244) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812294652502148) (lf 10201096216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134152768077972) (lf 9298077831044803428376) (lf 134152768077972) (lf 134152768077972)) (node (lf 9002984002601856041108) (lf 950373881590972452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 130853695766576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988180) (lf 864793393975787578) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 1144006672784932904) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 1062965524495695952) (lf 1728667) (lf 1728667)) (lf 66528440393833)) (node (node (lf 8486322021408760414342) (lf 112160789856286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 7527136373262611120182) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 6789167508031340363788) (lf 7852564549) (lf 7852564549)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 139651802185806) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 1004403881100640264) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 765703200144965670) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472331) (lf 13826023502) (lf 13758472331) (lf 13758472331)) (node (lf 1107986675685277846) (lf 8264898036627138740254) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023635) (lf 1004417077522071594) (lf 2023635) (lf 2023635)) (node (lf 1085498367919587504) (lf 134152767569976) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 12550627475) (lf 12550627475)) (node (lf 3959873583) (lf 9150503887250951602216) (lf 3959873583) (lf 3959873583)) (node (lf 14832804045) (lf 6567671468958578475016) (lf 14832804045) (lf 14832804045)) (lf 1121530463204868280)) (node (node (lf 57728185999397) (lf 123156577386536) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 9372026953419035902006) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 936825693676208140) (lf 7047274535) (lf 7047274535)) (lf 3326229))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333678120) (lf 6862900447727854010392) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192777) (lf 116007872462860) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135037413930598604) (lf 801734196187250730) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 837759151492251678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242404392) (lf 7084369466302363254814) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901705) (lf 1062972119417978928) (lf 8120901705) (lf 8120901705)) (node (lf 66528306045013) (lf 129756331606096) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1581209) (lf 1144026468625399884) (lf 1581209) (lf 1581209)) (node (lf 12953518256) (lf 864793387331960878) (lf 12953518256) (lf 12953518256)) (node (lf 12986944728738600517712) (lf 8707610875103090622472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9372081034555501134010)) (node (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 9371900854828492554298) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 9529950222) (lf 66527500738633) (lf 66527500738633)) (lf 3260711))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550824083) (lf 7379517368183718068248) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898653896) (lf 116008006680590) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 129753781469226) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691192343) (lf 116561319460910) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184553) (lf 9371846796239801221150) (lf 136902151184553) (lf 136902151184553)) (node (lf 680011) (lf 114354779979836) (lf 680011) (lf 680011)) (lf 2023543)) (node (node (lf 1026913085091496068) (lf 105563317338136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172896167502018) (lf 1080980466318344238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 6272559594774731063308) (lf 1892547) (lf 1892547)) (lf 2089087)) (node (node (lf 1053944578863022218) (lf 123157785346106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114897932) (lf 9298113881832055013440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 130851816718356) (lf 128108608430249) (lf 128108608430249)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 7315169293) (lf 139651399532616) (lf 7315169293) (lf 7315169293)) (node (lf 8707854109071898083468) (lf 9372081013107238862932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 8707691955289546227748) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 1335342) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 1062972118612672548) (lf 680007) (lf 680007)) (node (lf 13577312604388730732592) (lf 114361155321906) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101715094462601) (lf 954870335869190202) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389140541) (lf 8264961092519480180776) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1099005866588143720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466164280)) (node (node (lf 31338833174565) (lf 131951999451166) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 7527172402059630149686) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 6567833600744187363340) (lf 16443580645) (lf 16443580645)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 3154436111) (lf 138552693194836) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125265038) (lf 1062965519663857672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630988) (lf 828753594928267302) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 43433863667727) (lf 16107724912) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 9371702681051725103134) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 1071979318270083114) (lf 1826967) (lf 1826967)) (node (lf 1085497268139327664) (lf 1062963868517138492) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220749) (lf 1135012670153392192) (lf 1220749) (lf 1220749)) (node (lf 8523309103) (lf 9371900844932887904296) (lf 8523309103) (lf 8523309103)) (node (lf 1810637) (lf 6272559592575707807752) (lf 1810637) (lf 1810637)) (lf 8389615723)) (node (node (lf 57727649128457) (lf 139649252048936) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 7379562422871689527354) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375)) (lf 3522841))) (node (node (node (lf 4764852231) (lf 3244399) (lf 4764852231) (lf 4764852231)) (node (lf 16107577512) (lf 9297870665461944008728) (lf 16107577512) (lf 16107577512)) (node (lf 132505178595533) (lf 1044951121422778380) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856700463) (lf 101166478721066) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039678052057092) (lf 1008913529518686238) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 9371765731446508404766) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 14966718512) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 134155988795496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 303139) (lf 1144030864524427348) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 954865381221548078) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 8707628889501600137224) (lf 15101272273) (lf 15101272273)) (lf 14020088513050675347516)) (node (node (lf 101716705222793) (lf 113261912113206) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535388921925) (lf 9298239979323086733370) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 792714902304587796) (lf 66527500509225) (lf 66527500509225)) (lf 3178801))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 1062946276330930224) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671562903) (lf 138549404860462) (lf 10671562903) (lf 10671562903)) (node (lf 4094124083) (lf 9150593953745941037086) (lf 4094124083) (lf 4094124083)) (node (lf 1007643) (lf 127558314950716) (lf 1007643) (lf 1007643)) (lf 8121147447)) (node (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1144037459110920238) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8781316788803793485836) (lf 1925283) (lf 1925283)) (lf 140204511707358)) (node (node (lf 3288686605) (lf 139650460008506) (lf 3288686605) (lf 3288686605)) (node (lf 112713566560397) (lf 9298239982621621616704) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 8560036937906308562980) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 131955086458956) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 9372063005305799114848) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 11006345252) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (node (lf 3691405351) (lf 9298275989428408090648) (lf 3691405351) (lf 3691405351)) (node (lf 974871) (lf 950356289538883622) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 12348522552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 1116994973108994106) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362559519) (lf 7084387486198430908456) (lf 4362559519) (lf 4362559519)) (node (lf 8389402717) (lf 1099008065611399276) (lf 8389402717) (lf 8389402717)) (lf 136905775456441)) (node (node (lf 26940786663433) (lf 11274666024) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 9371864823832450269238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 8707655913298387664908) (lf 15906676933) (lf 15906676933)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1004392886252634124) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 127554489745446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124955787) (lf 17046986878) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772715033) (lf 900806791724908574) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 950360688256548912) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 1099008059235991612) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 918844280247222307) (lf 1302559) (lf 1302559)) (node (lf 8523276319) (lf 9298239969427482083368) (lf 8523276319) (lf 8523276319)) (node (lf 1040479) (lf 6493992579054663139336) (lf 1040479) (lf 1040479)) (lf 16980599027)) (node (node (lf 92919941079177) (lf 13422362670) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 9150449853951027707962) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9150341748868272947224) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 14161117196) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 11408998442) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253525) (lf 1144021518340046878) (lf 1253525) (lf 1253525)) (node (lf 136901614297257) (lf 7822257243650597011486) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711950553) (lf 116010825252920) (lf 16711950553) (lf 16711950553)) (lf 139104933028069)) (node (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 1144016568389681198) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 8707691939896383438856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105067245805)) (node (node (lf 8560118005452542083208) (lf 136351656640566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 9298059838636526469184) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 101165002326036) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309875))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 16443138213) (lf 8264979098121896673304) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 14966489108) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 8560172052492199690288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 900827140072210486) (lf 12282224791) (lf 12282224791)) (node (lf 3959840811) (lf 9372026940224896368670) (lf 3959840811) (lf 3959840811)) (node (lf 1810635) (lf 130856849883196) (lf 1810635) (lf 1810635)) (lf 16712130743)) (node (node (lf 88859811120685952352403462) (lf 138548666662936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 1144050653250650158) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 6567779557548658819084) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 7315218469) (lf 116561118134336) (lf 7315218469) (lf 7315218469)) (node (lf 130306960662733) (lf 8855446071655795523656) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803241) (lf 6789167521225479897124) (lf 136905372803241) (lf 136905372803241)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p27024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18647e6485d8d2e21c4439885c9ff3057c1464ff78df61ca27e0c28d1f820a3a3c1c007105a1e0a298c6e90a6119460b186509feb03b40874f578a8e3d5a6a3c1b91a8d3eb61bd8fac903f20e440f47dd910e203a24ac7430dc21d9a089c1630fb9042e08984950215122623a84889ebf11d47af485f90c2217a7f9c4ab097a1ca243ec26910f93e6e373876a8a6311d42988f9a9ecb03bc15081a7022121f616a8f64855b0ab443e4f5189a63d427f8cfd30e313fbe2a480ff025a05127f6c4bb09720aba7f5c5310ed53fa61e585169fcf0d6c1bc85d107353f9614a82a305253f8e3a18f8e9fc302c409e47f188ea14cc3f848198a4620627a8c10f1ea21c62156c87f10dd0aae15584bd0559206639986f308e2131436688189fbf1c1c3bac5470ee93f76280850306113f6e23886cd09093f66374848c9faf10ac063488984d20b541474819890a206440f887f107221bc44488830e2a1dc47eac67d0ea93f4e2f1886e9edb14ec265851f1ed93c3623a8f0c9fa311c41ae84808fc7221c3f14fcf90de1c62436c88510d92086443882109413f3638087050af93c2e23a8f0a8fe3038426d848c88cb150c23284dd0ab11fbe3f887ee9023218440847758e7a1dd27e5c6e90a621d9a7e4c4cf1f8f174438d454d8992113c2a64fc58b7618227e1c09b00453f06073816e9f7f1bfc3944fbd8a52118c2ac47638be215f431c87410ec53eee4198fb990e61eca7dbc62f1db53ed637e86f90af93ece2968fa49f6314e47d7c7430ecd219e43588669f5b19a42184fab885619ca7d4c7470e8a15f273cc2351cf11dee2a387490ef53e9e23a852f09193e9623a848c89130d9c2444fa38b2a19227d0c3c308293e7e23a84889f3b20e441b4f9b81c21232047c2d70e5102360468009011d3e6629587669ed717c47b54f2f8b6a16547974f978db21b8c2be4f9584d20c127c9c73906261d627c8c5390ed13e3e13483089f1b1984332857c8f63131c23887b09f17138c2fe872c9f1320bc442c88711093e1e29a86430ed13e1637f80ff04d20b5c1574f83899a15427c0c37b077d3dfe77c87589efb21fc43e4f7b903e20e444187588fff206443f87fe9ef33be4770481b90e6206a7bbc471098212147bacefb1dc11ec6242810f103221fc3d84f738e923dc637d8f6f8a8e1dd27b6c7590aa23be677c887c9ed71bec2a385e50afa1d1c33087728dbf09a415746d78dae1b7c2be4f698e323d9e41b883910e93d9607d8707055d3d8e39987589ec3135c299848a9ebf14bc1b3848a9ebb0b2426981109eb7027432847c980e61f2443b878c8b83170c2e084be9eb318943384f578e923d5638387748e5f05842e1872e9ea715dc2b5805f03193d4643a87b590721ed27a7c5950c0d3d362ca864a9e97029c28b4f4989c612fa7a3c61b1e6d3d1630f81ea9e871a9c2ca85bb038e181a7a0c5bb038e21122abc4a70952155a79fc4e30c061caa79ec0a303d93cee29c87668ff720b43fd4f398f9a1efa79bc3f90816145a79ac3f70a2d07c604e81f09e670dfc011436386a211fc1b14f3189ae12fa797c6990c111cbe033818e8e4f1c9c254872e909721ac4254f2d8c321922795c131025e008a3ccc8790f313ca6443886c9e4f15cc3384f2580c607b42b5819084c7056414d82628efb1df40034f238b421922432c86510f22122790cf1b0c9d0dd61aa840906e91f661a8858f08fe0d921fac40507ea145a3dbc8770fb11e2e088878b0f6d1fa63f487d88ecb1d94280876c9e3f0d541ba4f1d8b6a1822434c7f910b221a23f4c8770fd12116031818c8f9b21dc3e4477f8efe1f323c4c55f0f12211278dc61b0c3a145a0c3c57d0046061c2be80230e123c6608082b2882f06ec0af8f1902de15842b184169e330024005818d0ad607b23eec61f03d9098606582608f031e043ee4f1782560c2278ac3550092169c1b84f1386aa01242d383728f5b0d0c12947858f0a1eb220bc18d002607b2208c41709fe1042788c3cf08253c3e77e813c9e1b135c785c53309193ab63cd87f790d61fda6a1c15f0092169c0b74b3f8c5202a40f748418efe21042af46518c4a07b2326c64d0ac619423dcc15b00aa08b40bd40c9910e1ee2063c0c700260322599cb3f1666112c21e8a28967f2ccc50884411419296616382bd05922962559cab31dad2cf676a87131d592cce50c8a1f088a282a576c0510b5e05ea575cb3f167a1b345994ab39db619f476e4ab18152145a555c6bf0b2e1bb20f8c61f03e1155e2a185570ee61444218460f8c1e2aac57685d315d5200e43088028c1f183c55985d11561183e2ea85d715f5183630785610c1906560d081951a853c262a18455079610ca21bc545086d3c1e31286729e0b189c0f64f038c4219ba780c30d07831d343a5857c87770f0425383ba8c43188c31085169dff13940904efd824e04a40114efb9062178e43f88188bc3178c2ad85e09df321fc41841df82be05840ef4ef78a8a0dec1e58453086510de1bd84369deb0dec2a1845908653bce3a487769de3150c22f85290ab13bbe3a1876a9ddb0f2c20646778c4a07c233ac6770ad619d2183c1e903da04ac31386290a2d0c16183851506093bae2d586170cbd3ba631e8ee78c8a15f2772c4d305861c62771c2e902413b8629d84c10a36154276fc4cd0a99026e04d809f0a2d) (q (ReplayFast.packedGroup 6 0x20bc3f180ef021e0444068806b051e078412f817105413d1e1e68537081e103409a8f46a18b05bc004818c8f8f1ff43e34ddd9d0611fc6ee50c38bfe1c9a860c66d0cd615f285fc59f06e142f64408754a17721ec3aa50b98e7220923c3c78710e942de2d1836ea16b21d47ce8550a167426409e50b186f610c2857c52f1f4e122c362835b1f0513ce27983eaa15b20f44008f82a03718fc80d50ab8162008a854c0430b460dca178c4e70bfe0bc439650a78a361304224835d090541468288484a14b0dcc2cf8412a147175c8014eed88ae3bb2850c6fb0ee51b0e13a86c28bf317e42be509f8b4e3c7a788c5390c8611840578f1095570a2c5558294884b22143ee87330caa109c24d8424a13b1864325509b9fe2121284cc04306e1425e40f8754a12b0264059506987d613cc3aa439f89a21b14248835b073e41a41ce509383061c242e2508982561d0c84450918dc21c9a847c05b010d42363a48f6ea117403428b50898ed21d9c28b859d0c3a192a843c4030165421626b80eb1ebd420e25c872ca103190c7c3876d0a22104c206804306e541f63ee888520f941fe381826d0d8541f6210907b89e6109a83cc09b016541de26a8fd890c71354431466387a2198c2185075825a09a47f78309060a1d3479e50738e6641c63798426a0df04b40a2506d8072021a825c7490a2d1ffe3ff848081fb03f48255061815e4182835c0a30ca141a624e871302213ca67e687728c431b14794442f8c4210bc1e9500185864002833c37b0865419626b8fd8a0c70d7482a5061879e103a82fc0ef0586044282ec59d0c91416e1e68516a0b3137c2ac50578e661d5282ac51b0d9a414e7708efb9df61202828c5e310621542405c80b1039120e24185e31062153a827c0eb0dd941362668554a09709ac06750498b460dc27e9cfd30901411e1e584309f9f131c3668523090a1ec42f1849f1f9d411628d86cd2087153c77d848490ef21dc24850418e7a1dda81fc7071edd40f62fa81e2a0570e3c4104f1983023c627c1cf830e293d1641e8f451eee0d6c3628490a0531b347724fad9ece15527c1c49b07353dde2e8871c9ecb1d0c1844f45900220f42e8839b09361c6a792c3c508412bb613482aa910f011c1b843f187e2145a43fc59906dd21e60b6816b1e3d21de78a829490e70afc8144871807200f4245486b8202018425f48638a4e1562430c2bf1ec91d8e2f2876290b714f4815485989ce3e0a183c163060d215628d8f7690a3116c7d6484f82c23d12421c1631e4920e60b18f44832b067c0ca426182ba09823b8c1a715d905de0ac81768aab14ec2aa426582ba0992133c15d04cd05ee0ac817a82ff05640bf417982b205e21b0c35106c10d961a88364884714f4211448588e21212240c4710901154e29d8552828315040a044278a7e1dc2212c53d084d108629e842082d314f4212415782ae05a23c3c8390f0d1e464358790904f21e4413477d90f21df23fac8790fe91ea643c87a88f8321e43e0483f90f22142405c8611015128643984a0907b21cc43846bb90fe1aea411c87f1045202643f88088fab21fc3ea4825910e20923f6c7ed10b520b63f6884e902b1fb440a47fd8fda1ff2409c82d10251e9641687a48f2720b43c947e790b21f9a3d5c8590f55157e43b855e905721dc42a479f90ee1e7a35dc8630d75157e41e855e9053210c2af4827907e157a27cc82b09f1209641384f8904720a427c44a1904612823c3c8250941001e3c38006a07716bc0bec15902f9153629d854ca07313342a7c53b0a9d122626b852f09113b9637b8ee4a00b139c8024f6188ea3d823ecc0330fb13cf60b18f3c908b05844224f5b82c63d6a783c5bf1e0d3c160b18f049de7151c779467782c619da1b7c35506dd0dce1aa83728d8711e436140cf88f6033a0b7c15f02dd063e0b0818e832305840c841e982c607a22acc5430ab106360b0818c831705840c5418982c20622248c4750921122e23a848a891f11d424743d386b20f4a1b8c35506e110ce2a28432870b0d5c1c241eb82c607aa0f7c16303dd07b60b181ec886b151421a44318a8a10c221cc54508711dce2a387728eef151c3bb427782ca09da3bcc5470ef140de39e8f7083e3058c0f84f4182c23d0259fc163167d3bc626e8ef0a06b00f404250338b8e1c9a818c4e30bfa1caa817c7470e8a19947b58f970e4d05162a48144891b1364299847501d61232816c37d097d40ae0a084f508451236372848ca05303bc76fc4cd0a7604447dd8edea04f1334770878b107540962fe8724a04700dc04250218b2e1bb42b68606a03f1cf47aa501d8db63e327ecc53308ea03ac7ec501b8c723f323b6c63f0dce1db280cc06b06b60ee280bc47f19a5203644188391019207e40f88829f7b150c7de50158b3618227c1c6fb05da20de394872d0db23daa3d9c53b1f0620dc419883910e621d43d98ffd89a60b2c03685d71ff9154629d8550a0270b0437b8718a0230ab43ac500f8a5211542064f2981a23e92407cf29101d40363a0873f0af92006439880082173eec08550078c7e401a805c4d10221402629584649ffb3ff408850078c7215f23edc86b0fb5023e37f86e1011d401637f82e10e593e863158fa0a0070b04800c6f70e353ffe23086ac8a63136c2984f558a923d52241c47109053ff624f871a9ff7) (ReplayFast.packedGroup 6 0x1dd4257873d0a2e00442ba801d0ace02848c981ed02de04d447d48f58aea159c32548f3923e3fec2ba801d03da1cf47c38547123e3fec1ac8775095e145c3b3862b06aa1ddc32990371fbe2e2413f8285060a0d3c0a98135047e103c21d88f51a7e248448e8907065e23ca69fc90512320cbc4784b898e7a151c48f8ffb06b21dd42578517026a247c7fd8775004202843808fdf171223ea490c4cb1242155269dc85f10692e268848276924345d441a491f82c605940af80a111f6003c00d80b30e7a14d43b48775095e151c09a8f369213167c2d18764835724240d581a1036e34ea484c9090362066c6a4491b9eb623f647e891b1cf924264848d3e923738441098da291fb23f470f82091b6923f6103820d1b0d022e33484670d6d00e601c808a91f723ec47e8e4f0426363247ec1fb03fa369247dcdfd1c2608046bf48eb91d638246ca82131cbd23ae475820103f6361a475d18d1c3d238e14a80cd819a09da470c8e111c636440ff8d8091c708148c248e19b6238740fe8e5a8ec31d8410082131c0d1d866c981fb1b0909062d0876481431dd47ef8e2f11f6028439e877704be468c30c919e8143097c18290370e7a1ddc3ba8705234638bc0a18619233223f4050876111c62484475824111c21a747168e3303f637ca470cb8912391d86870825f060a40dc39e87770eea1c148d18e2f028618648cc88fd014212bc373876122fe3f34470891f23123e1c5c4891a9c5f23f439e87772346186412f87750e0a1c0417191932342467c18286731142227c86048fd8e7a1ddc8d1861901421dd47ef82f51c5e466c8ca8fc711f938be2b385691ff52e262e98e3e91fb0bfc17b8e2e91f71c140c540a18e7a3e443ba8705095e1cf43bb90370a8e186447d91190d3218148cd864b0a6a19cc1e58ef70142145a47dc73d0eee186414f825f0eea1c143808fdf17120b8c8c991a1233e0c14325918f11f623f47734b898eea1cf43bb86192332097c81b8fdf233e0c145c48ebd1cd607ec7134b89853e463c58888fb11fa2e2480d85d3170d050e34c8f4e8143050c05080c2a32b058c312919503dd468e39e8f90a34305b4373828ca33f45cc8c0519d880611aa8cdc015002e3f328ccc5a122fe05ba8cbc5a102dd465600e8fcca0871304821519384a24646171834ea31f0bfc17b8e5ea31b36d48c5c1fd1cbd462630c85470c961a748c09079227d461e0f38e5ea30b085c700518391f623f47c65133a2661c6a8c0c62503d524260d38df291eb2484484832f11e945fe00780111f9945f64bd844d12e545ee2658550a2f31ddc3bc87051f51030628e854e817f030405f8022a2ef0114024848a9f8f064438285bf0ee5188641e8fb90c413eb6265844f1f5a3f1a8bac85f0d2545ce1828309026207b28b8c51f0a9d45be269810e8c43134c7728621021d45b62808503061521b6399871910da109a8b5c46d08d63d7e26b8f5ea2d3135c1df5167807e010c24551659f9a1de28b1c7390eb1458604c80c4a2bf116c33486b4a2bb13342a8515b8a2210328acc4ab09760ef287dd0fb1dc9414628d9050a2af1c64156875c9ed33da42a84ee78c323b9a8aac5dd00e6454e3c9884ca2a310ac235514f878a05a28a6c7870e353fc63668ff0a29718bc39c875a9fe33fc424051498ae6192a7bdc5230d9a3dec24251478c6a1d6a8a2c6f70de62ed289fd13f228e451472482131b15451e0f98209040e36428a2c1fb03fa366a89fd13f1c1635f41008dfaa27f44fc6bd820d1c01450e0f9820b040e396a8a0c1fb03fe39da89fc1f703ea360289ecb4917672ecc1a0833715992ece55c833916852d2688f8333067e2aea563cac717122ecc19b8b48958f447c5ad8331158d447e19d832f067a2b927c4d11f021d16e626585b89823011c78f4a919f12153a2dcc4c509a62a422dbc5b90b6e12fa549ca93099a304288cc597223144ee0fd82071c9944e632180b2a26f1bcc37b89e29ec7348c3a98d26903f207c7b14ba58de61bdc5d251358e3244ce7b3854ea1371b3484d513189a620f47dc871b093e043a897c00b03d944b604e90e4a25713143668523213544a61bd845b077d434609590d0a24f43642a840e986d203a47b051258c863bb2891c2691fb9448616d86ff1f15447e7dc88331dc144763668718a05f1bec7b7902f0ef13efe16d8fbe800f1ff4003511b8146008a421c0a3108544662ca8764a22f157c3f951158c3e3c8a887c6e1069e443c3b25113813a07b2888c05f2045443e3538726a03b40743b9510da036442e7c68772a213438429c873d0ed216742a3812b1de60c2c3ba861902c612bc7e6910786b2145a882c28b0e96440e2d286eca2030b6487fc251069d43f681490fb9ece3b8287cc6e30e4d43de28d854ea1eb19a421850f385ce3e2a878c5390929433e2da8fa884d70a3c14a826b02d6433c01150ef8a2e0c2c054c629015207b2876c4ab09521b7a875c6cd219943a60968fe2a1cf1bcc38c50e58ac607b22fdc5ef0bf615f2871c12b1fc53fee870873d0a721da42ce87751ff61dda870c73d1e75437e13d8308a1bb167486dc6190af943667b38ee4a1af105c18250d590521fec1b050d38016433a868c7490611433e29b80af1e1d433639986f30eaa1c5433e8426a1970b2c2e9871ca193180c39650c78a6e145a0f0c8331f72))) (q (q (ReplayFast.packedGroup 6 0x2d560908154969706d427d917502d6057c672809d1696008c2ba81ec9697150c25b8549094a0554593c07b024113ee13e84fb164e2d2c0f7861f026e47ba5a5c09d107247ba593c50704fa142418444fb8a12141c18684b5096e0abc8d641b596aa06d414184fb02de158c0f6809d22e913ee27d81b505061424020813c836b1eb411c81b5169605ba0dac50709f616842d2859b0ece3d8c0da8b2696ab2d2c0b785a123c12d2e020804522e92b0666b8cbb03ea342233accaf03f633ca138c5450a86467211cc5450a12141c2a3823906162da4845827104a219d46348ac10a8a151c33a8549138e26ec8c282f90672474467f4ac18a8a151c33a8c690a9232dc4e389bb230a195419c8ac084e31424283823906162da462182d122fe422c0b084b5096e0abc136918f04e2309c5a58ca9190606b465a81af185632c47a98c8896971424283830b231e08c461e8b4b00be06342dd8b5505f226ea5aacce119ee06bc6464b4b98522d2c0fd8c33035a33825a5c5450a8e323464c820305f2325c5af8b550d4e19545ac42718a12141c11c830b231e2da462182d122fe422c25a84b7055e13ec1388b8104fe31a4612816f0b421dac7b18b4a984b010401d8c6518b230940dc8ce104023132612cc25040230ca62ccc59040233da632cc2b196206e46544c438a8e152489e8f8f23ea447c19a8b8a91ef23dc47c857c987b46348f04b818b7606ec2cd90c484e315142a385bf031a19e400491da847308e4684918d0c3e07ac283917304e207b4005801d170202748dc8c60970316848f98b5d839e05ba11ccd091a46422c27d85070ed2142410c821504722d2c7b18315193a09fc18489ba84732d746328c3d082e3d6c633823918e92d7611e823716ba3d6c6214b5d9932105c6524b4b8a8e15245a58ac9170230d419c8b5ca3eb151c2a48f8f223e44f456b51f38c3e058c25984b5082e16842e2857ca3e307a40f5800b23b547be6308d090432348a675d04f05191eb63d68ceaa3db07b418651e782ca058c1864cfb813a044a65accb5195607fc67d4cb583f6085465a477182b21dc2672c509096e09bc06747ad8f5a0ba48f347ad8f5a33928f5cc9d1a460854684519580be0212672cce523d144b62b581ec99cb465467285090a0e010413c816f225a0c328f4ccd7193a081c68451e78686150c2a48154a3cb058c0f785750045478e67d8cc3041632328f0cd091976080c69151df8b4a05ba8eec041232d476e2b1816ea3b30ba40aa51d7813a07a28e9c59b18a301040b74c478b76062a133c6b904cd30fe8e98c4718a2081c61f51d3a3a6321c1068c8ca3ab004c0f651d38412084c66151b984263272644c5bb0b2a46da0dac1b519ad31c62cd81d5185f00ec0b741c9839231c2614cc29185e3222672c343237130be61781b119c9473e2b5864aa38f350c20751bb83b61aac12e4d1b8d4e0972675cceb068a34220dacceb036a346a8dac5bb031d46ce18f89f6a35b151c2a491bb235a46d48d78ae8a35b46ec2a38549159e2e548d3c339170531c62dd805f031d2da62a38549232a469c8d68b6898db16fc0c54b4b8a8e15245c08ac9067e2d2a613c19318da31940d781ad18e2471c613517f896a12dc8bf51a7a36646568d39194a367151c2a48b6915b20d045e14b698a8e15245b491b3186a473a8e8c6551581473e8e68abd064e2ae28e6c32d067e2d128cac5470a9246545af832d157546562a38549063e0c845654f8f8a8e152489e8acb232a2d32649c41b1dd530d628485071f1d30a661481b9035a324a614cc35035e30a28e5c05f0319472602f8188a38f017c8e2c5bb03193d8e7b18d08a387013c03951c1a3822adc19d8b1ca3830d0419e8aa6a31f151c8c791c106820cd459151c18a8e152455b8337155131a68e08c69047a32da8e0c233046231d28dfc4fb094a09f413f8fa49e733ce48cc51bb8a9246ec8dec32d064e0c8456651bb8a8e15248d38acb064a2d328dcc50909f604f42a1854901be05528dbc18d002e15f2594c339165146d619f833315b146ce2a38549169e2af419c8b68a36301448c451af86622f0a8d6c335066e2ba28d5c1c500be46a62df818ca34f151c2a4832b06520c7457251a580a205f2845c5450a92031a621d08b1885468609b828aa33f1a148cdc5ab0bb9466602a823b231146561988b5ea31f151c2a48b07960e2c3c19c8aa4a31b15142a3869d0ce946262d8817aa30b151c4e6513d8a8e152489e508b8a8a151c312908aa2ff0b441594677814619da8bac50909f604f288cc289027943de26090f6a11716fc33c507d82f617747fdc82d0fa53f1e2df88449f570a34243828a9d5b00bc1b08ead01593e46033806308653b9e30f8f3c9c9f18642df869b1f5538fe1d58f149c6701cc717c7fd0f29108e1bc84430845300e32b844702d12ff65fe8c0d089a112c6014e2d8c32191a5fec44d089e2ff2709c667070210c26fec52f0796115c320836b081937ce29a908a9b4b0eb42cc803d06e535fe2ca859d0e49352626484430a9d34fe2648554971313241bc84430cb2155483e882e9243133c2e890ac923f366c70582171ced098e35c8262920f00f42cc83ad06e123ee30f88f58b42192a050c73d1f2214e405048f381c2122a050c8f3123e3fec3ba80210e023f7c884827711ea151c48f8ffb06b2) (ReplayFast.packedGroup 6 0x20f436291ef13c647cc15b87190dde239a8c1cf8d0ef1239e3bc91831f1a0cd447351f3a1fe350c14581651f1a1c043bc51ef8256278c3a48ab11de6194418551e18d8a2e1a588d1e1162147a618a8f6ca3c30f548e682d123c2478c4c991e91471451e18a9146a3d30ce44f651e38e0e0d3c3bc866923021a743518f69087e28928f0c3d5239a20948e891d9933a262419b8984a3a346b48dbc339236d473616890d6a37b2aa419b8aa4a3730ce44b651b7868226ea8d6c9f7066a273286bc12b04d23f74182828b027a415e04e8041016520961688fdf0e0e3d5c1a787790cd2460434e86a31ed210fc4f58a2d104a26427b4cebb1cce080c7674efb8d9a18d482b4bd78d9a2f5a588cb1113b21bbc89b908d1ed202844f04b1193b23bec86b898713c2273c19c80a113c5233615b82cb069e09445538b1d06722c42465c8cb119a2b54886c53921c21cf43b686db221a1da258dc0a121fe2c6a86bcefb21ae261c8c7c9e3231b0d044dc517f84fe3a5286bd10913c13bee28e84cb0aa220cc41e86cd1df61c627b4c987104a273a77dc2b712d60b2c87f89a0982732b417c8cf094a7294c0a48a0294a7294c5014bd78e66132c28e855110623df431a875497971474224917e8e2f41941ba83ba87b73df42f18525098a1b3424083db0e2d2e1e224835d1df6153a529ca53132d2dee3798f6894a7294c51d4b79886a10e41bd846e9563151c3a48ab10615294e5bc8a53099614942a888310bc62dec06880eb1fb62e1c609834116dd2e1e0758f5717960cd45b748258a4a132c2a884711c5a1b344124b7b970e2eb45bd4b87970e0cd44e34af595ea3e925d6c2d104d20d3c15590d705152e1e7ab89f0904b20c47be882f0a8214940918739104a0f6e1ed875496f3277419d89c695ff0b0c7fa4af589ae21da529ca5315fa2bd45d68aff17ae0cd45bc4aff9eae308c1a08b7895eb0cec5bc4ae39e2a1242529c14f14a52b4e0af828a958b11245084a53970e2bd428e8a5309a61544419883d231a2b8c8c78ad31fbe2b1457f519d8a7223ec3b585150e8230fc09e518f89a61544419883d1dca0ccc36290e115fd46368c690e315a5463677291858d8a3ec25c3d185170e44248a75185a1c63f7c5bdcb7b06720d045ac4b7b97b20cd45bd517f872e0fba562c33715892e1e5c380a117b20cc45d74b8786720cfc5c351758a7203ac3748876a2e714748ae514f948e0cfc4ee50439fea3eec8ae4aa3a0862a8a8a5c6cd1fa545062e885d3134d44f6192831f1715289e8de8a2715c9195e32b914e9f03002400580c290bb137422c8f8089e7217438d44ed89da13ca245c52d09aa122a888c4d305921c6a156c2ad0ea9443e22589f8a1db383c71a8e4aa1971bdc3798b94a18b0d5c23b84bea1733d3c2ca91cea08b23cc26d90492089425e7518eab07c636aa845c26f211536866d0847f1ae1422e07a80ce9cf73a8c6d583df1d4d39d60b281610561375e73a8e7b08fe375a757c47f1d89377e7578ddf08fe3a8a800c37f00d1289e18f90008fff016c01b80888e3b11342208a268e2f11c4290882280f31ffc1cd407780ee000403c44938e2e124c38e4fd38a4213142e8835d1fa61c72831c1232171309e2628c26a0c30a5414586bf04ed417e46588cd0045416618f8325139d415646d88dd004541160708f0aa0873d5c53b4ff18a4a0d747f8500f8a5a13540758fa4a0030c6c1908ad69fef05848db486d8de621b27c7c52522953dee26490629eef134c8654f6389923dda7a9c61f0c953cc61a091cc9e57146c8214e3583e64502549c5b915252ece173910e96932ecc3b78b489c5b130482a4e0d89a6400235dc4d320bd11ce23986ba890f168c2434df7838a44420a1c5b50285356e05181e89a9b0b448764d238a6e418267fc4df1fed21462a38850903314fc40c44838982146c241475d89aa1d7267bc52b20b133963a18fca98671534227883510be1a5a382c26902da05ac61947018e0a1c047d48f8d0eed10be23a8f308843110c1bc8420814b145c052842e99c31c1c36f4ccf852a0a2c35f86ec99870d54299848b81d6122a65bc6e10ec932d62608f7a996318d4318894a91e714cc4794cab86aa0d648074ca986aa23ca653c74f0a2d309e3668c26994b15146444c998ce210e2641c1cd02dd06ae28a8768832b06ac64181951bee06a46a64c9782ce238410a8760991b1d0c3b44c598a8e11dc1ab870718b1322629c835908ee04ac3a1851691e7136c4794c878e7a151c1ac84770a72049428b4c838356356c70681991c6931d60e78fc098d3073c8e94c678a66122a632c4e708ee0d5c37f8c5981f612fa626ccfb0619310e4a7894706ba256261fc09d03dd30f6164916e98670aac0c081831e5630ae1e08308985338b4323861b0ee5309e291909709091d76293848a890f121c1b945f98bda17e23abc75709da1d72612c6310d252e06265904496d304dc14a4b55847247a25a5c009002602ca27dd1e309f6081c10a8cce89f7321c1078c9686eb010c2cf8374836b08e40da8c3f09f6330c64381fb042a329c67d8cce89f708e40da8c3f09f632340fa820f190633ec64b44fb847206d461f820703e6478c67d8caa836b150c2a481b523b214242838b4b061606d427d91ad096a150c25b8549094a0acc0df8b5496972d2c27d91d722e9)) (q (ReplayFast.packedGroup 6 0xbec1ecc0eb13250bee65a82fb07b1078e075899d130e0786168882483bb05c40688a5303ba078c27c81e1119a21e4884897e919b05c40ee81e301a213e45644877887e03020f0c0d109f221dc075887903c21b344bb487781a213e437b80eb12ee2e04895843f11ce0b04446889112ea23345788b1089f303cc8b982c31f7645ba0f1c97902e207740f180f30dee034416184f916120cfc43b4b09a2120cec5ba487791ba308227cc1dd02e2078c0688877067e13e243bc2c301e61bdc7a886c521c20cc45e944f986622f520f1c9790dee0344161912b01d628c20eec17114a607740f184f912d50f66265851d07b113e6529817103ba078c27c887711f3438c4bf42ad855a1c6243bc87701d62f5c1a08a64919f027405948779eae260227cc1e310ee0b440f180d101d6209446784f8904b20948f144f9899614742a08a85152e048c39c83d988e22e047ed8c2707b2206c27c48cd84a2259a0f1c4cb01a245cc4198fb91fea0adc16588cd03c623e4584834123ea0d3a584cb1b21fe2c7247cc12b01da132c068917310663ee4086806b1fea0b2c15b88310bc614747ab80eb04d2438c1848b1506822c341288269060a058c59088f916112c56134830502c62d0460b896316131c1424286c50519078e46684cb01a245cc4198fb91fea0b2c15b88310bc614747ed8b1522e620c42f184cb0a3a03447ed812b01da20cc7dc810d00d63fd416582b701d609a418481e306822c241288b2184d20c140b182ab030623bc1e087052079078e134830502c60aac7ab8959166e1c141288183051a078c2cb83c0919b132c068917310663ee47fa8b21166a0b2c15b8b1b11992cd626580d122e620cc7dc8ff5059603ac8e88fdf2202209459a4b21899603448b988331f723fd416582b71062178c28e8fdb16422c5607590ff16292c868b988310bc6132c28e80d11fb62c8419c834101d62d5a590d1731062178c265851d01a23f6c4198fb91fea0adc07591e3179e0cd45b841dd92f2294c0ee8b211eae276a590ca5303ba2c844ed90e3147d2c860b880eb01a2290451887330c6a309a46ed1851ea1077639d81dd11ba2e120eec2d103b9237619a8b4683bb077446e417182e226545908171067627128afc53315c73c3457151478b3a1bb2578c66915e1449e72f8e4d040e382285ac38308713ca639e8768964305c45908994980b14cc28b4b2182e22c844bc41dd856e0b2c0ee4b2182e2294c4ed8b2106720f548e682d1180a23745204c0585960b441ea91cd03b92c861ea91cd13dd2376383834f0ef23a7c8c0869d10c3395c1018eaa8e7727bc19c833516ed077687f8b0b066a2c820b8c73b14a605c4430896509960774060844913190776419883d1dca1b1470685c705861bdc26581dd131a175c4c1486191ba218443c4b2d8a66124246ec86111ba2b22473c44912e1237646e908d03c21b3425486c51e1625da430c8e722e620cc41e8ee51c1a0cc419f89f70d8a0b0c07984cb10663ee408886f70a763ec443084710d9a12841c78c0490c3132c37b82c30b8e07744198fb9105e1f8c1ea88db067614cc2488f150526097c4308b0e91cf45cc419883d1dca1b1487084cb0dee0b0c70685c703ba03cc7dc8111105e0cc43f1853b11ce11c436689f5094243441c7825f10c22cb2473d173106620f477286c50662236c19d8f0b095242344dd41718e76294c0b888e712c92bc6428915f0a220f442f98f2891cf03bc16184cb0a3a239c7b08e0d1dca171c3628f0d133614e43b387650a2a18ac09e80ab06ea1544418883310123ee435d916f00d60eec21d845b07de0fac23f83c515e13d8628e90b491cf132c28e91270d8a1b34786899282e305c447388dd1ec12c4619f8b1091bb23743628fb112fd239e4738f6182e22b22588c33115092b26198896c91cf05c446e86c50d9a3c344bb48dd83c221e619f898083c3132c779866903c2030421f897483c31bdc419883d0e32404c15b90ff12cd05c68b9833f106620f47068ee50d8a3c3426586f70d8a20cc7dc882f06621f8c079853b07aa236c23886cd10420ddc0b889f521c227da0b8c6bb00d60b0c37b8fb102e229320eec25103c105c62e380f321a23bcc846825f09520a8443083bf077a0cec0b88b0d0d4621e40ee48db8676270a0f0c2e303c1233e5eb833914f921de4b6897f06723f7c4c0473b94a6239c7b08b110a660f544c382d110ee45d436286eb0dba233c46d8ac90a660f54168917510ee1b1437586dd0e76233a46dc3d5239a2622467c3d5239a233c5728b0311b623748c14ae58e7247a2467cae5119e23448c14f6196223d8478686dd0dd6135c66183d5130e47348f791d895930cdc564473b8e7647a26f4c739228d239e5298b1107aa239c8f991cd1bd246e41ea853305a221dc36e86eb1302224444691838e0e460a6f4c3d5239a46dc1ea82d1239a37a422489e7066a26fa6f4c34f04a246b404687070ef21a8c7538de90212359a8f9d18d23e547d61288b04a3e747cc8fa408b81161aba8fac9cf066a26e28f9c53308ea0f5409589e30a8e1d247798ab10a2e198433483d291cf2c4426b8f0d1ec2330c37586dd11ce47bc8f9834106720f548e689baa3e70f548e691ac81fb049c07e51ef85a247ca473cb111ec23c3436e86eb09ae330c2998475231a147426585511066) (ReplayFast.packedGroup 6 0x27f4772880f0cad0ab65fc835309da2104296846509ba04ac07685411eae0ab4501478790123df483442ad89a6281c4e889ff0a4a1bdc16186cd055a1e1a5fcc35309da21041ea8bf91fa7274477ac33b13792fe6296812b0e92150c23a851709ba1c1c8c1877315620c2c31283d291030cfc44042ad887627fc1568a068f771b34503478788e2134c3dd871906ee1e1a420caf11411206e4208bf889db0d4c40d8f57201e3fc41a983d50256202c77a89f8855b148431786cd21361c6415680d110de04f440480ab09d93bd64ff8fd30d8a3ec477a4ff186a6206c7ab86f51fe2403e16189d09fe30f541a9812b1016206c7ab89ff13f2134c4e886f71fe2281a77dc62b07d13bd68a58a0690370d4c77a82c31036220687189d0903727e41a9812b07aa202c4ff8a09140e0d7429084d30d9a120440d88811df53bd61a983d50256202c77a89ff201e2f8419f90e31719403e290835d230a134c24085e310de452438c4ef586a60f54095880b140e27fc4fc84d322923fc2405c0eb1de90fb640583ec9deb14b409e875d89aa459c3ae4af1868226f2420c34116cd0d4e1a988410791217605b89ba90830c7c1a9480d828213dc838435386a627923ddc4d30e3221bc43a85e30f6a120480c811086a70d4c8dc83310f471cf481f89d08deb1cf445288a7203a280a378c7990f1d1bae18f89f486a70d4c2e7c31f0791155e18f832d13ed122e18f89f087930ca44dd4353940e0d4c8dc83c913ca14b423280ed024614944ff8a0308e21b341ed862f0f762bc40a083c3078a02d477a89fc87932794269852d0e7214944ff83c908e21b3440b881b03c222041e2875513fa18bc50184418cd211742ab8558879314944ff89f90d9a3f421a9c9e52372403c24586eb0dba0d4c16186c501d61ce41ad84d50a4a14b44e8870708821194501862f0eaa20341e44441914a0d6c1aa85250a5a0f5484c89f9027a14548858a030c5e443c49090bc879314b42328a03230627f41e2844107c90f1e383877286a7403c36289e50c6a149407684d302461ce46f482ad10f6220c44084990dea1bc406487b5107a07840a0811109260d4c1e283c707920cd4035804f0b8e228c4fe80bb10ba1e8c4fc85cf108146e64f283391411460e296917588b215628b9c6010d6145263798a08a2570cd45b050ff848a26f286fc1f31c3d431637b82bd0e3137a62928de8a17705c4859c13f02a9407629c901b8ed2406c80e509f81d640f27b0c5011ec1425e124834a999f0a542ce8ccea0c71b343ac4fb3865a3eca824c5130279407639e85390eda407479d503d8dd63c2a810c329064a2d1a3c1c7830fa13ece1948b7696c72fd41a08b628caf110405b86569ec3145409e4171829e05c27a8c5c1031d3a9e28784be9cf715bc2bc870b2189329e2bc857506b2329a64cc56f06ae15d41ac8c98996b02640618c27801202ca610c1cd10d90f6e2a081230e720f6a0b8c15302e13046024909e97af1a6c3b94bd5825614e43a190df1f5d2f3e2ce8f52970b18cc34b43838706008a0b8c171170a44245e78b1b14812f4e0548516979f05c48718b8582e21cec7ef89ef0662276a471c8e305192dd604c80c282e305c451f4b718a661244786882521652d5e29980eb15e92d060c4818b00ca17023aec4d51f6641243ae4b378aca452258dc341067e2d1a1f7c16504e6061a1f4c3e909d60fba58acb1506720cc45d54b1597aa0cfc5c2417182a62c6c58a817083c713147ed417183c62c6c0b8862f166e3b6c0b8867b0ea20f543264b37826e18bc33d875107aa1c341ec82891d82370c59ac2131c512c860958b1d8e920c2a58dc0eb03c52c363fd87c502ad05c61a1813f02e12c2630f81ee91bb12a425582ae8d7b1af43a7437f86fe01fc1de41e382a6078a465c05b010921e62b185730dd921b62d28c5083c721b41a1813f03ba18bc58481e307aa21e458a8eda90db0d0c09f81dd0c5e2c242dc81e30ea20f5438686c507b2232c15b82e3069a09ec76090211d1a23748688ed30ba61a144368b3a91971c34584875107aa078c1ec8343027e07743178eab1d82232c09591cd161a3bcc3a490d1061609fc71482131eb6370a465c70d07aa1d441ec88ca962b1b345184b118b46010c78f43d987b2451a584c15303c60d0c09f83d503ba18bc58488791d820d347468ae3040e38a246ec27b11ba3a62571c533050a2b8a584c343027e077431781e307aa21e44658bad16112c365868a9d067e29ca586c2c317560d045a34b099d5625e416189da919718bc4658ec096071c1c3bc4af18e72078485d4ac9894a145a473c74703dd237617b89ee919b0cd44e248cb862a27ba43cc7510c9920962ce859f09210f662b285730c8d078e1a1813f0cf605c60a9817083c31504831417194a605c40ee899512ca078c06881e10dee0b0c07783d911ba266a1ecc4cb1312266c7b08ee50d8a4384199899c83c307844cd90e3130d0bee1bf83be83c303ac0f0899b130e03ac1ea85390eda304407382d1026e44041a791bd05960bec75386a9212d0bee1ea843b131226144c181e70596395c4678e7a83c3078417d8fdf13390bee4658ad683c32b540f08b0283c7078c4b286f701a20b0c89583d883c7078c17d873301a203ac4c98b81184e0f7471642fb933a3d5c4c341e383c62624399853b01a2)))) (q (q (ReplayFast.packedGroup 6 0xd9c4ec8fdb01a204f414a80ab02ce18c410d822713710dae36286cd04da0d9e29b812b08ea484c0758f35092109b646d89d884d73d5c0914169824644247ab89e10676272a091c14f099605a44b6897b04d625fc28f91e90e7220c47be833112d6048c4b983db0c5e48544bb4123899609ac4bf91e9105e0324198896b0a3e20c47be82d11066200439c812312f61d6429b851f111a224426585410d8a1b344bb848901d625c47d38491051e174422784a706b60dac136839b093a125c1bc8141104625d405a83c3218210e2135cfdf066225aa0b4c16904d60d9c050833113c10d9e1358fdf066a272a135c0a113e905a60a783430a9604fc0b4826b05b3077450f426b82d2132c8f488311efa20cc28f814f04d61ce419882d913aa0f6c31789d90eaa14cc07586c515ea3c3415b89ad13a50b6626591e9066a147c4188f7d0e723f5436286cd2032270a135c4cb23d220cc41e89e904d6273c8148ee51c1a13e44f686c50ba2034478689e684d727a413586c50d9a40644f6426b8e0e18bc22684cb23d220d442f88311efa147c1a1854b0f0e1d543ab87310ee6194c106869282d305a419a89c7099647a441780c901da05a40918141016a0cd428f88311efa0cc441982d913723bdc39c8fb9107a3f5436286cd04d6267c7fe89be84d70b44383826a85b3147c26591e910623df40b483310e7214dc419880105b2275c2238fd50d8a1b344ec848901d612447f389d285b305a419a870715ca1b14366836705b209ae78c8899112e09ac4e143678d9a1b1426591e9105e032407681230282147c41a885f10663ee441e87510e1a0b441b382cb0ba63ff47fa871b01a212640f0839f144a111c20e824b0d290e7e2a5848922d6283430684471d490d9e36285371f722004265870d0a9626ac4078447091203ac23689a7228218341cf8f450212379a0b4c4cb23d220d442f89f102d202d442e89eb1dee279c2e8844f137608f4113869482d314dc26591e910623df441780c90a3e03b40a084f702d227ac1e589bb0676273c383885b13ce114c1b389ed0d9a38b43aa835b23fd216e26591e910663ee441e88311efa147c7fe89a305b23c6442d8fd58c621d5242dc2d9113e228436286cd04d627b20b4c4cb23d220bc064814109ee13d4419883d10623df43ee851f088e216c21181690936279c7ea86c50d9a12244f652158eaa1b1480c40fd81ba03f280cc2d116ad09ae075826a9fab3f5438a48118d9a1c523dec3cb08a642c228ac5390c860f2c22b8eed1c263e1c484900c89d703b44fb8123099613ac05b89cc89d705043de80c9102220bc2a790f709d628e42118f5f142d011e288841308c214542888047027937f66fe901886cf14dc1b38f5f026e103a87ac3cb08ae43d2909c0eb2179457629b8481090a0d6c0689049a092103a5c2c6e901d63f2c3b2851516e12aae2e98b84951f15542268a8f180e146c8ae4273a3a62aaa067c273019d30ce2e88c329f8712c407c8fc2a007174c80152118e7a249c492901ca41f1cf47c347018e023dba906c59f1e3d46be39e892d12564072529ca5317cd469e09591e6970b092c5c24b95a34e46bc5ca4a738d8a4312243c2bd059229ca023c415008e121a905c44f0aa9481e29a9206a4131fb43e952078c863bba097cee90ed5036e06d812ea40b0ca41968b4ca27b0cb489e5203833e46c27f5c16502c60c12783c6e91fd51d6618a8758861f1c1c3bd82b51e0e0c3a900c379087a0e727cfc59f0b3a3e7a8ffc62b081947f62cf8648a3f7134c16186f722992d9e5e0833516cd476e2b586488f0f147c265813f03ba18bc226854f0f0e20c28bbc5770c91459e18a875aa087147c821511d97720ce45f550a580b6008a851c4c52239422e26790a2825f04bc84549b1a14a103a3efc041013a476c0f647858a461b347c940d584c2032c3ef878501aa034c0198e2c935b113c7a24871935a20c2124c249049a26c225cc2d319c10da604d83d280c7018c061404b86d221c48b3917700951106220866908ba13fc280843109721dca8fcc969048e25ea8fbc4cb23d147d61b388f2a3e712b428b51ef8a463e4a8f4c51f0aa1478e28f9135899644d28ecc0d11fe9202e334887c82e3202c0a88170a34f0cfc8d351cd86722eda8dec35d2379200e290835d0ba2200a8dec4c50a421202834d0690a2d443e362888981be2222816c70920590e8606f83a111e5411629984db208a21c4090487d8e0e1dea0b8c171140240840b88a011016443c43e9185863e27ba1d0c54701f61c1c16a842f07423bfa1b7c59f06dd460e29c90bc9007133c40142dd81f60b7409051759eb60c2a8abc6f722ad452e07d808305ba3bfa8a4c249135d443e0b88fb31401442e2928f92a17b04ac09e50bb8dce1b6c2be509b88ba218a405c171101642ea7c1c0b712d121be3bf879a903b13748ba4803890220742f1880310de3e0a838c5d3092541a63a48ab1061618a41e950198782145a405c80b055a0ca44b44f33865a2602405c2ad12dd0d4e095880a855b3ccc1a982ad1eae403e194832513713c9624d8f249fe30dd409e4f3390820ab25fcc3571e6526b67be875690830cb422c480f935a1b344da47a3864a278a32bca4d09db0cfc4f0445986522732156c3530a5a13b426e884108ca0ab47d885590d8a116450187a3137a) (q (ReplayFast.packedGroup 6 0x15c0ca80531f0e1d0c19c833f139d065602b841f029e014c02b91b701da1bcc2a58343027e19ec0ee8541032a059c1a089c304d235341828cc302c60e220cac05300ae46dc45d88bd032a0e2616880eb06d70dac1c44195917a22ec0298057236e132c51b82d11dc20dac41989b507123ee416591d882cf132c8f48833107a20c42f1882f0d9a1c5438c82cb02cd015e0a780571302065402b854b029e0d0c09f80530cf607749078972832b015c2a5814f068604fc029867b03ba25cc02b814f032a260220ec4750a8a0f2c22b8e131bf909ce26591e9106620f441885e3105e1b34139439f8a8a3fa21c4c2690a6e42f4145828f0162477a0cac14f032a014a139d0130437059c38a41958a8e132c4bf91e9106620f40ca896b066225b43a4821b2026464c4b341959eae25b419a89688223218474f405780ae152c0a78343027e014c33d81dd0996288c45f88c10a6e04443218f870a2a1d9402385110e8628bc362813709d610ec221840d142e0d6c7af8a390a36414a088c057139a044419d89e28223015c2658a4d23d2014c2a5814f068604fc33d81dd144627340ca88331f72147c29b88c1117e03b438682d104d235347f6836b136e0b2c3d990430222285c068806b08c23d7c85e8273077d0dae13482ab02560c2429b870503060a3414583c10b3a04dc023405780a6152c0a78343027e19ec0ee805706d60e244ea833b13810e262a38537071204ac3a4908d061612bc5e94389939e0cec4dd436b866a0cc44dc405780a61c1c3bc86651ede3d5c2a5814f068604fc33d81dd05a244041a7869d0d460dac02b89e886d71444280840d08260d546a18137052a0a2c2d181651f51015e19a89c080a7014c02b914f00a6015c265836b0a3e47a441885e3148e0ce41a08b59175a03447ed80eb16dd0dae029836b148a0ce487189f086d7015c0298a4682d33cdc3b5405380ae053c265836b00a605a428f91e91062178c1c48bad01a203ac7ed8a6506822a5a0b4c36b029e015c02988f90711043601987f506c1014e1b5812b00ae053c1a184cb0a96043402981690a3e47a44178831106622147be883d083a14cc90980eb01560e7c8668ee50f0e2e7a1cfc54b0d8a2dc4786846f092e12220b4c10d00ae0e7c0b486e90cad0e7e0868057093a107c1cf449d8d8a05a6086836b00ae05a220fc33f2319014e086836b00ae132c29b805323d220cc41e841d242603ac7af8497083e1266362849108120ff42444497889e274c19f8a1689133aec3a98ece883b132c8f48833107a20c47be882f110a147c20e90cd1dca278a20ec6cd13b20cfc51c4053821a0dac02b834300a603ac7af8489083a113c50a441d81d63d7c2658555083a20cc41e841f9dca107a244c7430dd23f642528366883f44dc4e985d10e2910760758537242611f417a86c51f4e1244252840907fa0d9c75d8ecf063216243f588670da61ae474b83031ed1014e08680ed06d6015c029844f088e05a4362839f067e27644e989d71dc21ef477b882f0ca602d4064888510190e7e51c90fb13c505a61cf8fb109d9014e086805700a6132c2aa8833107a3b948c74053821a0dac02b86c50996155441a885f10663ee4417853707aa03b40958541226e0e7c19f84ed13b23bbc5ea847100a605a441080d10ca619541bb918313ae0f6620183f908610e7e7d88a4c821b0dac0958057029e132c38690e3224609a46a682d106120c141558fed175a0d3c39885110e96105c068813701d60a3436286ed0b3a168c2cb8415021a147c8f4882f106220cc44285e31efa20f47ed8755219a18bc604410d81da152c54788331f72043403583bd17fa3cac51b438b93d20ce4511438993020cfc4b5436b80ae474216cc5370a2604d420a426b85862e2a029c6cf08e203b426585411fea043424182cb0e2200ac410838b00a6089e7198360832b0d0419a89f682d314dc31586910e263fd4068847f027a100c1ba8ea082cf147c26584711fb638b441080330b0a16b41c485dd06c2048e3fa884880af048c3a48547029e0d0c265854b0a8205a428f91e9105e20c4419883501923df441e885f02ce223c445897b04d625ac07986f7044e25cc8be862f032a1c543c387570eaa17242e684f709e21cdc39a88270676050441087a10126015c05d820d083e30920cac14f12f61b14366819512ed089e37b84cb23d220cc41e821b0e2a17442e485cd12e2089c8428976844f0f54445888f099647a44188f7d0bc6147c7ed8e2d00660d843fd86310eaa1cdc39a882884371b14366836712ed059e0b48123029e0d0c2a5813f04d6059c16c814f024605a41358167099647a4419883d10623df42f1851f21a204ac3a4830b22120d0c2a5821b1dca3ddc4ea89a10c5e1e1c3ab80ab044e09b62999212844f1c344ec8fdb01a2089c13f83d91669089e171829511f63b6a10dc12302d209ac0b384cb23d220cc3a486c50d9a09b40cac533029e132c3868b5701d60adc1a682e315c626b4786877718da02343068195134d059e26591e9106620f43a4854702ce27748148ee514661b141b34167899647a4419883d0a8e1d24868836b1dca3ddc4d0853701da20c47be85e30faa20bc064851f02560c2c884870d1faa0b8c27b814102ce0a0409e80af043611d45e9421b90f207b20b3c53702561d2418581e50a8e) (ReplayFast.packedGroup 6 0xdac06a8ce113c903560da851f0ea20b5406f8105052e1c345e18bf1111209a40f1828b01aa169466e86ed0e9643ba1b5c0b1015e0b5407d80df01fa14dc23a84db207a32a41398121004621ac383870907822f0a1afc1b5026a0b5406f8105052e0d7c1b586451fd6243a1afc7330de6147c419883d10623df42f184cb03c61b3471680d50eaa1c5438c835106be11cc31685cb0bae0b343f288a30abd191626586f3016202bc419883d05aa03ec06f80fd0a6e1fc426d903d195209cc36e86c50242061c01187150e9a01ec2eb89a2800b173402384cb000a059e8f48ee1140e14c44ff400581e2173416a80fb01be03f429b8047000a0ce40b38645027a04a434a8711008e27e234ac2d501f61c1c73a854701be03f44fc84e517f23a9c09e464581be1a5449d893d0026434a0b3c2d501f6037c07e80af01621a543838e7513f2139477f8c590ca900160028833107a20c47be882f110a1734078804709961b4c322851f02cd1b4e06f85370caf42f44f2416785aa03ec06f80fd015e02c43698f5711121a5436290cc800b03c42e682d501f6037c07e8537008e001419c865702ce281c09e81290dea1a5634a8be10e23020477f416785aa03ec06f80fd015e02c40b386f50d29195e19c85370cae1c444ff87390a3e20c47be882f08e21b3471681e10eaa0d6c7d0471181f614dc23a84db11e63d7c654812106da24945f085470e0e21ac78746578e7203ec05780b10d2a0c543838f6d1cea1b1436687f1125a195c5ed400581e2173416a80fb01be03f429b8047000a191485e8bbd176e2f047888eff01021b4a322c2d501f6037c07e80af0162059c87186d282cf2f7c49c89370cad001641880df0a6e191400290bd17762ef45db846102cd001632282d501f6037c08280fd015e02c4002869519c21b4e488890f0cae2eda34acbe1127624f432bceff0cab01f401140058a3e20cc41e88311efa178c4178885052e0f5426586f30e66109c1b581e30d9a38b406a87150eaa0d44019858b08e616ac31683610fe61fe42af87ab000a034a1b5cbed125624b41b58bba8c8b0b5407d80df0a6e1fc426d88f31ebe04845ee8bb704d242f47d5840907fa30846a181d50d6d107e28f8f7d083d086e28f88310bc6132c7ed821a86ef147c20f421b97763d5c5f8834116c1059e28d85e30996059a078c21b064a086c07880470b9a280c32a83771dc227fa1bbca03066227942658833107a037c37b8537025642f406d80af016206d41bb87431912479c01180f90c8a27e42728bf900fa3bfc15b871b0e32171c36283bf08063bba322c0f90e86132c2e88fad0e2a0adc3628eef052a191479b816f09462c9a1bbc0df025614dc85e80b1015e036c2658833107a400c4188f7d105e195437b80f30a82195c4fc89ff08e220841bb8a070a36139426586cd1c5a18c438a835b0eaa171c1de873100fa020c8f388e50045195e419883d0996174438a87bb13fd195606f833f099614c47af865523d2482c5ef46558fe21b1406f8f5f0dee14dc419883d06621c542e88bb717c204ac85e87490a8e09ca2e6c0470a9642ca2e4c0ed187916b602b8a768b130b2453645158a3e47a427ccef90eb513de3d587f889e3146c24044ed879647cc21c421b808e03c409f854b02aa086c4e8831f139d13ae12c8e90892f125c28b441f8e7218c48b3421b81be14dc09590bd043627444ee824d0e8606d43b48743092e3cda10dc41f0d8a1fc410d89e0883f037c29b90bd13a20cb40da812b0996107c3a4827309d6349428b83cb07e63b444ee844713ad13ae4e8870d10f241744ee89e1093b0c5c3188ec0892f096466a441f976a2ebc8f483170c6221c2078c41f064a107c078920f2409107e20f80f1008e0cfc9078a08883f011c4e84389864a132c8f488310bc6147c18f8a6d217a484c06881e314e103c602380f107121bdc1c5c32913710e2637b89d081e303c41c4832513c10e260238a0684e714dc23a8f3511e503c602380f120b206564e8833113c903c626591e9106620f409f854b008e055406f81950a6e0bd409590bd036a09cc192838901e21c6410dc6cd13b103c619284cb23d220cc41e88310bc6147c1ea82c7043603c44ec8fdb1c5a1b341c580d500661c541f980d30b0a1eac3e18157062e3db4398851719b2340413f8c8a87ef020c77f438b858e132c8f48833107a20c42f1851f1fb638b436680d500661c5406985850f5e1eac3fe87c306c2055c1c883171d26386c13f8eb884370b1c33d83d50a82276426591e9106620f441885e3105e1b3410d4389825614dc23a88f30fe20fdc36285170e620c5c7b64273808e04fc2a581550cf60f542a089d101e60cfc13989ff0256037c0da8537217a11d447983f70a2e1d2450441dd80d604820cac0470a9604fc082815482cf1b348ae40578996015c7dc88331dc22fbc1928ba280af03b461e8ff505862e4a029cf8312e9011e0a78057008e0d044b4404780ae1dbc2a5814f068604fc029867b03ba011c1c580530a96053c1a1813f0cf6077402b833f008e059c87189d482cf1dbc2a58343027e19ec0ee838b0a960d0c09f867b03ba065407686f30a8228840b38a1b05a203ac86b4195867e2752023c0570672014c29b81950c863e1c3b280470e861d0439f80af01620e24450889f0eda0b4407e81868713))) (q (q (ReplayFast.packedGroup 6 0xfba272cf9d23d10fde1e590b487b70f6c0958749061614dc2a3908d095e2ac4183436b8a6e0014871849506d50f6e1ed800507ee13942d188c089cb04fc2a58155186a353416882691fda04ac184850d0dfe12fc080874d055613940c685bb0e59168e1a0889889cb09a415581831fd61c147cb828c88e701b443943f793920d0452543dba31e0cfc1d0c33b13990e2600b801d06ae030c219436b94960b5619f89de843713348f440f1887e3c92041c08301e106560558efa81cf12ec159407d81ce04f2002c0050b9e01f20b3c2e907ed0206194831f16a5001603e8057000a17341d080df23061d0c0958389064a481203ec04700ae06d429c80050996152c10d81670e7a173406f853113f614742a88831106a202442f819501fa1c1c07d82d51cea0f6c529844d0b4613948a58eff18b201f404080231e1e3bf404c809f013612b412e863306d611ac21c865308e61a422d1c54b08de294c226851d0e7a14e42d1876b052a18ac1b7919d13fe27e41ae8c331d6207d473045a38d8a27fc40189f887b70b5438380fb1cea14c439e83db203a139462c4195808e086c0ca43eb8e7a14e480e87690036003c89c43db8a3a1cf48d7921123c23cea1b5c0ab0a3a113431983eb0786145c6788d0f198e07d40f88cac82cf086c0238057036a00142e680df0cae168c5ca80fb05aa0f6c2868f6102ce1394816900d0dce090414a4167815614c488e851d099615441b588311012059c2248b8706ba1b141f4862b0ec916b6020909487b714c488e8b9505aa03ec2d1865701be14e42d683db1dfe01f40408f0e8b5b14c488e851d172a0b5407d80fd099615442d18657106a217c06f81b50a72152c1ed914b1dfe191401b807d0046026c2d68a53089a2aaa2d6c4790b46195c2d685c90c7e3e6a2e4c64502de33a464d81af1a3116b62f985e70afa18e43b443db86d6132c1ed81668b47244419c893c87b714745c386c50ecd086e02b85cd04360e8606f91830a72107210dc0570b9a037c8c187430256001410d838984d20b5418590570515086e02b85cd01be460c29880db02561d0c8f38047036a322429c80050996432c31686d31dc220c441985e3107a0c2c67d809d06121dac13d86c5162246f438a85a30b8e03c4040865481e313948ac812080af0e2402b80f10742034400284cb01be03ac10d88331f72172418f8a828713011c078805716cd086e2a88ee10a3a301a02bc047074203c402b80d101be03ac19285ad1eae1c444198fb90b920cb4551405781a2037c0758a8d00ae3d5c40d40f18742086c1c4831f01a2037c07580f08713086c1d0851f099603448f488310bc63f6c002804701d62eec1ed8be284370e8409c81370436034426591e910663ee42e4832d0a3e20c42f18fdb01be03ac1c48f57152d086e28f84cb074203448f488310bc63f6c023821b01be03ac544421b85ea132c06891e910663ee40238aff0a3e132c06888310bc63f6c075821b17210f6e1ed912a8eb30cd45c1441d8e9204ac2a3830b17a63d6c257877a87430014023854b027e05541d08325063e0cb419489b9139a3d5c4dd43a1940e132c20e88310eb21d6c4fd8195074227fc1ed89e48eb71d647ab8fd28eb346e436e82d521ad1b767988a0887430b5407d83a120891b4e5c8833f17e118b65f5833f171d168e5c6833f17c110768f485510a3a2fa21cec477220d07761008e4c81e3132c28f91e9106220cc2f18fb91fb6172453e4005800a0c7c0ee80f11eae0f2400241dd81e217340ee80050f5a0e748d9832d00090e7616a80df01fa14dc0958743230622241348c8923ce02bc05886e706160a2c011830702de128c3164383858e41c20eec1dd01e200142e6832d0e1a46cc16ec2d501be0b74444826922090db6881828a85bb04ac29b80df111242f41348879015e47b20eec0f10b9a00140ee853105b909ce139918285bb132c19682dd06da47a49058c2286db1fc436288f306b60cb4419836d063e0d7c5ec436d889e24821afc2d501fa23cc1b6835501c2136c29b921304d202bc7d58d4302be1b4a16ed1f5065a285a0eec5cd0a620014265832d03ba47a452641dd800a173407091f50fe223cc1aa80f1065a285c2d18537083a077416e835f0796115c70984130c760b5436e81e30af90b76479835b01c20b720eec41d1066200400285cd23ea1fc4479835501e20cb450b836d099604d405783fd03ba0d7c2a2827301fa1b743a785770706198a1afc31f17910b76419880109b6132c221837906be0e742eb806b05ba26da20ec12b1066200400285cd01c247d4479835501e20cb450b853709960774517841d02ca057c39bc2d505150776479835b01c2136c07d844306f20e7416a81dc8e6b47d450a4711899647a4770832d182d172e2e589f88deb33c40fd8cac8da718b40114695882a10441e5846c8caf24ec19c890e8c8b2ca458f462d80f60b722e5c44f140511ce2e989a486d72fc419c8bba82cf47345f040d5825645d2002c047099617340b38047000a0cd44de4005800a03c40238a0721c62792002c5cd008e0354002435f900220f426d90ae81ab1ce418a8f6d0d8a1b343f889fe800b001402380d50a3e18c487f8c3281ab173406f8537008e195c00280f10b9a0b5406f8047026a0d7c06a81e382ca2b4a06ac1b51062178c16a80fb0a6e) (ReplayFast.packedGroup 6 0x177442387cd045e1dc2541c5af034e29f62ee8ffb0f710d8e415865e84cb1f344268795234a177c1618074822f00cc1b140858196099202ec05d022e0212538c19b0b5e015483e4a6d838e3f12133c0cb04cd299603a878f0f2a1fd441683610c661772529c04306e23c3478f4a458d4e3d323c3c7871091176e2d785da947300ec6414a37807a42fa51ac02507be12ea519c1cb0e4d28c6075915e945b0f7c5054a278ae6193a27bc4f701b1026e326864b0a721d0404d4a2588fe132202bc75100ad286e6a1848e86d703bc1b54a1589c61bfc16f90c8941b135c04649ff813244e24f6ccbf197a0a6c64f49d98e7e41fa4e3c5390dd203ac2488fcb170a1d942048f60938743648bd44219a92196441787dd110a41ec21049b58d9a41424d6c4e705da04824d3c0eb1e15188e41e90a287a7188c1e946918d220cd419b8ab68d232aa41a08b228cd714e434845b782ca058415544bb8b0a19aa259c12d16390e9e25984a7097612b42db81db074e18222edc17b1ff6176a4d0c00502e1264e7618e5f045e38f2276c5450a6e13b2085c10b0aa107be59f861f1e9607ba4bbc6e112eb0bac8614973848e2722124c249134a092c5014971931605c44fd4967a0b2259c566831d1571259e18d8323157524ee2b091da926f2d3c55e833116890a7e17f822b053e2d0a07ac0f51f8524ae7ab86d323021dca492c6090c0e1bfc7a449219242450c71a8e489243382c70e81f91c01243e74f8e1f032e38f2350c6a1121d2386006827691b73b143898ebc916706b40d18df491631a7c487488f8e7a14ac80d48838de61532264c88f13fe236c2648a35111e27fc00288e08993132444789ff116622c4441891f85ce2bb437f82691a9a3efc39686e3025616ec6154883910627622a9c44d0aa5220e44789ff09923dcc51c8149067e264a272c4e5110523e60e391c48993223c4ff8149132627b419a89c2818313242248de91df20302447c8f9111e28e247cc8f913da0c744e148f99eae23e44ec44b9a0b615f215ac4b90569019e033818c921f3dac3a290a091f30c8c4e148e589be023a470c1531461043e07782c3021d236e0a4899291773b04451ce1f112f07fc72f488f8656270a445c4b109463b8a444c6410af921ce37185950e4d0ad61e387071f8e0ad2438c35121a921ae37d8778904b20942488fa50812135c84c46d58b1e1b52433c59906e5216e1ee839306c11b5623f836310d21b52397c67f08361142032c4ab054a1cbc0c78065097d0eb61d6885a82af3ce40ab48618026002c04447618026002c042472391c21d8410c82031af50ebe39183af0c1916462c8803102ad21762c3815684cb0a6c132485b8b32182a41bc125028920a6353860c81a7032c06948239ac60e5c75a481b86fa0ef2407c01d002202ca406c01b001e02ca401c4e309be11ba3f5c3d108711a16342868b1db11f5626591328abb04b48468ef3097a41ac0a242658f9a1edc8d2855d04c901de2c2839700ee38bc1b0454d899617442a68f670e291f0e74487131d211f0602787bb804a01ca3d7c5810b5e0e6434485dc8f5b16143b887a186c21fd43e547878b2617363e08156841308242e6476d825a1d243bd906b0615012e26b804a8eb7189c0f7442789a60b2438c40f1910a1f7432c80f1084d1cd626f852d0ab11c4630f861b06151c16009818c8e070154111817a84131c0c3828207041236c2382c7031b3e084c48f4703842a085c1058d9a8b9b1c0c2e68d7d0432247a2e6c20f0b991c0e7078d85041a3872369c62703d51b0e29c8c8c8d233d843b4466d804a16041f1866b872e0d82178c6fb05e1195e3a190ee86db0db4147465581f61bfc1708e748c8b147c2a94621866a2d922f9c32916b513c600a801b0185133e89e8a26892f130427843db8e061b0a1b5c2c30c410c3e0af870485bb14e484442d58a724202139c4cf215905ce8fe840e81e73d8479d40e1894e420a064c17304e640dc1ed814f02e6032409583cb04e6483c29b87430a8e00145218a05049a125a064c3db02e609cc0028a2b01923d5c4ef40c98a8e038451a8ee1105e483c52180f301922722139c36b02e503863a1812b01c209ca0b9c3db029e001416a81730be61bec322830f0ef619ac33686fb0a6e04ac2a38749073a0b72187ca4502561d2451684470cae19544f080fb04d20c3a32bcee11a7e1cd451b465581e620bc06489ca8c8b0b547ab900f05aa3d5c1ed814f02e6280c45282d5000a17cc37d84e70a6e04ac2a38749073a2744079864513fa0e7c23c877b218235fc3188d208c8b147c2238553105e03244de462d81be42f22f9cf5713be0c9450241738a6e04ac16a87490a8e0e741ed81730df6139c06f82ed03c620da0b9c17305aa00147ab832513bd0d7e05b89c882e70b543a483db029e04fc1af86fb21420bc47ab86650cd2062c06389d113fa26f44d280b702e6371a1afc00507b6053c50242d587b600140a7835f05aa17cc1ed814f0c590d7e52582d585aa17cc79842dd89ce037c17681e31f2e1ca216ac2d506be0b72316c7a3141117e622b840e8be7037c27380fb05c2048437f8537111242f413486e301620a2c15881bf02dd09d613a85f88bd717fc39645cd8422360227ac6fd0e5905062f5872c81931f7406480b7028213d460145c986b20d5420a43ef84ea)) (q (ReplayFast.packedGroup 6 0x15848e74a938b36073c30446078b36073c30345b983823f1a263ca930b7213042638a9885ff0bfc74a4be18e8a1d1c7c6916485ff0bfc72f4bdf86ae011c495866908712df619a8b7c82e705cc3264b0f961e1a043468d10961f34743438d0e954b2c3c19f8aa48f0701543c14bdd842233e25edc20d1a092f666898d1f0e26339a0bcc22502f12f5614d89dc97931d4c68b4bc38a1611d427e8c111e260ea4209470382c611e423b861f0b4215f20d0c1a10e0506763f387ce82f3067414d85b102f12f06389829b13bd2ef609185dc8fd31fa41304bbb88ea12b425183bd077e0ff46084bb781562e125dac86d02792ebe23a84c88e0716bc3814ba3807a48325c4c587033616bc2ee4b87844a480a5b0c5b516c11eb61cb87ac970b143c27e813c96c311e423b859521b52d7e34e86190ce52d6e01b847708f602648524ae395c632541018c8095c708540fd8cb2959331e40848c30956331dc0848c2c9523128c564465f8b624664904865e945b1f443d280ba945307d46d84949929228a46c582031b3528a610c82051c9125266cf8e4b040239da4a2c2890e4525062b085630ce124f650e8995134228f249bc475180924ae00b801d0185130e2618fd0921b24346dc8ec707c23b2248cc393145910b62a284ad085a145a486c90d1d9e0f7c6e1490d87ba0f8c6de49059baa35640848e5691ef004c00d801d01323c3a478cda11b3923be28f84cb152241ca476c45d0e6923a60a583889193329402348c5914e22dc1238898915f1a9c32646d580661b52032c4bd00c922764b389368f5b00ac3d64077805601da087c4d3021d01e6290807891231c1c495485b8b16216a43bc51d1709196600e86588e4b1bec39246bd8c321af208bc58f022d0e261ac83889043326402345b79956011a24cc52f0931061e2db8186861f0b4c187475d88ee329a33cc1311561196600d90d287130e2402345278a4e1d72311c0eb15c50f6e3a583da8a3314dc2998f1e8843010c1ba840922d242fa07bcddd1d2103c633f89dc818b10fc514404781ee03140788153008d0e7636684c881ef229c07b88b5176a0e743a48bb70189011e02388b481ef031400280f0818b232406280f712922462062c8950292252407b8931018a241419188f0818b225400e8017018903de44a814901ed0db637b80ef104104b613e827f092103de44a8bb501ee330c26b836d1182152464480f1115e1bcc096851f11321084454412d8aea15e42b78567128a2e2447b40f781ee2d840968519117a13245ad87310c451466078812d01ee15e4386856716c21bb41b6892d12721b3428c88ec8c4703c4366851f0de6132c2a88f6d10660d14311412d86da230207bc0f7095604b228cc8af0aea15bc32c86791db903de1b6853701ee24f44a788af01e2132c43b8833107a152400e801719122eb486280c5121903de29b836d01e2132c2a488af191203dc494893910ee1ccc5c3882e81ef224407885491912146400e801701ee03160628fee81ef15243868e7b01ee132c2a88833107a0c9c4858b5f1189224619588ee8b472e8c4a0436d825a12f4846412d825a007400b80c50289053613482d106d903c6078814d112903c607885a3114d03c60a980f08b472324450832d0b463d5c46045a3864a2272078c0f11169053647480f1975e22e446488af115a228428e843f17763dcc46085a30a9205344489039105e322445e873301e222622d1c8c911423dcc46085a311292eee4538bbb112a0ca444c4bbb919222847b988c1114e0c9c7c2889c975f2ebc45c4bb7865a23025d7cbb7112a2ed444c8341175d2ede5da8f7311823e1444e833d11312ebe5d788c0976b23244504baf8e92151c1ac84770256431a5d6c9590d9a258a4afc9510d9a257a5d1c6cd128925260a5889491af235c0b88948973f03bc8fd4b9381fe20da5c8ce5f1cfa07e47604b2d81d62cb25c7c52f19512e3626a8cc29717138c17790c8970f03c44764b8589822e1a464c8c917060cd444c441f8a3e153c20f88309707052444a4723992e1c8a464c8c9114d2d7626f8fbc91d3052c45a48c9863e23a418e88c891d30c6c5ae831d11d12dbe1aa835916cb14dc2064b5d803a005c07f8b5c873b150c296812b07392d863a18b5a96bf0b2437990a287cb1d4c1f24b5d818a20da5adc549025a0e724dac4cb01a226d25acc4cb1369039626d80e48a07143428384be8357140c0d54b538e862d4a5abc23316bd2d4e7ee8768969f14a42ac4b458a56156259fcf1b1f452cd62c18397022d1c9626f8724965301140b74811898617444084b27850a1c92591c099184e458258fc0ef058645bc7dd917a84830a14120816e963b3fe47e04aff82b216c43c449d99c7a31b476142d5a0123ef423184d505a90fce28b83f320f11b6e36d89d88bd71bfc16f85ea95eb03bc37b8e0d20561aea072c0e5091d17ae26f85ea898b1314366915680f3130c1ae843d06f201e2572c53522492b4e37e86f90d6e437435a40cd819a09dc14a800d16b92b3663a828c897700ac25d4abb9166352a55bc6fb10d6433c7b74aab80da402a554c45b21612a8e0958c4d21791af62ca86990c910a4635e874f0d820a4205cc22d00aa1ee405c87a50fa12a5e30c869d0c952a3e28b873d1e0516662cc9098951b0424013807494fb16bc53e4a898b56) (ReplayFast.packedGroup 6 0x17ac5f540b78eb20bc4296846502a219ec22080c71b9e0bcc2e686210bd602346b180530caa02dc18f89ea8cab26fc036899e8c432b8468842f3931626f405b89fc85730ae41798e9e85e324f439d81551a120bc431087590caa319480291490d4239f2310c155125e24c442c44cf981e05c460f41e1973605c45d3408b97ca05c45f9400f82a61cec0a9808103c22f7c0a784cf0c42119c37585ff05de09440078ad3011613641b784c91d6a283c1ae8a1c8dd702346b18979141e01b44d746218cd221aa267c6fb21e507860a981e0878f270405b8a1883c3265446686ea810302040f083c70c42133c545903711ca2e52545c98b099f40dc47284ce8c430784545833715b20cb43104adf82e20cb45114ad9940a05c488e4337978e0cda2e0c5c115bd0cde5748ad9066e2af2570c31f134227a2545c08103c22b82543ca8702e22a2a570cfdf0eb121ee26e8b44878f0f1c39d46eb978a05c45e843c78a721cf43b487670b3a1d6484e83c683c3054c0f0462194960cc60b88a2283c31cec0a9808103c240dc7ef862106622f12310c53902e218820f0c53903c23ca2310cbef1cbe2f440f38b7283c32b0c5708839230d020604081e102a226520f0c1e10102054450e817118163b0451e84e71931078604081510e7502060f0808102a626520f0c08103c236721ebc64d183507860a98a3f147627bc6818a1d02e214943178f8f1d8221ec0f08a3d0df630a46bf859f10063ad41eb8eba86630cc45cd40819b3a055431080810b9b262418e89848917161c2e687ca810302040b8848b01021bac3178ec1192e17ce18f85f28c43262c0aa89fb02e2280c5b3862f1d82325c3108bbe88d32ccc2348eba992f1bec26f8c969b3b36c42abcd9d0aae2f1a6ced1b913152fae0468d631b3a25ba5e3c989064226725dccbb917d60c7c5e34bb9865a0ce45dc4db182a61cea60dcc0b1d81303674f8e1f121e06b48d58d629817302c60d863318193686313874e981718c431a8c0a9b3f3e7c6a54a278aca289a6cec9a500da27e26cdc33713793666121834a95f32614123899695bb3ecc56e8af8814b15240524d858d5e277215ec6f7057a1c6a653cd85194d364e121899e97ff175c5ff43cf80160f3a6c8cfa71e29162615e858894c329845234aff95fe1f4a4d8c32b064226ea1e7c3cf13612226444840c9b1725cc5024c939192443215cc343057123de00588f695eb1a0c6494065896201923d7c1a70f5d297e1f18a5e90b700ac42d465980261962544c6650cc219a4023857c8f0f134c57a46578256195a262c523098900c60188786896f069c54440f5896e03d21b6c4d306d902160d180848173025c05c4a718b0e29c2649c2351925060e0c182aa9b0b0c6c0c0c3231375040608081810561360619589849a2f345c1938323159535f618e89cc9af719a485044b9878212e26b8c2c5212d11ce2248472886710cc02346938c5e1a4a6a5cf1b0c91352619589c895bb0cac1968ac295730cac55c4adb8486271255cc343064e3cc455c47eb8fd611a22e0cadb06ba2b7222ac455208d019e25f85c100cd298612389cc903f0cac1938a60890b207c2424d3f8b2a29b268bcad706562ae2688c9c91332290c22080c7145602dc6e7497392e6290a1a3c3471d3d343e4f98ce1863a272215ac0ff056a3fba659c447090532b65f88e7c9957372c73c8e48897b423425e906e97bf0d645ef41df9efe47a2007c015001e021c0ef4ca99f524282653c9cf194b0c744dc4805a182031a349c44d0d251e2e3c5880499331bec64bcd7f18512f865bc846a92b31444289830890cf13fc288876688271adc206886708251c065f0870092af25644ab8022911318ec4444c899ece4312641c59b0b4a1caa640c8fd18eb33ec6124bb388c245ca3b1c7630e4d0ad613487490569023e16886e11fe60b4437f808f17661b8465b8727069e0acc271887314d92b4e2ff8ad298db358c70f81b11d7931666da8ec1189b081472f410b899a042a619c2e323b930ae02885af22a908a672e82291b91309e6b88d2d021236620eecbf11cfa07746d14bf197e2397c1068d94984b449c61290df1cf9309689d81f51c21308e1ab83590862011a490c921184630940fa820f1c0d309670782031bf5308e4909143042a43b260bc1d323a51d6e04e81f10eb61da258acb1515a22b841998af898131d0c3694c078862301683580a90865300e173909097fb44bc0b744c38a42130a5f7c8390da61da239dcbef0e762b0c19b8af897e307dc0fa8db494531444709900c929325245f88bfd03ee28a25fecbf11cb608346c94bf1841e08440fc8d9097df1cec5704b6b8dfe3fcc1594b59896212bc15748678086219a583c12b06152c165ac84c8954b147c6194a758ada3c9a52dcb0b155e0d0459d46918d222c1a52cd1c1154a2c124b3c2e505c6023244ec5230e660b2437986cd2022428a098c1ed015207ac09885168eb3259c44e8759065e0cec56c47598eb22b3a15cca5b14b20b1415c8a74814b02940a24b2589c61bec8124b138a723bba577d0bb201a3cea569d0c304a22b4c3964a5f8b1600bc1b04a5b95de296c52c8a5e95df2bbc58982c316492bbe15d8a5916312afe577832b065a2afa577cb6b06522bba5f4c5a114720fec5f44bed8f1e1e640564be99e26350c0e783be97c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b84762427583de358c6da8061070e3b042c58a5f0ff61ff44268795040a397c20b8e3d04ea0b6c75e81a70b5e1f042ee8dcf0cfa41ac76142db8d56073c12b42759ac601441ad838707761eec2cd81cf034605bc74f80e9008a0a142648eaf1bc507be6da8061070e34146848e1f0b261954760809502323aec35481fd0c9a397c16e883882330f7c756406180c20b6c0f780611cfa003c2a5811905be13fc01d85a1195a05bc638861f037e3af43278e3d0a7236d413a8ebb0d36119c7618419044a165c6e7908f014618b458445978126068402a8a2c84eb09d41c88a0a8ab30e441b044ff80c223f2243c5b5090d133e1088e7c890f075480a44698d4a1a6c75e84291d850b7e6da80611cfa084476088fd11f62fc20f7c0611cfa36d46b1800f0a963414684811905be3aec23786a50d363af476181f71cbe10a475a836f0b3e14cc4438f61027a04ac0f74429836e07dc72f861f072e16148cf884d0f261f0419bcf3d1b9d0b7e6da891905b73ad478a88fc85730ae42268ac4823336d40308e7d04223b02030cdb505b60cdc03086a70d52025475e8ebb146e0f4475a4061866e0b6c6da800f0a963b0416f8ebb0d46119c32a81cd00760234044806100b610e427f8513023204f21e8c39108510b7e13a8ec107a23af4505839105bd0f4610b8c711c3d0cde16d8db5001e152c2378ebb04ea0ae216dcdb51a0a34246b182db066e3b0435386a9012a3af475d839908523ad478a836f217e387c29983d088530f7c1f0c5851d590f4600581fd060e397a19bc67b1ac6003c2a583371d761aac3518ec307a2106423343d19d7a358c00782df0c2616ac2c0802507c60e5c336893f0fe61fec438882b10a6213432d86370bba1764379851f03721b1c89a433787c20cdc50542db801e152c16d846f1d750b6e6da82db012a0f4475e8d63001e0e64214844d142110a61cc802517f602b4341879b1d861fdc51a8eb50b3e427204ac0950126078472f43d18b2a3d4c72f81fd17c62a4c70f42db9b6a003c16d8ec0866f0e4c16fceb5042e3c5470f42db8a9611bc75d83e10573287c2278a0a855b0e641c98ebd0b323ad213ac3e107be3b0451b8eb484930f841f18ebb07563ad20e1cd631c3e31b40cc859514da38f20d9c10901b1022e14e903a801f022c0a8800f0a5a0924232808d1ac609d473e81b31b2605440e142a59cfa34146848ec117220844183809d1b6909d60a982528367341468481a9033e06cc0db8e1f1c7a3a7c75e8c470b76166c15282a70c16137c033424984ae39f40a982488387054c5f5400f8116003c13a814b0a5a341468482b90386054c19b845d0ab2129c3318657055a193c2fa85a10d6a246c61242ad9722301435941c3857239f4296814b025634146848347055a0b4c0e142ad88820ab215cc52d08ca19ec0a5825107a20ae476086a90d3a156477984a909560b6c16986de85730b7c72f82b9040a373c65a8db485bf34146848307013a36d410b82df13f10f462968465029604ac6828d090cae0f4476086a90d3a1a9c388864f1d763bcc75e859f157e0e4475a43d182560f4472f830b0e922afc0ff82de87a3341468483070cf2027455f8db5042e0b7e70f8f1507ad0ae60ff8e1f039a073c0dd8f151ac63af471e88230b022a0a13ac08b02a610a473e800f0116052c2968275103a031c6e782f315f20ae47ab8a1515be25ca15cc14b0a5a20740638dcf05e604ac6828d0903860ab63a4906884eb10a473e88c5001e022c0a581510a5a04ac6828d0908d20ae42438feb13160ab426f86ff05be1ca439685970bda0f0428b830907a209d2243cf571cfa052c530832d15f10ae6234800f0116052c296812b1a0a342424382b905b50ab66c58a87055a27ea243c469001e022c0a5852d0256341468481c305731d2415c85168853022c0a9825887af07340e785ea866f031c1798dce85b71b745678abd067a2ba215cc7490eee423421484a90ab1070e55c87a31a2d022e045800f20ea070a0ebc38708cd070e04581491402022c00781c303ae45241298e7c83af3dcc0a382eb1d3e276c15d881f1539070e04581c3028e0ae20e1c1c31d3e051c16d41c38c42064c0eb81cb03b2070c6b18e1f1d7a38f4028802910ba1efc3e6903b06461dc2177c5b300b205ea16dc48715320aec5d3423d9eb6228a0f0cee71b9d022e007833701160f5c4ca81e11eae0d3c16d84cf06821baa0f0c3d7132a053c1a781e105de08f20f0c1e106761bae5b6817116e508f637585fd09c608f46e78f81018e232c89443d7811609440a7834d0dd63a7c7f583d70eb23d5c8908a5b119a0d0426748cd94a20b2c57b4759932a0d0419d8bab1ee607821ebc89916160f5c53382bf168d0cde19b800e81171d640458f5715ba2d8a045d0211e62022c7b98bf48eb32b0c5738add06463d5c568423d9ee60d3c16d823c87af2b0c5b68171123e2dca11ec3d7047a08dc4ec43d795862c6c5bb43379a0a342416e83d6801f003c0a583368e7736d47608655842e387a19bc00f02920cda310cadb1cf917ae4118ebc8897112c50e433794020bc64f780b7863a2712040c2591cf9003e040800f05e214b40a884650eb202dc19b86210caa17ac0468d631e660c7c4f3806d134519561788759016e0cdc3108bb9065a0ca40b88b7e8c4314b4232815115b2) (q (ReplayFast.packedGroup 6 0x19342358ebd12122de475a91ab006a38f42d7848b0f7102e601f80c518e23af48ee81bf1c7a16bc0c985a11cfa00dc2a58d051a12233c0598e5f0122026404d821d1b9e19ec0d080550fa21f4c3d287ed03663aec05c80bb083210fc1e341b398e23af42d08e3f02323ad476185851dd629f420c81d6818b00fc01b88cf184900fe6828d09018a00fc02091dd18d216840c981bb1d7a2a5c76180711d761a0c7618e3d0082233c0598e5f1326026430b8dcf0267106c32f40718d52026c059403f80e23af401f8ebb1ac603146828d09101e203409983bb0086167c210851920f20df430d900d0c9d04ce1cc82b90d3a3b0c67d89bf0466397a038c0c51a0a34244578a450a7204ca030c79100e100fe70f80c50a961aa4030846b0c9a2f8c29c803f0c322a5c2ce87670e7a19c201fcd630c9a14e40d98ebd03de16744848ec50ece3ad42888b79013202cc01f8de30b221f1c59a41ef8c9a14e46828d090266192a0d9cd051a122914099c1351e3503162a580c518e9046634d909c818b47740c985a1008239f46b18d051a12233c0598e5f0252026404d8dcf043e031475d81191d7a1ad41cc86190c9e1c5c4df41199cfa01044678e5f016602646e7821f23ba180415689be818b087c6b1867b0b423414684869b0d4a3b0c75e80c5070e046475a8c110a3241947904119805616148e19153233d03166b18f1508ce3ad441184190056161408c88571dd5018e7ad8ec2800f00f4003803700c603140e68c210166350c76288610ec23ad41c3810501be378c23f8117006613da062c0c51c3d047e0c980371a0a342405e8ebd035e066c74f8e3d00ba37dc02f811f01123d441d282a7097d03167608037119e225a05ec6ab076611ba031c03d000e00dc09940319d8239f41058e1e800f00f40078d63006201040d98c691d7a018c0c981a7037221b46a1816f1c7a3a7c7628eb50ac2105c13c828306a200ac4228e5f1d2a378c6e7815b012e032c59a804f000d018e6b1854b1d82018c1c38c691d7a160402088cf0166397c04c8dcf009e031471e85af150608b43dc867b0fa21f4c3d2882d0bbe02f43448eba817b010405980910a9611ac20c80050179031602080b3002606ec0b785610319018e78a8eb518d23af42c08041119e02cc72f80990c2a373c0278063018a3aea031c46f08ce19ec351806308323b0c42385ab046a0d8a0d9c03d00620104099c8cf1721031678a82ad1d6a00ac719885a80cb031450f40319d8200f40078e1f0062082c73e40319c3e358c7608d051a1207fc72f809d0062064c6368199035a38f474f85bb23ae0c1c0c582a31fb900c67608e1f03fe397c04e86511d8616346b1854b00ca0e1c0998ebb119e00fc0218de31d6a06cc75e803102f106ce467809d0ca21aac1d1846b0152096421c81491f0104ce1c381ff1cbe02743288ec30b1a00a46828d09087604cc6e78437009e106c039878d0f2a1f3440a882d23321cbc0bc8e3d0c6a3af40e38b310a720c1a099c09d0ca23cf431490b116450196760858d0a96019475d88cf08de00fc0218de31d6a00c40314065813a19440328eb5008643941b84065855a3b0c760867f08760f7442d8b2b17f61ff43568795119e04cc01f8de280c3387c6b18d051a12064c6368199035a1aac71e8e9f08d611bc2dd83af00ca0dec03084be82f319f48cd4133838e076471e8e9f00a22a32031c67b0d561a8c75e8ec3072e466a030c2a7168100f603080631d6a05e42cf8133174600f40f78a39195900f60318eb50266241c75e806107563aec0bc8ba30a6600f42cf8355070e36d46828d091c3e23f40fe8a971cbe3b0c30f8ee70d06193c6e781b31c7a08ec53841b382c6017c4278efd0e862f4a099c0631d6a05e42cf8061036630440998e7d17e207be30f90650c9d04ce0318eb5036630440248db51ac600940bc859f02de28c40dd81cb026506ce0318eb502f2018447e8db50b3e0e1c70f8d6303fa2a5c72f8ec30c3e3b9c7a98a451b9e19ec75e8c6d0b0e16ac3e091530bb905e60318eb500c236d476081790756241c1248ebb1d7a1a2439d81b30d6e287a0d9c5a7147105e67608db5099e01840318eb51b6a195460884d70b4e01246b1802502de06ec0e589a7026703ac0998e3d1d3e09fc6f187a7010a3a52051c0a3060d04ce23e862301d63a7c0d98de280c701841c38db500c604cc0af803b03de39f41088ec10b420b6c1d98ebd0b0a32b40b7861f11f6064c03f81bf03a2193c22d869b1c7a3a7c29c80471d863c3c8cf827d108e3a543e6817885b736d475d8cad18e223ec75e86b507a241ac0498dce83df04cc03181ef1d8209d62d08a3883df04cc03181cd00c236d412481ef1d760ecc1d88ebd040a28e472f85a5213e105c76284c91c7a11fc6f182831d3e1c9c0d288db165d07be1028a3918e2397c2b18ebd1e7a373c04983d0826707bc47e406386b601846da8d6300c639f447e82111d821684656861f11f6193c234861f0b42057c1dd85e70d32308c5774119836e212c3c8919f00e6470c76180511b9e393c71e40639ac636d40178061001e152c6828d0903de09d42d08a9702321aa4326864b0a72186c30e8f1b0ece11ac0948133024a0a1413f8b791bc6018c74f8e951c7a042404287a701a5046604a835b070e3aec1dd81190d4e073c2c7864d2172) (ReplayFast.packedGroup 6 0x6bc2288e951d3e09841c380391bc502ee354825681473af400383d51ac631b4069839910460fec75d409b9c3e017c7618001000e0f54353809b1c7a028c72f899303fa36d420184091d763ad405d8d6303b6095a05dc593006a066402883930f424622051c0070002017c70f809b1c7a3b0c1ea8ee71b9e015411d80a31b6a025401680ad0f361e5c3bf879f233202ec48781990836358c75d834d2375028e67d805e813716543538ec307aa34146848f41038e16ec5368dcf070e1ef402380771cbe07f411a80971b6a100c2048ebb1d6a106c01a859306c21fcc3cf809b1ac60e9c0e48df701f6249204dc04f017501de7a185bb038e05842ca86a70c3e213c7d18ff7188e1b5c1ed405f9d86000400383d51d82184c03b809b1cbe056c10281ff1b6a387c0208c691842073451c8ebd1d8a350c2b0857f0b563ad41a8805f239601c471e405f9d6a0d447608ec31d7a19f43b28ec507aa017c71e89930146013402a80891b9e1ef48b0405f80be37dc044818f200a03947ff8aea81373b0430983d5013607346388a39082e350c75e85630afe169471e8eb50b563cf4762815906a2373c02a823b014601c60d28e9f050609e40388de28147056433e85ab0c2646242ed87cb107e209c363863681373b046828d091c3e085c01e8db480ef3b0c76086130002001c1ea8d63017201dc72f815b040a36d46348ebd0b0216ac33e80a31d6a208c04d802b10e2064c0dc886d1d3e3b1413c86b91d29028e6348ebd1a860ff40dd8ebb1c7a0e6425b40779ac63b04000800707aa105c71e80c51d7a160433e81a7013601dc6da802501ba028c08f40dd804a069c2978f13070e30aa051cd051a12028a03bcd051a1201da062c001000e31a40e78d4308221aac12b40b99c3e3b040ff8e5f042e36d40038d091a0a01dc05480b916c901de04e80768173027420083068137358c04d8eb480ef101c183405b838a016c8b087bd0ffd01c674a806f8fb21ae488b403d813a00c629b83068003001c1ea8e7d006201dc01e8ebb018a037401d85a100de3af4347816f032606fc0e88e3d00023ad42048bf120d6373c0d08223017100062d7868f0b0a0e442ee884710921f343fa81a106c2373c000906b00e101be03780dd990201da062c03d1d7601dc0188e7d000e0f547618c230d0e32040af803b0b4231c40b78ebd032606fc71e8225018a397c6568617081204cc75a8dcf0b0a0e4402d8099233e008c06e8849021a378a062c5a1007605bc0df8e3d044a31c475e8cfb1b6a3b9c6e7841b0b2d00f603b80311cfa001c1ea83fb08063ad46da802f018a00ec2d08bf118e205bc75e81bf1c7a00f4761906b1b9e024c08d81a0807b00c406280770b4200ec0b781bf1c7a064c00384031b6a0fec75a802f07aa00f408fcdcf012604768cc811b90de02b201ec077000e100c01e8e7c818b01dc003840311f901de0038537054901be638803080c7016c044400f8766003a01cc11b007100c673e800707aa358c0188063018a3aec03b8db517e2187c0378ebd036e0e6419b80d3804a024c5f687c080df358c0038e7d0062018c0628ebb00ee36d40128bf107aa340c68385c701a638f4028819f023a3b0c34c86bd20d6373c0498223015a1e6c3cb877f0f221e7c17781770f7601bc05d8b9f088a110c5218cf71475047600380771b6a00941ea8b870f961e6405680910225034e30f85a103822ff203bc3d50812477475a819300560e4c0698ebd0d1e12ec2c2807718561fec71e884d037a178474f88db02120a246f140d38056064c60b81c11d3e38f402880730f1a1e3c3e687f506c2156c2c791a51d8a0a6c8bf40c5800e0f541fd84031d6a36d45f8802b0c3e034c761869b20d6373c0278093015a1e6c3cb87f70f3e12ec75e80c50b6a38f411180bb083219ca069c61f000e100c6da83fb1d6a00ac1ff83d508523af43528fa301a638f4028819f170e1f2c3e887990f2602b4039806f01220e1c58487430ece0a246f181091d3e074c390860c81a7187c7d185bb03823d3c38284951611031634c85b50c3216e40e08f2f017b3bdc339407182f6087472f40639cfa3b0403182111b69018e76080311cfa2e447ad8d6300c63aec346800707aa3b0c61180711a86064c05e8ebd0b020e640bc8847109a1f344098b870e5e38f46e78843061e356a05ec193182e070471e8b87044a02e63e687d7068e093a031c00707fa018c038ceb50b16358c00383d500e23af40db809b904612ec091817880e3184c340802b0b160d4400383d523a6305c0e08e9f1c7a05645c385b1044a1f2c3e98789107e1ea43fa87ed0c6e0d841b2865d0d960e542918ec5090a09fc08480d31d2900c66b18007006223f473e8e1f035200a41ea840308123aec75a859307260d8461287fd0f2a470c0f0403f8ea2073c549860702de350c1c3870d0dc2011475a8ec50daa378a01ecee717e1003e34f8486800f003c01e8007007e02e40388e1f039a4772038cd091a0a02e401f80370166026c75e809f013204a44678e5f00e23aec05e869d0c9a0ae45f1853920ce2a3a05ec5871d76373c76186830836185c11a8eeb10ae212c05e8193035e1d8408e8e9e817b16ac32f85dd1c7a0e1c0e2886081371a9c2ca809a80e302e401f8037016602646e7809f119e397c2a58d051a121aa405e811f00e2))) (q (q (ReplayFast.packedGroup 6 0x284c036897c828711344fd4133833a0b32094c51d08e5047e2b0811e824f1684327412390e63ed47c5406580ca28ea08fc56b0c9d047629c81270a2d046e29b9048821b0d5c1ac843281cb187c41c87430261037604c908681a714e404440c59ae636b423f8db2817b01044ff40bb89620482044c13d024a0552012c0251955018e2b0856323aa063201dc0510f75003e01d800f076611b4044806307ed02e62cd8f1c815b2b2466f40a79ca63a6c0ff8e148147028c55d8e368147028c0cc88b31c29028e6a081971ab9017e02f8eb68137062c0c48561001205ba04ac1890316004c89640939de61b4c3bb40779d6e386c10b8dae80e70524061407199e2001a02fce5903fe386a02ed1d302de0b9c87c405b964e1cb2027c13b06d2001a01fc5b50b36182a01bc1370a4d00d601d9194805b2edc62740299a0233b423f8c78804b08a4110821f1b99001e09d81350a2d0006000802d00be1a7430c802904ea16846b18649006e3af40038193034e05bc71e80092351001e000802d00be1a7401485a10c32192401b8ebd04ea358c00383d5006a36d404a802500ee38f4028803f07f63aec1cc80ad0de201ca01fc00707aa0004016805f005209d434e85a10c32192401b8ebd006a013a01bc5b5007d00d613a8d6307aa102463491dd1d6a3af40dd81cb07ae161401584bb1c7a3a7c3f987fb0ffa01442d78264805300b4000805f0d3a001c6828d091c3e00a40c98c0d006a358c8d58e3d03363af42ca83a71e5e050c1da83b30e3e3aec25f80931cbe026c01b805c806b387c30c869d00d6066463681c31c7a16d47a080bc8053387c02f802d0002001c0148d6300e23aec0498e5f0136387c2048eb50b2600d434e825703b63af4586805a8127017c0168001000e34146848cfb022601846da80910a6a101435e8eb507a23af2038c05f005a00040038d051a12100c1ff8db52316018630c869d107204c43a1874912821922014ce1f00be001c03580611c7a01c475d80931cbe00a404dc1fd1b6900a6028802907aa102475a85930726089a049c05f005a001c6828d0902c63b9c67d81130152373c6da801d014e028c2ca85b51be61af2038c06b1c3e017c00384031b6a462c02f8007080636d41ff802d0c32000434e8d051a123b9c08988390262373c0538743167e028a030ce1f005201ac016805f0c32000434e80070b7e2d7c33883cb00c23e440c68191038e3d5c75e884f1cbe07f46da805b0ff61f1442e40618002017c01685bf16be1a7400384031c9e114c6da8dcf1a7e028a02fc02d0002001c76080611d7a017c05c8071032602ec016800100e2064c04940718172001c000802d1d82018475e805f00e2358c0e6809b0177350c208409b839a024e351825680e3018475e80711c7a001c000802d1d82017c6da802507aa026c6e78093015a1e6c3bf82370ee1026e000802d000e3b040308ebd00be36d48358c4c80e3001c000802d00c23af405c83d500ed017e2c083d51eb6397c0ad861500be387c04d819310da350c7628eb506a202ec6b191ab1c7a16bc03840bb8326350c75a81b909763a7c3f9828304f21edc6f18e9505fe099a04dc05f1c3e01047ad8e5f0b02026c6b191ab039a38f46a18eb504a6095c33d86a31d760e4453e8dcf029e232a04dc05f1c3e0f5403b8e3d01363aec3d780bb10923a7c3fa81cb0976350c75a409b9eb6397c1ea83fd1d6a1eb4116809b1b9d02ee02885af0f5e0e64423884d0f9a1e4c8d28a8d0536378c13e8e9481371a8c7eb814904b101de03585bf037606346a1804d1d6a208c25d802b1c650186000802d00c236d476080771c3e166c0e78c4d0c4a2ff203bc001005a0184037cdb5042e3b02030cec118d208f202fcf5b112d00e60ec834d04b500b6000800707aa3b0c02f802d04ea358c01c8ebd00c238f40d3806f1b6a025401280771b9e3b9c4c9811b236101de012811c80df16ac6b183d50806102475d8eb510461a0c2c28bbd0975018601c8ebd0002017c0168275000e0f540dd91dd1a86013e6da8eb5104602541f040398002017c01682751ac61684761800707aa31a40e78db502de350c04a8025008a3ad46f183510072397c0ad8617009e38f44c985b100a201843e591b103463a7c14282791d8a3a542c7806e80c3056c1a887f50efa1f64065917f1d89013e016805f000216840e7816f008a378c00482751ac631a46da8025012a1a9c00383d51e823d0c53691b51b9e0b5c1c3804f1d3e02b408480610f3500e6016805f000216840e7816f0022002c6348db50d4e09d46b1800707aa3b9c03b91151612373c71e85350e8612543b38829050a0e1c74f81a301a500b602f8ec3000e387c04d8ebd007238f40168dcf1dce397c0fe8db50806102402d8ebb1d6a1fec3418391109a2e22016ce1f01363af401c8e3d0336161c02f8ec3000e46643e587f500b636d4016815680b7161c1ea840308123aec75a80350ab100e6761809b1d7a16ac70f858700be000400383d50072397c0fe8db50806102475d8eb50d0600d41c883610fe61fec415884d15ea17746e7805b18d900e604d8ebd1c3e017c7618001000e0f546828d091dce213c6e782f519f6044c0548db500260244053802d014607148e591c90b860a5c21c80bb1d761a0c1e8841b015a3ad43cd879d07ea26ac3ed88150606) (ReplayFast.packedGroup 6 0x159c0c88647116a0f4426582210af21bb4023835500ae091c4a883a5129623647658edb07ba153c768883108563df425e87851239091e12384cb23d220d442f831d06461a4c48a8f57120109262ba856f03a219c4047832312163d5c18e892283a3023c0e8832b12c62c0c191890a842f001482a41d180e6023c45a822107a2159c0c885750c8e15e437684c90996308c21d854f10623df436687851db6074448a832b1de6253a0e8c62f116d064603988b9113204340c88243114d0646023819108ae308c5b786990d3a0d541ac8537046a023c03985790ace1bb400882171d0a3a2474187c3072239cc2d18c25077607440b741918aea159c047864903210886047851b0a3e25520c8c073021a023c023856f0ace08841d28b6f08a618140c883af12c2127449a4191918a0642110c073021a023c2bc85670dda2314275421780e6023c2bc85670dda0884748410d916a15d42b3808f021a19241248011003a0e240598216871315d42b3808f0c9215e403986ed008e0d542b7801716de114c30283891db63b2476983a5075e254c4a1847f072e37b46b580df20d90ebe04785d10b450e96047807312be25721c4c631116d085e6588575003a370c760820103da39ba086c2490af201cc2b3808f0dda011c0088575003a0e9422d81ed021a02cc32783891292253426482510d9a05bc10b43a5821a22a41e884c91ef622b21c4c355121904360238457021a05244954249917a023e04788c907ae0ed412488d311a20c8446f4249876a230404788c904920ce4488424991920e22047c8c907ae0ed40088021003a005c8f283a5002215d400e856701660924047864a849300442b38949075e09240b743d7919204fc1da88c111420c845c188a6876b1cf402388c901420d540088021003a005c1da8ae523ca0964023854506b211dc00381dc876b0ed41e8c07311710ed66438895076a321c002807311ae256a1dac0a10a96321c19b88c900e605e444a8389863e228219bc0470af20d5c2b38455066e3c22047c04706b20d5c047407380e60e24453832b11310e2646083890af215ec2b38a8910d50e2603980470aea15e41ab85670712192432588c907a2100c1ec810d114e0ed4643833687a315d42b383890c92007446483d10022005c01091e503b90f460398258876b230419088a0875714dc2e443898aea00740f68073065f09641bb408f871224ac047843884431aa434e8c22811f1a6c351894880e70d540088575004200742b3801702a6023c039822123ca05241a683ab0df62f7c7b888990712192412b8501171611bc000869506e231a4393872d04fe23744508315065e242a1d5c149008e15141aa801106b215d42bc84770ace1d3c124800702de0ebc32786490a6e17e2110c0731ee60884039808f1ee60eac407853704ae0ece023835506ae3bb434e83d887570d5400883590aea159c110816f075e193c32485370d52103a110c149049101ce0088575003a01cc11080b3075508861d98f7304410ece00b8073003a008400891e50ace24841a782e302dd01ce04780470aea0d5c00e8567002e193c32490f500e60e9a110c1490749023e1aa8047011e203c5728cb708060e24643822084930944124408f802e008400e8011119247942bc857b0ace0b9c3708c03011e09dc56681dc8763172420784570c910ebe2ba801d03da1c8a1d5c1ed12910dde1bb8b911c9a080c74643a7808e208422b810c874b011c124845707110e8e44c8245116d0e862018b4e872b132c64491f681b7036c06f85370cb242ac316437d8dc6320c14a41958a72460c0ca8eee86f720cc41e88311efa20bc44290ea81d303a45fc842e86ef2e440fa820f1cdd0dc645d83711c52080c704437183f6085473743698cfa19fc76643658426080470443639cfe376423f8e8685970864746423d84fe08f210bce2b1db6085c6e241b78e6606da15cc2b9141e112c51d426784ce0b2a1a3c355008e10ac206433789e224ac402433181a203ac582424f849e292a17fc00515a90bee2f684f485df3494686847f18f90b7e4ac823506090b6e03f82fa84cf0b6c4c2833d04cd0b2e4f183a113390afe16582bf13bd050637e84e302810b767138ea9035a35a216dc33f04cd0b1628d84c88583001451f42ad9502001452742a79f9e1322152c15312f10a8e6b68d6508fe34e2139cdc30ea63712133c9b90682261a132c34d1d11096e4c3817113a9093e198899c849324ac4104237852a08dc147423d84fa3644247423784fa286a11ac40d19f6103a114cacb223e2b5a113c5d104e620ca112c6f7102104be29a812e84471d0c13482d1186a448c7ca8b5916a618e409840838b8e020a0ebc5d305823aa2071c0e303ad08862b785750ce2308a10fc8a710b2281210ec1651ff107f669a8dab037236fa0f7c44f0ba21f520f0cdbf1b561c4c6e241df91b63a7a0eccd430259075e0b5829480bb010402e411d88f6047201ac1bf006907268df8b54838f2fa460841c59bb63a0423f8e8a8387146c31884f91dc106f67bc8376836f147c0ef41b38a3e13948b14107820e1c3c25041a9a302024a0cfd0b710fe1c9a0cec2bf13a101b6162806d033901e62e386c500f10676268878b2401066e37f80fb05c20ac20c8c2591d1106262a5817992e228120bbc4751b3d0586291906282af)) (q (ReplayFast.packedGroup 6 0x345468985168177128c05d40db8b6a036a0b4c74302d110ce18b8d70885f09a439b42218dfe0882215c9e507ff366c50443f187fe0fc2210c4290842091a214ca01089a280a210c42108521ef40a18be68853106c501442194762f943de841b9402111c4fe441990a214446bd41b7899606da203c743160d10062c085af034e17721fbc55d09650f362d08f2c873b341462f820d19a90c6634b8d3b0aa90bde2b583cd07390b762d0815f026a04ec78d88f51a960d6479b423d9eea125a11bc4d90dca08dc14782950c0608f2166c2991406291c51d814b065a265a14cc1531475098629c875b0d863ec45f18b370c3e167416e425f84be034455141f3997209840fa81f31915098666081fb1909090652e8b1705862ce2079c0f30b4a05bc0058c51185e1b8413f828904821d4433591831612000416682f7053209841008e5085ef0bdc6cb81f51b190bde10682011c890b3607985a518a20a240a9800123061b840a782cd02920bdc156c2ad14fd0b3607985a5185e0a24000816f00163144335918316121b8413f82410ea20b3414c83190402098218ccb0912090a661a183f70402355469b8d5305320bdc18c43f79a5e34ac6988d2905fa0a6418cc7e906310b3616683f7041a07d469542cd859a08341008400859b309c0fa8d8f021235ba130c3431b2a35e46d58da70406042417e8dc3053209843db87e5059a07f40d18f431b1110166b18d59040234d2200ce470212374a1fbcd2d04023542079c7650b4205bc02291dd01e507168f88948818b03140e2820d041e36dc6e0847f1ae9090614182850482010407941c5838a086447840c59bae03141088de11d6611fc75f40db8c4a0b72008c01101b504be008812e817f004405f41238022048a1fac01122f10fbe0088ca887d7004425c43e1802222221efc01114510f6e008876287b3004457743d780221c021e8c011200d0f060088ab6876b004485d43b380221a8207ac01101e90ec600888b0875f004444743ab8022247a1d3c01107d50e96008910c874700441f7430f80220c3a1cec0111be50e5600885fa872300448174389802221621acc01120190d5e00886d686ab00447e641878022061a1a3c0111df90cde00883c0865f004478042df80223ba216ec0110af9008e0088022835b15a48bb41999a7a37c40d18dfe832f08540cc8d5f032e353a0ccc1ad033238e2124cc83165106c60d88e2503f639a20d8c21504063812096c1b10baa174c6004077825a01da0d8cbff183104b609682150432360a0d7c2dd049206bc0d88d608493351c70c42478b962802110c4e70e55085e662901718ed07467388dd508fe398a0c8c1bb18a10516008893b0c9215dc30c8ca880df01bc70f8d87043238a2037c06f042a084c6e1412d9c42084c6dd410d93ba18cc3188b9c811f323c648851680cb019438e808f088e2872047c71d1431021e3a491a680e704dc02bc16302be44fa023c743234d0086280915a803b00440b1911a802f238c58e88e102dd004604780170022226402b832b198612a42bc857b0ace0c7446088a115121dea00bc021114d004602b835511e6015c5c6801d00ae330c02b807306aa00442b78567002e135c04382b90c0a11bc7668ec71ace0e5c454401d80420f4402b8b8d008e0e8c0868c23003a0eac3158145025a24e44988aa5126504b602b8cc3095204343bc812d113105160108057198612a408687791132135c0968926803b15d400e840303da0cba086c10d008e015c29783590aea159c3248346825b0cac460410d80ae00845c78b8d02aa049466184ab0289011e023854500ae14bc1ab90f5074e0d5449581250eba06441d9835908ae301c612812d05bd00860108057171a22d2010c3d100ae0d54479814900420014461402180ae330c0e88149042e20cc41e83d109960d540088021003a005c59686c51dca0434110905f1a9a2342110c00507a1085e0e891f707a107461e880110042007400b8149042d064602b804706aa0d642ba85670a5e0ec2086c3150365015e04788bd021a064402b85750ace023c32485b7044201cc45c80570a961b340b8814b11a9064602b804708ba23a2086c0570af201cc2b3808f0dda011c1aa8359021a117461181910a5216dc11a8ec51ce21a740fa8e90832315e40398567011e1bb42ba801d03da193c7628e7104063b6a086c191021a015c023857506ae15bc33884548323043402b814b066d04362b3808f0aea191c2bc80730dda004400e8cb103da3afc73682010166370202bc08f00e6011c1ac810d116a064402b8939126a24b449486cd10ee249c12388511552194c0e84247811e043402b893900e624d449686cd032224a42bc85670dda15d43238fb71265015e02b8898844301cc1ce894c80af023c45e805707a2064445a822109921b34265804723d20e5441889011efa0cac3c2894f10162452110c05707a2011c1ac824715520cac124839d116a08842658c230876153c419883d10623df488590c5071221dc48b887d12050e26489887d11fd092645a808f0022008400e801712ae2eb443b8946848f015c1e880470ca619a41ce81d1832222d4039808f0af2159c376804706aa3b2c0e88ed111de116c62141d186aa01cc04785790ace1bb476581910aea0f743278eda80af09242ba856f03a219c43298073011e) (ReplayFast.packedGroup 6 0x32fc65e8ccb0b1e00bc35c871306c221a43684113841a33b4680858f1d5903de25784b1056231746258c4918822f0462b40e781ce313c0fa8c4481cf08040fb8cc0803312b425183b918e20eda006c83911d5002e073800b0c9a2f3c10e400b83c2039c41c82610292054c089800b0d3a3bcc09580a904a206a4354861f148a3b9c006814f0ec200040c68223241a0eec00c918308a23ec200cc0130032040c34e86a9086a291408f8a270c9e0e142ce8873052a03dc274870b027204fc28182390a2e318c1098c3a8447039c41c800d04d906360f0826101ce20e4089801304a2088c08f818d15d909861a681e0843b3ec441c41e1869e0b8c0d4800d11f906a6073861f0b4203cc32740e7801a07740068149069a039c0d4864d04a223ac353815f0b4209d423183d71ec22c1c0fe86908353039c0068001069a05240a785390142101c0f0861b0c3218e40d4876711d609d4144827f03760aac6ca8b4905f208745428d331aee042422d421d85f22d5a0f0c00d043906a600681e081cf00340d480e70a721d9c3a0821d91d6168407982510c95039e0d480010402193412883651a86118c51880e68353167454b81a900020d340a4826106ca03cc0b7827f023e00240c6821c84c300341a6814904c209fc47542618b3a2a5c0d488eb03760876155826683c3193407988ea835341041fa85770c9d049e64d8c9d0a2d03de0ef81e10426386471587131c4d02f617180f2801b00341a68cfb001a30cc612400d801a02f4326853917c61d9c2868507026e0b7414a40bd99f6003410e8b4b017a03dc020812723ba0d1c128813b0c3618740d48d051a123c6a0d4c487000e32e40fa8cd481ef00345b440bd801a2da429c800d0ece1cfc1ed821d06be3ec402080bd146230448ee80b304a217a400c8149026e0a3c13b838101ee373c0ef813e81ef039c0fa80f70991039e0e884c8801b00341a740679d7601960328f1b199207d46574065997207d4663400d88fa1d7c29c859d152e052409a9041101a00341308065008209fc11c907916b2099a032c1a900ca145c021c4851a0900364068b4b026e053c2ce8a9708fa1d7c31c82510d4e1aa488990230002003405980190e2e019a006d113026e003402183bb00cf101c12880f3029e054c1ec86e11f962d5414590610e1213a407382a900ce121665c81fb1935039e38480e70b8901962a285090a0a150c032827119e6023c0fd8cae88fb1674327847d10f211d430d861d0c3e193424291dd04a22b040034487997607d466b448588ea2d54003447d8c36187430f864d08ee001c25284b516aa1cb42ff91d288ef128c2578d0519721cb40fa81fb0d4e17fc8ee8c8488e709642358e4c88db03ac78386e9104a0222235c243048a280a0c3c6db030d04ce14e8133011509ae5a48ac704d62a1221bc43b00ca10dc15c446981e644521d6cce7034a328a0ccc4b1095a11ec1d64069894e12ac03440a3814e028c0cb84670332068c1018df880bf017c2348203042a380a234ce6503f63882233cd3d04063512231c5a11651116e74e82011b5106a6326861d10ce16743254093812606a47b78651095e19e222cca27228d115e1018dc288ab02a43698f4b03d111461408f64859739f41658da2889b14e46048768889732343ad820886bf1d9c1af8764888b14742a9443995fe05fa209cb4b20450bde2b182f684930a0c12443db843a0f6a207c1eb1241022e0d2808a87cb1b0421c40db82c6036a071c2e901c5037602080dc83ab011c649400f83aa003a1f0c21d15990f3e1ae8807102e0f9426143818cce0e021afc73f07a10b564e384c880f31bfc24682d709921ca403c872c8527266c0b88a48827f28ac1af89988043052c0a9813f004208d65048af1131504fe09f81f9829605961968d80827f052c0108459133904c665c8031806207d41018ccc806333040fc8cf88043052c09f8b5d004227244cc833513e63d5c19189de804305947de84a90a52128c2a1802100621dcc330869d02620dc2018c7490da61de434e8370804305947de82350952129c23188630a5211940af8f130376073c01885110e8a00841f0869d0b8900c6231852908ca218c7de813f046a150c25484a31e26348c018816503960f3c16487730d3a04420b2c2d516ba14a47de846310c611940b284a91edd059628887450826190437683d702ca057c0398292879f04fc7de84e108820b544bf814b00a725940638053062e373a09fc13f02a6052c4c5413f82a604fc7e943ad80d2008a179c64107ad04fe16a8a07027e11044488f57018e0bcc1d68dc9137a079c4f242359f7a135426e84a302a614a4231854304a608d41e7807d006244fa11ac15304a6118c11a91dd23a61ada11ac2d502a6094c11a8c2480fb350c208840f232e144c03e40a7814e11146ff82151ca911160fd82031c2d10e61818da0875b0c5c18a89e4841707cc0034207840e321464a820f1915081e1058207042a3332105ccf9041633020ffcae3197233e40ff8c8a86e714342858439179233d211ac543013a118c29480a9046a010c22280310296031c09b81ed0ae6158c5ae84750dda0dcc0b1847b004612c42b58f5b19f61ac45d983ad23a640047f28094888f358c6b687531ad511160548307095a301a221ceb51d7636d448c8d6287030e042f490928873)))) (q (q (q (ReplayFast.packedGroup 6 0x746a140499a86000a00ec00308ea304425684a3003a00cc0e781cd077e118412c4035812e33e41028c4e806700d4001847506ea0e7200ec34f000600743a884750b4e11e425684af0946071c51c81cf17762e2c00086ed00621d4c690403198ba086468f401d803a00cc00184751b4a0a142d384790512350c078827f0c02073c07380db00b601240188ccc8093083c0654033803a000c02484751822057c14480d6803b000c00e803303a6350a019c0030092007423a8c1102be350c1418032803b007406c801d08ea000c28784fd04fa3fc403f40f1895a11d42518003038e350c07385ef0e0501fe00e807f04d2000c5e191d700062f0c634813080ff007413e84b1000611d40788da51dfe0ea423c8c110b4e0e1c0af850d095e350c0c98f3f038218041ca85ef039e1844097807f01ee039c38180db00b62c3c1a7834917ed039e23a8cb902620dd407340f788ea31dc6698c9f185a2ac40ac8051004e01d454f8a77118e2a543c686cf0d92157c0ba8a6a80ff01fc65f40f1803a036613e8003009211d4608815f01af00cc6a1407f99be11d410780f706ea339a019c50f08f613f4251813d0cb20ff416d8022803b01fc11f8003009211d4608815f08f612bc2518d43003a04c401980cb041e337c66c8c4f07fa027467880230d1a040416d86010382277414d8ca0803b000c14780d1095e350c79f807f047e012423a8c1106b6057c23d84ad0962128c1ba83fb01ce32e438185ef077e0b6c0df8023003a0ac477b80f101ee036406b829b19b2083462440f799be083462540f19882083465040d99e222f6c01240d793ba093426489d713a2054c65989da8197000c6a1823f009211d460885a702be11e423d84af0946339c66d81310066316c1fe809d0046040416d86010382036c6518b0f17a901fe001850d08ea12b425784b109fa128c0658d431e7e035c0e3809103761dac6738cdb17b20ac403f8ca281af000c0658d4303260e1c23a8cd3197e32f466686b906ea039c65c87030b5217bc66587130b06177c43286d08197032c66f8cbf0006169c10c809114722eec62540cb8a1a13f4315876b0006169c25784b11a863cfc0188091147206ec5dd82b1004a0864682402598ba312462b8025188101fe14d8bb08063000c6a1862b009211d460885a702be11e423d84af094604c40198c4507fa0274663802302020b6c30081c101b627b40788cd0805b0bf466e402585361c4c5d8400f895e128c3958ced1a02337c67a8c4f19420f8c38981a5165d000e001827d05120a0c25684a3005a02441de8275005a128c256800305060a2413e8091077a0734257872b001e00c40128219040a33b46808cdf19ea32e41f18713082e2cbc0d28ca0804b000c141828904fa00b4048802519f201fc04b8417197102462cd83e080ff000c1418ce704fa336c651829b095e12c41588289095a128c1de872b17b2344c0e683ad163100c600182890a1a13f43b5802d004a09f4141800f095e12c462e8c4f1892312c6298c5b012e1d4c65c84170562310414d810d173a40c41ee8bb118aa1c4c3558c56805b0094001802d08c600cc6278c5b041e3112016c4af0946000c141828900621cac25683b7077a00940738cb904fa003c0b681bf01ee00cc0168702806700cc5ee8cc08067083410c8ccc806300940738cb9001e12b42518c710772024401a4025826e000e007850f0a1a12b425784b10946000c2d2827f050a009401883bd1dfe00cc5c2807f18d2314465c830d026232fc65e81c10c06002c55882fd05622a042c48a78812f080c1008c5a8067000c01884a3095a0ef4012850f09fa33040e78bb48063000c13f8025006209d465e8cc1050a1694007815f0a1e12b425784b1094630bc63881bf076e327c15889ed023233442e28703065e32e417e822f168500c601280030b4a28e46608ccd0262086403f8c44804b000c13f823f004a035c65c8b850062057c5ad815b23ba07d463881bf18f233b467a8cd918de328401983510196025c3c181a081af143c27e807f027900b608c85c4804b2edc00784ad09460ef41dc802500fe00b4048820f18b5024635288fa804b000c14284b11dfe128c25683b9077a2edc11f800f02be024462780ad0262002c5b086a501ba00948fc8a628007035c0018b8500fe32e466981f51a01035e5c2807f197212b42518c69077a09d468282031a41000e5c2807f001e0e1c089821718ee331408b80330fe61fe43e687ab18ee32e40208131212a4774635819301b2035c00180cb197a09e465f8ab118e206fc6658c9f0b5e08b40bd4113822600a45d74113970a01fc048c1f5197101fe00790568033313c3a98c5c801f143c27e800f003204f2017c20118bd006600c8403005e474c0e7803480b702ec67c8cc1015a33f4340897a805f00642018041001e11840af847b095a128c1de805b02620274017802280b7143425784fd094630840e6876b04ba016c682834d08ea34846748d191a4a0bbc38987531829003e28584fd001e04dc20a40359a4234141078cd4805f0dfc3ef400f84fa0a0c144801902be11e425684a30b42100c231800f077a0e541f0861f01ce32e2007c4af05120a0c2318f3f0032100c06f827d008a117c23083d5070e057c23d800f006a01fc13a80230122039c65c91150ea203dc0898cc519a6) (ReplayFast.packedGroup 6 0x279432c89bd03d2032a067c9bd0197079c23940bf8a7211b205dca011406025c504814300961cf429c8f5713ca05540928b0301fe029441b867722a2304a04bc04b0ede0b54504809713160ce444089e4812f025c502801d0a7228240a58a010a3602ec4e88333138627943628fae817743a421540b9940a02b60a38151131600145004097a1e2279481b83fe8097280c02589e5140e280404b81bd0991025e0418a030096025c4fd89e51402281c2658f5f048e107a041ca0706622802025ca071402012c26489b51402281c50180ad0d8a012c264851f0996020c770404b9402012c0a380051315012e29980ad0d8a04ac5018a01140e147c26588a5003a03ac05c89d11eae2824441815513f2154407f8fef1ebe012c41780cf016a02fc0a1842513f902e628f86f7058615348f189f91ebe050a056c0ad09921fc405c40ad815a349c6928a031402281c28f84cb0176034404180cb0a9d020e418883306f6178c41e8a0909023d5c1ad89d10dee3b9480182250e321c5400e89a513f20adc04140cb9406280420d82470842050c77b906b04b239c474881f51d8902ee0958a011702206420d814314120f2c29b904a817302b400e84d301d614cc5018a0714023c34248824713f20d6c1139170815b281c36684c904da03ac2998f0d104a091c244849908dd025e50385250c5e0f5438689e50e7219ec04b814b024a2804214844510623df43aa86c50d9a13240758f0d16e211bc244404988c64774024409793162684502404f82763c6c79b804e8123119c10a81fb1aad01ce1018e711cd61c4c03940819ec23c5a03fcd0519360854690407d940a0c5c524407384061d4c0e88c1480b70bfc5d840559cae07ec70c40539d5608646d540499a8614dc09e807d0d520b6201fc7d3105a1f2c3fa8397097618cc200403b872e21343c9803a806706b479683f48063077c01782031cd500be088802d9db61c4c769401f82a600b400f8258805b00cc016802f00623dcc207402f806600b44908209013a1bec3bd88e7214100b626f802f0df600b4142872c805b00bc2d2802d078100e60ce801c806b007407680ef130d00ce26f86fb1afe00bc00f86e1028900be67f82eb005d00c63128619124100be7b88031005e1c9400f87490e8e21ac79780b9081d00c667f8725003e00e2017c725005a17dc1e0402d8296054c452808711260c7c44f401f8df6137c22081510a5a052c39a8465005a00542b88385003e1a8c3bc401f82c6057c00f80150df624840398bd703c6140c16b8102805b1cd41d887250dc60f5a00ec02d12de00740128980805b00744c0896902920d044b2401d803a00b400e8969005e0ad4191896a805f25b418e8968803b25944b4802f048625bc0a9801d12f100be017803112de054c4bc8965003b00744bf8001062a25b47b9800512f900c61a181550686096400e897f0882014a017c02f003a25fc4b683151cf900be4b289690e920cec81f896a803b00bc4b78969048600744c0873d111a0e9479d91a3010209641888c8112da09fc868402f803a02844c0401d805e259429c801d12de00c419c896d191a03240054031803a0a944b7402f92d20524195896e805b05244b74025804a0592014c4e705c21bfc1be80fb135a09a4217819b037e30ba012c147003b0cac4b440198a4214ac1ef8e131f321da41e185130d8a18ac09e84c301560fb2007cbaf003a003c13a80190176168423c847b095e12c42518029005e31a40c880331972009400583a10e5a34140a482b304ee00b463e8ce9021230e2016c02d05590096014802f0066003c2d0819118d200740af802504b211e423a84ad095e1a7423b85c507a21bb2017c019170900a600c800f0b42143c28684ad095e13f409e8c69032200a42e28703061a09fc01240298a1e14348ba4025803211d40018f1305dd006609b800f08c600640128cb9005e3412012c1bb039e12b425787032302171200cc4af04fa118c0dd81cf0512143c28684ad09fa0c3438185c50d3a1d9c88a400f801e09f423a80031e26003c13f82ee801f003c66d84fd0052143c67c8035197204f420b8ca3007e0074673829b02ba11d40018f131a160d4414480310b1e1ae400c82f504c61f843c087cf0f1200943088f3d18e500fe23c85b10b5e3474689859b01b500966518055000612bc251817f02fa08ec0c983ad1a3a092401f8d1280331ae414d91811ab6347463985b10476015421c861103d5003e014800f082e00d465c400f801e025c25784b1003a0ac428584fd08ea000c7898029082a143c286804900b601fc144829b0ed6006410c8ced18620f8c5cb8b9d072e02441b9401988ea000c7898c5300322e741ae8b98801f025c25784b1003a0ac428584fd08ea000c7898029082a143425181cd05121dac638807f0492003c01882190ea6009204bc029170901fe625821919bd016e66c8219189101266508219188100a6014850f0a1a0c22014c137006632e4634801d08ea000c78980490176016c6858ce718f6336c6898c37072e042401482fd14f5016e10180288093308414740338082057c20b809d187e356c2b18a39033100a6634801d08ea000c78984af0962337c0148ced19b233d42d2886d184206444458c31015a0ac46508397053629ba00ec1cb069a094a001c0030066072c02440038006)) (q (ReplayFast.packedGroup 6 0x14b4010854b08ca006c036801902a203b401b84c9003e18ac00e814b0042152c09482c9023e015c7ab825b062e131202bc021003e14b4232814b0252132408f86cd06de152c22c8ec51d960c4c03c85c0806f01b429684650042040426a8f9f006e015c1eb40ed803e052c097406d829600842a5806d003e05e40368131003e00642968465029600842a580ed028a0a4c5104145803e052c010854b06260d4c4c4807980f227a2076c14b004203b44c78329138103b6264847100da04c400f8441003214b42328151003a052c010854b0a4203b44cc8991131a266c29e83c506f210f41e7831306da26247ab825a81db152c0a5806d003e01e60b8812880db14b42328151003a052c010854b003702ec0fc8a1714462674076824f003623b426f84c9145e0d7403689b700f20bac4f1819f05763a8a00dc54b0042052c05d81f9091a093a00cc52d0296006479486c30aad0066296846502a200740a580210c7218fc00d80bb03f2285c511899d117e03b40a2845d213623b41ef84c914963e64290835d05921b143d880d100320ed20a2c14b03f22674076852d08ca285c0108a230a9628bc4e384c906ba01b44db8977049d006e82081d50d3a006c02b83ae828702b47ad8376827f136c50641358dda413c63341318882007c0a58131018f031c09f8dce8263468c0a580211d8204c44cd8635131d04c60a584410042152c0b880c7078e373a097c021031104a64cc83291391047e4e58329133503762958f28811f27244e28005130901c600e8025028e2672033c7330a2901960f382451c9220e473b404f896212bc3b6906e803707c432180030a721cf482087670d3a19941da86690e7a151c00d815f07a6082a001c04f0c7a002c30f86390a7204d41388f1b000609640f94003895a186406e80030fd5013e31e861d0c32187c31c861b0ad614e402785430252019409a82dd0006003c599806680cb019429c861b0c32187402781290c7a18e443d8b3280cb14e409a861d0c3e186c04786f50cea3c6a027c61d0c320194858863d0016187c30d8539036a41941ba8135009e2a44256800303e60edc1dc81db1a35019631e800b0c3a18e430d81b5057201c408f863d0c72002c0da82b90a7204d430f8f1b001e019208fc63d0c72187c15c811e825310d421881350859047e7118ebb03f6399a08cc9bf13ce0c744fc40f180de0dc404e8f05015201fc8f580068013002439340c59eb61aba004c5ff0012474c5b440098bfa17942f885ff001203141a786ab031601bc638816f1a86011411b841101e224344d440f180de350c0228411088613246ef82a30346004e6c482191c8100262f885ff0dfe002410487231fe62dac15788f904d2004c0f4400982de011414782690011031603785f10bfe05bc022823701e2350c06240f18bfe094a066c129002f39bc10c8d948013166c0af811902de002408f8017076647141298b6b0292099a00bc11f02320a3c2cd801714da03c45b580cc8253080422b4017823e04642cd84e304aa3efc39486f9002d047e0e281198c06073c11b8f13018900ee6b58ec91da6370c720802d0075045e0dc8ed28227044c76a8ed30d023a22089c6851d1a19f43458e8e821f37b46f7867d1bd5043617d83568207187c32441018d52218a056c0ad059503de0e78a3281e315942b68608818b031426440e7962a2b1c5a480050451036e5508a55068229a206cc9af0192260a06bcba50d9a4512055c9210412027410384fb015500ee2c2803a819f0b8411040ad815a08441068ec0815b370c1078db4815704ec183403b872e16bc01d85de814b0a0478b408385da26b4638829480d700e43a88a0113a2033c4fd806b140a020c8fb88311066202441e8fb9014a132429980ad003a02247728e0d0d760dac05587531796135c4fc40a593a243f4056801c80d727ec28f89d10176229424683890992007407780a501ae27e4592806b0db21b8c7b08a892141035e05d88a5071200744e8887702521b144ba89a480d702ec4528389003a1bec4fd8b2509c617f420c8f8b0db21b8c58889fd056e2a2421f83ef1dbe01ac40d40cf8a6e1d4405d80d7028e033c4f28f73140a020c20e808881af280405d88a513160554002821e819f0c5401c40a581761bec06890a713f22c941438f8a8073274401c81471dea262a01cca01014a281405d80391ee6279201cc9d1003a03bc24684c9098247a44198fb901761ce40d986c501ae269401c8aab13f22c9406740d792ea033e0e18a02814b280428f87510a76274404184cb014a27948fb81b3105e20c441986c50d9a202441e8fb9099214cc3f884911e1a022400e835b13f202ac70686bb0f0e0e642778cef07ce0ff44fd40a5825602ec3a48a0113a2151c8fb8833107a02b400e81551dca43f436284c9134e11d42998367095212ac052877a819718641aa40bf8a6e3f8205dc235141202ec4e8833d137902ee83a842a812f280c0258097141202ec4e886f7003a0b0c077873d0a72280405f84c90a3607bc4fc80cb011202ac7709027106220cc0358809107a3ee47068ee5021e171c362847f0ed618ac38b843b08060fa44fd40cb94021cf405f84c9003a0b0c07784d301a23e2205dc04b012e282439e8a01114a02ec7ab86db13ca02fc26480cb01a22154362812f0ad607ac06740cb9eae) (ReplayFast.packedGroup 6 0x1048ee80170036350c079834d05060b44172827902563f74184830512b212443a488cf0292103401d8045019200c4229866f022627744bd8afb15fa43f45794031802e00dc13c895923ba3f746a18041060a233c206843b02920b94079801b02560c243a491d318a215842b1834d0b4a0b441418491007601140218833107a032426382b712ce183c0188ed701ae1c6a022c2990226092c337826508a604b201dc149002e00dc079801d136601840648b3b067e2c5a00dc153002e04ac01b804d00360d341418279027a0c148ee91d3018900c60ab8447183a0324580401b82a6011401b8017029e00c40b785a10b3600ec00d802f1366014c088401b806e054c00b8045006205bc01d834f013608e4007859b0b42158c026814f1a86444c00d8306807700ec7ca4061954e2ab455a90fd155d016e12080c905862a9a029c2bf0039013600b813b0272004c040404582a6005c01b85a504fe0a2462880808077018c576403180820114009828e804301cc010401b8ec2006c000402f83be00bc08880990e2600c201bd19300a6054c01b8013061e05248688266806f014c0af806d007600dc026809d025614dc17181ed00c20d3a026c2e3069e04dc0a781cd12f6000448280c70222080c0848dec806f014c036804102a6233c05985ad0d862c841828149013e00dc5f084371ed100ee029806d009a010401d88cf0d862c8418282e302920d3c09b814f039a016c01bc2e3069e0734000814f026e01344a0827f01ee457c529808b018e044401b810901b501b667d8b07080e1d34791404d98d2305c1a7403b8082014c0c9815f068601b418280af05c60d3c09b81cd037600041378023009a031c088803b040637b47208ed3021204ca036c15f013a3d6c095853703da044c030c5630ad615cc007823907d5016e0638111021e042400e405382a6005a021d04d0192191452b4013802e004c13e91828027010c036802d04fe09e413e801704d202b403a84170602014c1368149027a053c29b80791822016c030829d0025014e0298e9e8087005c050823900a2010a050c279069d01b600b827f04fa04ac136813d0a6e002c608806104e608646f68edb144a3b22030cec51d6a28946f140518b42445430f825117f9010e02180498256005a021c5a1001645b4007830b1a96144412886a9238d00b613c802d069e09e413f825700671c9c3538008805b09fc13c80f7069d005e0308017005a010c0a7800f047216840af800b0a6e007401989f5009209446a583cd139604944cd834107ea2932024c34d04ea00040058463009211a417c8904806700b400b8043029e0074000806100da13341a6800f047208fc2d0800b0c560c5401991dd08c6350c0248149023627c44c4843b00a2001418c827f206627ca019c00b0a6e09446a589bb024a26241a08033235901b64f78315147d0186021801700da002a028c02d002e010c13a814f003a0004005805123ba118c0798049222a241420282011af204246d540518292010c01680170b42002c12881bb00da0aac01982668087464400b802d00164774231865916120772016c043005a3092021c01703e223f4016c01710722d5400b800b00a2010c475840907f2100c1a681371e8e001c01681e305e60a42016c40308122d5409b8f4720ba0a5200bc0bd06e2005c0508c69026e04ec1a680bd00c20444066827f0e4e030c6a181d9005a01cc000402d9d8200b47378edb1bda3b2417c847f1799030e00b80a118d20d34066827f0e4e02f4088814900c20d0c0c981bb039a000401d8203005a030a066c017014231a409b834d017a0d0c1478c210b4a21b4000819103260aac01d82031c820a7c74c40c7800235641018d6a818726644f9831516f902f68eb80168143005c8eb8376802f02b411c807500de079400780a102da07340e7816b0002005c22a40a180ea47c403740178a32005a030c06101420dda030c539196e1d943b486e7089a014405e834d101a0d6406180f304fe060c03040c3889a0dc205ec765128a19aa050c5390eca06ac3ad9119089502661018e70811700bc0398110810b1c9c0ef80c680f32ea454d82c3183901d60668c5880db14d45f7805080c302840a480e680a300340798251039a06ec0e78061017a03cc0c983430077395c7358e311ab216bc14e8051007605f2030cc0301e6000405e815f0402080c17c89bb014208cc118822b1c86390471d8dc71b1229d404c82df0292053c06185bd1e3209aa01dc7cf02661f9c48282cf05121c4c738400d86e20184006813705160a5405880af16aa18f41fc875f023a101c01d4061807e015e1a68c24801b1c8c203800c807f00fc12c8c24807f190c1b8403b8d7e09dc373827b030d00de0dd8dd1039a34e40e78deb006e37546f18203040237b46bc869d0b4242741ea84091bca08ac3d6403798fe31f46f18f5b0c4a35e410c8ded00c21a7447a85351e4500ae475861f02e6049c1098c6118be0fc200bc02b082e005a015c34d003500866b58ed3034e390200dc053003607f410c81171ad5006e00d8021043235ac7648ed31c8200ec015839700a20a2403a8ded0f1a021413f8e98804336e46e18dbf1a6a36242c58397005601442d78a648037006c10c8db91b7e34d46c48051007e022a00dcd6b007604241448dec8033054c0a8801d0296))) (q (q (ReplayFast.packedGroup 6 0x5c00d80451ee601564f1832b1371008e00b89cf194a011200dc0171136011401d80250046052c4ed91f7106220cc41d8f7d107a1fbc0a3801d059201dc1a5801b099214cc02a8067006e329a033c03b004a276c8fb883b0fde0114164834b047e20cc41e882f110a132c4f1913700ce41cc888862b0d16194c2e38d84806f04942a48749096624dc31480370952427c1aa40378e9203543bd401b847e0114366801b0f0a428c3ab89e3139e1bbc31581430ef5008e00b80790089005e0a3801d029603fc2a4803b00ea147c266807f00be013c5c9870723d220c407e82b50086005c01280810a6603ac02a88f701d200543d9803705a63c6401180c1016200fa040c03b0e723df4264831502c1005e03f805f056a010c03a803b009e123400b84c9037a00ca03ec9b100f901fe03c800080fb35f44fb4079862e00ea03bc0d101d60a9a03ac14b0082271403a89ef056a0cac5204075829602dc020403b80ee293403a803a80ef00ec4e580770646278203bc03b13960c747ab89f480eb0cac4e540738d8a01343f884c90d9a0b044cd406f867600ba032c14b0992054400e8025007a01944ce83171139019601e80651eae261c036c323130901962e6803c805b13542e787510a5a00642a18631062e3b040bb8125131226140108064804b0094024814b02510096024806f147a01b4524802d00920094266821b10761fbc21989b300e627cc7ab8a4b00ce18ac18780f080e733840244025809200740128a4b028e26647ab85f280db0124687806d148601240ea8a4b065a0c9c4cc90e913bd01b633d8073009201b47ab8d0e80e701245258073003a051c196899880e701b45258049065a266402480731eae35245254073809228f42668a4313e601cc1908a4a80e727cc0248f550e621cf452483130c621452036c9df00da0122037c9df00db0c8c4e4405780ae00fa035c3171b31018e06e90e10b3a1dd406590408013002405c4061801211aa02fc00901750176004809680b700240354039801200e2025c0090095015e004842880ab002404440538012034a028c0090369013e00488a4809b00240aa404980122812022c00913a1010e00489e480830024500403f801227ea01ec009131500ee0048a06806f00244d240338012280a017c009137900b6004807c80571a4c3298ef2802f0b5c1c84015805e00ac1fb802d002a005c1918b50805f00bc4c64015802a274a018c4b30e9204942a3804f17a500be00a89d3064a00b200ac0150057285c015802d801227e2014c0df005100ae19589be8043002412c401b8d9a132c28f81b7068a2dea00ac015002f002417a8118802b3d5c4f3401382560ca437986f71fc62d32007c00902be058c01f400b822a04f2004c00b069a002447e800b069a00240558cfb0012015c005c00900160dc4007813b0012002c04e91eb00fe0c1a007c00f0017054c00b8015001614dc095813d00261d0c0528fb08027005400980090036005c095800b0a6e04f4475861f1e2e1d2c010905d051900863208cea8037005c0058149029e002400d861f069e008412886a703da1d840d780d88043005c00585370292006c18180930c3e3cf40958015001224ec7d1905d1eb213b4054802b0109006e010801582a6005c67d800916aa004c005800d081604dc14a8ccf0b3a11d40958d4b069e0944353801504ae0d3a00ac017002a1d2c3a68149015e02c400980091e0a46840a78137052a0dc42048641228e0e8c09a813f000206bc02a89b300b6007200ac137002e3c5c095830b0012004c14a9113015221e40e4893680270d3c009801b04a2005449d8017035a21cc19b8103160d008600488ea80370024055801b00120dc403791eb00fe00f200dc01304a20024010856b05f60504401801b0572444c02f40218026094400b8f730012003c5a5814916ea00840548f59086e2f840008e23042a3b3a010c00906e10056009801700120054361401b89c6200c15c8076802b002c31e800d0a6a058c7d7810d094612940724013869e095c1a7814f0026002c31d86a90d4e00540048149035e036400b401581c202342718123076e005481a40138002003c00b814f00661b64371800916aa05247b9801303fe3e54010801b14b10086095808d0826408c0a08537002a0faa00dc0a70146024462381b90361004e0078017029e00245aa81491ee6058c05491130756189c04a8009000e12bc7c5808d1936065c52c400f80de002601b80f3001e0b9c009801b00ba054c00b802d00a20084004828901010086009800f006e0174017401b801e0b9c1a74013806e004c00585a108c605bc0a98049017d004e007803700ba01d2007c1530036003c0098021005f00dc2348257015900861828016801f003c01b8c510aca350c2d28b2d01e6005c09b814d0276053c01891d3008247744d9841d005e00ec467400f806e31442b28d430b4a2cb40798017026e05340a780310ac2474c02091dd001e104c4678b4b000204440c78020801f006c01b80f3002e00c409d841d18a2169409b828f0aca350c596814d0256474c8ee804501920a64125804d005e075c2e983e517420d8c0178041001e08e47ad83f30085013660f833f174d011601b81490062266462885a523a647743ef802e80872acc2e98b3d06d23b4a018c03718a216942b1856123a6) (ReplayFast.packedGroup 5 0x17c1c3801700021d0c29c82c50042002412f8b1e8043005c00090e900aa017a008c6c500be0b242698001002e007c87484c9226e1c6443a8f9d1dc22904006c32713b5002e1fb8000801303bc37b853b0592134c26482c508e23b848138b1f105e20cc01387e306da20f419182a100b20af43b881a70f91001e000801721d2003a002c0050e1a265402680090652023a002c04d000e0014265870d0012005c0008743008e14c406f84c91dc220cc41e800d02ce452c005898714e6038a006c70d0012005c29884c91dc220cc41e8005099600044c182c7001a1b141c190e7132e07544ce400d802e3ec40004007800a1c3402680090002005c00a8531000e13244c18ee1058e175c419883d2116124c8878986800f005c0008743008e04ac29c80510a62037c31682e909923b8441788310fba2024001898f002203e403d888b0242001c1cf816905ee0f0c4c883b50846061405a80688007112443b835d0d8a0652000c003003a008c004802906220002005c0f90a720d1c07a800a80070034001400f938a0c8c4ed400d8046009401080170a96052c0318893001e05c44554003802e14e40108f290e7a1d9c2ce81050046009401582c9005a3a7c142828700a60e9c00181f1001a192a016c10500560c44014402b802e00840118025009e0e9402e4029808600b401080170052407c4e740298302010a011c017206e008603e805e803f271c00b401b88e2133429d8397071e0e6411e81070905005e00f80210036005c1c589868043006c192801b002e01b200fc01b0042008c00f8017005236044ce40298042008c00f88410035008e0108017009a037c0158023003600ec010848d09923b844188f7d0052005c36291ef005b0f244c4402b8042005c0268029003646144ca402381f6020c06740218036005c010801d02a2008c4ca8fb3004200740a8802300363d5c1784023804a005c010801d02a201cc00d803b000a147c26591e900e220c47be8f931eae2622010c017020a01342a580190042006400d803b002e008c4f8831f132d008e2e7802d00c9008600d803b1eae0b3418b824d004239f200dc01b008a005c01e805f1eae010c19a802e8037005c037803c802f00ec00b82970036052c02d80390056015c011402b80be14dc18a80310085008e00d814b0082005c14b803b00b6012c024848d099243dc41a885f007200fc011805f0296016c0198041005601840174023862a010a00dc0170296006c19189c48037006c00b803b028e007401180871ee6009487e84c9006e09b2011c147002e00ec00e82bb043620ec3f7831b00d626ea00dc017064e0c8c4e640178046)) (q (ReplayFast.packedGroup 3 0x3f2443a87b520ee438c7b284c9006a11c48a68c3d1eba0e3406884f3230618ac0028eee800f14fc2a0899c800b17441c3827b21520014279862b0d8500161c9838d19c64532001c005028e007400080170012005400581d500ba001c16484d30002005c8748ce50006132424f849b0dee3b8481389dd1066006c227883d100244c41cd847f1ec5002e00a8001002e017c87491370006290400b800121d200540068003802e000467284c908e20b24269853b1f5a146c770882f106220cc404883d1f72109c38d87870d8a006c4ee810b240e034400189d4801300740058011003a002c02f801700022c4c00f90e9001e) (ReplayFast.packedGroup 2 0x8017000643c401240038e1a005c00080470006018c2a5805f029600140b2824e800b000c0028ef10029001600b8001008e000c031805f0296001437980131339001600b8001008e000c031854b00320b342e8805f049a052c0038151003a0b24269812b0a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27024 : (runProg 6 (evenMask 217) (s27024,get4 s27024 0) p27024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h72 h78 h80 h87 h90 h94 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1103 22),(R (R Z4863 u8 8) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1984,Z5808,Z1984,Z1984⟩,⟨Z2673,(R Z7414 u94 94),Z2673,Z2673⟩⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,⟨(R u90 Z1343 90),Z5009,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,Z6298,Z2176,Z2176⟩,⟨Z2844,Z7669,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z558 107),Z4484,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,Z5310,Z1509,Z1509⟩,⟨(R u109 Z2316 109),(R Z6594 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z970,(R (R Z4750 u8 8) u72 72),Z970,Z970⟩,⟨(R u107 Z1827 107),(R Z5586 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z6937 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R (R Z4881 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2017,Z5868,Z2017,Z2017⟩,⟨(R u113 Z2718 113),Z7475,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4008 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1384,Z5055,Z1384,Z1384⟩,⟨(R u43 Z2225 43),(R Z6366 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2873,Z7748,Z2873,Z2873⟩⟩,⟨⟨Z615,Z4544,Z615,Z615⟩,⟨(R u31 Z1576 31),Z5368,(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u45 Z2334 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3093⟩,⟨⟨Z996,(R (R Z4787 u8 8) u72 72),Z996,Z996⟩,⟨Z1867,Z5693,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6980,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1202 22),(R (R Z4897 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2052,Z6046,Z2052,Z2052⟩,⟨Z2772,(R (R Z7563 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z344,(R (R Z4048 u8 8) u72 72),Z344,Z344⟩,⟨Z1422,(R Z5228 u87 87),Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R Z6458 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4600,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u31 Z1592 31),Z5417,(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1019,(R (R (R Z4818 u8 8) u72 72) u87 87),Z1019,Z1019⟩,⟨Z1889,Z5715,Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z7032,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1275 u26 26),(R Z4967 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2087,(R (R Z6100 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2815,Z7612,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z498 78),Z4270,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,Z5263,Z1449,Z1449⟩,⟨(R u107 Z2275 107),(R Z6536 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4724,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5545 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3201⟩,⟨⟨Z1040,(R (R Z4847 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1959,Z5760,Z1959,Z1959⟩,⟨Z2653,(R Z7261 u94 94),Z2653,Z2653⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1107 22),(R (R Z4867 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1988,Z5827,Z1988,Z1988⟩,⟨Z2677,(R (R Z7422 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z190 u72 72),Z3882,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u90 Z1353 90),Z5015,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2202,Z6312,Z2202,Z2202⟩,⟨Z2852,(R (R Z7681 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z579,Z4504,Z579,Z579⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5334 u87 87),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z983 u87 87),(R (R Z4773 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1840,Z5660,Z1840,Z1840⟩,⟨(R u49 Z2527 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,(R (R Z4885 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2025,Z5972,Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4016 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,Z5197,Z1400,Z1400⟩,⟨(R u107 Z2229 107),Z6412,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2882,(R (R Z7762 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4560,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u31 Z1580 31),Z5381,(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u109 Z2357 109),Z6714,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1001,(R (R Z4791 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1875,Z5700,Z1875,Z1875⟩,⟨Z2575,Z6998,Z2575,Z2575⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1212 22),(R (R Z4901 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2060,Z6058,Z2060,Z2060⟩,⟨(R Z2782 u86 86),(R Z7569 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4200 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1432,(R Z5233 u87 87),Z1432,Z1432⟩,⟨(R u43 Z2247 43),Z6472,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R (R Z7829 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4632,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1636,(R Z5529 u87 87),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6794,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1025,(R (R (R Z4823 u8 8) u72 72) u87 87),Z1025,Z1025⟩,⟨(R u45 Z1899 45),Z5737,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2633,(R Z7098 u94 94),Z2633,Z2633⟩,Z3498⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨(R u90 Z1281 90),(R Z4976 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2098 u72 72),Z6120,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2821,Z7623,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),(R Z4376 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1453 90),Z5276,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2294,(R (R Z6566 u64 64) u128 128),Z2294,Z2294⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4737 u8 8) u72 72) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1772,(R Z5550 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R Z4851 u8 8) u72 72),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1966,Z5766,Z1966,Z1966⟩,⟨Z2661,(R (R Z7282 u64 64) u128 128),Z2661,Z2661⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1111 22),(R (R Z4872 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1992,Z5854,Z1992,Z1992⟩,⟨Z2681,(R (R Z7433 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z194,(R (R Z3976 u8 8) u72 72),Z194,Z194⟩,⟨(R u90 Z1357 90),Z5042,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2206,Z6328,Z2206,Z2206⟩,⟨(R Z2861 u64 64),(R (R Z7687 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4516,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u22 Z1521 22),Z5352,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2325 109),Z6662,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3056⟩,⟨⟨(R Z988 u87 87),(R (R Z4777 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,Z5666,Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R Z6962 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u31 Z1162 31),(R (R Z4889 u8 8) u72 72),(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2043,(R Z5994 u94 94),Z2043,Z2043⟩,⟨(R u22 Z2749 22),(R (R Z7500 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4026 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,Z5204,Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z6432,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2889,(R Z7776 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z664 109),Z4572,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u31 Z1584 31),Z5401,(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u109 Z2361 109),Z6721,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3105⟩,⟨⟨Z1005,(R (R Z4795 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1881,Z5705,Z1881,Z1881⟩,⟨(R u49 Z2588 49),(R Z7005 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1245,Z4932,Z1245,Z1245⟩,⟨(R Z2072 u8 8),(R Z6068 u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2786 u86 86),(R (R Z7587 u64 64) u128 128),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨(R u90 Z1440 90),Z5253,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),Z6482,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2968 u26 26),(R (R Z7842 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4680,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5533 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6806,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3158⟩,⟨⟨Z1029,(R (R Z4839 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z5744,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,(R (R Z7214 u64 64) u128 128),Z2645,Z2645⟩,Z3505⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3860,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1287 90),Z4996,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6152,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),(R (R Z7632 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4404 u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1459,Z5292,Z1459,Z1459⟩,⟨(R u45 Z2307 45),(R Z6578 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u43 Z3002 43)⟩,⟨⟨Z936,(R (R Z4742 u8 8) u72 72),Z936,Z936⟩,⟨Z1780,(R Z5576 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z6905,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1094 u87 87),(R (R Z4855 u8 8) u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1972,Z5778,Z1972,Z1972⟩,⟨Z2665,Z7398,Z2665,Z2665⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1115 22),(R (R Z4876 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1996,Z5863,Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z3996 u8 8) u72 72) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u31 Z1361 31),Z5048,(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u43 Z2217 43),Z6340,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,(R (R Z7729 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z602 80),Z4536,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5360,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨Z2329,(R (R Z6686 u64 64) u128 128),Z2329,Z2329⟩,(R Z3075 u64 64)⟩,⟨⟨Z992,(R (R Z4781 u8 8) u72 72),Z992,Z992⟩,⟨Z1856,Z5678,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6972,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u31 Z1166 31),(R (R Z4893 u8 8) u72 72),(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨Z2048,(R (R Z6026 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2762,Z7527,Z2762,Z2762⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4040 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1418,(R Z5223 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z7785 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4584,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u31 Z1588 31),Z5409,(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6763 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z1009,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1009,Z1009⟩,⟨Z1885,Z5709,Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z4940,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2080,Z6084,Z2080,Z2080⟩,⟨Z2807,(R Z7599 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4240,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1444,Z5258,Z1444,Z1444⟩,⟨(R u107 Z2271 107),(R Z6498 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),(R (R Z7850 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5538 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1033,(R (R Z4843 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1946,Z5749,Z1946,Z1946⟩,⟨Z2649,Z7233,Z2649,Z2649⟩,Z3553⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3868,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u90 Z1335 90),Z5002,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6198 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),(R Z7657 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4416 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u31 Z1468 31),Z5306,(R u31 Z1468 31),(R u31 Z1468 31)⟩,⟨(R u45 Z2312 45),(R Z6586 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z958,(R (R Z4746 u8 8) u72 72),Z958,Z958⟩,⟨(R u43 Z1789 43),(R Z5582 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u22 Z1099 22),(R (R Z4859 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1979,Z5788,Z1979,Z1979⟩,⟨Z2669,Z7407,Z2669,Z2669⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1104 22),(R (R Z4864 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1985,Z5809,Z1985,Z1985⟩,⟨Z2674,Z7417,Z2674,Z2674⟩⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R u90 Z1347 90),Z5010,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2177,Z6300,Z2177,Z2177⟩,⟨Z2846,(R (R Z7672 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z559,Z4492,Z559,Z559⟩,⟨Z1510,Z5312,Z1510,Z1510⟩,⟨(R u109 Z2317 109),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z971,(R (R Z4768 u8 8) u72 72),Z971,Z971⟩,⟨(R u107 Z1828 107),Z5653,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z6940,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R (R Z4882 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2018,Z5871,Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4009 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z5056,Z1388,Z1388⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,(R (R Z7753 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),Z4548,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u31 Z1577 31),Z5372,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u45 Z2335 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3098⟩,⟨⟨Z997,(R (R Z4788 u8 8) u72 72),Z997,Z997⟩,⟨Z1869,Z5696,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1203 22),(R (R Z4898 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2054,Z6048,Z2054,Z2054⟩,⟨Z2774,(R (R Z7565 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4056,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1423,(R Z5230 u87 87),Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z6460 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R (R (R Z7795 u64 64) u94 94) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z752 80),Z4612,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1625,(R Z5521 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6788,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z1020,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1020,Z1020⟩,⟨Z1890,Z5716,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1276 u26 26),(R Z4969 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2089,Z6110,Z2089,Z2089⟩,⟨Z2816,(R (R Z7617 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u90 Z499 90),Z4272,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1450 90),Z5264,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2276 107),Z6543,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4732,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z5546 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1041,(R (R Z4848 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1962,Z5762,Z1962,Z1962⟩,⟨Z2654,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2654,Z2654⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1108 22),(R (R Z4868 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨Z2678,(R Z7425 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z191,(R (R Z3973 u8 8) u72 72),Z191,Z191⟩,⟨(R (R u90 Z1354 90) u94 94),Z5018,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2203,(R Z6314 u94 94),Z2203,Z2203⟩,⟨Z2853,Z7683,Z2853,Z2853⟩⟩,⟨⟨(R Z586 u16 16),Z4508,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5335 u87 87),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),Z6638,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3047⟩,⟨⟨(R Z984 u87 87),(R (R Z4774 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1841,Z5662,Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6959,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u31 Z1159 31),(R (R Z4886 u8 8) u72 72),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2032,Z5980,Z2032,Z2032⟩,⟨Z2734,(R (R Z7488 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z247,(R (R Z4018 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1407 u95 95),Z5199,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2230 107),(R Z6416 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,(R (R Z7765 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4566,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u31 Z1581 31),Z5382,(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u109 Z2358 109),Z6718,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3102⟩,⟨⟨Z1002,(R (R Z4792 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1876,Z5701,Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3795,Z87,Z87⟩,⟨(R u22 Z1214 22),(R (R Z4902 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,Z6062,Z2061,Z2061⟩,⟨(R Z2783 u86 86),Z7574,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u1 Z414 1),Z4206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1433,(R Z5234 u87 87),Z1433,Z1433⟩,⟨(R u43 Z2248 43),Z6474,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R (R Z7832 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4636,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5530 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2435,(R Z6797 u94 94),Z2435,Z2435⟩,(R u109 Z3150 109)⟩,⟨⟨Z1026,(R (R (R Z4824 u8 8) u72 72) u87 87),Z1026,Z1026⟩,⟨(R u109 Z1918 109),Z5739,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,(R Z7109 u94 94),Z2636,Z2636⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u90 Z1283 90),(R Z4977 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2099 u72 72),Z6122,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2827,(R (R Z7626 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4380 u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1454 90),Z5281,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2299 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u90 Z923 90),(R (R Z4739 u8 8) u72 72),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1774,(R Z5558 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R Z4852 u8 8) u72 72),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1967,Z5767,Z1967,Z1967⟩,⟨Z2662,(R (R Z7286 u64 64) u128 128),Z2662,Z2662⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1112 22),(R (R Z4873 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1993,Z5859,Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z7435 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3982 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5044,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2213 43),Z6332,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2864 u64 64),(R Z7699 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4520,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1523,Z5353,Z1523,Z1523⟩,⟨(R u109 Z2326 109),Z6674,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3067⟩,⟨⟨Z989,(R (R Z4778 u8 8) u72 72),Z989,Z989⟩,⟨Z1850,Z5670,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6967,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u31 Z1163 31),(R (R Z4890 u8 8) u72 72),(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2044,(R Z5996 u94 94),Z2044,Z2044⟩,⟨(R u22 Z2750 22),(R Z7503 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4028 u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1411 u95 95),Z5205,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2890 u128 128),(R Z7778 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4576,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u31 Z1585 31),Z5404,(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6728,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1006,(R (R Z4796 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1882,Z5706,Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R Z7007 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z4933,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2076,Z6074,Z2076,Z2076⟩,⟨Z2787,(R Z7588 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4216,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),Z5254,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2252 43),Z6486,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2971 u26 26),(R (R Z7845 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4684,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5534 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6807,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3176⟩,⟨⟨Z1030,(R (R Z4840 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1939,Z5745,Z1939,Z1939⟩,⟨Z2646,Z7215,Z2646,Z2646⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3861,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1292,Z4997,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6154,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),(R (R Z7651 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4408 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1464,Z5299,Z1464,Z1464⟩,⟨(R u45 Z2309 45),(R Z6580 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z941,(R (R Z4743 u8 8) u72 72),Z941,Z941⟩,⟨Z1781,(R Z5578 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6908 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u22 Z1096 22),(R (R Z4856 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1973,Z5780,Z1973,Z1973⟩,⟨Z2666,Z7399,Z2666,Z2666⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1118 22),(R (R Z4877 u8 8) u72 72),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2006,Z5864,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z7455 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4002 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1362,Z5049,Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,(R Z7737 u94 94),Z2869,Z2869⟩⟩,⟨⟨Z605,Z4538,Z605,Z605⟩,⟨(R u31 Z1573 31),Z5361,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u45 Z2330 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z993,(R (R Z4782 u8 8) u72 72),Z993,Z993⟩,⟨Z1858,Z5682,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6973 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z4894 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2049,Z6030,Z2049,Z2049⟩,⟨Z2763,(R (R Z7530 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4042 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1419,(R Z5224 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2916,(R (R (R Z7786 u64 64) u94 94) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4586,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u31 Z1589 31),Z5411,(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6779,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1016,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1016,Z1016⟩,⟨Z1886,Z5711,Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z7023,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z4942,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2081,Z6086,Z2081,Z2081⟩,⟨Z2808,(R Z7601 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u90 Z488 90),Z4246,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1446,Z5259,Z1446,Z1446⟩,⟨(R u107 Z2272 107),Z6518,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2979 90),(R (R Z7851 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4700,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R Z5539 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6824,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1034,(R (R Z4844 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1949,Z5755,Z1949,Z1949⟩,⟨Z2650,Z7234,Z2650,Z2650⟩,Z3557⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u90 Z1337 90),Z5003,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6218,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z7658 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z548 107),Z4470,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u31 Z1469 31),Z5307,(R u31 Z1469 31),(R u31 Z1469 31)⟩,⟨(R u109 Z2313 109),(R Z6588 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z959,(R (R Z4747 u8 8) u72 72),Z959,Z959⟩,⟨(R u107 Z1815 107),(R Z5583 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),Z6933,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u22 Z1100 22),(R (R Z4860 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1981,Z5792,Z1981,Z1981⟩,⟨Z2670,Z7411,Z2670,Z2670⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3660,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u22 Z1105 22),(R (R Z4865 u8 8) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1986,Z5816,Z1986,Z1986⟩,⟨Z2675,Z7418,Z2675,Z2675⟩⟩,⟨⟨(R Z188 u72 72),Z3880,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1348 90),Z5011,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2178,Z6302,Z2178,Z2178⟩,⟨Z2847,(R (R Z7677 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z565,Z4496,Z565,Z565⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5328 u87 87),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2319 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z972,(R (R (R Z4770 u8 8) u72 72) u87 87),Z972,Z972⟩,⟨Z1833,Z5658,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6942,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R (R Z4883 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2020,Z5956,Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z7479,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4010 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z5194 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2227 107),Z6392,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,Z7754,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4554,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u31 Z1578 31),Z5379,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u45 Z2337 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z998,(R (R Z4789 u8 8) u72 72),Z998,Z998⟩,⟨Z1870,Z5697,Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R Z6983 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1205 22),(R (R Z4899 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2055,Z6054,Z2055,Z2055⟩,⟨Z2777,Z7567,Z2777,Z2777⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4076,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1430,(R Z5231 u87 87),Z1430,Z1430⟩,⟨(R u43 Z2245 43),Z6466,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R (R (R Z7796 u64 64) u94 94) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z776 u95 95),Z4616,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u31 Z1626 31),(R Z5522 u87 87),(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6789,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1021,(R (R (R Z4821 u8 8) u72 72) u87 87),Z1021,Z1021⟩,⟨(R u45 Z1892 45),Z5727,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R (R Z7036 u64 64) u128 128),Z2626,Z2626⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),(R Z4973 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2092,Z6112,Z2092,Z2092⟩,⟨Z2818,Z7619,Z2818,Z2818⟩⟩,⟨⟨(R u90 Z501 90),Z4276,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1451 90),Z5267,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),Z6552,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4734 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z5548 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z1042,(R (R Z4849 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1964,Z5763,Z1964,Z1964⟩,⟨Z2659,(R (R Z7277 u64 64) u128 128),Z2659,Z2659⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1109 22),(R (R Z4869 u8 8) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1990,Z5830,Z1990,Z1990⟩,⟨Z2679,Z7429,Z2679,Z2679⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3974 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5019,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2204,(R Z6316 u94 94),Z2204,Z2204⟩,⟨Z2856,(R (R Z7684 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z587 u16 16),Z4512,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5338 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3052⟩,⟨⟨(R Z985 u87 87),(R (R Z4775 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1844,Z5663,Z1844,Z1844⟩,⟨(R u49 Z2529 49),Z6960,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,(R (R Z4887 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2035,Z5982,Z2035,Z2035⟩,⟨(R u22 Z2743 22),Z7489,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4020 u8 8) u72 72),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1408 u95 95),Z5202,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2232 107),Z6426,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2887 u128 128),(R (R Z7767 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4568,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u31 Z1582 31),Z5388,(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6719,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1003,(R (R Z4793 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1879,Z5703,Z1879,Z1879⟩,⟨(R u49 Z2578 49),(R Z7002 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u22 Z1216 22),(R (R Z4903 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,Z6064,Z2063,Z2063⟩,⟨(R Z2784 u86 86),(R (R Z7577 u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1434 u26 26),Z5247,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2249 43),Z6478,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2958,(R (R Z7836 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z809 80),Z4640,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1668 80),(R Z5531 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R Z2456 u64 64),Z6801,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1027,(R (R (R Z4825 u8 8) u72 72) u87 87),Z1027,Z1027⟩,⟨(R u109 Z1924 109),Z5740,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,(R Z7142 u94 94),Z2639,Z2639⟩,Z3501⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨(R u90 Z1284 90),Z4991,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2100 u72 72),Z6132,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2830,Z7628,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z519 43),(R Z4384 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1455 90),Z5282,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2300 45),(R Z6574 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2993⟩,⟨⟨(R u90 Z924 90),(R (R Z4740 u8 8) u72 72),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1775,(R Z5561 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z4853 u8 8) u72 72),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1968,Z5775,Z1968,Z1968⟩,⟨Z2663,(R (R Z7289 u64 64) u128 128),Z2663,Z2663⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1113 22),(R (R Z4874 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1994,Z5860,Z1994,Z1994⟩,⟨(R u49 Z2688 49),(R Z7444 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3984 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5045,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2214 43),Z6334,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2865 u64 64),(R (R (R Z7704 u64 64) u94 94) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4524,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u22 Z1528 22),Z5357,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2327 109),Z6676,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z990,(R (R Z4779 u8 8) u72 72),Z990,Z990⟩,⟨Z1852,Z5671,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,(R (R Z4891 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2046,Z6012,Z2046,Z2046⟩,⟨(R u22 Z2754 22),Z7507,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z300,(R (R Z4032 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1412 u95 95),Z5206,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2236 107),Z6436,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2891 u128 128),(R (R (R Z7781 u64 64) u94 94) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4580,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u31 Z1586 31),Z5406,(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u109 Z2363 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z1007,(R (R Z4797 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1883,Z5707,Z1883,Z1883⟩,⟨(R u113 Z2602 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1249 u86 86) u87 87),Z4934,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2077,Z6078,Z2077,Z2077⟩,⟨Z2795,Z7593,Z2795,Z2795⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4232,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5256,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2269 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u26 26),(R (R Z7847 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4688,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5535 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6808,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1031,(R (R Z4841 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨Z2647,(R (R Z7226 u64 64) u128 128),Z2647,Z2647⟩,Z3528⟩⟩,⟨⟨⟨Z165,Z3863,Z165,Z165⟩,⟨Z1293,Z4999,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6160,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),(R Z7653 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4412 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z6582 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z954,(R (R Z4744 u8 8) u72 72),Z954,Z954⟩,⟨Z1782,(R Z5579 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z6913,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u22 Z1097 22),(R (R Z4857 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,⟨Z2667,(R Z7402 u94 94),Z2667,Z2667⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1149,(R (R Z4878 u8 8) u72 72),Z1149,Z1149⟩,⟨Z2012,Z5866,Z2012,Z2012⟩,⟨(R u113 Z2713 113),(R Z7457 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4004 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u31 Z1365 31),Z5050,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u43 Z2223 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,(R Z7738 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u80 Z608 80),Z4540,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u31 Z1574 31),Z5362,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u45 Z2331 45),Z6690,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z994,(R (R Z4783 u8 8) u72 72),Z994,Z994⟩,⟨Z1859,Z5685,Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6975,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u31 Z1168 31),(R (R Z4895 u8 8) u72 72),(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨Z2050,Z6032,Z2050,Z2050⟩,⟨Z2768,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z326,(R (R Z4044 u8 8) u72 72),Z326,Z326⟩,⟨Z1420,(R Z5225 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6450,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4588,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u31 Z1590 31),Z5412,(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6780,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1017,(R (R (R Z4816 u8 8) u72 72) u87 87),Z1017,Z1017⟩,⟨Z1887,Z5713,Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z4947,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z2809,(R Z7602 u94 94),Z2809,Z2809⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4248,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R u107 Z2273 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2982 90),(R (R Z7852 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4712,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R Z5540 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R Z6839 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1038,(R (R Z4845 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1955,Z5757,Z1955,Z1955⟩,⟨Z2651,(R (R Z7237 u64 64) u128 128),Z2651,Z2651⟩,Z3559⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,⟨(R u90 Z1341 90),Z5006,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,(R (R Z6230 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2841,(R (R (R Z7659 u64 64) u94 94) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z554 107),Z4472,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,Z5308,Z1471,Z1471⟩,⟨(R u109 Z2314 109),(R Z6590 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z960,(R (R Z4748 u8 8) u72 72),Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z5584 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z6934,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3319⟩,⟨⟨(R u22 Z1101 22),(R (R Z4861 u8 8) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1982,Z5794,Z1982,Z1982⟩,⟨Z2671,Z7412,Z2671,Z2671⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1106 22),(R (R Z4866 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1987,Z5826,Z1987,Z1987⟩,⟨Z2676,Z7419,Z2676,Z2676⟩⟩,⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1349 90),Z5013,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,Z6304,Z2201,Z2201⟩,⟨Z2850,Z7680,Z2850,Z2850⟩⟩,⟨⟨Z567,Z4500,Z567,Z567⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5329 u87 87),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z982,(R (R Z4772 u8 8) u72 72),Z982,Z982⟩,⟨Z1837,Z5659,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u31 Z1156 31),(R (R Z4884 u8 8) u72 72),(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨Z2021,Z5960,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4012 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,Z5196,Z1395,Z1395⟩,⟨(R u107 Z2228 107),Z6404,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,(R (R Z7758 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4556,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u31 Z1579 31),Z5380,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u109 Z2356 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z999,(R (R Z4790 u8 8) u72 72),Z999,Z999⟩,⟨Z1873,Z5699,Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,(R (R Z4900 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2057,Z6056,Z2057,Z2057⟩,⟨Z2781,Z7568,Z2781,Z2781⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4115,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1431,(R Z5232 u87 87),Z1431,Z1431⟩,⟨(R u43 Z2246 43),Z6470,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,(R (R Z7822 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4620,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u31 Z1630 31),(R Z5527 u87 87),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1022,(R (R (R Z4822 u8 8) u72 72) u87 87),Z1022,Z1022⟩,⟨(R u45 Z1898 45),Z5731,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R (R Z7094 u64 64) u128 128),Z2628,Z2628⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),(R Z4974 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2097 u72 72),Z6116,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2819,(R (R Z7622 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4374 u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1452 90),Z5272,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2278 107),Z6554,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z883,(R (R Z4735 u8 8) u72 72),Z883,Z883⟩,⟨Z1768,(R Z5549 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u22 Z1044 22),(R (R Z4850 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1965,Z5764,Z1965,Z1965⟩,⟨Z2660,Z7278,Z2660,Z2660⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1110 22),(R (R Z4871 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1991,Z5831,Z1991,Z1991⟩,⟨Z2680,Z7430,Z2680,Z2680⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3975 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5034,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2205,Z6326,Z2205,Z2205⟩,⟨Z2859,(R (R Z7686 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z588 u16 16),Z4514,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1518 u95 95),(R Z5339 u87 87),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2324 109),Z6658,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3054⟩,⟨⟨Z986,(R (R Z4776 u8 8) u72 72),Z986,Z986⟩,⟨Z1847,Z5664,Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6961,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R (R Z4888 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨Z2748,(R Z7492 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4024 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1409 u95 95),Z5203,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2233 107),Z6428,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2888 u128 128),(R (R Z7768 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4570,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u31 Z1583 31),Z5394,(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u109 Z2360 109),Z6720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1004,(R (R Z4794 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1880,Z5704,Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R Z7003 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1226 u8 8),Z4926,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2066,(R Z6066 u94 94),Z2066,Z2066⟩,⟨(R Z2785 u86 86),(R Z7579 u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨(R Z1435 u26 26),Z5248,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2250 43),Z6480,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2960,(R (R Z7839 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4648,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R (R Z1673 u94 94) u95 95) u128 128),(R Z5532 u87 87),(R (R (R Z1673 u94 94) u95 95) u128 128),(R (R (R Z1673 u94 94) u95 95) u128 128)⟩,⟨(R Z2457 u16 16),Z6802,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3153⟩,⟨⟨Z1028,(R (R Z4838 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u109 Z1925 109),Z5742,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2642,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2642,Z2642⟩,Z3503⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3859,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1286 90),Z4993,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2101 u72 72),(R Z6134 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,(R (R Z7629 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z522 43),(R Z4400 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1457,Z5284,Z1457,Z1457⟩,⟨(R u45 Z2306 45),(R Z6577 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2999⟩,⟨⟨(R Z932 u86 86),(R (R Z4741 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1778,(R Z5573 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2513 113),Z6904,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3211⟩,⟨⟨(R Z1093 u86 86),(R (R Z4854 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1969,Z5777,Z1969,Z1969⟩,⟨Z2664,(R (R Z7291 u64 64) u128 128),Z2664,Z2664⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1114 22),(R (R Z4875 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1995,Z5862,Z1995,Z1995⟩,⟨(R u49 Z2694 49),Z7449,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z3994 u8 8) u72 72) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z5046,Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z6336,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2866 u64 64),(R (R Z7722 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z599,Z4532,Z599,Z599⟩,⟨(R u22 Z1534 22),Z5358,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z991,(R (R Z4780 u8 8) u72 72),Z991,Z991⟩,⟨Z1853,Z5672,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6971,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u31 Z1165 31),(R (R Z4892 u8 8) u72 72),(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2047,Z6014,Z2047,Z2047⟩,⟨Z2755,(R Z7522 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z320,(R (R Z4036 u8 8) u72 72),Z320,Z320⟩,⟨Z1413,Z5207,Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z6440,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2892 u128 128),(R Z7783 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4582,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u31 Z1587 31),Z5407,(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6751,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z1008,(R (R Z4798 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1884,Z5708,Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z7018,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z4935,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2078,Z6082,Z2078,Z2078⟩,⟨Z2797,(R (R Z7596 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4236,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5257,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2270 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,(R (R Z7848 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4690,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5536 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2479 80),Z6814,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1032,(R (R Z4842 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1944,Z5748,Z1944,Z1944⟩,⟨Z2648,(R Z7229 u94 94),Z2648,Z2648⟩,Z3545⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3866,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1306,Z5000,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),(R Z7656 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4414 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u31 Z1467 31),Z5304,(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R u45 Z2311 45),(R Z6584 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z957,(R (R Z4745 u8 8) u72 72),Z957,Z957⟩,⟨Z1784,(R Z5580 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z6914,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u22 Z1098 22),(R (R Z4858 u8 8) u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨Z2668,Z7406,Z2668,Z2668⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R (R Z4879 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2015,Z5867,Z2015,Z2015⟩,⟨(R u113 Z2714 113),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4006 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u31 Z1371 31),Z5054,(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u43 Z2224 43),Z6354,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z611,Z4542,Z611,Z611⟩,⟨(R u31 Z1575 31),Z5363,(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3087⟩,⟨⟨Z995,(R (R (R Z4785 u8 8) u72 72) u87 87),Z995,Z995⟩,⟨Z1863,Z5686,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6978,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R (R Z4896 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2051,Z6044,Z2051,Z2051⟩,⟨Z2771,(R (R Z7560 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z341,(R (R Z4046 u8 8) u72 72),Z341,Z341⟩,⟨Z1421,(R Z5226 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2241 107),Z6454,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z7792 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z4589,Z724,Z724⟩,⟨(R u31 Z1591 31),Z5413,(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6781,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1018,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1018,Z1018⟩,⟨Z1888,Z5714,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z4949,Z1254,Z1254⟩,⟨Z2086,(R (R Z6098 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2810,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4252,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1448,Z5262,Z1448,Z1448⟩,⟨(R u107 Z2274 107),(R Z6534 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2983⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1745,(R Z5541 u87 87),Z1745,Z1745⟩,⟨(R u49 Z2505 49),Z6844,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3189⟩,⟨⟨Z1039,(R (R Z4846 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1956,Z5759,Z1956,Z1956⟩,⟨Z2652,(R (R Z7256 u64 64) u128 128),Z2652,Z2652⟩,Z3560⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨(R u90 Z1342 90),Z5007,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,(R (R Z6232 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2843,Z7668,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),Z4480,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u31 Z1477 31),Z5309,(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u109 Z2315 109),(R Z6592 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z962,(R (R Z4749 u8 8) u72 72),Z962,Z962⟩,⟨(R u107 Z1819 107),(R Z5585 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z6935,Z2522,Z2522⟩,Z3322⟩,⟨⟨(R u22 Z1102 22),(R (R Z4862 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1983,Z5807,Z1983,Z1983⟩,⟨Z2672,Z7413,Z2672,Z2672⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27024 ok27024)
