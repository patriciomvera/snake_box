import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s27508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 56628540137479) (lf 819738703387082776) (lf 56628540137479) (lf 56628540137479)) (node (lf 4362575929) (lf 116009215361044) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 6936777502612443775012) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004103) (lf 3539285) (lf 13490004103) (lf 13490004103)) (node (lf 15906349229) (lf 94566322012204) (lf 15906349229) (lf 15906349229)) (node (lf 12249052440094493458500) (lf 846764700003172360) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856897103) (lf 1071953475720249392) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879587985) (lf 89620801388574) (lf 11879587985) (lf 11879587985)) (node (lf 33538661834773) (lf 9371873831031705026614) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823360118984) (lf 6789140490831622602772) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 68727329415221)) (node (node (lf 7969822190145161576584) (lf 1117024662070427760) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105016045559963) (lf 139646433230912) (lf 105016045559963) (lf 105016045559963)) (node (lf 761883) (lf 936842191719497770) (lf 761883) (lf 761883)) (lf 8523735103))) (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 774706001621647390) (lf 12416589989) (lf 12416589989)) (node (lf 125907840344261) (lf 129757338665068) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 8707800041680603316260) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 16040583339) (lf 100059853537332) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929465414) (lf 7674674271766769500168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 9003074055346641010738) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836929063844724740) (lf 10939760692) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 102262903406650) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 6936777493816350752788) (lf 134704738771093) (lf 134704738771093)) (lf 136355885383892)) (node (node (lf 1548443) (lf 79171280076816) (lf 1548443) (lf 1548443)) (node (lf 9224227823600260169882) (lf 1144024264971386952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 936846589766008882) (lf 2056395) (lf 2056395)) (lf 8523751521))) (node (node (node (lf 1122437) (lf 3440955) (lf 1122437) (lf 1122437)) (node (lf 10994736881380117200906) (lf 86867861569566) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8486430125394151096454) (lf 1004406082405629994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 7010555475006696325162) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794827) (lf 3244399) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369155863667154988) (lf 8322023476) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8781650092016033906830) (lf 747685508603494414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210993) (lf 8781532987974186729532) (lf 7584210993) (lf 7584210993))) (node (node (lf 3691175943) (lf 113262784528448) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957911) (lf 1116994970223116346) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038938879508502) (lf 9002857866071852417044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121131113)) (node (node (lf 86441664369572064459407374) (lf 8855337954478412857360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 1144027563506270286) (lf 12685107373) (lf 12685107373)) (node (lf 1040479) (lf 1071960076145508412) (lf 1040479) (lf 1040479)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3260741) (lf 10134560903) (lf 10134560903)) (node (lf 11879686315) (lf 1144008871808237612) (lf 11879686315) (lf 11879686315)) (node (lf 7969930299079227113608) (lf 1062965523153518652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824881924623630630956) (lf 9002812845468741419056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319406406334308386) (lf 8322285620) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395921) (lf 738678309751390228) (lf 53331750395921) (lf 53331750395921)) (lf 132507124990160)) (node (node (lf 84628054252196339615170568) (lf 112163273277516) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 112158508154944) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1098968479770247204) (lf 1777753) (lf 1777753)) (lf 8255266875)) (node (node (lf 352291) (lf 1143993478646038544) (lf 352291) (lf 352291)) (node (lf 140200551866551) (lf 131949717749856) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925351) (lf 6494019616045590200356) (lf 1925351) (lf 1925351)) (lf 3178773)))) (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 83569326686232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 116009483894820) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 6936804524210208047140) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 3539287) (lf 10268844169) (lf 10268844169)) (node (lf 11879669903) (lf 927836089560449068) (lf 11879669903) (lf 11879669903)) (node (lf 13758980293) (lf 1062937482117349384) (lf 13758980293) (lf 13758980293)) (node (lf 13503521126143666995278) (lf 8707691962986127622194) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114910844690577) (lf 89620801880094) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412501) (lf 1116992771199860790) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080978823360086160) (lf 9002749779680795328532) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 66528305913909)) (node (node (lf 1302683) (lf 136352529088632) (lf 1302683) (lf 1302683)) (node (lf 138001394393267) (lf 136347764326464) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007643) (lf 801737501433020464) (lf 1007643) (lf 1007643)) (lf 1148555360443678942))) (node (node (node (lf 1335435) (lf 3227955) (lf 1335435) (lf 1335435)) (node (lf 828759099600830600) (lf 819741997224329246) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 846766895469658148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 6936768496512700645414) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1417355) (lf 3342691) (lf 1417355) (lf 1417355)) (node (lf 16040386703) (lf 102258876825652) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644899552838074382) (lf 8707709954294892953608) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 8707709980683172020280) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 100066497658934) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 8855337977568157040698) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 8707664924895688933396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986798647)) (node (node (lf 1810593) (lf 837748699823554576) (lf 1810593) (lf 1810593)) (node (lf 68723839311931) (lf 9372062992111659581512) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 846777895753318456) (lf 1810525) (lf 1810525)) (lf 8389599329))) (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (node (lf 8633913990596238000266) (lf 1080950779504492574) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 116009886089258) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 6789203553321033809962) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3391859) (lf 9731956875) (lf 9731956875)) (node (lf 16174686381) (lf 109959484866612) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 936836692953399310) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 8781587031169715273788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 13087014976) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 9372026955618059157562) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 747687708834709540) (lf 2023641) (lf 2023641)) (lf 8121032761)) (node (node (lf 105014031999119) (lf 927820694518611984) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244511) (lf 1117005965608026190) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 936856485370658884) (lf 1826975) (lf 1826975)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 819749698503360556) (lf 130303739125925) (lf 130303739125925)) (node (lf 972891882211803272) (lf 720654014831771656) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507057873069) (lf 7010609521500759752752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023080250851336) (lf 3441023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133602945163411) (lf 136347764326452) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 801728704534691860) (lf 62127843385361) (lf 62127843385361)) (lf 132507124760752)) (node (node (lf 101715631349911) (lf 116559172075604) (lf 101715631349911) (lf 101715631349911)) (node (lf 136351858475160) (lf 1080977167783411776) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510288969) (lf 828753601639153702) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 1400995) (lf 774702703086764056) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 139646433460320) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 7674611236765148987428) (lf 1990891) (lf 1990891)) (lf 3326229)))) (node (node (node (node (lf 548875) (lf 3326247) (lf 548875) (lf 548875)) (node (lf 1892519) (lf 9371846792941266337816) (lf 1892519) (lf 1892519)) (node (lf 1613893) (lf 122606956314666) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 7231970443788607258660) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468647) (lf 1116987273641721900) (lf 16040468647) (lf 16040468647)) (node (lf 15906513101) (lf 6936723444023752441864) (lf 15906513101) (lf 15906513101)) (node (lf 132507192090831) (lf 9002857882564526833714) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 94568939257900) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 1116992771468492854) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 6567806583544469602324) (lf 1728707) (lf 1728707)) (lf 112434676543674628493180980)) (node (node (lf 10671579283) (lf 684626312492679184) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 918844281589432392) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 936845490254381104) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166882275464) (lf 86869740519454) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302198343) (lf 1062972118612672548) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 7231970444888118886438) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1679505) (lf 3309929) (lf 1679505) (lf 1679505)) (node (lf 1071953479747289230) (lf 102262903357492) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 7674728314962298044424) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 7231979464182001549372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295441557) (lf 107214866481210) (lf 14295441557) (lf 14295441557)) (node (lf 34638307581975) (lf 927843784262795322) (lf 34638307581975) (lf 34638307581975)) (node (lf 729159) (lf 8707691946493453205524) (lf 729159) (lf 729159)) (lf 16712130791)) (node (node (lf 14832607381) (lf 79171280175120) (lf 14832607381) (lf 14832607381)) (node (lf 35738221977645) (lf 1080976068271931468) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241820749) (lf 101165808025656) (lf 6241820749) (lf 6241820749)) (lf 8389402689))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 819749693805723692) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 846773492539424816) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 7231970447087142141994) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3309941) (lf 13892722831) (lf 13892722831)) (node (lf 16174686381) (lf 113256140750900) (lf 16174686381) (lf 16174686381)) (node (lf 44535523123217) (lf 6936768483318561112078) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584161873) (lf 1098981670956892220) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282224791) (lf 136352529055808) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813337) (lf 927851479636181056) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728663) (lf 828752502127525924) (lf 1728663) (lf 1728663)) (lf 136905708437688)) (node (node (lf 8191210140627843072142) (lf 1080943082923098128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 116556554829908) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 114359947558992) (lf 876647) (lf 876647)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 837764097012875308) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 6936642379230459625480) (lf 13893214411) (lf 13893214411)) (node (lf 1080994218402152652) (lf 8707709976285125509168) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10805715087) (lf 107212048400400) (lf 10805715087) (lf 10805715087)) (node (lf 1089971177395601554) (lf 837769594571014198) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858316945) (lf 882793497827508244) (lf 114912858316945) (lf 114912858316945)) (lf 7852679219)) (node (node (lf 119309428007061) (lf 131952334995552) (lf 119309428007061) (lf 119309428007061)) (node (lf 33539064487979) (lf 116554675683392) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 1062940782262845478) (lf 5973286937) (lf 5973286937)) (lf 8389615677)) (node (node (lf 10773348927599370608674) (lf 900803493190074392) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1144019321196298398) (lf 1144050653250683000) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990819) (lf 6789194542823244169252) (lf 1990819) (lf 1990819)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 1143997876692320280) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 122607493185586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 8781496945983028166692) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1269899) (lf 3490145) (lf 1269899) (lf 1269899)) (node (lf 12819194023) (lf 1080958476891324460) (lf 12819194023) (lf 12819194023)) (node (lf 15906611405) (lf 6936768480020026228744) (lf 15906611405) (lf 15906611405)) (node (lf 16175194343) (lf 936846586007912498) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 13086752820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 954865381221597242) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 6789194534027151147028) (lf 64327135043605) (lf 64327135043605)) (lf 136355885498596)) (node (node (lf 12550627467) (lf 711647910256951312) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 9371873840927309676616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 828760198708920370) (lf 1826971) (lf 1826971)) (lf 8523849793))) (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 837756396404949022) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13490512007) (lf 1004399485335765034) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 8781496947082539794470) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679533) (lf 3244397) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 116553870213172) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 9002947931467330224136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211049) (lf 9002866895261339729980) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 102265521143866) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 954865382027067450) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679959) (lf 7674692292762348781588) (lf 679959) (lf 679959)) (lf 17114783927)) (node (node (lf 10551960965571011592206) (lf 1143993478645547024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11658630518499585720364) (lf 1144026463994871884) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1810645) (lf 882808891795603516) (lf 1810645) (lf 1810645)) (lf 7584096321))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350181) (lf 94564442865708) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 950373882396278832) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 9002857878166480322602) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 1117009263874179124) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750395977) (lf 846754802251038734) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 1062963868517335120) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 139651063988288) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 109959484866624) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023623) (lf 936838893184614436) (lf 2023623) (lf 2023623)) (lf 136905573990584)) (node (node (lf 10805780625) (lf 9150666003643397701648) (lf 10805780625) (lf 10805780625)) (node (lf 69823216672799) (lf 1117009264142909524) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 1099008062188847212) (lf 1892581) (lf 1892581)) (lf 3326217))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906250925) (lf 954857684640202796) (lf 15906250925) (lf 15906250925)) (node (lf 1679437) (lf 765699906710355976) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 936845486496284720) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114909770817679) (lf 107212585041944) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339638579237) (lf 1080963973643763766) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 1098966279941685268) (lf 132505178579145) (lf 132505178579145)) (lf 16577880243)) (node (node (lf 6789122479188201341064) (lf 10939760736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 1144030862041055296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 828755800662409258) (lf 16711885001) (lf 16711885001)) (lf 8389369917)) (node (node (lf 15369347237) (lf 1116976278525083672) (lf 15369347237) (lf 15369347237)) (node (lf 35738356228145) (lf 1004417075240370184) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 792723701350400036) (lf 7315726437) (lf 7315726437)) (lf 3473695))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 1324087979878400006) (lf 837753097870065688) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 4362575921) (lf 122606285127700) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 7010564478907416199204) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488486564) (lf 1144008871808335916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285802504266) (lf 882793497022201864) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574799) (lf 8781713125362212110384) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071633) (lf 107212987432990) (lf 14027071633) (lf 14027071633)) (node (lf 64325524299827) (lf 954863183003811894) (lf 64325524299827) (lf 64325524299827)) (node (lf 941365585509941392) (lf 6936714443421567451156) (lf 941365585509941392) (lf 941365585509941392)) (lf 64329148440629)) (node (node (lf 7969822190145161560200) (lf 131952335093872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001528627387) (lf 1117024657037197376) (lf 138001528627387) (lf 138001528627387)) (node (lf 680011) (lf 93469226631210) (lf 680011) (lf 680011)) (lf 115457101795695841518534718))) (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 774706003769131038) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 950352990869733412) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 9002947946860493013028) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 16040419471) (lf 954863182198259764) (lf 16040419471) (lf 16040419471)) (node (lf 100948774286038799349235726) (lf 7231970428395444469768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 7010609525898806263864) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981044251920580612) (lf 139651063988276) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 1144016568389730362) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 7010564470111323176980) (lf 134704470204565) (lf 134704470204565)) (lf 2023543)) (node (node (lf 1319061) (lf 1116971880478572560) (lf 1319061) (lf 1319061)) (node (lf 1548349) (lf 1080973870054113352) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 97867273142322) (lf 1663131) (lf 1663131)) (lf 8523751489))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 1080950779504230430) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 950363986388828202) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 7674638261661448142890) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369155862660481040) (lf 139646432968756) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1712209) (lf 765699907113009166) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 9002893916859104002108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 116559171977280) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091735) (lf 102262903668794) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777875) (lf 9002866873271107174420) (lf 1777875) (lf 1777875)) (lf 8121131065)) (node (node (lf 88521357582479) (lf 7600977371862391160848) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685099180) (lf 9150666037728258162766) (lf 12685099180) (lf 12685099180)) (node (lf 778271) (lf 1098981673909780540) (lf 778271) (lf 778271)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 819749694476828716) (lf 130304007577771) (lf 130304007577771)) (node (lf 936859236700815496) (lf 1062952873400983612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016382146554406048989228) (lf 6936804530807277813808) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898505) (lf 3506557) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 139646433230900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 747685509006147604) (lf 62127843418129) (lf 62127843418129)) (lf 132507124990128)) (node (node (lf 10330573028832560988168) (lf 113262784675918) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16711622839) (lf 1144026463994478656) (lf 16711622839) (lf 16711622839)) (node (lf 6510288981) (lf 765703206855852070) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 417827) (lf 711652308303462424) (lf 417827) (lf 417827)) (node (lf 12819325087) (lf 1144046255204073568) (lf 12819325087) (lf 12819325087)) (node (lf 1990887) (lf 6789167521225479897124) (lf 1990887) (lf 1990887)) (lf 3195157)))) (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 1080947480969347096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 90170691674148) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 7674674287159932289060) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468651) (lf 954857685445673004) (lf 16040468651) (lf 16040468651)) (node (lf 15906480331) (lf 1098966279136378888) (lf 15906480331) (lf 15906480331)) (node (lf 13503584177088541573198) (lf 8781478939281100046386) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7674638256168252850312) (lf 107212987924510) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538930286629) (lf 100063880413238) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823225868432) (lf 6567788569145960087572) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 68727329169461)) (node (node (lf 1269907) (lf 1144050657881211000) (lf 1269907) (lf 1269907)) (node (lf 103916399583387) (lf 1144050653250650176) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608356753915930) (lf 828759099197292592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555360443547838))) (node (node (node (lf 1597579) (lf 3277107) (lf 1597579) (lf 1597579)) (node (lf 101166882275492) (lf 837756396002246686) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 9002812839971183280166) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1679499) (lf 3178857) (lf 1679499) (lf 1679499)) (node (lf 16040583311) (lf 927843783054671924) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300615) (lf 8781496930589865377800) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 8781496956978144444472) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 100066497888310) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 900822188377571386) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 9002812830075578630164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 113039213253971786519593014)) (node (node (lf 14832607393) (lf 837748703850086416) (lf 14832607393) (lf 14832607393)) (node (lf 33539064504365) (lf 1144024264971616328) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 855785095008075832) (lf 6510321749) (lf 6510321749)) (lf 8389599297))) (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 86869740879902) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 1062965521945559082) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 9002812842170206535722) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 3178869) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450129) (lf 954875276826345524) (lf 1450129) (lf 1450129)) (node (lf 44535523155985) (lf 6936714440123032567822) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194641) (lf 9002947960054632546364) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671546515) (lf 131952334995520) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1116994970491748410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 765702107344224292) (lf 1777815) (lf 1777815)) (lf 136905775554745)) (node (node (lf 8191075032088930599054) (lf 8855364976076177129488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956091) (lf 9372062995410194464846) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 107762877792324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 12684992683) (lf 837764092986343468) (lf 12684992683) (lf 12684992683)) (node (lf 1663051) (lf 6936615357632695353352) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 7231970450385677025328) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750792) (lf 89619861864464) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213598867) (lf 139646433460276) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 828750302298963988) (lf 62128917192721) (lf 62128917192721)) (lf 132506990543024)) (node (node (lf 101715094462601) (lf 116561319559252) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 1117005965339246656) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 846768000148668454) (lf 8120967257) (lf 8120967257)) (lf 16846250171)) (node (node (lf 1466531) (lf 774702705234247704) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 1117024657305698416) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 765702103586127908) (lf 1925315) (lf 1925315)) (lf 3375385)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 9371873814539030609944) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 116010289201200) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 7674692301558441803812) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 94566322274348) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629957) (lf 7674593206973476683784) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 7674701316454277955634) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 94562496806956) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 1144014369366966326) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 6789167512429386874900) (lf 1990867) (lf 1990867)) (lf 112434676557187076642734132)) (node (node (lf 10671579275) (lf 684626314640162832) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 8855355999663247949896) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 96767761514544) (lf 2056413) (lf 2056413)) (lf 8523849849))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 101166882259080) (lf 6863008537417445982238) (lf 101166882259080) (lf 101166882259080)) (node (lf 6912794631) (lf 950352991003951142) (lf 6912794631) (lf 6912794631)) (node (lf 13282196226605860044872) (lf 7674692302657953431590) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13758734481) (lf 3342697) (lf 13758734481) (lf 13758734481)) (node (lf 1071961176731369614) (lf 109955995140148) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405532717255) (lf 936823496263729160) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 7674701321951836094524) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235077) (lf 102265520914490) (lf 117108257235077) (lf 117108257235077)) (node (lf 65425170161703) (lf 8855364999165921312826) (lf 65425170161703) (lf 65425170161703)) (node (lf 974937) (lf 9002839851673342902292) (lf 974937) (lf 974937)) (lf 16712130743)) (node (node (lf 1810621) (lf 1080943082922835984) (lf 1810621) (lf 1810621)) (node (lf 68723839311925) (lf 112158508318796) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 1062950677867495480) (lf 8389369941) (lf 8389369941)) (lf 8121098337))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 837764092583641132) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 950362887279837232) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 7674692304856976687146) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10671480971) (lf 3342709) (lf 10671480971) (lf 10671480971)) (node (lf 132503030833297) (lf 113258019799092) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192783) (lf 6936804512115580141582) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161841) (lf 8781713131959281877052) (lf 7584161841) (lf 7584161841))) (node (node (lf 12282159239) (lf 10939760704) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 109957605818432) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827015) (lf 846766900637040676) (lf 1827015) (lf 1827015)) (lf 1121531563521802424)) (node (node (lf 8191210140077751713934) (lf 1116971880478933008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 1144030862041153620) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 1062963872007028816) (lf 942183) (lf 942183)) (lf 3211529))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879686309) (lf 900814488306450476) (lf 11879686309) (lf 11879686309)) (node (lf 15772262603) (lf 7674512142180183867400) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218402152620) (lf 8781496952580097933360) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879456911) (lf 89620398735384) (lf 11879456911) (lf 11879456911)) (node (lf 1089973376418857106) (lf 9371783759039157452854) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595529) (lf 936836693356052500) (lf 132505178595529) (lf 132505178595529)) (lf 111830139851395719213236274)) (node (node (lf 101715631349897) (lf 131954482479200) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 1080980466318344256) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 1098969579281874982) (lf 14564368585) (lf 14564368585)) (lf 8389566573)) (node (node (lf 10773348923200854310916) (lf 918817891967991832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260921) (lf 950352988990685192) (lf 35738356260921) (lf 35738356260921)) (node (lf 1597603) (lf 6936768495413189017636) (lf 1597603) (lf 1597603)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 1080947481775046680) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 116011094507580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 9002857874867945439268) (lf 7449944167) (lf 7449944167))) (node (node (lf 1400971) (lf 3514795) (lf 1400971) (lf 1400971)) (node (lf 11476983951) (lf 1116987273910353964) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898132676) (lf 7674638242969750470664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735759) (lf 8707800049377184710706) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 116559171977268) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 102261024358458) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 6936768486617095995412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136355885498580)) (node (node (lf 1319067) (lf 774698305040252944) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029082) (lf 1080973869248675912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 846774597218435122) (lf 1728715) (lf 1728715)) (lf 8523817073))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380184383522) (lf 8855274911780210950174) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 9002857875967457067046) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648376964) (lf 3342701) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 35737416605713) (lf 6442975284) (lf 35737416605713) (lf 35737416605713)) (node (lf 8191291231262545068174) (lf 6567707501054132387854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 7674728343549600366652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 107214866972730) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 954865383906115642) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 846758100785922068) (lf 974919) (lf 974919)) (lf 16577781943)) (node (node (lf 10551960982613777399830) (lf 7527172381168909221904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 95509714830349899919687724) (lf 9371900865823608832078) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1810637) (lf 936852087324147772) (lf 1810637) (lf 1810637)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 1080958476085526572) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 1062972119417978928) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930162339885) (lf 8707800044979138199594) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13892837519) (lf 3187075) (lf 13892837519) (lf 13892837519)) (node (lf 63225610018867) (lf 116556554731572) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843418185) (lf 8707709957593427836942) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 1071971067906293840) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330428896601853558792) (lf 109964249792584) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279119897) (lf 1144024264971190336) (lf 66524279119897) (lf 66524279119897)) (node (lf 1630359) (lf 90170691747876) (lf 1630359) (lf 1630359)) (lf 2056315)) (node (node (lf 88521290481808) (lf 1080943083728535568) (lf 88521290481808) (lf 88521290481808)) (node (lf 11732696719620923932726) (lf 9372062998708729348180) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1925349) (lf 6567788577942053109796) (lf 1925349) (lf 1925349)) (lf 3162383))) (node (node (node (lf 9740205143286557491204) (lf 3391829) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12684992677) (lf 94564442964012) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162635) (lf 792721504474628104) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994217999302828) (lf 8707800048277673082928) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10805715081) (lf 89620399226904) (lf 10805715081) (lf 10805715081)) (node (lf 31339638579221) (lf 1116992771199598646) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 6125057704176870785044) (lf 114912724066449) (lf 114912724066449)) (lf 16846315699)) (node (node (lf 7969714099905612644488) (lf 13087244384) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550600218) (lf 131948912312384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 846770199171924010) (lf 14564270233) (lf 14564270233)) (lf 68727329366077)) (node (node (lf 15369281669) (lf 83571205636120) (lf 15369281669) (lf 15369281669)) (node (lf 4362592313) (lf 122606285078542) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 8707655926492527198244) (lf 7852597349) (lf 7852597349)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 1324114369164140578) (lf 837753100017549336) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 4362543153) (lf 950352989795991572) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 7674647265562168016932) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907717) (lf 3408215) (lf 9731907717) (lf 9731907717)) (node (lf 11879669927) (lf 900814491796176940) (lf 11879669927) (lf 11879669927)) (node (lf 14027432139) (lf 936836692550746120) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324303) (lf 6936804531906789441586) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027202705) (lf 89620801650718) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 954863184882860086) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 7010501419716539875348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727597867093)) (node (node (lf 2080595987) (lf 131954482577520) (lf 2080595987) (lf 2080595987)) (node (lf 103916399648939) (lf 131949717749824) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 1062942981286101034) (lf 1007691) (lf 1007691)) (lf 140204578824383))) (node (node (node (lf 1597575) (lf 3162419) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 9150359766565317345310) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 1004396186398179364) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 8781713118765142343716) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3260771) (lf 13624500363) (lf 13624500363)) (node (lf 12819161231) (lf 100062001020980) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465358) (lf 7674692286165279014920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 7674692312553558081592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981059645083369476) (lf 100066497396790) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 7600959380553625829434) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 7674647256766074994708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147447)) (node (node (lf 12684894357) (lf 79173159125008) (lf 12684894357) (lf 12684894357)) (node (lf 35738222026805) (lf 9372026963314640552008) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056347) (lf 1062947379332612146) (lf 2056347) (lf 2056347)) (lf 8523620417))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 12550758539) (lf 86869740617758) (lf 12550758539) (lf 12550758539)) (node (lf 57729259987013) (lf 950367284923760682) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 792726999885283370) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593089371192508422) (lf 3342703) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124835161333661712) (lf 109957605818420) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 44535523156041) (lf 792721504877281294) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194665) (lf 936852083566051388) (lf 7584194665) (lf 7584194665))) (node (node (lf 10671562903) (lf 116561319460928) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 1144016568389992506) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 9002947938064399990804) (lf 1827033) (lf 1827033)) (lf 66528306077753)) (node (node (lf 105014166282391) (lf 918813495263854608) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564735) (lf 1080977168588996686) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 104464342908990) (lf 1827023) (lf 1827023)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 819749696624312364) (lf 103915460059301) (lf 103915460059301)) (node (lf 972888033719779464) (lf 1062972120223285308) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824868412175078228012) (lf 7674674293757002055728) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44533509398543) (lf 3359103) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319405306755432466) (lf 1117024657037197364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192777) (lf 765699907515662356) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919390896)) (node (node (lf 10330573028832560971784) (lf 113260637421646) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 136901614297241) (lf 954876376337989696) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385289) (lf 792724804620124198) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 1351843) (lf 711652310450946072) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 136347764326496) (lf 17114325179) (lf 17114325179)) (node (lf 1892547) (lf 6936741473815424745508) (lf 1892547) (lf 1892547)) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3227943) (lf 548871) (lf 548871)) (node (lf 1499303) (lf 83571205734424) (lf 1499303) (lf 1499303)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 9002839860469435924516) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (node (lf 12819243175) (lf 954857687324721196) (lf 12819243175) (lf 12819243175)) (node (lf 14027432133) (lf 6936714436824497684488) (lf 14027432133) (lf 14027432133)) (node (lf 13503584177088541540430) (lf 9002839868166017318962) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1204243) (lf 1144021518340046878) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1144014369366736950) (lf 33538930286613) (lf 33538930286613)) (node (lf 696403) (lf 6936723450620822208532) (lf 696403) (lf 696403)) (lf 112434676557187077582389300)) (node (node (lf 1269899) (lf 139648916504700) (lf 1269899) (lf 1269899)) (node (lf 138001394393259) (lf 139646433460288) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827037) (lf 846773497706807344) (lf 1827037) (lf 1827037)) (lf 1148555359906676926))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 86865713987614) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670172895966150788) (lf 846766896274964516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044900) (lf 6936804525309719674918) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187973) (lf 3211625) (lf 1187973) (lf 1187973)) (node (lf 855780697633505422) (lf 102261024309300) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967755) (lf 9002857859474782650376) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762366017742) (lf 9002857885863061717048) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295408787) (lf 1144021519950659638) (lf 14295408787) (lf 14295408787)) (node (lf 65425170178103) (lf 9371846811632964010042) (lf 65425170178103) (lf 65425170178103)) (node (lf 9003002017000365523092) (lf 6936804515414115024916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130803)) (node (node (lf 1548437) (lf 900799095143661584) (lf 1548437) (lf 1548437)) (node (lf 68723570860085) (lf 927853679867445324) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321741) (lf 882806692772347960) (lf 6510321741) (lf 6510321741)) (lf 8389533793))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 1080950780309930014) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 1071972721200316458) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250155) (lf 6936804527508742930474) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3195253) (lf 9731956871) (lf 9731956871)) (node (lf 1974449) (lf 112156629106740) (lf 1974449) (lf 1974449)) (node (lf 53331750412361) (lf 6936723447322287325198) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194609) (lf 1062952873401057340) (lf 7584194609) (lf 7584194609))) (node (node (lf 12282159251) (lf 131954482479168) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 9372062984415078187066) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 792723705108496420) (lf 1728711) (lf 1728711)) (lf 136905641107641)) (node (node (lf 8191210140627843104918) (lf 954842292282884112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 1144027563506499662) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 1062957274937262148) (lf 843877) (lf 843877)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 837764095133827116) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302231115) (lf 7674485120582419595272) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 7674692308155511570480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023082331250696) (lf 107212047908880) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 837769598262853778) (lf 837769590544482358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 846764700808478740) (lf 114912858317001) (lf 114912858317001)) (lf 1990771)) (node (node (lf 101715631349909) (lf 116561319788628) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638710399027) (lf 113258019799104) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 855775199403425830) (lf 6510288921) (lf 6510288921)) (lf 1144052310303654074)) (node (node (lf 1351717) (lf 774702707113295896) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 9372063014101892137072) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 8707628904894762926116) (lf 1925283) (lf 1925283)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 1080947480969609240) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 122607358967856) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 846766896878944292) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3440993) (lf 2885804043) (lf 2885804043)) (node (lf 16040583345) (lf 1144008871808598060) (lf 16040583345) (lf 16040583345)) (node (lf 14832738501) (lf 6936741458422261956616) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735783) (lf 8707718984583891894322) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 107213926957100) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 900822184887844922) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 9002776801278559600660) (lf 1728659) (lf 1728659)) (lf 136905641320661)) (node (node (lf 12550660251) (lf 684626316519211024) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 8855365006862502707272) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 1062946279820984368) (lf 1827019) (lf 1827019)) (lf 8523849841))) (node (node (node (lf 1409359877) (lf 3408183) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 819741997895434270) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 1004406082137194534) (lf 13893181639) (lf 13893181639)) (node (lf 13282196226605860028488) (lf 846767996390572070) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1417349) (lf 3178861) (lf 1417349) (lf 1417349)) (node (lf 1071961176731336846) (lf 112155286831156) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532717199) (lf 8707800026287440527368) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 855787290273235004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408773) (lf 107214866743354) (lf 14295408773) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 927843786141843514) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 7010609506107596963860) (lf 729111) (lf 729111)) (lf 17114783987)) (node (node (lf 990895282853200020) (lf 1116971880478670864) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723839311917) (lf 1144026463994642508) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369933) (lf 1098979474886524984) (lf 8389369933) (lf 8389369933)) (lf 8121098305))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 94562295382060) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 846773493344731184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930637) (lf 846770195413827626) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3252619) (lf 13892706443) (lf 13892706443)) (node (lf 16174686353) (lf 116554675683380) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412305) (lf 7231970431693979353102) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 9003074060844199149628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 13087244352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 1080973869248479296) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023647) (lf 855774099891798052) (lf 2023647) (lf 2023647)) (lf 1121531563521802424)) (node (node (lf 10805829785) (lf 79173159485456) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705591) (lf 9150666041026793046100) (lf 69823216705591) (lf 69823216705591)) (node (lf 942187) (lf 129753110380648) (lf 942187) (lf 942187)) (lf 3227913))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685025453) (lf 918828887084367916) (lf 12685025453) (lf 12685025453)) (node (lf 13893197963) (lf 738678308946083848) (lf 13893197963) (lf 13893197963)) (node (lf 8855504637150434525356) (lf 9002857881465015205936) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 107212584779800) (lf 14026940559) (lf 14026940559)) (node (lf 8929061901273685835922) (lf 927841584031465526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 87970863185940) (lf 114912858284177) (lf 114912858284177)) (lf 16846332147)) (node (node (lf 119309428072601) (lf 136350381572192) (lf 119309428072601) (lf 119309428072601)) (node (lf 94902964506261946789871642) (lf 1117009263874179136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711885013) (lf 792727003643379754) (lf 16711885013) (lf 16711885013)) (lf 8389566525)) (node (node (lf 10773348927598900822020) (lf 954846689523826712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356260913) (lf 950373879711924232) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 7010555471708161441828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 1143997876692549656) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 122608164274236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 8707718976887310499876) (lf 7047274535) (lf 7047274535))) (node (node (lf 1663115) (lf 3539297) (lf 1663115) (lf 1663115)) (node (lf 16040419495) (lf 9372062976718496792620) (lf 16040419495) (lf 16040419495)) (node (lf 1695823) (lf 7674647250169005228040) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 9002947954557074407474) (lf 17114734831) (lf 17114734831))) (node (node (lf 46730922074131) (lf 10939531316) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987297813) (lf 1080966172667019322) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 9002803822876323872788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1117027414004498644)) (node (node (lf 1269909) (lf 774698309066784784) (lf 1269909) (lf 1269909)) (node (lf 9224227824150619963546) (lf 1117002666804510792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 855781796473192498) (lf 2056403) (lf 2056403)) (lf 8523817057))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 837756400431480862) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893165191) (lf 950360687853895722) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 6789194546121779052586) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 131948912050228) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297806) (lf 6936642382528994508814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 882808888037507132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 109964249595968) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091763) (lf 9371900854828492554298) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 8707709960891962720276) (lf 581655) (lf 581655)) (lf 2039929)) (node (node (lf 10551960982613777399822) (lf 7600959357463881646096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11658900736126696767532) (lf 1080977167783559246) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 794719) (lf 103364831281212) (lf 794719) (lf 794719)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 59927477755949) (lf 1116987273641361452) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 122608163815484) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 6789203556619568693296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 63225878454323) (lf 131948912312372) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535388905489) (lf 8781496933888400261134) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507191877809) (lf 8781713142954398154832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573011789929414664) (lf 109964250021960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511308769138242404404) (lf 112156629106752) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2023575) (lf 1062939682751217700) (lf 2023575) (lf 2023575)) (lf 8389615675)) (node (node (lf 303139) (lf 9372026932528314974224) (lf 303139) (lf 303139)) (node (lf 11732696719620923932702) (lf 1144030862041382996) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1990885) (lf 6936723459416915230756) (lf 1990885) (lf 1990885)) (lf 3457297))) (node (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884133) (lf 1080958476085624876) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 801728703729385480) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 8781587024572645507120) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 107212585271320) (lf 11879456905) (lf 11879456905)) (node (lf 64325255864371) (lf 100063880151094) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178579089) (lf 6493992585651732906004) (lf 132505178579089) (lf 132505178579089)) (lf 9224480056519836713138)) (node (node (lf 7969822190145161576596) (lf 139648916504672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 136347495694400) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711884953) (lf 855777398426681386) (lf 16711884953) (lf 16711884953)) (lf 114852565098911132447113276)) (node (node (lf 1026915284114751620) (lf 819738699360550936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592305) (lf 950352989393338382) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 9002803831672416895012) (lf 7047258181) (lf 7047258181)) (lf 3178789))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 548869) (lf 548869)) (node (lf 1324114368157466630) (lf 837753101896597528) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 11806208975238779568176) (lf 90170691575844) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 9002812838871671652388) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3424599) (lf 13490004101) (lf 13490004101)) (node (lf 12819243179) (lf 918828888426643500) (lf 12819243179) (lf 12819243179)) (node (lf 130305886871749) (lf 87970057879560) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584177088541573222) (lf 7674674294856513683506) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114909770817673) (lf 107212987695134) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412517) (lf 1080963973644025910) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823360118928) (lf 7674584206371291693076) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 68727597867061)) (node (node (lf 3959676955) (lf 136350381604984) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648923) (lf 1144046255204073536) (lf 103916399648923) (lf 103916399648923)) (node (lf 614427) (lf 1098971778305130538) (lf 614427) (lf 614427)) (lf 140204310388927))) (node (node (node (lf 1204363) (lf 3195187) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 774706005648179230) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 1004399484933111844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720617126) (lf 6936741474914936373286) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187979) (lf 3309923) (lf 1187979) (lf 1187979)) (node (lf 16040583335) (lf 100063880069172) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929432590) (lf 846751503716155400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 846777891995222072) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645284720644) (lf 107214598045750) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930803) (lf 900822186498523194) (lf 34638441930803) (lf 34638441930803)) (node (lf 8117540287063797563540) (lf 801722104512135188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800631)) (node (node (lf 1548449) (lf 819734301314039824) (lf 1548449) (lf 1548449)) (node (lf 35738222026797) (lf 1117002667073142856) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956932425629850) (lf 1098976176351641650) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8389599345))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13221568645) (lf 13221568645)) (node (lf 15772115115) (lf 1144001175226941470) (lf 15772115115) (lf 15772115115)) (node (lf 40136939708425) (lf 950373881993625642) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 8707655929791062081578) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450157) (lf 1117002666804314164) (lf 1450157) (lf 1450157)) (node (lf 53331750412365) (lf 846764700405825550) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 8707800054874742849596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 10939531328) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 1080966173472718906) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 9003074038853966594068) (lf 1777863) (lf 1777863)) (lf 8121032793)) (node (node (lf 105014166282383) (lf 8855355968876922372112) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 9372026966613175435342) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 1098982773421408318) (lf 2089183) (lf 2089183)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 9150404810258172526636) (lf 11611234469) (lf 11611234469)) (node (lf 972891882211819656) (lf 1062965524495695952) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507057873101) (lf 9002839867066505691184) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406267060242) (lf 131949717749812) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750363153) (lf 792721505279934484) (lf 53331750363153) (lf 53331750363153)) (lf 1085498367919390896)) (node (node (lf 84122774184073) (lf 113262784905294) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 113256140750912) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 801732003874881574) (lf 5973385241) (lf 5973385241)) (lf 17114816699)) (node (node (lf 1368227) (lf 711652312329994264) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 1144050653250650208) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 7010528450110397169700) (lf 1892515) (lf 1892515)) (lf 3293461)))) (node (node (node (node (lf 155659) (lf 3260711) (lf 155659) (lf 155659)) (node (lf 1368199) (lf 1143997876692058136) (lf 1368199) (lf 1368199)) (node (lf 1663171) (lf 116009886548010) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 7010609514903689986084) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490135177) (lf 3318163) (lf 13490135177) (lf 13490135177)) (node (lf 11879637135) (lf 1080958476085887020) (lf 11879637135) (lf 11879637135)) (node (lf 14832771277) (lf 7674584199774221926408) (lf 14832771277) (lf 14832771277)) (node (lf 140203907735787) (lf 7010609522600271380530) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422724115) (lf 94562295316515) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 1080963974449463350) (lf 64325524332597) (lf 64325524332597)) (node (lf 1745107) (lf 9002758786880050085908) (lf 1745107) (lf 1745107)) (lf 112434528969722038816768052)) (node (node (lf 1532059) (lf 139651063988348) (lf 1532059) (lf 1532059)) (node (lf 105015911276715) (lf 7600977402648716738632) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 882802294725836848) (lf 1810643) (lf 1810643)) (lf 1148553160883421374))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 86867861471262) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 1004406082002976804) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 7010609516003201613862) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1417361) (lf 3228009) (lf 1417361) (lf 1417361)) (node (lf 1071961176731369638) (lf 1080966172666970164) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858267791) (lf 7674701293364533772296) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 9003074058645175894072) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 102265520652346) (lf 10268876933) (lf 10268876933)) (node (lf 34638307680295) (lf 918836586887086138) (lf 34638307680295) (lf 34638307680295)) (node (lf 729171) (lf 7674674278363839266836) (lf 729171) (lf 729171)) (lf 17114800375)) (node (node (lf 1810581) (lf 954842291477413904) (lf 1810581) (lf 1810581)) (node (lf 68723570860077) (lf 8855365009061525962828) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 936849888300892216) (lf 8389402717) (lf 8389402717)) (lf 8389533761))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 9372026940224896368670) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166948361) (lf 1098994318964588586) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 9002839863767970807850) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671497359) (lf 3277173) (lf 10671497359) (lf 10671497359)) (node (lf 16174686353) (lf 112158508154932) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434569) (lf 6936741461720796839950) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 1071960072790016060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 136350381572160) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558581) (lf 1144016568390221882) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023635) (lf 801730904363253796) (lf 2023635) (lf 2023635)) (lf 136905708437720)) (node (node (lf 8191210140627843104910) (lf 954842294161932304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 1080980466318442580) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 1098986071956291652) (lf 876645) (lf 876645)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 9150422824656682041388) (lf 15906218155) (lf 15906218155)) (node (lf 7181295691) (lf 720657313366704136) (lf 7181295691) (lf 7181295691)) (node (lf 132507057627309) (lf 846773493948710960) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956873) (lf 107212048171024) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376620322978) (lf 837769592691966006) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595533) (lf 855771900063236116) (lf 132505178595533) (lf 132505178595533)) (lf 7986913395)) (node (node (lf 101715094446217) (lf 1144030866671910996) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399019) (lf 1144027563506122816) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 936839992696242214) (lf 8120901705) (lf 8120901705)) (lf 8389615725)) (node (node (lf 10773132750418740527108) (lf 83567179104280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 1144046255204171888) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 6567833613938326896676) (lf 1990851) (lf 1990851)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 83571205996568) (lf 12416508069) (lf 12416508069)) (node (lf 46734412128261) (lf 116010423418930) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 8707709969688055742500) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171595) (lf 3473761) (lf 1171595) (lf 1171595)) (node (lf 16040468623) (lf 9150666019036560490540) (lf 16040468623) (lf 16040468623)) (node (lf 15906480325) (lf 7674611221371986198536) (lf 15906480325) (lf 15906480325)) (node (lf 132507192058063) (lf 9002866889763781591090) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 10939269172) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 927843783054721082) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 6567833605142233874452) (lf 1744981) (lf 1744981)) (lf 136905641205973)) (node (node (lf 12550627475) (lf 9371630615761105649680) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 927851482723237960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 1098975076840013872) (lf 2056415) (lf 2056415)) (lf 8523849825))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 9371765731446508404766) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503794375) (lf 950356289807319082) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 8707709970787567370278) (lf 1925227) (lf 1925227))) (node (node (lf 1679493) (lf 3195245) (lf 1679493) (lf 1679493)) (node (lf 1071961176328683662) (lf 113254932676660) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405532684431) (lf 8781587002582412951560) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946225) (lf 8707718990081450033212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954846693886673028) (lf 1116999922454822970) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 9371873833230728282170) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680007) (lf 7231970434992514236436) (lf 680007) (lf 680007)) (lf 17114783975)) (node (node (lf 1302559) (lf 79173159223312) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1080976069077368908) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832804045) (lf 855787294031331388) (lf 14832804045) (lf 14832804045)) (lf 8120967233))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 900814488306352172) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614661) (lf 1004406082808283184) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 8707709972986590625834) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 3277175) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 1080980466318344244) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 7674692289463813898254) (lf 62127843434513) (lf 62127843434513)) (node (lf 7583965233) (lf 9003083068043453907004) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253401) (lf 139648916504640) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 1117002666804314176) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 882795697656070180) (lf 1826967) (lf 1826967)) (lf 136905708208312)) (node (node (lf 10805829777) (lf 1143993478645809168) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705567) (lf 1080980467123880020) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 134151156957288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304812916909) (lf 927836086473326636) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634004080183119200394) (lf 747685508200841224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218401956012) (lf 8707718983484380266544) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114908697059465) (lf 89620398997528) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538930286643) (lf 100062001102902) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595473) (lf 1062937482922655764) (lf 132505178595473) (lf 132505178595473)) (lf 16443662515)) (node (node (lf 119309428007049) (lf 136352529055840) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550665770) (lf 116556554731584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 801734202898137130) (lf 14564368537) (lf 14564368537)) (lf 8389500989)) (node (node (lf 88255274414894044026257412) (lf 83569326587928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592317) (lf 936823495659749384) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 7674638258362913259556) (lf 1876069) (lf 1876069)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 774706000816341022) (lf 12416508041) (lf 12416508041)) (node (lf 117111747322053) (lf 129756533358700) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 9002866882067200196644) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3162467) (lf 10403045515) (lf 10403045515)) (node (lf 12819193999) (lf 1144008871808827436) (lf 12819193999) (lf 12819193999)) (node (lf 61028331806735) (lf 6936804508817045258248) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 8781713126461723738162) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 13087014964) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 1116994970222854202) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 6789203541226405904404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416615636)) (node (node (lf 12684845205) (lf 79169132593168) (lf 12684845205) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 109959485063240) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 882803394237464626) (lf 1728667) (lf 1728667)) (lf 8523817025))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 9371783745845017919518) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503777927) (lf 950362886877184042) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 6936768498711723900970) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 3211631) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446929) (lf 136347495432244) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092566125265038) (lf 738678309348737038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211025) (lf 8707746011679214305340) (lf 7584211025) (lf 7584211025))) (node (node (lf 3691241495) (lf 112163272884288) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 1080966172667281466) (lf 101717107957927) (lf 101717107957927)) (node (lf 974871) (lf 8781496937186935144468) (lf 974871) (lf 974871)) (lf 8121147497)) (node (node (lf 10551960982613777367054) (lf 900799096754339856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11658900734477227950124) (lf 113258019946574) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778319) (lf 1062952876890751036) (lf 778319) (lf 778319)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 94566321913900) (lf 59927477723173) (lf 59927477723173)) (node (lf 972891882211819716) (lf 1062952873400885308) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 110016824881924623630630988) (lf 7010564485504485965872) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 136347495694388) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192781) (lf 9002857862773317533710) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 1071986461069115496) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560988180) (lf 112163273048140) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511308769138242387992) (lf 1080976068271767616) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9076798002143725928598) (lf 1071946882005975076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523833403)) (node (node (lf 319523) (lf 1116971880747565072) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 1117024657037197408) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 9002758795676143108132) (lf 1876163) (lf 1876163)) (lf 3522833))) (node (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 1116987273641459756) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947140) (lf 828750301493657608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929871) (lf 1062946276331290672) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940553) (lf 1144021517937393688) (lf 14026940553) (lf 14026940553)) (node (lf 33538661834789) (lf 1144014369366474806) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178546321) (lf 6567779561946705330196) (lf 132505178546321) (lf 132505178546321)) (lf 2007157)) (node (node (lf 7969822186296669536392) (lf 139651063988320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105016045559979) (lf 8322285632) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 882798996190953514) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 1368103) (lf 819738701508034584) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 1004406080526581774) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 6789203550022498926628) (lf 7047258149) (lf 7047258149)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p27508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324c30e81fb193a19d464d81e501360b9c65b804b03fa176c2fb86110c2e18541248cb5196232e412e863908121bc465285d706fe228465787c1065e20ea173c24b042e324c0fd8c9d03ca0a8c1508c6d195e016c19782031012202c3de87c110b622ac41388a10f8a32cc10b8c930c3a07ec64e8675193617dc30886170c2a32d46588cb90d921024378862d0bae0b9c3848653000a107225bc1e505f60bf46398cb9009e18540fe43bd881a01ac25b8623088107ee33a8c9b03ca07ec639804f02263dec0fe85dd0c2218541798cb3196a32e43648f63077a3cde128825d108b3cdc64b43bd8582207440f87bd0f82204c4228f7d192e0e14652877b07793df631d823a9ec707ec63981e5009e3dec0fe85dd1dc60c9430a8cb902260bcc33a8c9b1efa32941c2837d192e32bc7b183f919413df618783f519420cf46574f7b83f631cc33a8c9b03ca3dec64b8f7d1942085c7ba8c9319660c947b9861d1dc6204c37b87bd197222ac2fd86d30c5a1cf4642816d06d13df613f8f7c9eff190432185a69efb3dec64b86751ee6204c3de881d1efe092c64d8cb51f0232941be8f7c9f0332d4125867519360ffc36682c09ee7092c7b94f7f9ef607ec639811303ca3d041768cb9064a3dd4650830f1ed53df66598caf0d920fe41604f75992e092c7ba4f7b83f631cc0898675193607941328269194a32d41218f4105da32e4187877b19420cf465783f516413db640488db103907ee33a8c9b03f6325c7ae824b04ca09a40fc8ca5196a0c3418d8ca11972085c37b8c93196618742fc86c91eda0e3c65783f5058220843e188af0c5a1cf438c4f6d8dee079417783630e313d760f287e70bb6177430a8cb9063632941c282f3004e09227adc3851eb907ee33a8c9b03ca3db40fd8f5184a23cc665a804b1ea107ee7ad83251eda32cc33a8c9b03ca1f9c2ee861103f63cc41788cb508f2009c31d86c90476204c05d87bd01be20741614f7983ca185437b81fd00320bc27b6c6751936092c0fc8f6d1942085c6498cb30c3a09fc65a863b0bf21b2411d88130f7a22ac45a862d1dfa1cf43838f7799721bdc38c4f5b9eb6092c7b68ca11eeb085c6498cb30c3a081440587c1102a3dce11d8f718c763dbe13f8cb49edb0c347b5c27b19493da622186329eb73d8c65083151eb53d8e33a8c9b03ca085c6498cb30c3a081440587c1102a012c0fe8611196a18ec128823a8ceb0794163822119423d246398675062a3d8a7b3c8dd102919d610a86749ec732e430a87c49ec3043c16f439b831e0e6a7adccb91eaf18543f34f2f83ca07f241dc80b040919d633a8cb90c2a0b1c3f3c1e50f8b012c0fe435d86ba209446d883a8ceb324c3f38cb3058e3d5c64e8325044232841958caf0f8a32943ba86748f8b07947974675844232843a285fb1e9231cc30e8f5b0c62110c7b08713119e1f14430862d1ec619d27b2c40b00a6185c2144675858e19d43628cb48ceb1abc30886750c7e1ae465b4f639e9231cc23c8f631962102401e841c9ec71b1424b8cb49ec3145c28c8cb11ebf102c029861708553d6e163822119421d142fd8f4918e6079445687c1119a3d6c3894f5d8c8a09223f3cf4918e60b1c0f287e71eb714647ad47e799260b1c0f287e71eb732c4029861703f91f9e659861d044232843a285fb03be3d24639803d0fce1abc31688ab115a1ef43e088090fc611a400581248fcf3d24639803d19661874163822119421d140ef87e711971ef440482048a5715d429547e7881217ec42d88ab11961074316871308f2195433b8cb48f931f243f34f5991b6204a7abc22119420ca40ef86f11e9231cc08782e3104e1f044058f55996618741024f53996a3d4630881fc9e9f08141708f4d901623744134f4b820232127a4c1a319093d1e2b98f458b7214a27a1c8d510bd3d0637b82f29e7f22e479ec8d510013cee302803b03ed3ce632780a504913cde1c28ca49e6b185437b82f3003207f2799cc73191e3c7c1828c9d070a0f0a451c7c31146175a798c5f70c2232d431d86c90476198c40988db11693cbe1be8f2d85da0bbc00c85dd03f919ee14086778cee176c33d4f2b83c2016c1034f29817e2daa793c8e70fe53c867928b849e3f323c652831718e526f64de8f211e3e136c26289ca937b3c9c78f89c1099226f2793cf271726132c5ca4f2789c6135c5c74f258f4e1e4c3d58b869e4707ac0c5818f05e53c8627484dd09a22eba78fc9c3138e133c4dd4f1d80b218741034f1b8bea1a5c33a40cb81963c660c481ca9e0f17147834f17873e3c563b587690be93c4e0c9803088d31874104446388d2151c2314f118816148c309842c9e1f192432385a69e1b15ec0bf418d831606340184f0b912618d6470887a8c6718d42e68632890311b42404f099aae08846c744ed8b8a10d423884ed09753c1e21a84be9e0b1d9c3c64f0388e2126a780c1631dff1fcc47387ea83070d942be818082f3060c2a5817887330e2c0518248872f0e642d283969dfb18ec3304efb829606440e94ef9869e0f1c77bc2d90671058609e811f02c13bd62ac8549011e1192776c3cd1dd93bce35d86b51d993bc60c481cc9ddf0f1c749c2d91d253bb609f81ba9dd732dc65a86b71935026604c809d0b4d3ba62f685db1dcf013c0fe4ee583c20dbc11d4ee382260bc2770c1dd03e5) (q (ReplayFast.packedGroup 6 0xd34659861d001e0b5c00b8f85194a3cc41fa8caf067a3dc45288f2d06d60f8c1f2823b143e298440a813f0e4e1f0419c880b106e3cac3e687f7037d3dc67c28ca506ba1b9464b8c930cea32cc30e80171f2a1ef445a88ab001e326c0fc827f196a1b242fc86610c5a1dec39e8f769e630d743728c97192619d4659861d002e3e543de881d19360b043648cb504fe32cc33a8c9b06ba1b9464b8c930c3a005c7ca87bd103a0b0435e8cb70d9232d431f86110d5e19ca0fec6d30581005e79886e51ee2325a007cc93196618743728c9703c2327400788150f82202c1028f2b065e31b46578f9d193a324c3728c9703c219d4659861d001e20543e0880b040a0cbc6578f2b18da081c02a88bf10261ef440e801706ba326c1558cb70d7a0b0c34480df093a3e3406e400f992632cc30e86e5192e07841ae800d03ca20ec7cd837106e632946578f9f10121ef43f08f31047a000c007804b035a07f463986170c2a04947cc8cb09e631b9464b81e50c763cc27cfcc93196618743728c9703c20d741038f2b001231b411e8f9d8556296a7cdc1e1047608e42ea8009001e081c7a682e490771b9464b81e110763dca7ccc51919713e560f088091026081c004823c9e9f1dfc34347c38d820b0200bcf4f0f8632747ca8027002e1b946498c9703c2079465981fd0c3a1774102832505e13e5e33a82309ea732dc1558c6c9e9f3e5404980170dca325c0f0835d03ca3d3a3e1cf950126005c3728c9703c20d740f287c31e9f202c3e08815047a18ec7a947c381263d3c7ca80170dca19d46498c9703c20d740068c9b03ca08141038f2b064a0cbc0058c6d195e034c1558cb3196e1af431e823d102a205c3e087c3117e20a4343877f07e20dac17286f103fa185465c4f9581261b946498c9703c20d747a7827f196a18ec04b823d18da3dd640b87c51e553d3e649861d1965296e31e8cb68f771eec0094a538eea0eea372c2670dca0d740068675193632cc118829d196e1af47a746e584ce1b943258f7514a51efe3df80128dcb32cc33a8c9b196e1af4529836b06ba00340f2826714b61b94308864503fa005c1244aaf8dee32e2529ca53196619d464d8cb70d7a00347ca826904861b945574f95996619d464d8a53196e1af41ae800d1e9f1ba452d4a539e9e32746598217192618740ef835d001a19d464d864b054631b402d820710121ef440e82a1195e099c5298385194a0fd416086af0d9232d47c9c6110ce53e360e38c849e9f085c6498f4f065e32bc659835d001a19d464d81e504ce012c0fe8611196a0a8436486e514b53d3e7a782171926077c00681e505c23d843788c731972013c30a826703f93d3e10b8c931966187441387c110163cde0ef8205040e0cbc02d8caf053e31b21aec00d0cea326c0f2824b1f16176c3088615196632d465c825104ba325c652809b04920dac79b837f193a32bc0f186f106ba328410b8c930c3a0cbc7a7435d8cea326c7c58611196a09746528251192e176c12581e5013609241bf8caf1e6e32741b58615197232cc00687451f1a0fe4193835c9f23077c19582050406187c02d8cb7054631b27c7c6bd0c593e360f186f105c20c9c1948caf0532324a7c5c24b0fcd3e2646a88b8919b233446e88ac9f0f3dfc33c4f85834e32127c1c5170a3232c47c0c40b1dcf125c21648d18812181c28c841c8927079477344878926121c2d347f191b620923e7c7cf0fe11f2638881250f9223427b5c71108f23daa7bdc2a7195d3dae28b8519085a32c27aec06b0abd3cd6205842c9dd3102420e8711096f218416ec8c3119d09f633082c1116e07ee46e881e801b07ec006836b03ca09f416e8ca1096e32747748cb9062a3daa774c1e51e690b7613e81fb001a0dac0f282dd0c2a07f400c804f1e8231cc64e830105cf0f0c65242dd84fa07ec00681e519720b7464e8f5d194a0b9c18d8c971dd231ca16eccb30bf6085c649861d04fa07ec00681e505ba0b641848c73009e07f43088617196a32c42048ee9192e18ec10285d7101623744504ee99dd207ec0068f7586d6079404d82489ed731cc027811303fa17741794f5d84fa07ec006836b07853cb60f28f2c84fb07ec00681e504ce325c7ae8c9d04fa32847b582e786d60dbc657833d05de0bb437b811319720c6c639427d9eba32740fd800d06d607941738cb504fa3294186830f18e632e47b1c1131e810b9e1258f5d193a0b9c7b54f5d83f6099c0068c9710770dc47b546238f9622ea173c1fb001a0e941b5867519360794311811318e60c6c1868cb919421bdc10b82ef192632cc19282e68c4707ec00683a506d619d464d81e51e820bb465c8325061e328410b8c9319660b9e30e86c910760b0216dc8db101107ee0f281df03c2078c6498c97193a085c65081fb04ca3294186830f18e632e408982431e8107ee0ef8c93042e32840f18c9d03c2325c0f28f5d18e6013c08981fd0bba18541798cb9070a0c3c652400d83f632740068ca105ee3dac25b400d9ec6099c7b182e71966085c649861d03f6327464b8f751ee60b6c40a87c11016081c0068f7b196a17e43114f7b84fe3d8e02581fb193a07940fe861519720c0c1848f51994a22a60d68c729077208410287c58f862032311cf7d0c76206c2eb87cb11510b9e33a8c9b03ca092c1738f51192d0b9e1258cb3042e) (ReplayFast.packedGroup 6 0x31cc01d82e705d6045c1b5801103ba2fd45fc8a53070a0e2464b8f55063a32e47ad8cb51efa205c46a880103e53d6e13b860d0e321c7c3a685b90a4e169c24386430cf13d560068c8f03ba07dc3fe88db102608ec11c863d1197025465b829718d90ba65fa8bf90a2e1464658860f1ee50b9e173800d191e07747ad8325067e324c1748f55196617fc30e81f311961ff27b7c1a519093d560f5800d191e00ec6398113035a3d04652831919710ba67ad833f19260c9417381eb001a323c0ee82e91e8232e43048f5503e13dae24485a685d33d6c19f8c93064a0b9c0068c8f03ba043408982e918e600ec7b78cb91ed63dc638f8517024a1f94461880314a607da7b5c00d191e07742fb8f6a9edf0034647803b03ba18247b5c1f71eab1ff446d8809001a323c0ee8f549eb70b9c00881eb001a323c0ee82ef05da17742f786f7003204340898cb918e6182401d831d03ee1ffc40188dd118622b43f281250242145c28c815719620da4215873d0436110c6598c930c3a18c2173c00d191e07ac00882e7192e094c771cf8519490b9e12582e7001a323c12f8ee29e63094c12f8c971dc732d404d8645115d294602d820a94530dbc11d82390ba2002410548af84c20922376c6b1115d10b621c80308307102428c841a8023326c0068c8f03ba10b419f8a2906d63d6c64b824d030632945298cb31dc61bb437b8cb91e621ff446d8813113e294400880950f9632da798c00d191e077479881f09dc70034647824d03d607747718f6b18e632dc01d82a903e631b43fe809511b6204c11c4f5b993610b4514800d191e0a7414c8385196e32bc65282590d823d6a7b5c1eb001a323c0ee824d0c7a08ec40b88d5100207cc01d8ee318e53cc618e88a89077025441d4a29993610b419f81eb001a323c0ee8bf9196617fc7988c97049a0bbc17686ed0dee045c08a8113197231cc01d831d03de1ff43ff88db11ba204c44f881f002232dc15382a9195e074c636809514a207f41e483c71451004631e861b0021060e0068c8f049a060c3fe88db102620ec04a8c6d05520a9465b8caf1dcb18f47724f319966326c2168f31067e0034647829d053232dc65786bd1ed6329412c8f5a9ed707ac17785e904d609227adc18307ea1ffc0fd82c09e630cfc0f5802705d920ee0068c8f04b2077411e8a510c7a0dbc7bd8cb6885b326c0068c8f03ba10b446d87fd030632945fb8a53107607ca773c11303d6003464781dd1dc60bcc192836b070a080c64b880b1ece08e25fbc1eb001a323c125824d04b6325c65a809b1eb5294e00687bd191d234e0068c8f107700ec454418383d6003464781dd074609643888cb90dee20ec4698cb50c0a07c40f98f1f006600fc77181131962184c29181370e3a068c0c148d3801a323c0ee88cf0f7a07ca467c60d001a323c019803f007632c4639840b0a463b9a388c1dd0c120c640f8442d9926326c388842c915f18e43304711902620240068c8f03ba0c9445782030ba2187c004805b196e31b4467823d0e21233e0068c8f049a1c461518c96885b324c64d81eb001a323c21682ed05e21bdc65c8f31001a323c304836b03ba199464b838f070a32bc65283f5063207c440088d5108e294a332c813101208ec11c85d10012081a216c8131926326c0f5800d191e07740138019005e043408b811318e600ec4698bf705de17742f486ed0df61bdc65c8609063a07d4400880311aa230c45c87e5119e3dbc7b882490cca32941368cb5085a1dcc388442d801a323c30485170a3232c4216847919661b243314665801a323c18e86091eee32d43bd8f6b0cc93dde0068c8f063a00ec5fa8bf9024a145c28c8cb11ee7121c2164f71801a323c01d81dd063a18240fa880311861f9440988091936325c7ca823b047a187c0048095196e080c6368f711ee60a0c7c181249ee70034647803b03ba0c7430481f51002235445c8281196a1b343b98efc9ee30aac65783c714a93dbe0068c8f049609341248c9697ef00346478bf71e630964126884497ef0dac0068c8f18e600ec0ee823b192e0e3c1c28caf194a3c7c1fa8a6103dd234e0068c8f022631cc01d88131012324c64d81dd0b9e174410282070012016c63688d306d6294464b838f070a32bc6528f1f04b20fd40fa8a619002235442383b894a30774126823891a7044c6398027193607ac17786fb0df21bdc65c88d3196a0034647831d001a323c0ee863717f2287c64b863d049a32dc11c82ab195e0f1c1ea878b1585287e137824891a718ec31c8c97054632da457c00d191e0774192833f040a324a41dc341022a0bc23e6c6051dc11f060068c8f1dc21ef62ff8cb28dcb148c39046758bfe3b821aeccb1001a323c182830718e632e413ec0511e21003e37b8ee2801b19d464d835d0dca325c0f0800f042e3284659800d0f8232941ff827d195e0dbc7b988130f7a207416086c91edd1f2e1548c6c84fb19d464d800f042e32843e08ca507fe003465986e5192e07841ae81e504fe32d431d86c90bf209f4160877b103a32e43de881310763dcc64e836b068a1bdc17747c184f600323acc7cb11a51d463a885490eb100360078217194219d464d84050019004611e80110bad0666410819791aa22ba00bc199032e00c2006c35d001a2952007c6e5192e07841ae800d0cea326c5fb8c931f2e))) (q (q (ReplayFast.packedGroup 6 0x14446781f287f308a464b800f193a003464782ff04a600421dfc00f193a00346478275071f00441aec305115100461148011192d09d612583c28453003c64e800d191e07a414382a1193632dc30f8f371012236c45a87fd0452096412d8ca5196a0dfc1c34229996e003c64e800d191e07740f782ff194a0dfc08b8cb51dd6181431c866303e611e401f835c822f09b41e1401183de1ff446d800d191e0efc4238f52801f0044006800f045209d46578117155e0e3c0f787fd11b6204c0068c8f03ba0a6415382a51196325a1c7c00f19360034647825917ee329213ac0111942003c64d83f9022e2abc0068c8f03d6077413a8c97053a0e1c65a8eeb0c0a096c16081fb03e10e1e322809b143d09d60088ca1001e326c1fc8117155e0034647824d03de1ff43ff88db11ba204c40f82c104ea0aa4636883b1dc509d664d86c1196d07ee0fd87fe822f0044650800d191e003c64d836b022e32bc1fc8387192e0e14652830b04b2298413a4387801e326c1b5800d191e0774126838f070e329413a87fd11b6204c3328239192602543e54387822e32bc0078c9b001a323c126801119420fe41b581dd17ea2fe41c483870f8607bc3fe87ff11b62374409881f1efa0b0465a86af0eee19ea3e1c00f19360034647824d002232840ee8bf517f20c441898c731972234c02881f30ffa236c4098f7d047632d431b87770e230a041cac60d0cf101460068c8f17ea2fe4028438f822e32bc0078c9b001a323c126801119420fe41b581dd196e18f411d881511ba207c3e14275802232840068c8f06161c4208bc36b002232840068c8f001e326c0ee838f06fa325c652824d06161c443fe88db10263cec0088ca1001a323c0078c9b194a0c2c64b824d0e221ff446d81dd054e199464940a38146169a007c1eb022e003c7728ee2801f003c1438c971dc6045c55787110ffa236c409800f052a296c0068c8f03ba0a4c11e809518d9045e007801119420034647836b071e0df464b8ca50616094c38887fd11b6204c7aa400f94d6003c0068c8f17ea2fe40c78f85194a097c1298cb5192e0e543bb8f4b14d609d40088ca1001a323c0ee83850136329405d830b00660134658860b07ee045a173c28505ce325a007ca6b06d60044650800d191e07745fa8bf91dce325c0078c930cca236c3fe81ef06220c4c1858c73197232944698389070e07cc028c60b0c0a32c465a8051090e3c420f7c00d191e077438881ef11a63292007cee7192e29ac1b58011194207ac0068c8f03ba32cc2ff820d052232dc31e823b102e235440081f106220c4c639800f19713b9e5358caf04ea0044650800d191e0e14652830b07e62952535ccaf04ea004465081eb155e3e1465283f31dca1c443fe88db101229ac1b78117192d3b960068f31191d2abe0088ca1001a323c188831318e632e4514c1eb1ec50efe31e83be919732dc63688498c7a1f021ddc1eb05d909d61dd8c93051e31b41308c97012a0eec6498011194200346478275194a0c2c14688488e23003464781dd0e212126125800d191e0774657836f0472205c46a880103e2181413c8cb48777098464b824b002232840068c8f07760a4c636809500b6211c1888313061631cc65c8ca50dee3b9a423c05b03ba211c10385cd0ba207c47b887c0908f0774404880b11b623743fe881503e2173c3e043bb801a323c12581dd195e0cac13a8ca506160eec46d87fd0e2307c438881ef0c0a32e44678cb4908b230c42447c1812a08f21dfc61f1f29045e142828719263e4465740119f0a045c19f8c93067a32bc1928011001a323c0ee8f4918e63c7c01d83bf192e294c1458289196e31b430f805b04160fde40488db0ffa07d21dfc00d191e31cc01d8ca503ba094c1dd88db0ffa1f021ddc809102628a2173c00d191e094c0ee8ee5119608e211fc5d10415045e173800d191e3bf465a811704be095442241179dfa32d40068c8f022e3dcc65c860905ce0dac00881dd077609d46528aaf0ef60efc77e8cb500220eec1308c970c76045c7b98cb904ea3294557800d191e1824173836b03ba000c11f881711aa20040f843bb9dfa32d408b8f731972003464783bb007631cc0d68ca5155e1dec52f43bb822e3dcc65c800d191e0eec557831d1ea10eee77e8cb5001a323c08b8f7319721824173836b03ba07dc40088d5108e3ddc64b8385071e3294657877b07ee0eea7bbc7fd11b6204c77e8cb5001a323c173836b03ba3df27b8cf590ff93bf61738f71031e3bf27b9c1eb0dee0bc27b8c11703d61bec1784efd97ea2fe43bb8efc90c7223c4314efd802209e477e4aaf83d600346478319155e0bc27adc2db0ff93d560068c8f03ba0a5479dca5b04750efe0fb880111aa211c1df4efd822e07ac17882e98bba17a433c4117804e006408b82e91dc6092c1738011001a323c5fa8bf904a6097c64b8cb5072a1ddc05d82cf0ced1dde24584990b4d0ba6006811318e60b9c1758117021a00bc00c81eb1eaa3c7c3bb8cb505d232e4306800d191e00ec0ee8f7085d30034647803b03ba18240fb880311861f9409281210a2e14641748157196219041b4860f085617d42bc843708cd1dde089800d1eaa3c7c64781dd18e63cec40088d5108e22e4652800d191e1814173836b19661b143bb83bb1dfa0fdc64b838f195d3d560068c8f0226) (ReplayFast.packedGroup 6 0x237c53a47f3886a1fca438c55b02f5216644d887e8fbf21643ef416591ce21c20adc1650a6a056a299c5350a660cea639c50f041531b62e3872f0f152fe62798f0697ef17240a8819503a52fd623885a6955f04ec1ae4083810601f40184339830e0ce241ac50f1e8d0ce619c8379106a20fe470883e94d71434209851a94c3010405d483391ce20ca52dc6a314a5220e47388830a81294e39a87370be929462878f4490ef231c43b4a1f80ea058a472c55908c9237e34d843508e212e2392c72506a63bda469c5130b4d233e27b84be9197104c6e448bb8ad2139c2e548a98fee0ce441bc8d9106d226644a87ef91b21fba43dc7310e5a17d241dc5410fd6239c44147f38d3612e2170c2e10fe520ae2b685bd030e20240dd48298eca1d8c2fa48278a261d8c37e452b8a1e14aa412c50f0b6e14a240cc50f0a51205609f83f4902705443e545258a1e1492406c89b11310bb608982ec90133bfc0af480182760fd23e5c1d71de11f0e2e383ef0d3a1e3a3dec6a30d4e17d2372c68f0d2a17d2332c57d02f90b864738890832715f417040cb829e032a063c193018e072a2e7c3590b9d0d762b3850d06b9175644d88568b9f14342b3813b023e057c3f587ed11ce23843f9887b0376160428f45cd8af21d5a234c8e711c90fe60b1830d02b907be1f081ee825f061c3ae85c3027e0b641e98379107e23843fa81ba825304bc094803087ef238446f43f58b860f240c381ba877f0b64191439985b20de21aec51f02be0b9e43d88e10fd90b860a4817c85bf143c38b8f0f0be90a2644d87fa850b01c4075423f8fe6239c427423b8aea1d4a11cc56d0b9507ce01f81f2845315cc2dc8526841716dc20f852683df1d9c39c878a806717ec3a0862c80233dcc37b802f0be900160078c9d001a323c0ee8bf517f2001464d80330022092c126825b04b2325c65a8ca503d219141c38399071a1ddc0d68c7300760c140878a5303ea1ff446d882505ca1bc41ca8cb8802300cc0078c9d001a323c0ee822903de1ff446d882500220b940878f4918e500461148005193600346478cb303de1ffc46e881f0ffa236c45e88251026082c6498033002232bc0078c9d03ba17542e9823b192e0a7465b86bd0d0e0b041e783f51ec23d42114c00f193a003464782ff06ba32920fec3fd03f9082e0068c8f001e32740088caf065e00cc0ee81ef0ffa236c40488250406002c16f41178c261b92028c5cd0b9e1a1a019c011195e003c64e8373192e0db4652836b04d60f0a002c011195e003c64e800d191e07740288cb9060e1824378803306e6325c1448285051631b46498cb700b60cbc30f820b1012202c46d88dd0ffa209c171800503e900ce0078c9d00a232e4378800d191e0c1c0088caf03ba045c64b803319260a3c1148c6d012a090440b88d510520b8419383be8067045c64b800f193a014465c86f1001a323c1838011195e077419782e11056230c4078819047231b414b8cb70c7a187c0194239812a016c11f8240822f003c64e805119721bc40068c8f060e004465781dd05120a141458c6d192632dc197805b0c3e0b847a6820a80a3003464781170f7a014208bc011195e003c64e800d191e077431b85d10452324c1978117196e0a2c14b82e7192e31b465a837300b6025430686db0416202c46e88150472098e1258672822f003c64e8011195e18f431c8c97196a098c1b5836d022e3292131c00d191e07741148c930ba2003c64e8011195e0cbc31e8c97051231b402d820b101623744138639196a098c2ea82e105fe3ccc7b78ca484530a141488a5b192d01460088caf001e32740288229065e0c9c64983bf84363282114c011195e003c64e800d191e07741148cb705160a4414b8c97192631b41b9805b012a090440b88d5101a080a114c61b196501460288cb505ce08a465b42e7802232bc0078c9d001a323c0ee828b05220a5c64b8c9318da0efc197805b102e1f14105422980a232d40088caf001e32740068c8f03ba0b9c46e8815077e325c144828518da324c02d832f0416203446a88c104510efe0ee837304aa3df2173c051196a004465788bf04531e04359868680a30044657800f193a003464781dd119e18346598051194a09dc1148c9706e60b9c6498291051e32dc63680950482205446e88bf071f1e0435c868685cf0044657800f193a32cc4678051194a003464781dd065e081440488db0ffa0d740fa4229802232bc0078c9d001a323c0ee8289050a0a2c3228c6d192632dc339805b065e1abc23481f7901a1e0446a88c10d0d01460088caf001e32740068c8f03ba0bfc0288253192e0a241428c6d1926016c19783f708d101460078c9d001a323c17f8011195e0db40ee81f70ffa236c404881304760b9c64b8c9305120cbc5288c6c8067082c00482408023003464781dd0022324c1468299054e0a9464d8c97196e31b4126863d1092205c40d88d5109a200445d87bd001e32740068c8f03de0c1c65c830518e607740f98033007e233c6588cb51dd63c4423c86628023003c64e800d191e08a464b83f9194a004465a8255071d00461fc8ca50452325c0068c8f03ba0efc1b58011049a326c149829518da32dc04a863d0c3e3dd4120401187f232941df838307020dac1148c97001e32740068c8f03ba00443328305060e236c6398cb90ffa)) (q (ReplayFast.packedGroup 6 0x1b9437447bf841a0d22395c7a914fd1bbe3a1851e86b70d6c52a468180a6185c797467f996e3d02009c0131e61175e23684a089f7235c53c44f58ab21d52211c9e9069a0d8c43f44178ab21d5a196c7171e5e08ca105c41f08c5030e173851c802727a40eb8a2114f604ec2b680c3020e0cb453c801304150cb60618109020e27a453d856d0b7215d41968a750b5a3d0444a87ef082a149c0638a81069a3b9a20ac9e914ea16b47a0889310da22440b28411082a29cc54087ad14fa13dc53b843108da128423f867d0ca21b8a20ac57509fe115c53e84fb15010cb6061818514f5004e4f4856d14f216ac7a088911126225431a87ef030a29d4196801311b629ca009c1651e4e14344f4813b0b861cf406f8913121e110c27f84f50af2119453e8a77085e11b445e88830942015c06087bf0a3a147c0af8415082e1bbc009432d94f227a420888d8830b13f446240138d021a0c33f85d70e5622341968013030a21a2061c9e914f615b40eb8a210276030c21185b90aea29540588a750b5a3d0411c88950fde057408d83111032149c6478717008e0234214442393d229ec2b681d7144204ec53c820b8b563d0444a87ef08460572061c9e914f615b40eb8a2100e2237416a80c314f216e42ba80b114ea16b47a08893112a21b43f7820b117614942938717026a031c797834d046522ee53a85750b720b544f48911122a10447b28481046629dc1a680c71032184c38a86eb11761ba2105c57508ce156410585cc818727a42b680c291bb231453d40c38b563d0444888931e4e059431a80c314e602c453a88db88262366211851c91af108c4f440c380e227a409d80df1226243c22185791e92119c2318a77085e104445e851d0182030c3dfc035023a01e43df87d291ab10d422f48cf8086011c29348c980ca157a463c4250a4923166598a8091871834307874f0ab2117a0a6c14d00610b7e38a82de917b16fc7a348bb8c7e3c6a065c1d7019522de3038ee88b9f170c2e7401183d600421c7c61b071d05862b3816091670c6c77547f389e61fca457c5c5119d16f62de88ba83e7182c0f946ed8bf21bb2453c1e9115d1f060ef87c083c7078c7b041bd8b8606f2101c1df04050b8e0f182e285cb078c172420783be081a102c1df040908f60f0823c8483078412044198812106220dc40908351076204841c83e307740f844a38b7e128a28fc50d0a3d146e286851a8383170c0e041b98b8606e20dfc5c3037d1e0e2e08782895316fc25444a78b7e129a250c5bf094112962df84a483eb07740fa47d591aa1f52445c8dd11151efe46e87be90bb237442e47e391ba1f8a3ffc8dd0ffd229646e88b690df231c43747dd918e1f72443c8d9110d20be46c882e8de72384379488991c22222436c8e110d9162e473858a909b2134462488f909a22ca432c84d10c91f5e44787d68e57230c395484b9186212a41ec8c310791f9646187e4913f236c44f47bb91b61eea450c8db11791f6e46d87da8e57235c39546f391921bca2ebc8a50bad227e44f85d6911b229c2eb488b9142175a2c5c88b0b152226446858a8a8322242a04887910e1502442c8850a813d3630e820983be08227a5c13f0377170c0dd4f418ada172e2de85ca86831bdc08a834105e13c660c481d5028a0732776c5c31dd9326e2be8c9a83270d940c942ed83d60bb2114c50f0451234601e88d0909307844244f058b923c62778c1eb1e8132762e38f048857102c21546fd8a261bf208cc515023114b6287852c8a4f143c2934477881e11da213c40b084d10a620584288977171425d4441881a1102124c1e9049112f62e284bc8973171425c44bf8b8a12fa260c5c509811e462e387908f13171c3c4478d8b8e1e32647c00d191d003e0078c9c85e707ac17942f583d60bd2178c1eb05e10bbe0f582ee83a317240e84bf78b923bc20e5c5c9039507362e481cc839f17240e7478b8b8e1e2a3c7c5c70f1d0f7e1ef8bf6904f1cd4413438783d20e1a79cc1e91e713bee2e48efa9e2300c4094814302f532de2d78a8083a717240e947cb8b921f2a43fccb702bd14a62e3887e8847047c52a40cb8b92032c05380ef0062052c78c420b8b72143c1a6856d018e14a4105822914ea10442118f4b00e211640b1813902763c442af4f4b8e2a13fc2dc8911122a3d242338a770aa610e421b846d098e063416f847f0ca21b82063c911122a046c09a812d02be04e409d8a210b92075c06580c69e8f06e42c384a289f73d2453b846708ca13ec2088f4714e93d2621a84f508cd3d1e32a846d08fd3d1601081369e77298c09e82398ada16f40b18899047120ae09d882a9e6f15e43a740c7818e00c2409c5c707da204a799c4c309f213cc6578a749927047c6494f31996229fa78fc5b9036a04d40968efe9e2317245104eff814e00c277ec5c5086a157a77bc79715053bae18a831d1c113b9e2ba879715063b9639787569dc720fc3fa4cb98e5e1f0a063c5c9018d32de09e8a6290bf3e2442f48e390b2238a65ac6ff0ea132ce3d68a7c99632a043d48a7a995f120453b48698b8604ec0dd47fb91b221a22eac7fb0baa101a64dc73306ca1d5a64bc5c70d361e242ac80d1119d1476286851c99271c241ae47c78e660d943a940138026223c3e348df8276057a44dc4ff0dd107be2e381ee90ff130c26a84e114ee) (ReplayFast.packedGroup 6 0x32727e5c6f71f93183438c46f985de1bec37c878a9f8f1c6430985269f8b13fc2334fc38422189a23ac47500613f0608c80309f7f012402685269e3f063478f4f13829607440e7814f1e250336529878e8193032406680309f47012c7d14fbd9052296e3c58a5b0f1908e62738238821713cc34d86e88197042c05680ca9f7718bc7dcc88f100d3c6e2a5855b08c9202678d8809060a0c046a94f1b99d2366c18b8d4e825f0eb40974eff815a3bfa446cf1b083106460c8888c8297052c5fb4fb78c5e01e441cc7d711611c96392883911cd0d7608f835c9f6b16843c64085829e02127d9c2ff1a453ec602088e09f5f1a743714725827e1c927c2c11f1f09062e0c584770b4d20e614488389f133e240e04831831606d2404cced05fe3382392c3d30e490d762d9835c8a3f04fc4048f4a8647147c4188322877f20c41df4e57849a096c12c8e569f5b094c12a8e709e8b04440aa4015802a3d127d5c04f1f5318547974aaf8b562aba7d3c13b101221a27d2c4f30dd108e603a82389f3f16c428f471d8c2a1c727cec7410c653e6e7cf8f9b06063e727d1c61104fe3cba7cfcdc31f3e369a7d0c4130a393e162d98f849f3f0bfc6b04f9d8632353a7cdcd9b060e354a7ccc2430739216602481369063216441843bf875a0efa7b3cf67103d3e5e21a84f308cd3e561708f629f2715e422f4f85827a1c2c7c240f78aca03da7c8c0db09813e363228f929f13220c2534f8586a20d727c1c11f02bf0d440af4f7d8d3e3dee27784bc9eef103c2d34f718d3a1e3a7b7c69d19393d8e2d585ca9ec31a6c25c4f5588263aea7a9cf2711cd3d463b1871e9e9320a43c44f478c221f9a79dc60d0c7e17d2395c0bf0e561292799c24707393cc605f81b89e37219440346a18d4a1a842fa4f118c1e10a2781c041121d3bde3ae858a922324440dc4eeb8bc61c62774c6f50e313b9e3b387909b5f10d425c4cb788da162a37ec72d0df92a0e0268426950315740be4a7f8c2610aa53dc0bf0379004e53d801315021ea43cb8a7f19622a0a659c4310bad32c63978caf8afa0d9c3ab4c8f86ce1d42639c1d314fb034c06b803094f316ec0c681b494ef13bc7814a758e5e1e22539c57d06ce05fa531c6171e69295627085ca944319f43c749e98aba06024cdc877112d244e489851e922b1474489c6351126172a488c53d0945239e1e981871e9523760a38f108e57161c0dc4529886a141a291c063045513ee2ac84c088470fb40e644158a1e169c293804d091221fa173c04d0851004e54082e7082a29f453d801309f6266a20ac013133613ac53d42e793d20b9c2b68a7a85cf2a044738a7905ce29ec39585af0b9622543f7841513d10b9e5408a7b0e562a044738a7913d2004c4cd807514e6237453d85af0b96224c44a87ef10da15cc03885290236108c17385230ea114a654089e90026266c03a8a7314f616bc2b98c73045229d42088f330a51243e04b80ba91cf2a0453d85b30b96224c31a89e914aa105e2d9811f0e16147a20ac575082a295420b875691c3017c04848db817e22f21f3c3e711af1d9c3c548c58f161e241e2867d037e1294441c8770ff119fe08f835c882f1ccc33f42e78846105c232415b85ce056a440c3e90f7d21fe04c80ba90fb010c04847cf8d5612f2377c0410176007c04844b59e1e12d423b467f94c6058e09e835102c514a6038846308ce104421a8cae89f7139c53985291ded10564f4834d06c63cea1adc43109450cb6023842684171834339415d88e6169a0a6c1530299004e7988a8114f616bc0ae8a770026061453984d9016229d20c2c08d0af23d220aec9e90ada004c26184cd098e29cc53a808d0af2118c233820b0822156453c815d0a3a22043e784230b99057604680130986082c27d40f78826147423f886f10f9031e0ff822c810b052c0184013996229ec53f808513d20d6c33f88950fde15b400980c700e203dc377815c818f10544f4856d030a29e433f88950fde108c09a89e914aa15b433f88950fde031c1a88a630e660cb4462418593d215b42d588830b96224c31a851f0a3a1bfc20884f514e6104c53a818506b510561ad80ff082a21fc4f4856d06b616ac2e588930c6a147c28e86ff082213d45398413030a29d227ac57909ea119243fc883082b105453c408594f6046c53f88d714f215d443f8085011a236a43fc11b082b15d42dc852706b602c408284148ddf04e409d8f0514410d6e4f4887f0dde0d6c53f46ef91c2004c67986ef14f221fc4f4813514aa0d44531873311ce1c5c7978d59061606b46dd48e78aea0d343aa432d8aea0b54196875491c327a443f835b002627a443f81590236321404680850dde29e453f857511b716e429388190162232e30984288ddf29ec4f4856d1196236c43f85ab0b96224c31a86ee91b729ec46d8a7e801f003c17c8c8e91b7232c2d589e90ada21fc1a685cb112618d465a851e9197145c43f801313d205646428085011a29cc05888ca8e4311c425c471b8e42177438d48cb94ea109c46542c59dc207ec16248d988da128a45dc587094521fe798887f14f522360a5811890ff21fc540488394aa27a42b685ab023e172c44c842290ff27a40098daf06c6298c09e8a550ada244448a85af0b9622543f7815f0236047c53c85b90aea206438a87170f5a1e5c53e8a8305aa)))) (q (q (q (ReplayFast.packedGroup 6 0x170c29b48a98e721e2229bc46d017e132c83981b90a6e22243fa451f8276147c7a58301115137e6431841a8baf0234233458b88da05942c585370bad084e2c98df882a7008410981531de20d2a775c5d91dd5427e75683171c19347e68f8e091d0a0c1469647098e0a1c245eb405380a6298a84ec6d90f11426e2ed85dd0ed942660f78b42a12f11744678428a12b06742d343478a92152c1a344938c2e124a849c18f0ece0e72848c6f50ed910e621c808108c942062ed85e90e313f268408fc8a11f184c0268f34a11b04ec79846a58d4a141a845c7390f1d422613c8676a10f15142d350858b8e3ce404d85a70eca0922841c60d0c1e14b2840c5dd0bd219c277bc5c31ded41fe3088f2ea0fb026c05d4af38b7220d4579507b8b72169a83cc243055d41de2dc90759f8e294206cc0d90061148e29182329f5b13cc7d64fed8cd217d2291c523012139a673486e29b5f19742414ad789e636ba383c4c716d104460c48bf7039e025c088452988ca14a42314435897a130421a850a8e0b1c143838ad695e73d9429649c189b2270251fc5771fd928de1e683c915e528ce5198a37147d41ce23680bf0372220c2514c938b62324a838c12d026a00c2837c3a507520e9c52f485990b206d2723cdfb122a391a836d06d0e0e1c1455c506d95821c245bb506b8492176c7975069881a14442af418b804e14540c5506785220a343c8506590de15dc4658fec91bb152c46e50638a8615440bd506182860462540c5491501417e0a3806ea0bb07ac0f38346a0b7153c28982f3068d3ae669a8eb10a323ae2438c54710e128de1e48a369393138c26f84c91391416628685b1111136be34f8dae9def061c77b505787d61ce40a483610f7d4146484890b006101fe0a3807f02f53fb60988a509f5b1a7c7834fa18e721cd4178414f8b623e82088c14f022200c251bc3c7079628da722c1d91c890d76385835c896b164425a43d5879e0f525c7cb8f1fd9244e2d58912866f0c5419b4915849a3eb20b0c35102c11fce2e3905082cf01840b3442382a2108a20bc567082d12fe2e387f283e707740f944758ac616ac48a443d897e12f421e847483ab06240ea81b48e6f1cdc39a88290dca1e3282ac50f0b72169c25ac0a10969414e82987b10f522542829c9550f6e2622828c511081a15f4397855e9fab396c73d824f1d8d3b6e2ba8fd490df16e44374ed99db239e435b8edaa09f3f8469982f91a1137e62d281b4811713fc04543918722169a632c73918c929ee1eb8a7a90df15dc6fc446190de225a045c40b081a022c2bd8460a09b103c2068f609f27102c2068f9298b7316c3dc87ad12aa17d2825c575207f16e42934feb8aea149a7cac57d0a2210343998c658292157a0ddcf950375316e2fa89490f5e25ea62bc1550abd3106674830719c1229e04d88a698733fac33886410f11235627988d4984f19f4371437787ca235a1bac3770b120dd2612cc271872310412c8c249873093c81f4c2798ae309c1298c3898633194618825904be316a618cc2704ba30c27c0c04d0c1e3e02824c6990d2617d2823c79716d941162aa85450ead410e0f581e9073d307660a8c1d04b23032705c05b1c153c760ef8f1ca0833ee4316503f849a30ba632cc6518ae096c617503d981a30541268c1082fb155c2a281a702f940ee6068c2104b6305281cca930f4a2a7a81bc18710d140d645088aaa0671f5c4025031893e1f6c062502f97de1e945f0502d893e272a815c95920532554813c79712914096031805f0561408e3cc8be6a043171c2e4893112b20f5c4814bfb817e2fea809d013148d407e1eb8aeca03b18ec11e501b93721e5c4d850198c72198a80bc05700f13d6e7ad900694670f441e783cb146516662cc85970b8e17241f88243073d0f561ec83d51471405602c9004a0270f4c59150118f721e8c3d78be8a01f1edc3d58be8a01b17142e4809701de3fda7ddc5ff0d7a186c7dd81f0a0171af4804c61b0c5d401e02d90048de71bcc44250058c3e081a801c09701b9400602d861d040d3ffe4488f638ac63d8a7fec2071ff718bc7fcc88f10213fde02f80dc8a7f15f43ab4337861a0c4470d4335866e14fc19a416782ce3d127fac0371dc13fce79f86629fe33d94214804704653fbe31e82c31ece08f2743c05b0c3a382e1618f6d040d347e7058d1f062e37fa705c30105fe3402697cfef1a5e382c1828e869fdb3fb45c984cd175d3fbe7f78d25062238127f7c2f905f6341a5c7c4df09a613945c74fed898e13645ca4feb8c7e19c234bc697087612e27f4c60d0e9d3f9e298853d0b960b840dd4e45826216e42bb85271032184c05680b1014e10a404588dd02f537e609885269bd737ac72a8e15049a39ba6f5cdf9049e09646f54df99bf2094c7224e698d36140c3754e41888610626face411bea094c7344e1d9fce3fa470e825d1c1d3fa612c825b1d6d3f9e6fa8e7704be39a27f2c6c50bf2197a489c56312253e562b18f949fc7095467b4fe19fc23f8c703831519fd3f8e18983111a553f867468d1f063a37fa7efc02d005e294a7eec4a51fb715fc2e54fd98f1a1e3c39b88289faf140c258c6eb09621b8a027c04f00a6149a7eac5b90a493f4e34d84f70dd13f461e2867d19393f3e2d785ad159d160e3fc88770fee170c05f8431110e160c2514fcd8d56) (ReplayFast.packedGroup 6 0x28cc29e8a21094d2d361428425163e1ec45a5472b91b60a142128b4d179613543954bcb884a2f2a395c4251e3e325c4488f6309461cac3d28696969b2d343d28b1e994343743d88ca0992f02fc0c38a7b192e06f278fcf2714f6430464bc3c9171528ce0c381b907ea3ca2210c4211051231e38b8575118d168e51b8a32896b168c25a48c38af2230a2b1c563192d053e2b2814e80ff15ec03f44158b7210525edc0ad1e3d2e5627584e717292f663068f50975316bc2de44fb89f61e3a488c43b0981128e2b484e7017e128a46dc0df21a9231637b871e917b13548848ffe8e572f6c20f8ba88d2f2dd420f8b568d231ee44ed45838ece29d2142c285084a160c87d91050f62439a2c1c709050912963c583c5017e135425285350a6223142c38f88850b0a1488082850f62438a217cbd9083e2e9a142d0f903b210941428583131a263c4f08bf1085e2f343488c9b16251a4626a80bf171a04fc1e681bf221222447b18bdd083e2eac2b484a38862128a2c1c28521f2160c34890ff0f4a25542178b6c8d230a142128ca08b070a1487c81d9084a32843d289b70b06326c57e458389aa02fc3d2813f0e4e0f640df90d111223d8c5bb841f175615a42c14285a1f2076421285af0f621e5c5c589591372255c2178b6f050a04fc64d8afe885f063c2dd847109de1a4434b89110c26323a142c57d017e135445e8b5b09f2107c5bc8f631122227479381650fbe1cac46d867d085e1ba423382b90509442626a90c0a20f2f5c3dc8b76978b2f143dc8b6ca20b439c3dc8beaa2070d445575101a1c61e943dc8bee9227047c48945d78af2175c3a750ff92a61e944c64bab96b21e945d550fd86b20d4457e4ca197121e945f8400f801e328245ec4d5017e15a42de84311122128c0b288bca1f71cbc1bb50f981624352773c3e51dcd43de34e8a74a1eb185438f50f38e621d5a878c60d0e3d42ee7d490bb1e5d43be28a851305e1439687287b915cf1ec457350e5a1ca1e943d8870915d543b6397874ea1cb4394875cabd0f5a2b02874ca0d0f5a282a873cb890f5a2e0a872c70921c11e865c587a11705438e8718b8d0f5a2e1a871c7a10f2e2e12870cac30f2e2b0286fc797141943765c590d78f2e2e2286ac1b703b5434626a8f2702ca43043c0872a97972f2c3cb8bc8a18b43148688b54a18b139486a47218aea2092348c76b0d221c82860c1651e4e02fc45dc1bf037a14f445d50b1827606fa390c5c508e213bc85887209fbb012c13348a98ece22a27bbc5111eed2fd634d8bf49efb13545a849ad9efa26b42758b549fb73b5472c82511ce93f461d58b209efb139c27289b289e303442788f7b88e212f264bc5ab0a35324e23890b109812fd62388f7a94ef17145fa46978b8a11c4277869714ee19ac333856a81b311c47be40d581aa036252ac85d11591cae26a872a933701d407544a38ff23c9c43b88911fb6128a488c5c50d2e15aa252c7890f1619f41e28fdd037a16042c385cb13361292469c4d50b5a172c4488f2702ca2442212c7b70f661ea42128b848aff16b452a44258f3a1edc3d48425171915ae2fa8f1511a511ce2c085ca884b325c0f78c930f6e1ea42b5873d036e26dc0ed905315fa04fc2128b610b5a13842e588911fa22db434d90c4884b1d9c2e3818f0b7610945b6847121623d82212c5bb03de2bf409f89530ece171c0c784d5017e3f4444890c10b962ddc2bf850f10de23142d3842508e53f4605f8f2702ca06fc7e8872a922311b405f891095af11c456b4fdd8ff23c9c43b88911fb93d8623884ef1ec1325e3db87a916421ea43ce87b7171a325c8518afca18316ac7b185bd09aa2d645b68471097d325e3d487b70e4a2b02649c7b70f52324c0588b609927435c3d481d90f6e2bf43ce8b8d0f662e1439e8a0d1926325c1bb85490e6a068c83b4c978b5a2c844738f271122325c7a04c93a1ae1edc3d48afd03b228341ab90c116ee324c56050db89ee3d82239c47314a543661678fae955f047c55750d78f3a1edc3d48b8d0f6e1ecc3d490a31709325e26c84c716b22db464b85a1097d434627290d0a1ab134c5a850d38876157a383c4df0e0d27a62a489e88e6f1cdc3c550d1899a2da2867c60f1e69410e0c79042a19b09546bd50cb806e18140fa442b8c2e10aa465c84d1021149e29388cb10310b861709036a19304fc1e681be946f0f4451b4fbb84b23eea863c1eb03d20e5a457c0d10d3e22ba862c3e5193913262648b669e03183c306852496671a743c445d78ab215242eb4b298bc219ca592cb2509ca13345994b25964a134c594482f905e2102771c13b1e0206e21bdcee306f5430e02f8030a18304ec09f8a00a17f00dc0fa50a59656429459750bd891a2a0a85dc4250a5929ee0c38a7aa173026423b4cb3898a32ca85bc20d0e720fac1a4441f883e21ba85ac01510f942ce1d28b42a16315342d350af81720f0a454c69d115142b609d835ca15713fc37548d9898e236280fc3d9203d42a60478f96910702fc236888284cf099c83e50a7919e05fa722c86f08163912441c1bf1106429a327c64f08ed14de05f846d0b6a170c0c383c90eba06f429b87f50a722222853c4cb09453dbe2a787888e130f947b747058e121c14573442d881a10b2852c4131675428e39c83eb1ee14286054814ca0e7138c32c84828a6f)) (q (ReplayFast.packedGroup 6 0x3f1e042855e9f6b2b8c3cc8ae095871e5c3d88ac29f4f2b7c3d58ae095d71ec45754f9795c23e263d58aba9b931edc5744b0f90f2059465948d78e5e235a27dcfb509f52c1e39783e695f3110c20984dd15063722203c7150e2e1ef211fc407047e2002075c075143e1014075466586b2192608f8fa6825304a458741818c9211da094caf90f622c1a041c5791df901f62be80a7015a060403e80830252050c332418191ba06027bbc6f50b4d3dd62bc8466884b17f421240098c3e18f40044f5b840e3fe43164f519aea36341298d4c992717142dd8c928f230fbc06d87910b421694260855b03a53d2e26c8f628f67439c3d487b317093ca63f9895881473ce432280a304913c861e28f7094573c8451883a914553c861d283b314793c7e28982f2884706242114981930a1eac4c04ef387de3c62749c5c70172121469b85a69b5f16d46d74c658b8e3192748c14711912f56426823c96eb42e42d3409f813e062406e4b298bb22ca2220d06d17122dd43858abe80cb116c03284408c13182485f4ae583ce07a415847058e0a2fac572870b17a93a3678784ad08ed38fe34d8a749bff0ff46db4915922a3bcc76286b11d8d24567648ecf0d8e3b4a459c8b31cae245471f48b39be6385c1288de4883f107c459909e86330c646ff4e8586062c8a4e7c9cf05fa0c4c70049cf9c120c1c74249cd806a17ec228851908362954318416982ea05a42af4111809204424d7c9cd135d05760ae85f4939b273c3d889cc9c0f0d3c2ea8f4a9bf319ac2fa4d378ece0f0a699c2c110421f1480347c19eea1f02696c72f0f1d15ce841852d1032125c2b982e6896f181c25b4795a1c62dec5c0879516fd34ae23e844b083112de28c8183096e1c4a5adc519030612dc3874b51860a0c246b0436d86e236dc1b683731af51e863d88a8e8f371e845a88b5b0f661e6c5c0437186da0dc46be4d01900a14646fc4cb5a0a6325e4a4897b0f5625da5facf5b03e92d9e5a984d116cd2fb664b8bed17ea0c6417f8d2a992f325c65a8e1b0612380265ac3010636381a64bccff1a060c0c6844bf597da34841838d4097db0c7418b83051d211ade35b901897971ad480c4bc9979200ec01f8d369793340c01e8e109777182418e803b03e92d3601c8b4d00f1206e2ff81f4847b204440d8009840e002411e4bab8b4a074a5d4c69b14a63d2250fc571143d2e662d684e11e812e5e0c481d2972b047c0ad841696f32d94294850a96d7184c1734b658af2142a3d0c7a116ca1e8c3dc8be696cb2f7c3d28bec96b73c845a8c79f0f6a1edc5f147a18f422df25a6d03303e52cf637b82ee8383061c09f83d3038104460d18110966f17e430e84530d8e18ba596c5fd1e3a106442e880a88e3182c3ff885d08e207d229ecd53049a35ea29ac5350a7a1152326c64d04912c8e5918e071d220c2c7464b239646386c17c8eac96470bdc17f8e0c960313545ca4afb8b9206247bb4a3386b20d72412c5770b6e3f1c41247538afa1d4a38cc71f1fd61c624d6c05b040d266e68083091c1925966b08ce10a32355a46dc2c920921b8a3dfc6f521361c7a2b1c50f0a261c7a278c4e7133512f634f84f0837f22440df4471823e106a212c451083105c6134907e802b019c035855f02e200542ba83688843037c4d68b5309d22dea20fcd2d1a660c6468041bd830e0f240de428591b610946508c9b0372236c87184ef050a25942128421194215f40db83f1097a239c1e987f50c6a11c4395841f144223547cb841102e632d42b14471897a139c2de8f630b5e288451f871515820bbc74944218372224479388db084228cc0c388e708e21efc82b8af595f21eb457e47bf8e5e1a6c5fa878f017a0f140de447191b610844488f27146611c40dc469782921ccc34b447191ce061c87184bd02921ccc1b28470897b2bfc3cb8afc88e311c4277869f097a02f40de83c50f7d28ce46d8421196228ca53dcb1d0f5a2c82519c28512cb2c8c3cb8b208843224479381b9050a109458f88e715f61084217c7390d560fac3c74421884a32820dcc42f11b606e426184d509ce28cc3d287b114f61cbc2be8965178a259c5cb85cd02e6119c2318b33086e108253dc4d5179928de1a7840694670a1458b8c9b15ea2adc0978b6c8d2f0d9482e41b9885e06e465888da8373236c0dc86971ec628cc3d28bbb083e2f345d48b9894672d9420f8b6d17522d4234bc8db037210bc4488f270d2e239c51987a519362c02519cf2711ce326c57a4697850a06e458b87a5166d1a0e34183d707922dba341cb1707a22cda239cb230d062c720dcc0bf11b610bc0dc8f6308e61a5c0df84a30e56107c510ca210f4a1ec45ee4a2196ee1e5c5bc472b97561e5c3d88b5a8d2f0f5c1e483d30e562bfa239c1b911b610bc64d8f63017e0a1434b81bf094611cc20f8b3d16321e6459d4473965a1e5c5d541bf837e06f429a8472837302fc46d842f11223c9c86083c51442061c4738a7b079206e457f81390e660d943df4a219122430421788db050a1a5c395c3650e660f140a487be8d2f28dc80f8b22885f109421784d50d2d10be212842f0d2f2dac3d88bc8885f2d340c388db084a02fc39590c1037a22442518f630d2e1ec4217472b969a1cac46d842507922e242d78a211ec616f434b4a2187920f4c57d8739078a02fc4488f2702ca) (ReplayFast.packedGroup 6 0x2b1a193cc7908a220d46c381ad19ca31e46bc817902b20c544f841e39aea09746bd81ad049604346a5804b024631e467281271afe3d9421584952175049e01a824b021a352c0258d751f52361c30081e310c2218c43287e511621f641938d7902b20c5409388b6864f085c6b18d830c3a1144364862e83c700d4125810d1a96012c7d48d870c02060c093c4511b05048e0868d4b0ca2092c0228d830bf2048c6ba86c904ba35ec7d48d87043208946b18d790c3a1d1431688ab115a0b6c42e89ad198603bc02f8237012228fc0d68479085633944688d7e824704341118d4a821b096c12a8d75024631e4113810c824b187402d8ffc821f11e420c410d83da219c12d82551aea048c63c86050ca21d6432d824b024e1c3c01d831103c63604219810d113e11f40fa880510c610642248d82821b0c4401d81f510061f943098311007603f40208c110366068419380bb0912169c37a871f0a2e0494086810f1aee0e24778443384aa1944302825b1aea048c63c81ed10ce049c0f18d810e1e0c4401d87c90de21d1436381f5100e223c316861d043a358a1a0c45d067f415c04841e38e1e03f40208c110eb2196c12581b303420c9c05d848503c6169a193c1b3182202640f1c311007607d43fe87f108660f0c6bb836b0706078c1938d7c824f19440d6865a82470954328865b02461d0c30441238ca21bc436286510de2048c12a825b1aea18140f6889f08a200dc32d81ad0e1e086c6b1861d00b211c4317412384aa096c6ba86050ca2196c0918157035a1c3c0ac8d79024e361c30986f10d8a0cfc39e86c50c0a086c6b1861d00b23d6a19fc369064a086c6b1861d00b23d34408888f166e18bc6c08443091a0b9a093c651024e1b1437841278ca2196c12d8255035a1c3c5dd8807111e048c0ac8d791aea181410d86f11ac6187431686510e821bc2091c2550ca2196c3048255009a00dc12d8d751822181432887590cb6092c0938305063a1d0c6bb8d87086606cc0d081230132169c02b8489198603cc05d412388660d040f5804d081601c40d981a10132169c2448b6b211e02ec221851701e601ec3e987e3024604347b98eff085a0cfc037443387120f0a093c04d006e07d440188050fca1f5c45b8443024e145c21386f1091a10ca3a1c1ed10ce0c4486588050fae200c3f2811b00e205e40ac803b14c622dc12a865100760c440ac90cb10061f943e48acb0e860b742218a83091a36042298d829507181432889f31506197428b87130e8a1bc2565c519024d298e43381590622432c40287d710061f9412a86511b0600ec45b844308a2114c3a18d81091a2daa45bc07b0016048244fc7431aad219e6a882551af120d61258f568fd3217444784190cb218ba3f0cd4b1aba095c6a947c99b0e09546ec4759981e095460f47439b9a09546bf470f9fc63392378cd8304aa3752214c04d085220d479a465b8cb6097c866465b9b0a094c6df4471915a22c423887d700f518a630e8f5a8c1306b4672456f808e3c4229ec5e90c1a0f0c38f85b9031e3dfa22ac5590e9d10ce2298d8086e71d3c399872d05e10b9633c82018bd21c7a0a0c631107201ea049c2db1e3901ce0398db50e92375a039c7430e8236c200fc2370496050481e820100e6024c0d981a1003e3e1a049cf51049e14f200fc0730366007a039cc13049a302200fc1ad00e6183c00f8d57049a363a039cce7049a338200fc60d0bee092c01e80731b2e35346c9831d003e31ec30484511a01007e18e80410176007c5dd8519007a200c40287e510c6049c0c1815708860242039c24b0cee18342fb85dd049a356c6b0809318ea010405d887f00e6009c184905d1a9d024e01e86af08a2060c43188b11f3901ce12581ad2106183c306824d12ca26bc6b08d5b0cee1abc2fb85dd0bb602ec43f8093012e32fc0728d590db2357c3a0863d0c3601cc3168d4f11560e244508f4f0ed908060a0903d049608dc6078d751a9609646bd81ad03660684672803b1efe19e42fb860d0c1e360c6c38d7f063a14640fa8803100a1f9443181270306055c22184510dde31e20a0cfa3046d01ce37886070812078401e810f0a3204944d787e10fd23d643f887bb113e21943ac824105c605041008729086623440c1870f06e615bc03984dd0c52115443388330e860cea11bc24b0cb61f246108c1f1b0a0784127824d1b7e35740d681b3009633dc43f80bb1f52009c6ec8af3116e298c6d28dcd021e1bc418484090c0e146401e81250fc21fa43f888650eb20b940c1870f1baa08dc314889e8f93092c12e825b04a2352c6088d7b181e012c0d681b30176339443f80271f522bcc6c38601116e35dc3e483090cba1f9c56586170a3235fa45bc3890df60bca3e4cce515e6361c3e48a631afd196e1258d751b2a3054609825504ae35346c6804b035a06cc05d8ce710fe009c83288b70cb636223e4c519007a1f226c4c04b0fce3ea42ee86171b2e363c28c803d0f92362482ec38905e51f2608786f106121f2245bc1ad19ce012c82e87e71f52177430b8d9705e6363c6c48519007a1bc418488b6a0cb092c32e83c320bb06b4673804b07121f9c7d48d890c2e365c5798d8f0612146456546658792061c3325057a0ca109a45dc5890f0521ce43987f5117540ce2bc90198e660d8c3ab4fff80820242587cb0f029d))) (q (q (ReplayFast.packedGroup 6 0x2a6454f870907de29c43928a2681e70d340798363002604344f6903914d204f452f8013078a0fbc1f2872f144e29c4473906f030e0b643fa87f70ff2381c41f883710ee0de41ba8ef9066a1d6c3b0853b0e522ccc3c487c1153219f435586d7094e2a22086c7af0f621e6452c8a9514ca2a3c1f78709144604bc53640f381e603f654d80130f6e2a4a079c01306d21e643d583eb1539024e02b845100f220e4319407786fa0bba039c38107061dda01ec24b0ca204340918251007a01cc0498c09181a1f846a688671aae06cc0d081ad19c20f0c03b838306fa043c6a780fd01620bec63a817902b227cc32e89fa80ef194408680930fc2092c1e1836b024601cc1288d4d10ce00f46ab81ad19c206840d98c0d181218ec0938389021e037c07e80f318ea32fc02b8159006a025412088170faa01da093c10d0126355432887e104960f0c0398867035a33840d08d4f07420bec69b83fb0243438455d411d8c3a016c7ad409380e600f409182510126078c6c78dad0496012c7d48dcf035a33c418a8dcb0e8a088c641817902b21d444fc4093807a048c12b824b0d0236e2039c03d0246094412b810d0ca2092c03987e104423632039c0730fce185c784407380e617e46a68d57009a049c0498d59091a02ec0d981ad013a025c090821b1a92187478e8811111e047422184b6823b109c293850b0a06151c36e84c08127047410d8d49166e024c45541278bf203f407981051ab21b1c63a8cbf08a6049c10d8d48824f18743178ff91e5501ce0398d5a821f01347b5887e80e708843408d8e807b048c128810d007a01cc6ad82211b2501ce01e810d1ab6043c01e8489035a092c0258fa91bae36c4038841119ea05e40ac83150a3201cc093410f807a048c128810f190e088c6c9410f821a356c01ec48902460944086810f08a206b401e8121824208841128c7a8243353408ec22718e900f6087845102460944086803d19c231bc1118ce6807b04340918121021e114463a8041089209446a6811d10ce35646068c09007a110c24486030822092c0f082dd046e0bec6a786f706a61c6c10e886f0ddd087628b8c7508f2209420e809110b6087402f82db0c3a3cac65f43538dee01040d981a106a612142d3838905e60bbc010819301210d4e02080bb0dde009c0c98f72846f092c224845104a2353408e8c75088618ec11b85170e360d4c3778a81195d0d4e12881a11ab2123c6a6811d18120d4c7b1889d0fbe03b44d28e9315850d4e0d0848f15c23a4c193cabb0f322b8a16ec74910cd08de22884491a9a0474222844d088608dc22484510c06268c0768adf0fba225c2de85af0b5a3f9442f841c846f104411b81b31fd508de6a6821d0c3a047463a8c071816180c12589af01da1f7c11b853f0d8a1bbc3168479115a217420e42378e462a04399854113ea04f455141e19ac225940f04121821e112422884890c06104409182510ca220d40908519064e31ec6c88d8b01fe1d1418a8219046e359423c861d11a2218443182dd11621c4c32b862c864f04841118c7f03c31d1418a81e10ea22b620f0c1b30a59049e4fc852b13e904866cb82231915047607e81051909043e2448123021a043c01c803d0c560474128822309290476128832718f5043e244812304a20434125810f0ba6187408e8d4d1aca012c10b82191f52362c63d8d97024e0c540f0411d821e18742e98489021a092c10e811d021a043c30e861b1a920a446af411d844208546b4804b1f5235cc0d68127062a338a087c48902460944086824b023a04840878d4d064e35940258495042e3ea46c58d970e8a27340f0c1ad19cd043e08e81210c06092c0f0821506ae3304318804b012e03cc45680bb10ba043a0f0c10d023a048465f828f1a9104761a984890c06102409181e1021a025479584f5115622b4458885d0fae106c20c84790c02087402b807b0f76047430482150c5706b46704609835a338a300c12304a204346a68d65003e086406f901718f513d630184b78d8a18ba1abc221042a35a43a2804b1f5235ca10ec21d18ee085463a421d843a088c6a443538c06202c3f48810824310ac244860302460944086824b092a0c9c1118227096e219c23c8419035a216c430886319c20b6c3f288b1040e0814318800b06ae0d4c09043278496353402282251f52362c0d68d97064e339a25bc223197e010407e890e892b092c63a8c7b0442012c63f8fa9035a322c63783278e8a0c5419344898246094412b810d0ca21f846c68223042a32046de84339ad610ae30e84510072180c5968f1d0cb23fea193c03d0c06060c25b8b5b10c6195c2e988b10c55049e3a286030072049c20c865d0cb21c344668632824f218443182dd11621c3432b8632824704346a581231af2049c6bd825d044235d2093c1231af20c9c6bf810d1a9608941108c79024e1822091c10d1a9620d40868d4b085635ec12e8d751b060c9c1118123069a361c27a830f0ef61d14574442b864e35fc0868d4b085620d411182151b0e360c63c8d630e8a18744e68608885704346a583271afe180c0918443049635d40258fa91b0e360c36487450c6622b442e8609030700f40c14327821a352c0f1c24b0d01048e0868d4b0496048c3408d7e824704346a5812303c608846c183271af631e42288d79106a361c18787450ea2) (ReplayFast.packedGroup 6 0x1a323c8c6031a551d0e2018dfe8c9f14543a1441d8c16107204ac2510129181e1348f8c80ef0cf403b41838c0e060a25ac59b09690296052864e8ec316dc4634759a09a022a2ebc4ff0bad147e1a8851e8197075c06547438aa2416a07bc5b101ed1c4e0468fc48e1f0f4480f441d807e1072386c5d90bc61cc41ab46f187fa0b02377c15900f51b762dd85b91e691a36305888d03e5025604a901c8d1719141ca42018bb60802332c4c71395185e3028ff48c130c1434645d185823db410243198d561e42045c31901161cf464b431981161cf482940eb8206076a045c319011624d42e8897f07ca0c64045893501d6174446b897e8ba30c644a483190d150a1601e8d9482cb15a4659816505090c6618c80ea81d322743ef80e887cf15e423243198632022c49887b112750c6687d81bf837e25543cb895881d725dc045893712a20c644c5870901d50c663d289508273394c72182591bd103ae4c087af0f6a2622045c08b0272022c07587b7192d04e6829897681d72524829808b81d6022c18c85d10c1225542d788f50c2e13547a088911e4e04e449388e7120632e407585eb0bde17cc2f285df0a3504e61b190b707ce04e448181871e611826075894886e336dc1b88d9c8ba3185c075808b0632174481380eb12a9174647f897f1246263c26a836b0bd617bc2d7876d1e8222444498f270c6a105c4b785b915f624340c3908c8b1718247f082fd060e266a18cc31901d623b44ac80b101d6252449f85ad0c2e174449e84cd011623d42df89550eba199448181871e822244793858b10d219f41e28d2c8ccb174439788130f8603ac493836b005e17bc17a8955127e185c4a4893d099a17ac2ef894d0ce2140432a8e9b05b224622e8c0eb0bd617bc2f985e50bbe199428d431981d640a2142c8910219055659181550632273a0aacb23061e273a045c285011603ac30b894911da1744481815512a917464a484d50816061c09f83d3037621bc4a24285811615f4075836b0c2e1444206802b004a25244768927029231947ca85d11e52408448180dd0ebe2fec2978285127d14be2d6846d09aa16fc0c380bf10e6234c2978888811703ac04586168d1b0c446cc408b92aa022c058893e8a37316c4a64155828a1e5c794408b88da2524263840b0bd617bc2f985e50bbe21bc4a2879718b63ca44a681450116240c49e85b50a1a104c2b28ef710d621e423f87730a3503ae075815511f232c4345897e82ab1a343d8890b0dba1ec41e481870f4a055437781bb027204fc3f98c9b12591bbe205886f12d91b763d880eb11f91a363d880eb037e23f40a287f2837f1ec43d2898e81d706fc3d287b1131e06fc3d885ef0be6177c2f585e501d6316c39787c3130906fe4bd85ef0be6177c2f585e501d6316c4b98799197225fa0aac617099a130c7c9895c81d706fc3d88907037e1ec430b80eb09863e4c4ad84d1098a23bc058895e81d706fc3d787b10c2e25cc346897f10021fe43ee87f70fde1fd40c3875d02ae00ac012815512be02c406e88ef03b602fc0758cc909f2256a0aac72f0b8e16fc236905912d615d48518154837f242c4008f271122061c1e485eb0bde17cc2f285df18b6055c30b802b004a25ec4c2856d021a258405880dd11e202fc0df410d898e04320dfc97b01be135446981bf03b625844ae84f919911a363d2868b8f3225ea075c13b017e03aa332c4ff1f25196e1b183e68c2f250430b89628c57063c1f846178f62259a304cfe1209e0bec1828e0c8c03196c3f045d18e6617240a890688a8317bc2f985df0bd6179462d452d8b3a165c2af452b8c7218143308f3f1fe913d64ee8a4f017e2f1a25bc68b0ba21a32251c4a319422f9a253c3c91691128e8078b8d0f522e0224ac66d1fd9057e09e815e890316fc26284310a1a16c4209888510da1202244c5a7090a21fa226c57514a11116234878287cf0544399888086730d6408f88de843b013c7d441e1804600a406e8ae4837f02fc2519109037d048e398872d024d004e009812282f3157477a808f04fa3c32093c6eb1e761ba2079cf3f03e5004e222844d0b5605e40798013043a049c39785cd150a0f9c0f0899d0b7a2244793869d06723b9c4f68a7110021f0c51343e781e61d420f0c6ff02f21134009821d024e07841e2872f01e614fc4f683e7091229c21f3c6ff0e5e0f9c51385cf14bd12261b5801314be41bc1e183590b9e36a40eb8a26889b05e454680f3089a2a6c3978236889b11143db8012888b05e45494425807210920aac025005e055483443bf8e16047c20b8351077d0e0639785cc86af1c7c11bc5750ead05e611b80f302f20ce6397853e846f08dc19c821d00250ce61ab833914450d5e34e83ef1a5a05e219cc33902f305e40094339836e1c244f580f30e5e1d5c00985610aea0ce21a9c5150a1e167c42c433994b229b451186651515010e021813685bb061c77142418ace199207ec2d9067103ce07980fd15222a4c3d5801281fb03cc07e82378f62004a079c01301e6087610e8a930f722a6210ec7af0f4103ce09180f303c31a7469641238246004a0bcc7b10f562a42093ca930f6e2a6a091d0390f621e6454a410f823e2c3a086c5ad0b9503ce079836706c2004c08687af0f321eac54b8a9d14ce297438483ef14de04bc512410d9536297c53487b50f3e)) (q (ReplayFast.packedGroup 6 0x1a7c04590488fa30c546b047c789ee12ea3d0c04520fd1dee01e8db28eab29f4789474599ce093467246ef807a1c743778d948e3b00f46c246ef849a3572292c0451f521d4226cc4d91a26393c1848e4889b3136468a82fb1c95136618a82fd1a21087610e852488eb19342d3437b830e0dec47343718826136423a436f8486004a1b6c37106da15341b78d768dcb16dc2ba852481d303a47b141a5834a2fda356c57921d90fa60a883e918e51a5e2a78f0f10f51a0e34180e501ce31a2341cc7b01c63312327c5630e9d174e2db8a768ba315d42af455181163ef4356409584a2038404a8f67058503363b187650f7a03322a6c36d1b3514560f381e9055d14463b187650dca0332249c697125111ce32a8b7a82db05b40aa446785b22bda20fc575083d109e3d68b1a883f1c5c3a7416d82da2fb21ffcf010dc50d7e34b892a86930b4c009432d8f6228ba194c5f90c7218b481a8686861f1ebc5244303880e422a179c57720e90b8e3d58b0884cb18441164223850622cc00942158c22183418742098a2a3c7a0c1c57d0f8d056622e832c828309b400941098ee6198203dc2650025010e30f8204806b16747b7400b85c630fc2cf859d0a261454021839d073e0bc41928345067a30cc01a8c37187a0ffc0058c231f46312c12e8c490d9218742e840438a2614541798c3b187e002c611850f009601ec17b8301060630f46028043189d01ee289851505e630ec61f807b17e600d461b800b18463e8c625825d1892060c0848a5703f2158c564877b189d0426287854d0a861194233848d00a501ee01a8c37187e002c6118fa31896097462486c900f630f41ff82191866187419485d080f7002c1128c22808704dc1b3871c806b002c611827300862fcc0058c2300f63eac6028035042a08846198c3d1892016430e8109188a114437787d105b6082419283291ef230ea084c00b0d02308a03dc0430016308c2a78543189e042410a8221186630f462487550bf61d142498c490c3a2fcc02c854d0a863114232803908a218c445588b105b61f5c104807b06a22b1a084c00b184604241108c3c8213010c5f98c05006a002c611850f02b208546198c4900b218742fd8745139a31147af84430281010e00582231845002e2878515001630f41af810900863012084c00b187a0d7c0848bfd007631241a487fd05b6400420f4109807631241af800b187a03bc6078173021230dc1a48807111e01043f488e103ce110c61986d307e5107e10f8c32808f011c86743f38bfe1874317435f97e631240c1835f186e31245f980370692201c44788050fae1ff416d85ff001630f410d8c3300b218747a6807b0c620c940ab873d06d10d7e5f9835f030631221afcbf3189200dc1a488050fae0cac5fe8807111e1ff416d85ff201631341548f1d1865042616381088693042412583491dc1060e287835e808705bc021410983061bfc2a7854302121d3c1dcc41f0fa50bd622887a082131674084854f0f12080e14a878a8307313c3ea80130fce0b8c61f4109986e0b8c61f82590025002e0848c3705c630fc12c81ed00160a0c009400b981e143c7c083b917e63124622800b1866018c0848c3704060b8c61f82590bfe07c4401883d008203ec0d18c050306110c048815705e9060e0848c3704060b8c61f82590bfe07c44028863001630cc0f385130a223eec0c18c4d189e189479d43b982120d340f68071046504261718c3f001630cc1468c4307e6167c2ce839d0aa20a3c0e98bfd0a9a166c14884c1189a153c83383b902121e0452341098d060f5c607849f017e311c08489b887732c5c51c8473017e0b3c4d4435f888611442298c45217a311a195c05701c201e217ac749080a0d7a171c1a7181d080e18583110ba630fa005c34d03fe002c101830b05f20b8c3278c3f06fa30ea101c3490016109c149832b04060ca461d800b0a260c9428a82f506fa30fc1b58803108a0ee2213c32b0016080c1948c3b0a260c9428a82f506fa30fc1b58803108a109c1dccc3707fe09641dc44278656109c622803f17fa2fd462682950015080e19587fd05b6002c10282030c3e016c62682ab17f9174e60281a5181d109e403888f084e311c2e98c48884f0134287848d1892423c213861d189e110c3a286308ba7143c7c08c4b009a1874363862f0c5a110c3a28a7f189d0cae1a4832a8017002c1a4c5ff1891002e005880b0ffe153c1a6855103fe0d24171832b83ea00ec60281a3181d002e2a7834d0aa207fc1a482e318860cac00587f10ffa174c7a68c488ba7000440d8c4885c70be48778c3a8017310c195820518860cac2e987f318760b8c00582028fe7153c1a6855103fe0d2487747e98082144428a809721851f9e12f825318951f962a190868fc706b401881a102311f8630f900711961a223eac60d0ac51e7627384eb1725128e287907a883f1cf4251841f0f3a1f523ecc56514d51f4e20f87d317151f563c98b7e8fa7435c5be47c9974e1ec45ce479f8f3e138c26f89be8f3f26ec2758b908f0f15643c384b8883f128c3d2879f0f322f9219bc4dd1b5d0c3e20f830f066e340c1898d4082ab05544e78b2282ab3a140aa430f883e0cdc185830f1a110e4e0f987cd1d7d0e461c983908f830d8c17747bb8f763a043628e828f771acc35c8e7e8f4300e4596468d807e) (ReplayFast.packedGroup 6 0x18e452f8e15199617e430d89c11042207440f81971142229431686870f261bb252fca710c0a185c40387ff111e207c4e08cd914be26ec221845116d63352531c22314c60a6c71c4a6394e2092c54a8a631d9a17fc30d8675100e223c80580330886114476a8b6b1d7d2a5653f822294c7092c11186170ffe207c3788a5d14c52a4e80a880b05b61ffc40e82c301ce384c30b8ec69523039c0708cd6951f3b4c12d8e1883ef187c14f901503ee3872546c1a90336169a545c1e91e2a193225bc01304462a2c76990151022213425b829f0f023872545c25b1c3218e44654a899016204416d88a5109a2074543c6610d0e1e641604a6994d23772542c4430a152a0e0d18cbc94ff0a6c6ee4a718d9a1b047694a6f820636fa536c1031b1929ae668825b19b529a6714825b1c6d299e66a8cd119ba336c30586b694cb07cc0fd86f0821339c47398e750c72042252fccdb14be1dcc66f4a63853e38ba52fccdd0a56336a52ec29b0445296e30a87d29173096c3028bcb116a22e416d8f3d200a00043e64a59854e1542212c42514aa26ea52bc5ff0c3a0fcc45588ad05b61ffc1038a4f80023b8241cc63f0dd100e601c85fd065620e48054a4d900e223c4dd49e988fa1a3248cc9190f3b13843ce46658cca271a4e9c61d0c5e223c11e498181ea3f5c28548cba02a232c4c049c181c20b0a4ddc6b12011246648c84df138124664e384e513750b9e30782e685070b34863868b032a090c83c87690d321f4c24a828286ab24641aa89d28c43159c19c408983b202241b389e9195d0176310805d040d12062b2848092570fbc34e892a850707e41414a3b89b62712233c467163522ce08f85671f3d129e2be88b687af1cbc5b288b287970f2c1eb84a7170d0f2e5218a4f079628ea1ebc3d107ae2c72463c3d707a22c8232ac65517c2231c5d9447388e62d7232bc6c90bf218a232ac657151e19545434a4b807a33da523c03d1b7d197602085228caf195c32e8bb08cb3291c32b865916c1291e5c2865d16bd289e5aa841316bd289655e870b16e5288e3d59099077128861dc8be10e122d0a442c1f900250b261648884943718f402c861f040e232c3434a0f849609347a38d5293f31ed44fac7ab17c127c60f783b8908b084442249818c3e1a222c7c59b13e110f6401843c86a7163c1a94795927e1e52345c40d130119d601b867484db09b4345479180721e4225ac59509691a3e34a868f0d36022c2fa40fd87a603f24f9c51715f111c601d84708c93159c324407d83b201f24f8c5911d1904962ff812493db127c3f045bf87de033229ccf270b7e14e41fa473b8b8a1cec86949eb895e157a262c46d098926062ef85ef1301279e1f7869d019e24aa4f0ca5321392776206840f111903360668a5a88ff0f34703446188c211fa4e9c3591549273e3d889cd8f4a27824bbc97713ad26e62ba874e898b13141ad48278aea40623dec9cd13711a463d886908b6f209c3de415d8a1e1d842db8f1502b927363cc8a2117a126e65108bd2825704ac83049ad935a1ee43d88bb6935b2ec43d78bb2934721fc5e787af17a1267625d808a93371ebc57048d391a62cfa4c5c66f0025032604580c88b7f16fc65b457b8af642a24c4c49511b505e6398872d0929023e2ac808f02f126063e9840f1f22022a4becbd50d0d0b46168801292ef1e644ea496f8f6227824b6c96d0f321e945d9496d976a1ec45dc49678166004a4b2c54b12c715743a748d58af223524aec3630ea125663cc895892a325443cc87a5161525663d28a1692a32c4c3d88b0c928b28743d88a18879f0f3c51b4941812e0ac20cac19507c63e6249fd011205e1ec43cc8be2927b2b7c49dc7b115d10c663d889d2810f021c11642f19df60bc20e8c3ef03a2052c045875483a30fbc18c80db0aba07420e6c5490a96073249bcced1b7214646e149318f5e2f92496c3ef056924ae3c7878d0aba2eaa493c485091e169a491c9231b511fce14187f2924710146c648f98f6223e248cc9f7069e27fa0e6c78b0b4a0732487c7b113cd09de13b80128f7b1aac04587bc921b20a453a490b858e004a47fc7af13a9234e3d78b42899f2c9459f8b25164e2c942678b30861f234c18748ed8f721ec450d48df8f5e285a469c7b90f622932187c30f149523463dc87b1168d233609487b90f5e2c2a463c659002522de39788b39fd230e244fc4350a0d1cde3a8872d0e3d14462888736912f199c6fc408f89f2023c7ba488d8982022a444c1ef0f35221633786e29103036c159487fa20e1ec43d68b7285ff389476982ff1d3d02961c6838b014a169a439c01b004615f42bc809090d728643cc8a1690d31e945754867941e437c504486594422dc2431cd191cce0c2472e483d92f225f43cc8946904b093472c4139827220f41298824907b20f47094861863a398242fc1031aa5216e02c861d1f6d17ee2fd87410239024e01c80928f8f103c3e348458fa60aba41ec139049e37da412ce53049a39b240dc8171036094c12c8d74903735341278d4a902f354c6bd824d1b19200e206840f0972022a3f9c01311661fcc401824f04ba37b2401cdfb04ae37823f9c8b31cae097c72344558a8e11523f8c6e3053a08aa3ecc5b10fb11f9e3f38e091c9a093473147e78fce38f412c8de28fcf094c1278df08f8f10343e3808a8fa7))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc01c8ed31d920a6c71c81111d823b3c0ef80ef0082031a088c47d13d2271c2738bb080730104111880301de1b9c5388a5d007204447668e3714ae110c06341118c0a18e4237805f01de026c0f480790f9a000401d80c5053e044406e849d0d12230445087c5103a40143788e2e8223036c08889bd1a1a34ec0efc44314ad03167628e331a7218a413e87411d9500e601c8ebf03e61ffc40f86f1053e3ada01cc29f0071001e0218a71006e32946548cab000e31ac072849f0586208440e8f3d0fb61f3400080030189001e01b8a71008632946548cab000e29746484051889227a2003c6050c72077430f88b900f211f43e681f119460004003803b200a31c4405827d114a222c65687010cc1010e02883db00a2123c2428a71006e088c195824b18620f7470b8c8d0086077c14c8e151c3a087c30d87811c121d2419441df9856026c15a83910c9a2a346a940438446385c2468e110c06102431c8c2d185211e414f829b1c3a37743c081df0c3e1a1c70a88c1117e0ca43e288a3114a1d1c39f87410086017432f832f066212263b786f287bb30c4125848f090a12345388223013607a412d8c6119523afc02080ff007e182c1ee81f707e6018c14c86e3031a3874244878107fa19343b38b8687e729ac618824b013629a415a8bf50722193412484890bb617a40ce8f230e322fb21eec2230136096c07f8041091a3afc23c81e900be0a7c14d8e1d14d20ff41ee8ecd07e6110c47084b704550fce305803f083229541f944b782e605bc4a68a7887bb017c27784f901ba3c64470432b86b60146538803700a23b4c70c8a8f1956010407f83dd19ba1b8c76784b71c72400440587ff065512de03183411d8207cc3ff881f0582101410f8eaa87bb00dc0288cab01fe088c5478e1914e20a6c71c86e30a16110c22e8ecf1d820f741f94051806e014408180ff1901014601b822300a211c6009907d00821096646825b1951014653880370496014470b8c8d084a332c70a85f9089e382410f8ddd200e34cc08e880b0f562294376442580a2385c31c824b14e2088c20dc29b1bba187c14f8e0f0f021bc43438393909a208a028c24b14e200dc02886e30836109466d8e371d9a401c2fd8125101636fc76a84430ffe068c5b58bc907251096237860500f20cae0f987cd00761094195845d0a1511be30d861f1c69106e125841b19523b342ff844f043e3aa2227c61b0e9210147c781990581111e3ff8079103e186c3788eb48837181405a824b083607cc3e6803b0656109410f845d20ae148a212cc710346320220dc7ff103e01e4160861b080a329c10f8ea686572f240d18db880a3092c53882230656297471b829f1d6e1e043788821103a3cf43e288a1200a0144527432b844600dc05a824b14e218e4302829b053e00e4208832b0c3e01e43e680011512401201cc60500710f767dc81f2865738c4648845d018f415c47040398072187c03c81f30f9a3ac400086f11eda401203cc6390ffa201c3ff88a10c46207c54340399c622994717403780f200dc373832b016211e46f98e711ce639b435a863900720f740638e7087bb39c47398e6d0d6a334407181fa87b72a3c1adc0b900250cae01b822300f202e4195801283f729ac7bd902c806f01e423c848d006e37cc7388e731cd618147378451084907de206888c818f18e4111829b03ee38a201cc6051fe6185a01bc079091a11e40638013006e2a3c0fd8e151c2200e466541fb84b629ac76680391d7d031e24684790496031c7678e191d821144346403780262a3c53884c3044600dc70b829b0c7207dc6ee403780262a3c5388223006e096c6318c5f1d7e182c14d8e37202a12dc405885d0832111c2279015101e212c05e801301360a7c0fb8e1d0c6e11bc34283fd04920d6c1b5887507ba0f6c09f8333110d031e1258a710446031c70b8e110c72180c33188b50c460b6c41190151382377414d8cca818f092c5388223006e0e4c3fe88070ffe0b6c311881f202a270453380c7053638da063c6050d6d01e611180c7002607ec48a832b1cda37cc7388e731cde114c01b8605137622b4458885d0fae1e44735804d20fa037c42d807914d2015c14d8cd086572454547832b1c2e385470986390bf2186c229900b11560b6c450901514d20a6c665849f0d110cae01b825b1d8e3b3407384530bfe402c42d88b114d21f5c195829b14d507ee371822303f637cc7398a6d1ce2181401b8e6f00e241f4024804d1a3639ac22889bb115a1ffc42e8bbb083639d428b8b790e3507ee0098223151e11c470a81fb199600e4708804d10be41f20fdce171c2a17e407a907d009a3844228900b11560b6c80a81fa88e3004c111825b1d9a11c466d80391d7e0134537907c8073114401c44718bfe096c07a907d0092013469e8ebf08a2402c238805903f70a6c53440c78446092c2958a71018e07ec7698ec91c32185c07387ff103e0b0a0fdca7104962a4c0fd8a7f04961e4c7638ecd08a617fc33a8fb920151e4e12586050c2e201c447829b1c6a38cc22989ba818f092c2958071018e1e4a295cdf31ce239cc73787bb0c0a14ac30b8773100e39d444789bb088611445b58e6a8f27092c3718a6303f63b3c66e8e190cea015c0708037100a37043eb8103150a01e20fdca710f26385c66d8ecd138207ec33a479394e2) (q (ReplayFast.packedGroup 6 0x3d5c00986810f2a29d43978d2d0b421d3c24d85470af2142426080790211017653880b100ba0d6a0efc00700021b8c0ef41f58f6e27e20efca7103bd07c6108882883bf02c405c801300ba07767ab875080bb017415d80c481fb04fc07e41d98a8e15240e3c6271e91066614c8d2c832f1cac5a940f38f621e945dc40e796c22d8c3cb8b5c818f38ec71885191a19001e00380e70dc629c40008225018d039e0038001044a086402582670dc603cc0fc80e70f2a044e3a88a750e5e1d8c1ab40e7844a0864025826714e2039a079c9410175039e02e80c505761e54062877f080a39347558ea71c5a18f430d897c800f000400380e7015e03cc088c0130d0204266de8c811b7e10cc6dc40f381ce02bc05380f103b2068c37187950462012c5388f5715e603cc53a876720d60ac2079c01306d21c14444906b1fb5039e3718a71042e031e05780131eae1d4406381a3018a2bcc20287051d59031e491865917063b343a48ea8818b1ecc5bd4009815e004c08189230cb236fa003c0070012000200ac06701b9002602582670562012c13380970176092c00a8a71192a32a46558ca7192200242fc863b0c3608f4311888f0dda1eac316405d93b627443d489d8802b012c04b80bb03f208c4125826700ba068c37181e50f2a171c062836706c61cbc1a98015018e102c5bc8802818f29d43b1872f105241c4313871f0a8e1d3a062c6e30f2a29c4062813100a6039a02ec04b012e02ec0fc86e30462099c02e80530dba10a43ca80c706ce0bcc77487350f1101763718a7100b901460288b8481cf1c6c3828ed11c763b547618e590bf218ec22889d280bb1e543bf80c706ce21bc38d870500b9031e0628d2d14ea01e410940c586d202561f5908a80f3071c0ed4009992a32ac64882c1104220743e28f590011017671d8ed714363962028cedb16e628945138ec280870384640403b8076277c3db89d480771eac18c4037936e26d43d489b0800f001c0004027831e3c5a003c04b04ce29c40f282170dc6001c01b8033007200ec00980bb004e10f400689bd0d02118a006cfd5001a335c04a8e52807710143718a71049600ea01bca71012e02ec1258037193e3a9c7558ea51d52114c07385f91376066416140378dc629c42028b7b13662d7c27080371d8900ee01b89b316be13845bd403794e23b1c76485f9089d001e371804b000e02ec04b809d113d001e37182170096099c53881e5049602a40fc8007006600dc01ccc9f19a63aa404a8e4c806f10143a482c11042065c7b4850a806739546538ecd012a3362003c06900660a943718a71000e1d0c4a6803102260e5c2a68b1c8067068c15280078dc629c40038ea71d563aa475186390de20e4c1c74007880a2af4003874917062d943ab8733025215741a88a731415001e4a68ecf1d6a1e040668b868007096c7664001844600dc0008e711ce6326431c86b30006092c00380330dce39b401c8cd11ef6127c4f68a69043e0a647318e1d07f62da201cc0330dce200c1258007008239c473986b31be6181431c8c53044607a402f85bb031a0a7c14d80791c3a38a43c0861f0d0e2fbc46081971e4a18b473740338496001c23c80411ce239cc3598df30c0a314c11181e901fe1234242848f1cd600fc371803303ee0fcc03182991cde063470e861b00f21e045f78f25065100ce6f9803f081239c435986050c7207746288c5504460a6c14f8e291c3a187c3c08687118222fc79e87c51e86228c45281f500ba081420c841d0cbe0cbc19883330aca1c0c24440078082088c83e80fb1b19000e0008013000639b405c8df31cde39c473986b30c0a186c0288e6b000e22b401989bb1cea110c5b540079ce239cc35986050ffe22943e68109007609f468d4003806e000464c80411ce239cc35986391be603fc003800319a21b8c737803900c638a43f08a57093a110c28240398c0a0d042858e6b088629340f940078c0a11e4246866301e639aa001c0370002326402f80ff008239c47398df30c0a0d0473581f3100e223c371850b088626ec7374001806e088c538804310061b9c000800300722a3c0038c2b1c2603147bd8ccb01ca127c05889ca800f00e45478223006e010c37380010006200c538825b18c23b1c0628007016207ea062c24b008207a402f85bb031a0a7c70e878107fa2e1c03ccc9d210900e61ad8000800f3b1c0728cda800710941ad4001806e088c000824b08e2109407d8d5304b636fa000c0430dce29c401b82230026000470b8c8d015e010470c86391c26106c66580e5093e27b44e389cb1bba11f47838063067e3842000c0430dce29c4003803900023b4c7648cdd000603ec6e0400381ca18144e3847d1d823b3c7438e39043e3aac3a4840513b20b143a8803b04fa34fa000c043000e004c057803914e2000c0008ec71c6e336c30f80e51c15000631c8605018a11bc03c87cd000200ec0ef82c3104220743e288a1200a1a2424f8ccc818b18147198cd70c3e016c03c81f30f9a3aec01d80c4800700e402080130dce200c5388223013607a4031803100063b1c66d80e5093e272c121829909f63bec1e58eb68007031c3028299088e1f3400080030076044422781df0586087c40e903119a5077e0728a83198d044675a8cd907fa03944d940c78c0a3b14227821f1d4900e63738a710446) (ReplayFast.packedGroup 6 0xb6c1f94273852e0a4c696425584aa000416d827303bb08840ee805c87bb412c38f425585b6017412a800105220a3614683cb9a5a1e5202ec05d07ba0f2c4988b7c87971ed41e5410982121ebc3dc89788213251c3d6895280a301444d1810908110b1e274879e84ab0b6c0008261085a0414285850708860b1c009809304aa0ad41ed861d040e2044447862f0c621ae4362873d1da61aac3cd442d80020b6c13082cb058e004c049825508520fce15a805d07b60fca12ac05900b609547818298885310a476386c51d8910a636586d11d9910964c189710f62252a130c28b04c2026c14387950f1a327432641f98ea20ee20cbc1f9032d10862a7864e883b1f243db87ab173d106e4248cca8833106475e845319451066224844b194d0fee3d2894487e71cf431443db8bf217fc70b42b5856a3b3212acc8d1952095464a438f8662380417d8d0286630be41888d208223044476343298f7a219212dc61b04b50b6e16680008127024c71b42b59c2a095472a42998532336a0fcc72b03f21e645d0429999960954667425b8bfe410433a42498a1e1742102c4c107ce140a0e1c38f08261ef20c8ce331922038c66641119ca6095470940939bba0954713400383363c3c01d40018126000400181911cde1e54355872f1ce21b140e181111cde1cf422185790c661d5c4558217044a0b6c1024111822239b405581fd015e02c45c7865481571084580840909a22ef2049c1910002000c34f86eb1cde1abc0e1873d1ce202ac12489810a063d9466880df01fe39ac0498c9884930ca419840ab817212340098f571cd61d4410b8225015638a211dc9ad16bd08c64d68b5f16c21eb45ae4223967e234458e41f98e562e7a05bc0b719a1070e0fc879503f2088c14e8e290546334402d82a11ce237cc302809b0c961cf41fd88d70d56092405c85071cda1b2c0e141f984460a7471482a319a2016c7388df30c0a1cf435781c38c5239ba0c8c003056a39c402e86c51cdd044628080b10a1102de08e8e28815710ac64c408781c6334201cc715047500260f28a5a800700040018009016200e2040c30f148500e605580b907b61e5487d86ab0d460924111808701721e5400981fd05762dec52381e5011643ec05580b70336068c0dc8a430b7e0fbc32d82c5038631cc2ee82ef03210026001800104b600241f9400d815e004a004c08703f2020405780130d46029c355847705320fec2e38009044a085c08880f1151a1e14156400983f2020405786ab07f600241188525015e004c0068039080a0e048628b7a846303bc154823083f302041fd81e50e5e192c87d82a10d561a9c3c585510b2616742d281f9210910265d187b117350fee111864b013602bc87d824881030204043872f03be07f420486ab0a0e10640728219044a0ab43ab853f07d60fbc2ba83fb0251106602581e5012e0aac05d81f9019910267ee808083fb274434889b28103021c111809b0c9607a40ef90fb053a0a8415186ab0492092c04081fc87f7076c49181f687e7000c1ed43dd8f721eca0fec505137a3b147198cd71d6607f47b6900087b7021c02e43cb8f4e2dfa1c8c6ab0a0d099e7628e331d7617f4314425b80061e52043c6cd0da63b32001c001056a021c34e800280671c343a840038dd613f427780b9016e02ac357873d091a000c12d801309f2130c1ed8f2f1eae17dc3b08751191e257411282170066099c1608391135e25441e589771f0a2732133c2bb032e219c1338075023a32421edc0b900261bac27e84ef016e02ac357873d091a000c12d84f9098602f41558f2f1eae1d84647895d148e068c13382c1135e0ff475c42678576219c0cb886507b601d4074425b83ca022c39e86af0c960a7415182490542063c1628f2f1eae17dc64781db1ad6331c08e8dbc8007004c111800304b60a7415185fd14d2047413343db96fe2bdc55d8f8516e10f2e4d087b113490e4e3d889928723265c4ca879713250e3e0cb841310c90cfe19f8ebc86af411c5b7433f99aa3a1c71843338582273c4bb432b834606a42b187190dea2a32121c87b0bea1d3c2898f76810f021c375410989ba3d52043c001056a021c12184ff01fe040c7b280af00263d5c3a882170211090e00082b5010e090c19583318af21a047ab87510e9e0894472432b810e0ca605485790d3e022c34986990096079481981f90fa621ec2e6874f044a1bd40088715211e3c6c23284390aa610b40c6818b035e0462121c24300010c662e48fc685e7021478242e1837e25fc4bd87992055021e375869f0116088c15182a1053a026c0f486af05c2090c040c44304560d9c11680870102063416281db1aa6331c6de81251ad50b8607f822c858b02140e942c1a03626da12dce1104b63afa001c0031c290ad60fd8000807706a415a4037807600da15ad0b915190a6663082510015099e5358cca84871a7c28140e5952232940728c6a8087010c663423d9bba332c70a85fb1c35084e32e823283f71a741dc40018dc600040fd86e3000239cc73886b300b9081664c8f1d1c5107ee7388e730d661e543bf873d1cde186c19441df929a039e4c287b112e503161708f4080bb03140fa8bdf0f622faa003c96d01cd000600380010dc6077c058805c802b037400a8f5c83ef2dcc5058b851f0a2af202ec05d044a085c1b385bb0172))) (q (q (ReplayFast.packedGroup 6 0x208440e8f3d1eb2015c0f98ec119aa212472840579c32106c6f24051820a1a7402883b880ab0b0c6688c9900ae0392028c105000218fc00586d900a2085c10f869d053a02bc009813900aa000430780230832080a02ac0b10cf101460008105001618fc14e81fb04e63e8c11980fb016602bc33c402d84e62432013c62503ce1aac52c40238a8e15647f4400b801600b434e800b000200b431f805d0e5e009c1458279211202dc339827311863fa4113836706c6152c16580c7052e1aac14a90fb00461be45cb84cf03b60db2013c05d00160004016863f020a0a3401381c7017219cc1328273118601041b388e0804f0004005805d020a0a3401380c70e5e1cf4016863f010e0104028848b092e02e4339827311863fa41b38547012212ec02a80ab04cd0146000800b00ba04141468027018e00b431f8671116e08ec307860d118615d40284105800203be0588176818f07f4103869111fd02de08284910721027e137834080b704541dd4027804e1b5c3688e6e804f39b43698ec4804711e424b84911d76329415a819080171e54000800b04fe008c013805f005a0004005866f096a0ee4336869f01161a6415586db0c7e025c077900d008208ac7fb809f06ce0a0c04885790842016c2f8876d20aa00ec38f896317ed016e01882430352052a013c001001600b436d827f0459002e016869f0d32008c15182ab00021b6c31f80270f42017c009808b00023094005809701de01047fb809f01763c64335848b09321ddc1dc80910af2090c2f890c70ed9009e0008fa3000200b436d822c804700047d18001004609bc01680230d5e000436c80f107721cf402d86990c7e009c33581e9070e122c24c818f0ad5009e000802d0db20ee4357863f000e19e4307860d1186065c76d81c31c62088c75e4023805a1a7c00086d907721b6c357863f016e092c336866f004e00a40c080af004502363cb8952804717c4011822d00820ab439e805b04560d9c1b18873012210842218269011a0f8c3b685a700761b740e5855b08bd02360ed8d531ad6295c6de4027800200b436c80f1016e19bc003866d04961b6c15686af07721cf402d86990d3e08ac1b38363045a05e424a823d008e009c06f808d032e070c19f8e6a804f010401380c6847b15d438a874e804f16e40d481af0dba02a419482f307e2009c37b8936818f092c01680a904d20604063405b986a30bc62e8bff00b617fc31440c78a26169c00383b9000200b431f85a50df61bd412185790aea065c2b790b50652070c5f680c71ca238444238cd4816f000401686db0db20ee4116822b0c7e004c05b8679092e122c11e828701f6205a143c023184a01041b388730122117c2ac874f0656205a11ec001005a1b6c31f86d9002602dc33c800b184a04e46f582ad0d3208b43e9823d01f602ca11ec001005a18fc33c84990916125c36d822b07720d8c11e877704d30624315423d800200b436d822b0db203c41dc8367045a1abc31f85a50dea090c37285790652065c85a8449018e088e66a85fb1d8502de000802d0db21b6c09c8deb07721cf435785f70c1e183446180b7032e08f4224816b849a3942078c40d081e2672016c02d000203c40b5860681e309a401680f1056e0a7c13480f1056e0f14143802d046a01743978a751dce1d6c16d822b04460d8c01f837b125a0202143c02d04d20b3414382b684d31e540b5c2cd0dd200b400080f104d2184432284910cf103c600080f1059a05aa078c00101e209bc01640f1859a000401686450cf203c401682cd045a0d0604d8a6085b70b6c73986b91cdd0b6e36086d31d9d0a4e025827f012e05ac05d41d989721e1c21d8f48805b00047d1802c82ef02bc33b40f184ca03a607f86e8816702cc074402d805a076415880f1015e03a640b8012805b00b40bb8a750002190407481d90562071c248822b045a0d9c02088e10172230c33941c78e5e22dc2538c390af23ec4132417781d201720b7ca53038d03a601681d901d232c41168041056232e4812809711c2042c06e40e983b20004074816b89221ba2074c00103b200b411582af07de0ac404b80bd006a171c01b8cb5052619a4336822d00e2010481286e901ba0d0426184f3095e02440bb816f02d621bc2af871b1fbe3e845298bed123a03a448d4293812e02ec09bc041045900b63ca81d90562025c157800107720b8411586e9045a0d9c2488041204a40341a0809100f202ec2bc84f308b60d4c06e81c90abe05e43a5802d1db60ca409b893683b30b2c16681d905260a6415bcd2d00b90ad617a8ec484c3006c016813683b308bc15b89dd059a000414c83ef211212440ec836703b6098214cc2cd0f2909866e08d6b1af609846dd422f859a01720ecc72f045e09cc3ab887303b10a3624883d6801730ac629824d001509ce306875084c318f435f89ed198d09563bf8794840f26c43d689b681cb37cc64c8e6b169a39ac2288e6e810f03940438c9884070ee47ba8196810f021c736404380863632030c06111910776397820314e904260848424807f233457a8af68003000416d82550172077401f8001052200fc16d800101270a3402e403f84aa02e400980b108f20b6c000805d04c2024c3ca82730532016c1f982b508520f6c30e86b90d8a12341038e171da63afc405803f0d562174720850887e7) (ReplayFast.packedGroup 6 0x25ac48f824906b2072416e8906843300ac4bd41bf80561e644a4402f91de00ae0df802b0b5e077c18585ef0be6177c3ac868f0986277469680bd078a3d044488f2721621ec410c8902805723c40ef830d06620c2c2b6801d0bde00bc2f9802b0bbe00944c789610d1e15fc4ee8d2d112202f41e28f27216208648284331811610347b0898e8627022c20588d4861b1e944aa430b85ce23f417388f911e9077e2a081de86070e9c0004285850a291a17bc40300010bc604584ef0d3e200a176cdef1bfa0c2467e42e7881621bc2f785df0e3e323a172c03d1b7e35ec5078d8c85c3046c22642db8b720b7c52842d3827a3e0a163c2b9058e0b2a0eac13103a9090e1218e791cfe1ad4740424384861b1c35d8e828487090c73d42cb9db21b0c3678ede858f1af436a8edc85871b043668ede84ff09fc6754285850a093c38e425d84ba096412f8d9484bb353412e8d5c826740f409940d18aee034210ec681043904ce3bb801e81a304cc85340c981a2032206fc0df123226fc51d89d0847b347c11e830d05ee33fa06fc79d01be2e6c26e8bb0856f02d485040a18142128a15ac8e105590a6e39b8756852b00e438b898885271cc42e6429185da20c41dd40fd8ebe1c9c07e428f8dd6123430c428d9c1e0c1474742879a9e0bec6a842839e963c2c3ec427f86263382047ccaf011e323a133c7170fa509966138b0e84b70b4c85542438d6239f211fc50f0ba505762ba803921e60572102c79715fd0236046895682b3153c10240f1a12e0562065c0f10195037e06f82c6847b0c2c198423b8b2a163a111c72d047900e63968038843317cc3454215830e14e2103c3eb060508162a1864e8407155434b41fd8faa14f20fdc47913e5023e1b3808e83e71c3477541f181b6022c53e41c78ed63cca0e1c2cf033713f4374419190fe2dc20bbc3d306f502ee05d842f011505d687d83c282db2f64371416b879208fa091c3e51f9904560c38398820b0f7c17841038782004a061c571018503ee3be88e3082d030e2d8811f0826030c19c40e9827a19fa072c1870c9102ee1f580cc809b168c02640b98d523f0a05bc3691b5502ae140849a81472b0487e8a0c813f2d446d3831d1a9d02764cc89af1322267c85689b6809b01348098afe80af015c5c64087948a0f6457e4057918e2912026c70f009901560a58754809b0f5451a401189ae4302005c34306d100060058011051e0002013c105000d0006008800b03ce000415482a5042201540138219043e010404b804d00ae1ba424883b9196a02ec33680cc809b34b43ca80870dd21cb424882e1092a02ea013c00b00220a94154829b03ce00040268057016e085c1dc8cb50f1e03342a485590c1e18343368465002637ac01380e9083a1d045ab4093877232d4288404d80aa002c1088011054a0aa414d80011a5a027410b82db012e024c3748491013e004c05d804d0092412c01381970af211942ac802305ca1d3a04fcd2d0002124400382e10022025c39e800b00d2079c125866d0cd205e424a823d06523e040728413032e15e427984651e361d3c06e84770aa60cac5fb409d84660154008800b0552000414980938016004415482a5079501560058011054a0aa402a80f50dd2015e15b879a80ab002c00882a5055234b43ca80f50dd10146054818d03463f02021c5d900a900d60c7839c80230044166800b00220a4404940118022014400581e70002083465a805d077207ec37485c70e1224ac01a80430432087c0208491070e015c00980bb1bd61f9c04e8749003e068c54681f1042a24f455f40578cda19a404f4043877200d42e3805d0dd2014401b8cb5001600040218491070e076c0d4819b1efe015c1198175013e1774306866d07fe0bbc009816d1bd603a43a0893d0881027e0f381f113c1015e308827f0cf100b6139887b0b99009e02b8deb08a202aa008c0510016079c00080110432087c1398027005a27743748491013e021c2a7855502f221ec00986430c822a3400f4087995e1734109402d843e1d4410781e70db203c40918caf0b9a3ffa013c00b0022087c000821103ce009c4ee802d0f29009e13980268023002c108805103ce000407d80870dd2124408180070172010c00885db0c1e1844306866d004625946478013040a076c0d48edb0b3616542d0809d08ee2e5c1f180a317f202ac082c1c3032d0046005821101f6021c00081e700a21ba424881030172010c0088679034606a40cd86430c821f942108f7f0b92155c53981da8023002c107820d042203ec043800103ce01443748491020602e4021800713ba1abc39e824b0cd209fc137849502f20acc657823d03b60ca47c081a3033602a405a81c501ca00c42098119032e004479b410393ba43dc48685a10c1e008c102408781f6014400086d90d3a021c19940fb80a200043ca80c7051a021a05cc051066502ce33289d0804f18fc01340578166326202ac5e10cf1009e013879480a30b2c00581e7000204143e3805101721ba427e84ff00aa040c1738057070e083c3848007032e36e45ed81c281d339d44128e1a80af004c10b881680ab0414028800b01721ba427f84fd043e085c35780df0002092c13782e700ae0152072cec11c223af412d8ca28173014408280e9016f00047d18232816732541268c8c815738440b58e6a80af)) (q (ReplayFast.packedGroup 6 0x102e03e8403145e2aec19381ef155a09d440087f50c6a0ffc03e90332032257456285750dfe2b543ec835b15990ffe03e83fe880b12fc2d08e3e880701f4570807d1576100c3d7802a880701f41658ae1080632e456f440380fa3e221ffcf9715bd0cb64cd8aba859701f41934277933600aa03ec3ff15822b0c03e83ff15821ea487d8abe80fb0ffc03e825b865a2afa03ec3ff15822b0c1ff807d196227ba03ec40300fa0ffc1658aa111ce3c9c44883ff158209d42d787ad1e8200ac261825b156e1a6c37082770dd1096e26a84cd098e267c5598ab51316096a165d0a321d501f61ff8ac100fa0ffc1658ac119722b0a201caa907ff0ffc201886921f6102a201c7b106d609d420682b9081e0ffc20182cb003621a43dc8405005643dc851869d0eca2a9c47386e905921b8c3fb8f2709863f3c12a883711223d8c2e58f410a662b6c2b489fb03fe2b24437845702dd1036206836b04ea100c16587b107fe0e8c43487b90056428c168869d154e04fc371814904aa0d340894413823200c2207c40305960f24206d0e508171ec45584407834e1bba201c3ff10d21ee465c802a87ff1edc49d432d8f522b02165ca2d065a28c2163c61104c5090e12182c70d920b2a1aacfaf07710586393813d10760582193c32715c10ba61aa8aba849706e44768a0a8153092c05442b784960ba20dfc24b037d00a6125802880270adc009421d8496087214ac2950025096e12d80128087092c02140ab8156004a028c05100250fd61258654872b092c1ca42c98592004a0bcc179002506560ca801287e7092c292433f867e004a0fec24b03f90fa61258d3687bf092c32643318662004a1eec24b1f51082e125820a87b7092c83f43d9849641f21ebc24b21090f562cc80128797092c7d543c384963cb2138c27100250a06140801284f709ec009426b84d6004a13cc279002509be1378012816b02d400943c18cd2004a1d5c24b0ced0ea6125867884ab19b4009424d84a2093475b8fa31c1d081e2ba820714a106e612a8be3075229240dc8ef3142906e65bd83a9149206e40098be100560ecc00083c1167e09545f1805d0e5e25c41c7841f179e0efc32d812887532f840dc801316f600ac1d9800107822cfc12a8be300ba1cbc4b8812f0252326c50a8241179e02ee20f80ba86cb0ea4000423f876228da0dccb7b037227d45ef41b980562dec1d880010327092c1e1817fa1f61e520a4c3c90baa0fd2068c57d06ca05240bf81930e5e171c28785b9147e03440598e910e2e06e40c6873b04fe08fa1cec3ab076e2d1a188c77b007a35741888a4a85b706bc84a419b8ec21c8438a87d30335007600e82da856f007415b4295803a0a5206ac01d01a9057600e815c80ab007402a4051803a01420b7c01d02dd00b600e802c83b300740ec4399803a3f621cac01d15150c6600e831885e7007417942c5803a0b121c8c01d12190e3e00e85be82f300740bc437b803a225a1afc01d10f50d1e00e83e8840700741014343803a1f8a1a0c01d0a21033600e80cc840f0074103433f803a1252093c01d024d0ce600e8406810b00740424331803a236a189c01d17510c3600e856a8617007446e42f9803a41c20a6c01d0299005e00e801685e300745ed42e7803a3c4a16fc01d0d410b7600e82de850f0074529427f803a20a20c6c01d0319098600e8f148493007478b423d803a17d2018c01d006107a60f4823d06221f4211ecdb5063a354210cc2190c120a1a10ccce919d60be467041e984fe33e20f0c60d1189077e00e808517ed06fe00e8b290ce617b431f890c82eb17a41ee908081cf039c0ba8e8906123aba0bac0e7062a0bec75040e79a8e34a417e8d30816715d4825852708b20922057c5a70fca128c2a787570e3502a679c809b034206cc23a408d8152023405784cb09aa2ec2057c0b30153272405484d309ae2712054c9c9138613ac5d6408d977a19942708bae805307f41ca401b837e006c054894f005224040848cb9011900a600d80af11e606fc054894f122e00a41308575005202340ba892f035a039a0bac1df12a500a609d895302ea0d744a1857502120234014892f03bf04bc80c892480531cbc2e385750bda00a40c78ee70ece039c34d84a3078211dc058841482eb079c0f5834d06a224941a39018815f0424166801b0152253c0f281e706ce08aa054c01b037e1ea44a9401b821206fc05482f70f6e1e943d8801b131a05d44c3401b815206fc15c87b70f4a1ec40f2801b03ce26344c380af19721a745728cb1045a07847d288e0815306fc3d287b1015226340848709127102a60df87b70f4a1ec44c68109130e32e41b581bf0f6e1ec4490898712120e94054818708fe0d7a0e4c5ab069e03a20dfc83d128e24744bc81bf120a1eac4ba8cb9021106fe0df89330ece07a40f5818f07ca0e820dfc9790f5625d40978929092623dc120882712d1039e3b39042815323ec49c8359074a05aa045c23d071d01f63d6802a805f02a4009402b95ba2b9c55e4025803a2b044908ae10f6e2ba41b3807c803b32d400e85eb0bde17cc2f285df0a3600742a080e6803b103404588af03be0bc4017830b005625240ef831312b615c403a82e7003a0094048808b0b8a102c2f785f3081a177c4af8219037e25fc3978e3f0d1e1d9c4ee8d2d126a02f403c8c830826) (ReplayFast.packedGroup 6 0x4403e8a0715e223445a78b4b0e723c8480c895d0aea1bfc2e78b3a804f004405580b70f6e1ec40138951104e0ee2013c1ef007e009c58840b78156004405b81ef161600fc01382e2816f00444a883b9104e02ae03e80d9016e07bc05583d10f320ca41dc8a170b9e1bfc4ae40d980221ee406c812900221c244a840d980221e943d880d90f6e01f40f78a1d06b22abc37f895d17e1036658281ef17b902de008807d13fe2c0c09d8a33161502ae03e8a1917a604ec5198be881133dfc30783a8804f16e40c780e30205004607680d9016e02243db80270022040c03e87b11696281c397856d1666164c2d080c3167616ac310811f22061fb43f786ff0c6a2254356851d1e82104485284c3015503b605b80890f6e009c00881030f6232c45a540d9816e0224008810311a102de0448027002201f41a7813f079a0e8c16c8187102a04bc0a487f50fee1fe43dc883f106e21dc1bc8ef9066a16143ad87230a761ca459987890cfa1aac5e284a51c1612a2044c02700fa0d3c09f83cd0746036416c8187011202dc097814911ce275415f87f5037220fc87b875b06f102de04480d900fa02dc07681b901e604bc50b40f3804e022439780d9030e01f416c834f027e0f341d1812f100205ac3fa87f70ff21b0436b883f106e21dc1bc8ef90b0a1d6c29d84a10f121aac5df408981b201f4097808881db00441a480d9030e01f416c8027069e0f341d1872f16661d6c1bc8841108620dc1448335038207fc05e869d21b2050415840d98022040c03e8b43016e28141a7813f06ba2ce43d58b41004e05dc061c5750e5e006c876841f0e2a0a0419840b7804e004408180b716861eac6588b40816f01f4097807d011232c401340898e4a2f92013c011020601f41a783a3004e03f43d287991685009e008810300fa009c5a2812f17d1009e0db83250022040c1f8807d069e04fc1e683a3127e1ec45a782d9030e052447382b90fea1fdc3fc883f106e21dc1ba83791df20cd411a85850a7607fc15682af017a19f434f84a91799004600880c3011202da008c07d00221e9413a80c3016e03b42b680d90f621ee428b85ab0c42047c88187ed0dfe18d428e90fb17de175c058802681db09d406190fb07f6004206cc275018600443d287b10f72036407690fb17dd03b606180110f621e9413a80b7031e16e407180f301da2f32079c0c3002209d40c785b901c61ec43d2856d016e03cc16785b9003606b437186e91fd6066c32884c308222ee42d6810d08da1182079c01b018615d42dc81ad0446099c40c40e38aea006c2e383e914ea43b434a82dc81b3004413a887f0e120ca2061c0c100221edc65040c180ba1c2413a40b780221edc03e83cd018208fc42780b701861ee4884827501b21c240918bc281b30af405b40c381b202de00887a512de02dc00883cd00fa030411f884f10ae20341d1847f0b021e9488485bd01c6030c49f40e38f622f32061c57b032d02de00883cd00fa030411f884f1e4e432405e8857101a214c3f783a308fe16043d280b70186273c88485bd01c6284c7d68a10818702dc00883cd00fa030411f884f1e4e432405e8857101a0e8c23f85810f4a06dc06187b90b7a13d41258ba509da2e6407940b780220f3403e80c1047e213c79390c910ae203442987ef074611fc2c0834f064a06dc06c87b9016e092c071c56d1e82038c0b140b787d2076c87b80b707ca09d206cc3e9018643dc01b40c38d220042060c0110576273c34882bb006e0fa487b40118182030c00883cd00fa0e8c3d787990372275c15d823f08fe213c42885871e4e21b486480bd017e2f0406c8fad176a0cdc5d040c3802204fc03e834f04ee0304167879902ae28641ae8bd3018615d40d68a510e2a006c38b87d30b7202b4058889b0a4d0af687d827484ef00440bbc7af0371055e04480c380221eac81180c1802209d43d787090371004606083cd17d209d41f483e5018606e415e801107560fd43da8e7703ba2f92008c01101622752008c0c303720af40608be907d209d40c783cd00fa0e8c11f847f109e21442c085871e4e0044436907321922efc5d980bd0d56324a061c27506d603045f483e90d5e43dc51040c1818227543bf83b90f4606e416780c309fe42ac37488c30d2602c41d440c38e4e04fc3d181b90efe0ee406089d5059e0f342e1801b032e055c06184fd097a1ba43758bbf0cfa1a641bd843104462f4428688870fee23a445d8eec818703044ea877f0e4e04fc03e81970f4606e41dc800701da2efc0bb8a1701862f442ba85b9015a06b42934177803639142408bd082af006c2b2857117a2391450b40ed859e13dc34f86e881831c9c1d1813f00fa0d3c3d181b90efe0f3415d83cf08fe213c42888550b02161c2c48f27106611a443687dd21920cec3c180bd017e2efc7d680d9032e001c26e80ed0906194c465407d80fa03044fb83ff19620c9a060c07d157609dc16580c104ea43ec1ff40c180fa2b840ab840b05d22a9455d8403145e0ffc1d18103155a20043ae816b0fea0c9c0bb82b907ee0304562810b0d5a2b4437f840d215e2b32206c75d00fa100c5178abb074616d429b877d1342194485540c182ae01f420582e9080628bc55d83a302062ab440087f70fde1fe443b816b05721abc09d8a1f13423f4c4b38ad1159a131465980c11fdd)))) (q (q (q (ReplayFast.packedGroup 6 0x7da0d8ca75055631b208bc71b022e21ba0d5c64505020ea403e826d070a18440d581b1013d04be2aa835c813b06b4300890a806f26dc4d389b106f20a141a88037133204bc3d4809d135226d4160872f11d6031c773841f04461a3a01bc2c106d626a4583803686d7269c1bc8285136e26c41b587a9077e0eb44da89af0aea0b0439788eb018e000420f90ed04ea0a0438a82d10d1e1b8a1c9d0f304790de61bc89b519620b021bcc73d006d0dd60da8fbf03190d1e0c4834686cb0f94849403b83523dfc3bb803a86bb3fa41dc4087810e2e321abc025069f0ec4187434b89ce1354270819706ae2b5c003434996ce139c7be433b86fa09d219bc3ef0f1e1e2c14b8baa866b177483b41e583ca185406640e596ee2c840728a4485ff1b1435c82fe864f2c645908f8515d90c3e1db8fd08117022c68f42c384421d5a0a3c7bb0da60b0a0a1c1470286250401842ed85da0b961d982e486070c0c5ac83ad16290c0e1d983a516550bb650689e313fa04bc50142e5874a281a167ca2b14710a164c883931329017e02f803084bf18542b1405980b2195a12dc5b707de0aba129c1390da237aa093c0f1024d093e5f68024836f06dc1724215842a0db455684d31555093604d8600842b36046dd82531ab10446088821504ae097c6f442159cb6094c71041b7850a06dc12c824f1f46352a0dbcd7504a63e8c6a64121849a09646f3410b8c1a125c0db4025804a2aec0128215145a2b0403e8001024200942d78ac30ee21c2434e90a315522a841d788e707a60b441648f27156a224429785bd156e042c5594215804a2b0456187a919722afa090c025042a096c51689e70241096e0128abb04b6009455d821500360b3c55b84f700464382167c02505da0b3c55a42ed81620852167c02515762b04561872f00fa00043bc82150036131c1678ab91c8a107c4f783411e820f1444887091e4e40dc55442cf80fa00043ba802515762b0c10a8283059e1a7444d8ab285d31f4c3714215804a267a0dec2bb04c100960de802483b316e42cb835b00c203c4825802f05f100960128fb4837b21a4012c1bd004a3e9a0dec02515c2009487d807d06ca2ab2086c3b5074e2ac2012c7b1004a32e46e440d182620342012c7b1004902fe152816e804b28c40128ad31b921a6c00d84050b062b245588569017e269401184ef159e15fc448842f1e4e205455340239c7e168434d86e1004612e205fce3f0b421a6c27b90db0dc2008e01181d8804b00945678dc90d3a01f487d8ab106060b22012c5ad098e043405f89a50f6e009457489fb21ee43ec7a0875b15620854448410d821a06f48648ab111522a9a171c4010001099e3b28266849b093c12640a9815209aa16ec5db02e90aee2f382ba805300a414042d3844a0fca0fec1fd050101a60f3806883ab16e40ea42cb84160a020f5c1eb0dee08f2001c1a90005014605a805083b307641cc42bd86de0ac215dc5e30bb20b3442240e18d06364466480e1190901a604b80690061005e00b839e84771bac11d86e285731c241dc4289895a0602143c38d07bd043679388910ff221dc086853111b109de3d68a4484cf171c7878a7484830d9c3a9405b82a2016a11fc6fb0ed908d63a685210e35081657e820515ed045603e83a3022905de0bb8d5882af0bb40ab8d17060e34720abc30510c105260ab8148813f027c6208cf88413150c3ea874e840f136c5a941ff887e157c036822c83eb16ac5068b5909ca070207dc07d07461c2c2d980fa83833d0444c82d2836f1bdc38c419b86fa0fc20bdc5450aae05ea0b9c173020e076a089c01b050e1e240898ee882ef33cc1828da082db3f243a688b682d703e40ed41698e720d2a0abc1571c3e0c247014157863a0c1474b41499a4634141838d42828331b43ca40fd81fa388c70283091a0d03f607e8e9d060a3512094c24b11da1eb450641238d3e2202076c0ed16fd03f6183831d1a4903ce2ce90ef074103b603e8b1b14122bdc1df8b7081c7038c4d884e30371038e27084df1365033e0b481da8197033c06540d980220c3a061c209017730246008305182d02de6068c03060a3062013cddf19f60c246ed40118176009c1b58275016e038c00880c2817702dc07180d90176009c1b5801100fa09d4582824114021e942be8b13007e1a7487b82d102da43b205bc0b701c703b407980e3017601f41ac8027079220ac08d87b90482036407e801b2146081c5eb40fd81e6038c03e80270482209c19440f3993603b2071c0bb11da1e94851894481b31ec405dc0e301e61ccc013807d003603f406c8241127e02ec4d140d981fa06e406c88de81fb0364013807d01fa048c120886b214603ca091c0f321460ca207ec0e30aea4064079c0d901c6009c1b5801100fa27fc1208b0304ea030e01f80c312a10366071836701c615f477280d91936038e07187ab00222c2c0fa90a3077103b605583b881c70ee40088b090157428c02e40278156038c0f783b9004e326c071c0b701b232c401340d98022254205bc011016e0b8c58540b780221ec43db8b10815702dc0138cb101b202ac3db8b4a81b31ec405540b7815602dc3d88b4e816f1e94055cb4301561e645a240ab80222bbc0138cb114462d02013c01100fa009c0558a0515de04ec5a187ab14662d044138b3881571ec43db87a5004e) (ReplayFast.packedGroup 6 0x191413140c3818601f2008c0111419009e01380cd063a0c1471540cd9a1e0c1c68540bf8216355205eccaf035a0d9c0d38a8080f701443ca405b96da2d845bf816516b10046008890f019101463978f7100a206e446b805b017e21fc03d8b1d170a02f40c186f9007e00ac16c8f190e163a5c1e98a42817b014403d8b8511ae2c740dc805b017e21fc125875100560d8c1df803e80f7014446b807b01b202f203dc05111ae01ec05ec163000101ee02d81a700f5016e0848d2d067201440dc887f0dfe01440dc88d70056016c0b687b1000209d406c835b1e3208c447681c912262334270881313b5016e028802b18da1bfc3ad872f11ae2c745c280e1000209d41ad823100b6290c65781b90b561434125841701f6244c43c847b1ded016e5c281b91e32092c20b83bf0c6a2bd444988131732031a028cd2d021202f419c805b10fe02f402880df019a1b2c36884eb0dae39fc6ea8101018d037e02d87ad0f7221fc06f8b5906ce0e0206fc0bd00b61cbc2728caf019b1bfc3dc87ad141a244c0a640bd91ae016c3dc87ad164231b42d2872f017e21fc3a886ad0e9e0d345ac857d09ca283405e8a45030e04ec0dd83d306c62bf205ec4e50a9616ac0e681d303ae02f47b180c7112a227411c80750ff61f7c29a86d309e102fe39789b880f71cbc0e6874e80b7235c0bd827506b605fc0bd88d704ea31b43b1875b0e5e02fc02d89b90d5a1d3c0be854b034a1f2c5b280df0f8201f403d80fc817f235c0288c9b1e321be401f80d916362dfc520811908e60f4c74a405b8212016c30980cc80b705fc3a6817b00b606b481f405b82fe1d340bd88d704ea31b43ad859d0e5e34b42e3817d001a031c02d852906c601f407686f9007e051c15f83c7044e0b6472f405b80fa142c06f80bf00b60544076803f1dde051a05fc0bf0abd05fe0bd88d704ea31b43ad872f046e14fc3ab835b02fa069c0e6417d81b203245bf8b7108e603ea0bdc8d700020cb40b6816916fd05b61d2814682c7051c1d2802a828f2344469405182c604240288611019901460a3827900a105a61d6842681c32c74033cb85075a00aa028c14702c6042463687631a5a191c46b838700ce03bc05a8671116e2d9406382731186152c2be87c100a20ad41164051841e0aa410f805101c1058e0a38c6d0ec634b400d8162828f235c63683e900020d5c6368d2d0c8e0b1c0a341638d2a0cfa0a9c30f15520ebc560414d95821eb455d41478756019e3ca8c6d06b60fa4000879511ae0e1c2488c6d0ec61684696863f0e5e098c10582731fd202c42a587c1028e094c14b833700ce1f3c7cd8214828f0e740154143983a0b6c6048c1304b2306a09bce4304ae39b2073cdd51b9a322417a8d70810b021407340f98e2a1132022c04507b5037606e8cf519c631bc2158cf081bb03e409b83091ae60374645413798fa359c2158d9e826b369467b83091bb104b62e289ea821733bc18e8dc6813b09d403e821903d206cc1c2809d207a042c0144125890e022203dc90b0036221410b807b04b50466233807c81e7167c079411789be081a07ccdd70612368a042c08504a2136206ec42b1b9d035e0bd822502f9034e03e827b035a069c10c409f80fa06b404f40c9941200444f24085810a218a05fc3bd172d00ae012802a813b09d41c28406812b050402e4085810a0c5417d8e60810b347417e8d1680f307f4165406b8f2a43ec02e40678482076a02cc19300b9012600d806b0f2a05fc0d887650dea021402480790ab6019c30a81e500b202fa042c29f054634b203cc06b0f2a06c437a87650b3a05fc00d874d0e9601243f9855b00ce09d404b801300b202d418c803f1a5a0364152814302de1c5c136406b80361d343a586eb0dc612c4154806b06ce01e4116809701ea238422d8ff70fd20c6203cc6e3055601ac3498699003618541ee81eb00f2034c06b81f1010a01440a540798dfe00940358faf0dd61b8c15582a306c60d9c30a83dd0d321a4c0f580090e2a0ca40b5827b00020e5c1b682ed009a0b3c2e7832680d71b8c154804b026d01263a6874b0f2a05fc0d886f50a5a01ac02c83670091016600d83390d5643d43f98275034e025c00680b503a20372024c74b0e9a1e540d8852d00d616942c9800502fe006c05e834d0dfe0254696803f167a0f141f782a50232051c0dc8081049600ac2b690b1155e1fdc43f87ef02c601c4116804f043a00bc0184005835a006c08b809d000a1c6c1b48135025a1ce41f5820d068e01241b282af055a054c35580c92005012608b800506d21c6c09a820d0136053200ac0f900f100161b190fb0e961cf404e8117046a06b400d8049034606740d7835303a205a4017835b001a09f40db816d03b2005411282170a52037c0028d911ba6374402c8d6e802b0d8c2e387f3002a08b414e8198802b087c0b380611ffe110c77e8015011a33246c88d591ba235bc369812483b32de4283850b02ce020a0dbc1ad022e027487d81a3033a06bc1a9801b04ce05a4017874b046a171c87b869d1f5e1ba437a860d1f4643c411e82f903b207fa0b4c3d7036d0276166890b044205a487d81dd0eca082c0d188a7013905a608b83690e3604d4166890b2102082c10d8221035a068c126814d87d61ce400d814d06ee28a208bc367022d05360a68168850b0b34174426d828e)) (q (ReplayFast.packedGroup 6 0xfa40ee805c801701fc005800d004e101c00580ad036602c40d68013001e03bc1dc802900ae07843a6804909fe149a02bc01300160ee40d9800d034e06b42b9805e8053069c04f8013001602c41dc80ef001a0adc05681b3035a003c01490f10e9a154c3898526801701cc05e81a7035a004c03e80750502040c3ca809300f606840d9835b005e030c005816104760ca43df811f1806169a005c073017a002c03a8013050201ec1ad80070126040c0d381ad001e0d3403e83a3089a023419482d700f2159c08f85b1017e33dc67383230ee60ff402b400b80ea01ec01780b5034e002c00d81df05e60a94116407b802601ec03ac27500ea02540d38013004e006c0c7879500fe007c81e85bb0cce19ac24582bb061901d60098795059a01d204ac07f034e009c03a833b011a1f5413a818f070604ca046c1a7013d01fe009829880f70b443ca400b835a004c1dc800f001602f437f807100260d3403e807b06b6058404980070652047c0ad88b280f7003c11381a7004e1bbc03d800f044e06840d981a70016009c00d860d0916125c13a82dd0e32178c81e830c80f7003c11381b300161d34009801b00f6183438882b700861e54093817480f7003c1138074809303bc41c87108017004c1dc81a70026003c03e80bd089a012403d81030016024c194811f06c6053203dc00f044e069c039844d00bf004c01380950e8a3382005c00f0312017c0e781cb12ca002a02fc2810026006c02f814b0556047203cc013001e0cf40cd407380260ee2024c227001d004e024807300260b4402e4013835a01cc1408049001e01e408181b3034e068405a835b005e02ac02e801b06d2004c830803100fe39a203cc00d00e70304024c02700f601cc203804880e7012413a85c700e61c2403c40738e5e012402883e914ea08240c785c70e9e01cc0d987e50cf6026471f818080930a0403d81ad034e06840d9802f06b60034081800f00a2030c04686ab14ea1d8c04b80770092027a04bc6ab14ea168401c8434811b099c03d80510b8e003c03e84770b4e1d8c3c280770dc6141c046817681070fac028407b92160fa40ee40138b8e006c17783bb0bba178c2f486fb0626062a007c0130ea2003c14080a48027003c006800f00260a0403d80a900ba1c6c168857710de16e43758233066a1234078407b801e004c140805d0e360b443758233042611740d6822880730b347d74013801e242c009402189c613840dc4013a08a06840d980130b3616740574013801e02d40068103017a0084100801321220e042914021834206b40d9835b0036412c01c871716d60a4c11e826702c1004e0078281034206cc057802f06b602d40068103017a006c10080d308ee2cf477880130e6600840418091047601ec1a2822c80eb009c203400f801e06b40d3809c801f003c0d381ad004e0c4403e400f801e01743ca8273037d003e13a801b05aa1b7c36d80bb0c1a07cc13080dd0772411419983b9017a024c3ea818f003601f401481fd012e16ec53b815d005a0ca40cb807501da003c85a8d2e81db01f403a834909a2139c1ac8b95177d037630685c703fa044a05dc6db04ea1d441dc8c9d06fa01f40d6858a80170514005409783fa183405d405f8082025c02f40bb9f96037446240b780f60172008c03f00fa036407680b70f5a004405180e4816f03640fb4027804e09aa054c131017a1c6a013c27506fe009c1458c9d0531025603e80bd0652047c049c86712b22512013c093004e09d2049c1ad0126069c1c388352076024c0d38835018602a2049c09501260dfc04d828702821c6a04ac093106a026c143807d04ea08040c781a7070a025438887d5016e1dda04ac09b050e09d41c281a70366063c41a807d0dc61bac14e822d008203fc1ec8485207602ec2d34093812a06b4287883501360a1c03e8275031e06cc0d38385025e024c7f58715016e063c143801b024a0a12049c27506fe024a097c60d0e2e0cd437186eb0fca1214144409581360a1c13a837f0129037600d80390aea0e4a013c1630ea203741b1802681bb058c1c2838d0dfa040c09781a701b904be00d86450c220b1c22a816481bb058c081838503c60b4c03e8751042e06b406e8134823b1b8c3ca40a5845e0d5402e4027804e058a049c01b01260172013c37f00f60e141c686fd00361154013824702c9009e1bf88d700f602f41c6838b070a01f401382cd035a1b8c374844d0292055c335832907fa06ac433817d023e1d3c097854f0b4e029423584f302f6065a013c5f706fe01ec166837f05460a7403d86af11ae054405e873d070a01f40d6844d0292055c013832907fa0cbc433811f1a4e047465d417d848a01f41bf88d7089a0ca405e838502ae05241fe8867023e01ec1c6838b0af21f940cb846b02f61a7c0c0866b051d05ee37186e90ca219ac26180f7000d05963e9835f1f8608f20b1c2b900b90586140850f00361e541dc82230aea16e408181610e9e11342aa82d1033e1bac3718f0f04061db43b084a301320a220b0c3b905021e5400d82230e2e0cc20a8c9510409053602683f119dd00ae015813b829a1ee4196412195822e345068b5916da2ddc57e85c100ea15c4218850d02c1042e0908df482030ec41db8b6d16c209945ac40fd87620edc5bb40fb853618543a840df805e0be41ba40cd8c1a) (ReplayFast.packedGroup 6 0x1d3c37480050036164c2ce85970dea1904878823d0eda05940148057042210dc0058fff045a0874164850280170b340e18075008605ac15e40058e5e002c1668cb10e9e1d5c3e1869d21ee001437485930b4a03ac034401586ae003a005c00b004a00740108015001615e42be8575004a007c33e80230766003a011cbb3173e285c5e8810f177d007e00a800b004a160c00f4021802a002c0128e3f0ece007e00783b32165005600585790aea009487b8767002a007600783b106b50056012800f07660e9459d830307660e940568b2e801743ec0058153001d002e00680150016262c013400b801a002c00ac01b0af2151c397803904aa262c84e86d907820d0413f816f0b420a9400f400b8aea0b448518579004a151c2b0857d00a2002c00d8023001e1ba433e805b075a0c9c501400b878a003c18183b3074a0b940058b3b168616ac1b88b2f1ec2259c59a89ab117a135451e81c107da2bc2005c3b3074a2cec08f82e4800301740008795001e00ac1d890fb061d00061ad805d0462000401080c7001600540338185022d0056015800f07620032005c02b0f2a0174007800b21f605b2005c0010462019c38384c8800301ac02580b7078a08c4042808b16fe28342d6806b164200040628a44800300ac045823116fe16b40428a0d0f2a017405485c7016e04241f68189007e005400090f30039000600a8795016e0fb401f8189005608c40458b7f0b5a021450680a90b8e017408480010016075c352801c802b00ac045806b16421e5405b83ed007e0b6404280a316fe019c02e80a9116e29d42d0876305de0254000800b002a075c44f40959d121acc745401d9e8222543f7856d0382057c43f811b0039022e03580670156003a025c04b001d002e3ca805d015222dc397800f001629d477387630eae40643e0803f005605b4033824302d20b0c59080a505b23a62005c79500ba02a445b800b01620254485806c809705b4015400b8f2a02dc3c2805d015222dc39785c702120b0c04580b10096025c00580af18ce1aac001400b835239ec62c800b151a000c04c800d09660c640ed40978f2a017405488b7012d02c615080b6812f374c0578d908117017404283670116025c73240af81161b3403340a98f2a08c405781ef007e00ac02e85750af215f42b0800f0152268c1d980b1023e057c3f68635029e2e7c3dc8408816323b450b40af805601742ba8579001e05b40708169060606440568b7e815301742ba85790afa15840548066810b019c007806b010a02ae0b4813a810b01ac3ca80b7010a0644033823116fe137c0558b21030e2dfc02e80b7078a06ec09f8c9b007d02160358067016e0f14118805d0f2a0424007802b02a605a40428e45026228fc5bf8b21148a031c07180f90b5a061c06882ef1fce00fc09f8339110629d45b685a10b4a10d409580b501a9019e033806b1639019e033800e815b0a0c18d837080030174000874d015a21fc007805d04461c5c287872f0b8e006c2dc80b1076205b41ad87671dce063c05740b1803616e402e87170a1e003c0358153014e02c439785c700520e42058c33900b902be13382df16e902b602e8367000216ac37f834d0252145c05b83c5001e03a401f83e1084605b4070816901c902ae1f78a448153064405487ad1f0a2822054c1f516fd000602e86ad0e5e26e4007800106b6003411880c70a1600ac035816d060607ec0c8400b801604da053c00b01bd029600582fe813f002c127409d80160e6a04bc00b05c502560058110802f002c00b408d8016065201ac00b0069022e00582f6810b002c0ea408380160a42040c00b038d01fe005813880fb002c42c407b8016309203cc00b07a901de005880880eb002c178407380163e6a037c00b049101b600587f280d3002c0da405f80160e5a02cc00b011600440aa4057887602e2024c14b03ce01a4173403d801600f41468d34807b00f468283011c0500f618b8fb2805310fc2af806d0c4d009e34e82cd0dcd00461e580110c1a191406683a90922122c01386990dd1009e00581a301360f2c1ca8142803f1b6448885028027002c085401183460042000c00b000201ac0a9800b00020e9c0a340118016206a007c0010017003c3ca800f0026007c05e8051078a040c01380d9005229045bf8b1b0eba00f40248011007e046408a882f00150126041801e807b003c0138029003e02f4064805100fa0d4401e4029801e004c0138103003e01441e28029007b0fac01f4029817a003c06c8029009200f403e832506a20b64008800b1ea620b2024c00f01b209dc040403d801e29ea014c00f21d1009e00f83ef00a1002e00581ed00fa0e8c190831f0dfe0b8200fc00f00b9004e02c800f80163e8c005827b0052003c01381a7003e00f400780130dd6029c07a804906d227c413a404980163e2c2ee8217009608940078835004e006c4b2845500de0d0c03b82ac807b06b40d981a1034e00a40058f8b0bb6004c10b804b001e1bac112801b01ae418c1b08871007a029c27b80f506162dd482f834307120f0a01ec1a7001e009c00f40298026002c10b822508f2069c00581e3004e00f407340138026002c41a81f88027003c0058835004e01f42e383e9035a02147c581a10dd61b8c2ed869b036609d40f7837d01e6249c5ba400f859a1e5400582cd04e2))) (q (q (ReplayFast.packedGroup 5 0x18540f5801104be1d3411282cd0dd61a7c00d80b5001a00bc1ad850300a610e478d8465031a005c2a981af16e900760c482c4802f0634209401180160b34008801704560a74036401780161a6400d87510022005c14a82cd0dd61a7c07d80198af200341ad8502802f1d4416688350fe201b2008c01b00161a643498751059a0094139802d002e07ac008883500b100461668fa3001a084a005c2cd0dc6002c0088017806609cc00d857d011e32bc14d872d10de0dec7f8401180160b3437186e90ea2006c7d182330456010407f80630a4606342e6802d0aaa1cb43208643094643c2005c2cd0dd21b8c002802500360d8c1b380110016151c2ba85790e9a3f0c00b82c9067e00642c885930dfa3e8c00680b5035e06a428184c101b60354175804d07e202fa00cc01b059a1b8c374836306ce004400585471f8600142a185450aea15e400b833f04aa00640c7836f002a01bc175807d001a033a00cc2cd0dc60014374836306ce004400585750af2005c00682cd0dc61ba41b183670022002c2bc8575000a1d342a380170592130c32880250a063e8c00c84c108d6024c194811f003d006606d816b010601ca00bc491004a003c00380930652065c1db83b1023e0dc45bf401189860014012801b0a9e155439687310e9605e41bd800f000e024c0a8834f076e0ec45bf856d0b5a063c0e083290b72022476d400b86ce0d8c16686e3000a006c3a78fe90dfe002c00883c102b20054848801d002e0b3437482c90dc60f0400c81890b92169c2d4834d004a024c19480e902a100660c485c90b222dd42c881890b92006c01784ab0632157c00c81c500f9005e3a782cd0dc63fa400580110782001400d8015212205641378016803f001c19480f7032d005e0c485c9059a0abc09180b50076012200ac3e306de06f4046401183120b3437486e3092200541d483e30101002e16683670016005c371874f00223fa43748159002a063c24882b7075243c416e86450b72087403d8124802f02d416686e30e9e0d9c005801d21e2178c7f488c502b20b241b186e9000a009400d90cf003e085c107826f059a003400b804d07e200f41598f45025a400a00fc363059a001400d801f02e20abc134806f07e1007e1b38363059a0094116801f0b1a01840b9807702ce157c032845b09ee024200fc2cd003e0084030401f87820b34010801f11aa13dc7ff401f80ca007a010c079013a0e1c157401f8316315a00ec2cd0dc60f041648fe90dd2006c2dc8223047a059402b843f0422156c2a98437014e062c00e822d020e21f446780b2803b16e400d804f02e2063401880a10561002e16686e31fd2) (ReplayFast.packedGroup 4 0x9400783ad16361ea458f4005801600040028025001e0e941d98001001a1edc3848b4a801b0e941d986af1441002e00183b880130954371400782a60d3c08640038002002400d800b0d320014008836306ce004c19f82231316005c0238225043e09540ac869f0d260b340128007001a00bc0d181db0302172400a832b000608fc04f40078cfa006c1378041001a00bc00382ab00aa3fda003c22300360ab4179826907e201bc17586f706e615e400340178026262c36c869f0cfa00947c08463000f024c0a880070652065c08f8f8506e2008a009c0171f460b34012822d001e0a9c154829d076e0ec41a7803500be004c3b48105010d005e36c8045004a003c1d883b700e219f4166801b069e2dfc0c7801701960f8c01b834b00fe0a8c04d80410589005e049800f076e0ec45bf856d02a22e34393813d148a021c1fc851f0fd61624222400980220d8c005869f059a006c375800900da0a74151809b054208b4020801d002e05cc12e800e802f03fc00286af06b60dbc026850302e6110c6b68d5514ae3712004c2cd0dd6006c00586930d3e002400b888506be00643a74017801211540088225059a1bac005836706c61a7c002802503c63b6c00783e7076e0ec407e8a0d0242047c16084fd0201002641a800b00121c5437a86930d32)) (q (ReplayFast.packedGroup 1 0x1400580010e12000a002c00b00021a74384800f07de14541c7800700120002001d0a3000600040128005001a2e245228afd0e4a2c82006c0050002) (ReplayFast.packedGroup 0 0x1059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27508 : (runProg 6 (evenMask 217) (s27508,get4 s27508 0) p27508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z956,(R Z5000 u126 126),Z956,Z956⟩,⟨(R u64 Z1638 64),(R Z6170 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2527 49),Z7435,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3715,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u70 Z1141 70),(R (R Z5471 u96 96) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1965 u6 6),(R Z6770 u16 16),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2793,(R Z7679 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u70 Z393 70),(R Z4214 u96 96),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1313,Z5692,Z1313,Z1313⟩,⟨(R Z2096 u112 112),Z7192,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2953⟩,⟨⟨Z616,Z4712,Z616,Z616⟩,⟨Z1495,(R (R Z5782 u96 96) u112 112),Z1495,Z1495⟩,⟨(R u45 Z2301 45),(R Z7326 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1026 84),(R Z5212 u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1769,(R Z6280 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2591 49),Z7475,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1189 87),(R (R Z5588 u90 90) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2017,Z6842,Z2017,Z2017⟩,⟨Z2827,Z7728,Z2827,Z2827⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4462 u90 90) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1329,(R (R Z5715 u96 96) u126 126),Z1329,Z1329⟩,⟨Z2197,Z7239,Z2197,Z2197⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4833 u90 90) u112 112),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1518,(R Z5810 u112 112),Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R Z7347 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3593,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1068 u23 23),(R (R Z5272 u96 96) u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1833,Z6416,Z1833,Z1833⟩,⟨(R u113 Z2712 113),Z7570,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z315,Z3821,Z315,Z315⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R (R Z5615 u90 90) u96 96) u126 126),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2048,(R Z7054 u16 16),Z2048,Z2048⟩,⟨(R u64 Z2849 64),Z7779,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4564 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1389,(R Z5744 u112 112),Z1389,Z1389⟩,⟨(R u43 Z2225 43),Z7263,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3063 64)⟩,⟨⟨Z750,Z4872,Z750,Z750⟩,⟨(R u78 Z1553 78),(R Z5846 u112 112),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7367 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1124 70),(R Z5442 u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1885,Z6586,Z1885,Z1885⟩,⟨Z2756,Z7641,Z2756,Z2756⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1276,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1276,Z1276⟩,⟨Z2064,(R Z7173 u16 16),Z2064,Z2064⟩,(R (R Z2887 u116 116) u128 128)⟩,⟨⟨Z589,(R Z4644 u126 126),Z589,Z589⟩,⟨(R u84 Z1447 84),(R (R Z5766 u96 96) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2242,(R Z7305 u16 16),Z2242,Z2242⟩,(R u45 Z3125 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4903 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1611,(R (R Z5864 u112 112) u126 126),Z1611,Z1611⟩,⟨(R u113 Z2511 113),Z7411,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),(R (R Z5016 u96 96) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6234 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z7444,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3724,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1177 87),(R Z5492 u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u70 Z1976 70),(R Z6775 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2810 u23 23),Z7693,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z399,(R Z4246 u126 126),Z399,Z399⟩,⟨Z1317,(R Z5699 u112 112),Z1317,Z1317⟩,⟨(R Z2100 u112 112),Z7200,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2962⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4724 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1499,(R (R Z5786 u96 96) u126 126),Z1499,Z1499⟩,⟨(R u45 Z2311 45),(R Z7332 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1036 84),(R Z5235 u90 90),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1780,Z6313,Z1780,Z1780⟩,⟨Z2636,Z7503,Z2636,Z2636⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3774,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1193 87),(R (R Z5598 u90 90) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2022,Z6852,Z2022,Z2022⟩,⟨(R u87 Z2832 87),Z7737,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4494 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1362,Z5721,Z1362,Z1362⟩,⟨Z2204,Z7244,Z2204,Z2204⟩,(R u43 Z3019 43)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4849 u96 96),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1523,Z5815,Z1523,Z1523⟩,⟨Z2329,(R Z7353 u16 16),Z2329,Z2329⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1093,(R Z5303 u112 112),Z1093,Z1093⟩,⟨Z1849,(R Z6430 u116 116),Z1849,Z1849⟩,⟨(R u113 Z2719 113),Z7578,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3835,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1231 87),(R (R Z5623 u90 90) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,(R Z7062 u16 16),Z2052,Z2052⟩,⟨Z2853,Z7784,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4572 u96 96) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1411,Z5749,Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R Z7293 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3070 64)⟩,⟨⟨Z767,(R Z4884 u112 112),Z767,Z767⟩,⟨Z1575,(R Z5850 u126 126),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5452 u126 126),Z1128,Z1128⟩,⟨(R Z1889 u116 116),(R Z6732 u16 16),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2764,Z7652,Z2764,Z2764⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3883,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1296,(R (R Z5650 u90 90) u126 126),Z1296,Z1296⟩,⟨Z2068,(R Z7177 u16 16),Z2068,Z2068⟩,(R (R Z2891 u116 116) u128 128)⟩,⟨⟨Z597,(R Z4674 u112 112),Z597,Z597⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z5770 u96 96),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u43 Z2247 43),(R Z7310 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4956 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1615 87),(R (R Z5868 u112 112) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2515 113),Z7417,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u84 Z969 84) 87),Z5028,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1731,(R Z6244 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z7454,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨(R u87 Z1181 87),(R Z5500 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1985 70),Z6797,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2816,Z7703,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z434 65),(R Z4330 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R Z5705 u126 126),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7216,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2971⟩,⟨⟨(R u109 Z657 109),(R Z4741 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,(R Z5791 u112 112),Z1506,Z1506⟩,⟨(R u109 Z2315 109),(R Z7337 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R Z5245 u90 90) u126 126),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u43 Z1789 43),Z6336,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2652 u20 20),Z7532,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3799,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1197 87),(R (R Z5606 u90 90) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,Z6863,Z2032,Z2032⟩,⟨Z2841,Z7769,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),(R Z4516 u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1377,(R Z5733 u112 112),Z1377,Z1377⟩,⟨(R u43 Z2212 43),Z7253,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z716 78),(R (R Z4863 u96 96) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R Z5828 u112 112),Z1530,Z1530⟩,⟨(R u45 Z2334 45),(R (R Z7357 u16 16) u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R Z5431 u90 90),Z1099,Z1099⟩,⟨Z1853,Z6457,Z1853,Z1853⟩,⟨Z2734,Z7598,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z336 87),Z3848,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u84 Z1240 84),(R (R Z5633 u90 90) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2056,Z7109,Z2056,Z2056⟩,⟨(R u64 Z2857 64),(R Z7789 u116 116),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4580 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1416,(R Z5754 u96 96),Z1416,Z1416⟩,⟨(R u107 Z2234 107),(R Z7297 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨Z775,(R Z4894 u112 112),Z775,Z775⟩,⟨Z1582,(R (R Z5855 u112 112) u126 126),Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R (R Z7383 u16 16) u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1132,(R Z5462 u126 126),Z1132,Z1132⟩,⟨(R u109 Z1918 109),Z6755,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2781 u126 126),Z7656,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u70 Z381 70),(R Z4044 u126 126),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1304 u90 90),(R Z5661 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2079,(R Z7181 u16 16),Z2079,Z2079⟩,(R u49 Z2902 49)⟩,⟨⟨Z607,(R Z4694 u112 112),Z607,Z607⟩,⟨Z1471,(R (R Z5774 u96 96) u112 112),Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R Z7316 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 Z3162 64)⟩,⟨⟨(R Z905 u20 20),(R Z4982 u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1621 u96 96),(R Z5872 u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2519 113),Z7424,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1018 84),(R Z5050 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1754,(R Z6252 u16 16),Z1754,Z1754⟩,⟨(R Z2574 u116 116),Z7458,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3762,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1185 87),(R Z5504 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1989 70),Z6820,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u87 Z2820 87),(R Z7718 u116 116),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R (R Z4432 u90 90) u96 96),Z455,Z455⟩,⟨Z1325,(R Z5711 u96 96),Z1325,Z1325⟩,⟨Z2175,Z7228,Z2175,Z2175⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u109 Z664 109),(R Z4774 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1514,Z5801,Z1514,Z1514⟩,⟨(R u109 Z2321 109),(R Z7343 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1063 u23 23),(R Z5258 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1819 107),Z6404,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z7536,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3813,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1201,(R (R Z5611 u90 90) u96 96),Z1201,Z1201⟩,⟨Z2043,Z6872,Z2043,Z2043⟩,⟨(R u64 Z2845 64),Z7774,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R Z4546 u126 126),Z512,Z512⟩,⟨Z1383,(R Z5738 u112 112),Z1383,Z1383⟩,⟨(R u43 Z2218 43),Z7259,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z746 u16 16),(R Z4867 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1540 u14 14),(R Z5837 u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7363 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1106,(R (R Z5438 u90 90) u112 112),Z1106,Z1106⟩,⟨Z1867,Z6470,Z1867,Z1867⟩,⟨Z2750,Z7603,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z345 87),Z3861,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1255,(R Z5640 u90 90),Z1255,Z1255⟩,⟨Z2060,(R Z7140 u116 116),Z2060,Z2060⟩,⟨Z2869,(R Z7833 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z579,(R Z4588 u96 96),Z579,Z579⟩,⟨Z1425,(R (R Z5759 u96 96) u126 126),Z1425,Z1425⟩,⟨(R u107 Z2238 107),(R Z7301 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R u78 Z814 78),Z4898,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1591,(R Z5860 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2506 113),(R Z7393 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3707,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u70 Z1137 70),(R Z5467 u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1943,(R Z6766 u16 16),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R Z7673 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z388,(R Z4104 u112 112),Z388,Z388⟩,⟨Z1309,(R Z5668 u96 96),Z1309,Z1309⟩,⟨Z2087,(R Z7186 u16 16),Z2087,Z2087⟩,(R u113 Z2934 113)⟩,⟨⟨Z612,(R (R Z4702 u112 112) u126 126),Z612,Z612⟩,⟨Z1489,(R Z5778 u96 96),Z1489,Z1489⟩,⟨(R u107 Z2276 107),(R Z7322 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u84 Z922 84),(R Z4988 u90 90),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1630,Z6008,Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z7429 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5002 u96 96),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u64 Z1640 64),(R Z6172 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2528 49),Z7436,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨Z1143,(R Z5472 u96 96),Z1143,Z1143⟩,⟨(R Z1967 u6 6),(R Z6772 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2795,Z7682,Z2795,Z2795⟩⟩,⟨⟨(R u70 Z394 70),(R Z4216 u96 96),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1314,(R Z5693 u112 112),Z1314,Z1314⟩,⟨(R Z2097 u112 112),Z7193,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2956⟩,⟨⟨Z617,(R Z4714 u126 126),Z617,Z617⟩,⟨Z1496,(R Z5783 u96 96),Z1496,Z1496⟩,⟨(R u45 Z2306 45),(R (R Z7327 u16 16) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1027 84),(R Z5217 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1772,Z6298,Z1772,Z1772⟩,⟨(R u113 Z2613 113),Z7477,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1190 87),(R Z5592 u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2018,Z6849,Z2018,Z2018⟩,⟨(R u87 Z2828 87),Z7733,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4468 u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1330,(R Z5716 u96 96),Z1330,Z1330⟩,⟨Z2201,Z7240,Z2201,Z2201⟩,Z2999⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4835 u90 90),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1519,(R Z5812 u126 126),Z1519,Z1519⟩,⟨(R u109 Z2326 109),(R (R Z7348 u16 16) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1070 87),(R Z5273 u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7572,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z5616 u90 90) u96 96),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2049,(R Z7055 u16 16),Z2049,Z2049⟩,⟨Z2850,Z7780,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),(R Z4566 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1392,(R (R Z5745 u112 112) u126 126),Z1392,Z1392⟩,⟨(R u107 Z2226 107),Z7270,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3065 64)⟩,⟨⟨Z755,Z4876,Z755,Z755⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z5847,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7368 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,(R Z5444 u96 96),Z1125,Z1125⟩,⟨(R Z1886 u116 116),Z6587,(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2757,Z7643,Z2757,Z2757⟩⟩,⟨⟨Z360,Z3878,Z360,Z360⟩,⟨Z1278,(R (R Z5646 u90 90) u112 112),Z1278,Z1278⟩,⟨Z2065,(R Z7174 u16 16),Z2065,Z2065⟩,(R (R Z2888 u116 116) u128 128)⟩,⟨⟨(R Z590 u16 16),(R Z4656 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1448 84),(R Z5767 u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2243 43),(R Z7307 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4927 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1612 87),(R Z5865 u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2512 113),Z7413,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z962 u23 23),(R Z5017 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6235 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7447,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨(R u87 Z1178 87),(R Z5494 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u70 Z1979 70),(R Z6777 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2811 u23 23),Z7694,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z404,(R Z4248 u126 126),Z404,Z404⟩,⟨Z1318,(R (R Z5700 u112 112) u126 126),Z1318,Z1318⟩,⟨(R Z2101 u112 112),Z7204,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2965⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4728,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1500,(R Z5787 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R Z7333 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z5236 u90 90),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨Z2649,Z7520,Z2649,Z2649⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3793,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1194 87),(R Z5601 u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2023,Z6853,Z2023,Z2023⟩,⟨(R u87 Z2833 87),Z7738,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z489,(R Z4506 u126 126),Z489,Z489⟩,⟨Z1365,(R Z5723 u126 126),Z1365,Z1365⟩,⟨Z2205,Z7246,Z2205,Z2205⟩,Z3021⟩,⟨⟨(R u78 Z713 78),(R Z4857 u126 126),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1524,(R Z5816 u126 126),Z1524,Z1524⟩,⟨(R u45 Z2330 45),(R Z7354 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1095,(R (R Z5305 u112 112) u126 126),Z1095,Z1095⟩,⟨Z1850,Z6434,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z7586,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,Z3842,Z331,Z331⟩,⟨(R u87 (R u84 Z1233 84) 87),(R Z5626 u90 90),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2053,Z7073,Z2053,Z2053⟩,⟨(R u64 Z2854 64),Z7785,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4574 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,(R Z5750 u126 126),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z7294 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3082⟩,⟨⟨Z772,Z4885,Z772,Z772⟩,⟨Z1576,Z5851,Z1576,Z1576⟩,⟨(R Z2457 u16 16),(R (R Z7378 u16 16) u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1129 70),(R Z5454 u96 96),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1890,Z6739,Z1890,Z1890⟩,⟨Z2772,Z7653,Z2772,Z2772⟩⟩,⟨⟨(R Z378 u16 16),(R Z4010 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1299,(R (R Z5652 u90 90) u126 126),Z1299,Z1299⟩,⟨Z2069,(R Z7178 u16 16),Z2069,Z2069⟩,(R (R Z2892 u116 116) u128 128)⟩,⟨⟨Z599,(R Z4676 u112 112),Z599,Z599⟩,⟨Z1466,(R Z5771 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R Z7311 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4961 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1616 87),(R Z5869 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2516 113),(R Z7418 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),Z5041,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1742,(R Z6246 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z7455,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u87 Z1182 87),(R (R Z5501 u112 112) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1986,Z6800,Z1986,Z1986⟩,⟨(R u87 Z2817 87),Z7706,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4331 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z5707 u126 126),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7217,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2972⟩,⟨⟨(R u109 Z659 109),(R Z4746 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,Z5792,Z1507,Z1507⟩,⟨(R u109 Z2316 109),(R (R Z7338 u16 16) u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R (R u84 Z1041 84) u116 116),Z5247,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u43 Z1804 43),Z6350,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2653 u20 20),Z7533,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u70 Z289 70),Z3800,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1198 87),(R (R Z5608 u90 90) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2034,(R Z6869 u116 116),Z2034,Z2034⟩,⟨(R u64 Z2842 64),Z7770,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z500,(R Z4534 u112 112),Z500,Z500⟩,⟨Z1378,Z5734,Z1378,Z1378⟩,⟨(R u43 Z2213 43),Z7255,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4864 u96 96),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1532,(R (R Z5830 u112 112) u126 126),Z1532,Z1532⟩,⟨(R u45 Z2335 45),(R Z7358 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R Z5432 u90 90),Z1100,Z1100⟩,⟨Z1856,Z6458,Z1856,Z1856⟩,⟨Z2744,Z7599,Z2744,Z2744⟩⟩,⟨⟨(R u87 Z340 87),Z3849,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1243,(R (R Z5636 u90 90) u126 126),Z1243,Z1243⟩,⟨Z2057,Z7128,Z2057,Z2057⟩,⟨(R u64 Z2858 64),Z7791,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4582 u96 96) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1417,(R (R Z5756 u96 96) u112 112),Z1417,Z1417⟩,⟨(R u107 Z2235 107),(R Z7298 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3101 u128 128)⟩,⟨⟨Z776,(R Z4895 u112 112),Z776,Z776⟩,⟨Z1584,(R Z5856 u112 112),Z1584,Z1584⟩,⟨(R u49 Z2496 49),(R Z7384 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3352⟩⟩,⟨⟨⟨Z148,Z3682,Z148,Z148⟩,⟨(R u70 Z1133 70),(R Z5464 u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 Z1924 109),Z6758,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2782 u126 126),Z7657,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4082 u96 96),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1305 u90 90),Z5662,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2081,(R Z7182 u16 16),Z2081,Z2081⟩,Z2916⟩,⟨⟨Z608,(R Z4696 u112 112),Z608,Z608⟩,⟨Z1477,(R Z5775 u96 96),Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R Z7318 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z906 u20 20),(R Z4983 u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1626,Z5978,Z1626,Z1626⟩,⟨(R u113 Z2520 113),Z7425,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),(R Z5052 u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,(R Z6258 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z7459,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3763,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1186 87),(R Z5506 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1990,Z6823,Z1990,Z1990⟩,⟨Z2821,Z7719,Z2821,Z2821⟩⟩,⟨⟨Z459,(R Z4446 u90 90),Z459,Z459⟩,⟨Z1326,(R (R Z5712 u96 96) u112 112),Z1326,Z1326⟩,⟨Z2176,Z7229,Z2176,Z2176⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4803 u96 96),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1515,(R Z5807 u112 112),Z1515,Z1515⟩,⟨(R u109 Z2322 109),(R Z7344 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1064 u23 23),Z5264,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),Z7537,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3817,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1215,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1215,Z1215⟩,⟨Z2044,Z7042,Z2044,Z2044⟩,⟨Z2846,Z7776,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),(R Z4548 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,(R Z5741 u126 126),Z1385,Z1385⟩,⟨(R u43 Z2222 43),(R Z7260 u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z747 u16 16),Z4868,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1541,Z5842,Z1541,Z1541⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7364 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R Z5439 u90 90),Z1108,Z1108⟩,⟨Z1870,Z6480,Z1870,Z1870⟩,⟨Z2753,Z7619,Z2753,Z2753⟩⟩,⟨⟨(R u87 Z346 87),Z3866,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1258,(R (R Z5641 u90 90) u126 126),Z1258,Z1258⟩,⟨Z2061,Z7141,Z2061,Z2061⟩,⟨Z2870,(R Z7834 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R Z586 u16 16),(R Z4604 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1429,(R Z5760 u96 96),Z1429,Z1429⟩,⟨(R u107 Z2239 107),(R (R Z7302 u16 16) u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3105⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z4899 u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R Z1594 u23 23),Z5861,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2507 113),Z7400,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3708,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u70 Z1138 70),(R (R Z5468 u96 96) u112 112),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1946,(R Z6767 u16 16),Z1946,Z1946⟩,⟨(R Z2786 u126 126),Z7674,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4114 u126 126),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1310,(R Z5669 u96 96),Z1310,Z1310⟩,⟨Z2088,Z7188,Z2088,Z2088⟩,(R u113 Z2937 113)⟩,⟨⟨Z613,(R (R Z4704 u112 112) u126 126),Z613,Z613⟩,⟨Z1490,(R (R Z5779 u96 96) u112 112),Z1490,Z1490⟩,⟨(R u107 Z2277 107),(R Z7323 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3176⟩,⟨⟨(R u84 Z925 84),(R (R Z4989 u90 90) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u64 Z1632 64),(R Z6108 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2524 49),Z7430,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5007 u112 112),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u64 Z1643 64),Z6182,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2529 49),Z7438,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3718,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1175 87),(R Z5479 u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1973 70),(R Z6773 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2801,Z7688,Z2801,Z2801⟩⟩,⟨⟨(R u70 Z395 70),(R Z4234 u112 112),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1315,(R Z5696 u126 126),Z1315,Z1315⟩,⟨Z2098,Z7194,Z2098,Z2098⟩,Z2958⟩,⟨⟨(R u45 Z631 45),(R Z4716 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1497,(R (R Z5784 u96 96) u126 126),Z1497,Z1497⟩,⟨(R u45 Z2309 45),(R Z7328 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),Z5219,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1774,Z6300,Z1774,Z1774⟩,⟨(R u113 Z2614 113),Z7483,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),(R (R Z5593 u90 90) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2020,Z6850,Z2020,Z2020⟩,⟨Z2830,Z7735,Z2830,Z2830⟩⟩,⟨⟨(R Z484 u14 14),(R Z4474 u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1360,Z5718,Z1360,Z1360⟩,⟨Z2202,Z7242,Z2202,Z2202⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z709 78),(R (R Z4836 u90 90) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1520,Z5813,Z1520,Z1520⟩,⟨(R u109 Z2327 109),(R Z7349 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1082 87),(R (R Z5275 u96 96) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1840,Z6422,Z1840,Z1840⟩,⟨(R u113 Z2714 113),(R Z7573 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3825,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1227 u20 20),(R (R Z5620 u90 90) u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2050,(R Z7056 u16 16),Z2050,Z2050⟩,⟨(R u64 Z2851 64),(R Z7782 u116 116),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4568 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,(R Z5746 u112 112),Z1397,Z1397⟩,⟨(R u107 Z2227 107),Z7281,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3067⟩,⟨⟨Z756,(R Z4878 u112 112),Z756,Z756⟩,⟨Z1572,(R Z5848 u126 126),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7372 u16 16) u116 116),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,(R Z5449 u112 112),Z1126,Z1126⟩,⟨(R Z1887 u116 116),Z6588,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2759,Z7646,Z2759,Z2759⟩⟩,⟨⟨Z363,Z3880,Z363,Z363⟩,⟨Z1279,(R Z5647 u90 90),Z1279,Z1279⟩,⟨Z2066,(R Z7175 u16 16),Z2066,Z2066⟩,(R Z2889 u116 116)⟩,⟨⟨(R Z591 u16 16),(R Z4666 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1449,(R Z5768 u96 96),Z1449,Z1449⟩,⟨(R u43 Z2244 43),(R Z7308 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4932 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1613 87),(R (R Z5866 u112 112) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2513 113),Z7414,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 (R u84 Z967 84) 87),(R (R Z5019 u96 96) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7451,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3735,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1179 87),(R Z5497 u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u70 Z1982 70),Z6784,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2812 u23 23),Z7695,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z406,Z4252,Z406,Z406⟩,⟨Z1319,(R Z5701 u112 112),Z1319,Z1319⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7206,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2968⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4730 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1501,(R (R Z5788 u96 96) u126 126),Z1501,Z1501⟩,⟨(R u109 Z2313 109),(R Z7334 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5237 u90 90) u96 96),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1782,Z6315,Z1782,Z1782⟩,⟨(R Z2650 u20 20),Z7522,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3794,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1195 87),(R (R Z5603 u90 90) u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2025,Z6854,Z2025,Z2025⟩,⟨Z2834,Z7739,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z492 78),Z4512,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1367,Z5724,Z1367,Z1367⟩,⟨Z2206,Z7248,Z2206,Z2206⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4859 u96 96),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1526,(R Z5818 u112 112),Z1526,Z1526⟩,⟨(R u45 Z2331 45),(R Z7355 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1096,(R Z5308 u126 126),Z1096,Z1096⟩,⟨Z1851,Z6438,Z1851,Z1851⟩,⟨(R u113 Z2725 113),Z7588,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3843,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R (R Z5627 u90 90) u112 112),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2054,Z7086,Z2054,Z2054⟩,⟨(R u64 Z2855 64),(R Z7787 u116 116),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4576 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,Z5751,Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R Z7295 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3094⟩,⟨⟨Z773,(R Z4889 u112 112),Z773,Z773⟩,⟨Z1578,(R Z5852 u126 126),Z1578,Z1578⟩,⟨(R u49 Z2490 49),(R Z7379 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5459 u112 112),Z1130,Z1130⟩,⟨(R u45 Z1892 45),Z6742,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2773,Z7654,Z2773,Z2773⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4012 u96 96),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1301 u90 90),(R Z5653 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,(R Z7179 u16 16),Z2076,Z2076⟩,Z2893⟩,⟨⟨Z603,(R Z4688 u126 126),Z603,Z603⟩,⟨Z1467,(R (R Z5772 u96 96) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z7312 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3153 u126 126)⟩,⟨⟨Z883,(R Z4964 u126 126),Z883,Z883⟩,⟨Z1617,Z5870,Z1617,Z1617⟩,⟨(R u113 Z2517 113),Z7419,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1016 84),(R Z5047 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1748,(R Z6248 u16 16),Z1748,Z1748⟩,⟨(R u113 Z2557 113),(R Z7456 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1183 87),(R Z5502 u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u70 Z1987 70),Z6809,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2818,Z7708,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R Z4332 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R Z5708 u96 96),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7225,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2975⟩,⟨⟨(R u109 Z660 109),(R Z4749 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,Z5798,Z1510,Z1510⟩,⟨(R u109 Z2319 109),(R Z7339 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R Z5248 u96 96),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z6368,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u20 20),(R Z7534 u116 116),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3810,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1199 87),(R (R Z5609 u90 90) u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2038,Z6870,Z2038,Z2038⟩,⟨Z2843,(R Z7771 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R Z4536 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1381,(R Z5736 u126 126),Z1381,Z1381⟩,⟨(R u43 Z2214 43),Z7257,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z720 78),(R Z4865 u96 96),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1534,(R Z5831 u112 112),Z1534,Z1534⟩,⟨(R u45 Z2337 45),(R Z7360 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨Z1102,(R (R Z5433 u90 90) u96 96),Z1102,Z1102⟩,⟨Z1862,Z6459,Z1862,Z1862⟩,⟨Z2748,(R Z7600 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z342 87),Z3854,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u84 Z1246 84),(R (R Z5638 u90 90) u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2058,Z7138,Z2058,Z2058⟩,⟨Z2859,Z7792,Z2859,Z2859⟩⟩,⟨⟨Z559,(R (R Z4584 u96 96) u126 126),Z559,Z559⟩,⟨Z1419,(R Z5757 u96 96),Z1419,Z1419⟩,⟨(R u107 Z2236 107),(R Z7299 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3102 u116 116)⟩,⟨⟨(R u78 Z804 78),(R (R Z4896 u112 112) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1585,Z5857,Z1585,Z1585⟩,⟨(R u49 Z2499 49),(R (R Z7388 u16 16) u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3353⟩⟩,⟨⟨⟨Z159,Z3683,Z159,Z159⟩,⟨(R u70 Z1135 70),(R Z5465 u96 96),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1931 109),(R Z6764 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2783,Z7658,Z2783,Z2783⟩⟩,⟨⟨(R u70 Z383 70),(R Z4084 u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1306,(R Z5665 u96 96),Z1306,Z1306⟩,⟨Z2082,(R (R Z7183 u16 16) u116 116),Z2082,Z2082⟩,(R u113 Z2924 113)⟩,⟨⟨Z610,(R Z4698 u112 112),Z610,Z610⟩,⟨Z1487,(R Z5776 u96 96),Z1487,Z1487⟩,⟨(R u107 Z2271 107),(R Z7320 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3171 64)⟩,⟨⟨(R Z907 u20 20),(R Z4985 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1627,Z6006,Z1627,Z1627⟩,⟨(R u113 Z2521 113),Z7426,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),(R Z5056 u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,(R Z6260 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7464,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3764,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1187 87),Z5507,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1996,Z6833,Z1996,Z1996⟩,⟨(R u87 Z2822 87),Z7721,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z463,(R (R Z4450 u90 90) u112 112),Z463,Z463⟩,⟨Z1327,(R Z5713 u96 96),Z1327,Z1327⟩,⟨Z2177,Z7236,Z2177,Z2177⟩,(R Z2996 u90 90)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4811 u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1516,(R Z5808 u112 112),Z1516,Z1516⟩,⟨(R u109 Z2323 109),(R Z7345 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1065 u23 23),(R Z5266 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1828 107),Z6410,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z7568,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1216,(R (R Z5613 u90 90) u96 96),Z1216,Z1216⟩,⟨Z2046,Z7044,Z2046,Z2046⟩,⟨Z2847,(R Z7777 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),(R Z4556 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1387,Z5742,Z1387,Z1387⟩,⟨(R u43 Z2223 43),Z7261,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3052⟩,⟨⟨(R Z748 u16 16),Z4869,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1543 u14 14),(R Z5843 u112 112),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7365 u16 16) u116 116),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1110,(R Z5440 u90 90),Z1110,Z1110⟩,⟨Z1876,(R Z6584 u116 116),Z1876,Z1876⟩,⟨Z2754,Z7633,Z2754,Z2754⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨Z1261,(R (R Z5643 u90 90) u112 112),Z1261,Z1261⟩,⟨Z2062,Z7142,Z2062,Z2062⟩,⟨Z2876,Z7837,Z2876,Z2876⟩⟩,⟨⟨(R Z587 u16 16),(R Z4616 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1435 u20 20),(R (R Z5763 u96 96) u112 112),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2240 107),(R Z7303 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4900,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1596 u23 23),(R Z5862 u126 126),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2508 113),Z7402,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩⟩,⟨⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1139,(R Z5469 u96 96),Z1139,Z1139⟩,⟨Z1955,(R Z6768 u16 16),Z1955,Z1955⟩,⟨Z2787,Z7675,Z2787,Z2787⟩⟩,⟨⟨(R u70 Z391 70),(R Z4116 u126 126),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1311,(R (R Z5670 u96 96) u126 126),Z1311,Z1311⟩,⟨Z2091,Z7190,Z2091,Z2091⟩,Z2942⟩,⟨⟨Z614,(R Z4706 u112 112),Z614,Z614⟩,⟨Z1493,(R (R Z5780 u96 96) u112 112),Z1493,Z1493⟩,⟨(R u107 Z2278 107),(R Z7324 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3183⟩,⟨⟨(R Z934 u90 90),(R Z4992 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u64 Z1634 64),Z6118,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2525 49),Z7432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5010 u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1646 u16 16),(R Z6233 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2530 49),Z7442,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3719,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1176 87),(R Z5483 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,(R (R Z6774 u16 16) u116 116),Z1975,Z1975⟩,⟨(R Z2809 u23 23),Z7691,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z397,(R Z4236 u112 112),Z397,Z397⟩,⟨Z1316,(R Z5698 u112 112),Z1316,Z1316⟩,⟨(R Z2099 u112 112),Z7196,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2959⟩,⟨⟨(R u45 Z634 45),(R Z4722 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1498,(R Z5785 u96 96),Z1498,Z1498⟩,⟨(R u45 Z2310 45),(R Z7330 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1032 84),(R Z5220 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1779,Z6304,Z1779,Z1779⟩,⟨(R Z2626 u116 116),Z7492,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3773,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1192 87),(R (R Z5596 u90 90) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2021,(R Z6851 u116 116),Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R Z7736 u116 116),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4476 u96 96),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1361,(R Z5720 u112 112),Z1361,Z1361⟩,⟨Z2203,(R Z7243 u116 116),Z2203,Z2203⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z4839 u96 96),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1521,(R Z5814 u126 126),Z1521,Z1521⟩,⟨(R u109 Z2328 109),(R Z7351 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1083 87),(R Z5276 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1841,Z6426,Z1841,Z1841⟩,⟨(R u113 Z2718 113),Z7574,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5622 u90 90),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2051,(R Z7059 u16 16),Z2051,Z2051⟩,⟨Z2852,Z7783,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4570 u96 96) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1410,(R Z5748 u126 126),Z1410,Z1410⟩,⟨(R u107 Z2228 107),Z7288,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3069 64)⟩,⟨⟨Z758,Z4879,Z758,Z758⟩,⟨Z1573,Z5849,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7375 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),Z5451,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1888 u116 116),Z6658,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2763,Z7650,Z2763,Z2763⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1280,(R (R Z5648 u90 90) u126 126),Z1280,Z1280⟩,⟨Z2067,(R Z7176 u16 16),Z2067,Z2067⟩,(R Z2890 u128 128)⟩,⟨⟨Z593,(R Z4668 u126 126),Z593,Z593⟩,⟨(R u84 Z1459 84),(R (R Z5769 u96 96) u112 112),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2246 43),(R Z7309 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4935 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,(R Z5867 u112 112),Z1614,Z1614⟩,⟨(R u113 Z2514 113),Z7415,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z5020 u96 96),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z7453,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3756,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1180 87),(R Z5499 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1984 70),Z6787,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2815,Z7697,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z414 1),(R Z4329 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1320,(R Z5703 u126 126),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7213,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2970⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4732 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,Z5789,Z1503,Z1503⟩,⟨(R u109 Z2314 109),(R Z7336 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R Z5242 u90 90) u112 112),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1784,Z6316,Z1784,Z1784⟩,⟨(R Z2651 u20 20),Z7531,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3795,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1196 87),(R Z5604 u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2029,Z6857,Z2029,Z2029⟩,⟨Z2840,Z7764,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),(R Z4514 u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,(R Z5730 u126 126),Z1371,Z1371⟩,⟨(R u43 Z2210 43),Z7251,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4862 u96 96),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1528,Z5819,Z1528,Z1528⟩,⟨(R u45 Z2332 45),(R Z7356 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1097,Z5309,Z1097,Z1097⟩,⟨Z1852,Z6442,Z1852,Z1852⟩,⟨(R u113 Z2726 113),Z7595,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3847,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1237 87),(R (R Z5630 u90 90) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2055,Z7098,Z2055,Z2055⟩,⟨Z2856,(R Z7788 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),(R Z4578 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1414,(R Z5752 u126 126),Z1414,Z1414⟩,⟨(R u107 Z2233 107),(R Z7296 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z774,(R Z4892 u126 126),Z774,Z774⟩,⟨Z1579,(R Z5853 u112 112),Z1579,Z1579⟩,⟨(R u49 Z2491 49),(R Z7381 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R u70 Z1131 70),Z5461,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1904 45),(R Z6748 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2776,(R Z7655 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u70 Z380 70),(R Z4032 u112 112),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1302 u90 90),(R Z5658 u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2078,(R Z7180 u16 16),Z2078,Z2078⟩,(R u49 Z2895 49)⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨Z1468,(R Z5773 u96 96),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R Z7314 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 Z3160 64)⟩,⟨⟨(R Z904 u20 20),(R (R Z4981 u90 90) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u87 Z1618 87),(R Z5871 u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2518 113),Z7423,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),(R (R Z5049 u112 112) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1749,(R Z6250 u16 16),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7457,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3761,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1184 87),Z5503,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u70 Z1988 70),Z6812,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2819,Z7710,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4430 u90 90) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,(R Z5710 u96 96),Z1324,Z1324⟩,⟨Z2155,Z7227,Z2155,Z2155⟩,Z2986⟩,⟨⟨(R u109 Z663 109),Z4750,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,(R Z5800 u126 126),Z1513,Z1513⟩,⟨(R u109 Z2320 109),(R Z7341 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z5257,Z1051,Z1051⟩,⟨(R u107 Z1818 107),Z6402,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z7535,Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3811,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1200 87),(R (R Z5610 u90 90) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2041,Z6871,Z2041,Z2041⟩,⟨Z2844,Z7772,Z2844,Z2844⟩⟩,⟨⟨(R Z509 u90 90),Z4544,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1382,Z5737,Z1382,Z1382⟩,⟨(R u43 Z2216 43),Z7258,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z724,(R (R Z4866 u96 96) u126 126),Z724,Z724⟩,⟨Z1537,(R Z5833 u126 126),Z1537,Z1537⟩,⟨(R u109 Z2360 109),(R Z7362 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,(R Z5434 u90 90),Z1104,Z1104⟩,⟨Z1864,Z6460,Z1864,Z1864⟩,⟨Z2749,Z7601,Z2749,Z2749⟩⟩,⟨⟨(R u87 Z343 87),Z3855,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1254,(R Z5639 u90 90),Z1254,Z1254⟩,⟨Z2059,Z7139,Z2059,Z2059⟩,⟨(R u64 Z2860 64),Z7794,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z565,(R Z4586 u96 96),Z565,Z565⟩,⟨Z1423,(R Z5758 u96 96),Z1423,Z1423⟩,⟨(R u107 Z2237 107),(R Z7300 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨(R u78 Z805 78),(R Z4897 u112 112),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1588,(R Z5858 u126 126),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R (R Z7390 u16 16) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3357⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3684,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1136,(R Z5466 u96 96),Z1136,Z1136⟩,⟨Z1939,(R Z6765 u16 16),Z1939,Z1939⟩,⟨(R Z2784 u126 126),Z7663,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z386,(R Z4102 u112 112),Z386,Z386⟩,⟨Z1308,(R (R Z5667 u96 96) u112 112),Z1308,Z1308⟩,⟨Z2085,(R Z7184 u16 16),Z2085,Z2085⟩,(R u113 Z2928 113)⟩,⟨⟨Z611,(R Z4700 u112 112),Z611,Z611⟩,⟨Z1488,(R (R Z5777 u96 96) u126 126),Z1488,Z1488⟩,⟨(R u107 Z2272 107),(R Z7321 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3173 64)⟩,⟨⟨Z908,(R (R Z4986 u90 90) u112 112),Z908,Z908⟩,⟨(R u64 Z1629 64),Z6007,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,Z7428,Z2522,Z2522⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),(R Z5209 u90 90),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1768,(R Z6278 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z7466,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1188 87),(R Z5508 u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,Z6839,Z2006,Z2006⟩,⟨(R u87 Z2823 87),Z7727,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z475,(R (R Z4452 u90 90) u112 112),Z475,Z475⟩,⟨Z1328,(R Z5714 u96 96),Z1328,Z1328⟩,⟨Z2178,Z7238,Z2178,Z2178⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u78 Z703 78),(R (R Z4828 u90 90) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1517,(R (R Z5809 u112 112) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2324 109),(R Z7346 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z5267,Z1067,Z1067⟩,⟨(R u107 Z1830 107),Z6414,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2708 113),Z7569,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,Z3820,Z309,Z309⟩,⟨Z1221,(R (R Z5614 u90 90) u96 96),Z1221,Z1221⟩,⟨Z2047,(R Z7053 u16 16),Z2047,Z2047⟩,⟨(R u64 Z2848 64),Z7778,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4560 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1388,(R Z5743 u112 112),Z1388,Z1388⟩,⟨(R u43 Z2224 43),Z7262,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3057 64)⟩,⟨⟨(R Z749 u16 16),(R Z4871 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1544 u14 14),(R (R Z5845 u112 112) u126 126),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7366 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1113,(R (R Z5441 u90 90) u126 126),Z1113,Z1113⟩,⟨(R Z1884 u116 116),Z6585,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2755,Z7635,Z2755,Z2755⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1275,(R (R Z5644 u90 90) u112 112),Z1275,Z1275⟩,⟨Z2063,Z7143,Z2063,Z2063⟩,⟨Z2882,(R Z7843 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R Z588 u16 16),(R Z4632 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1439 u20 20),(R Z5764 u96 96),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u107 Z2241 107),(R Z7304 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4901 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,(R Z5863 u112 112),Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z7409,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩⟩,⟨⟨⟨Z176,Z3713,Z176,Z176⟩,⟨(R u70 Z1140 70),(R Z5470 u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1964,(R Z6769 u16 16),Z1964,Z1964⟩,⟨Z2790,(R Z7678 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u70 Z392 70),Z4120,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1312,(R Z5671 u96 96),Z1312,Z1312⟩,⟨Z2094,Z7191,Z2094,Z2094⟩,Z2946⟩,⟨⟨Z615,(R Z4708 u112 112),Z615,Z615⟩,⟨Z1494,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1494,Z1494⟩,⟨(R u45 Z2299 45),(R Z7325 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨Z936,(R Z4997 u112 112),Z936,Z936⟩,⟨Z1636,Z6136,Z1636,Z1636⟩,⟨(R u49 Z2526 49),Z7434,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27508 ok27508)
