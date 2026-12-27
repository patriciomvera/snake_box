import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212987891742) (lf 90117) (lf 90117)) (node (lf 33538393350187) (lf 954855486422417448) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 1153052356423565332) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510795824)) (node (node (lf 11476787339) (lf 783705506442493968) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 8855365009061525962828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120967257) (lf 1153024870108856362) (lf 8120967257) (lf 8120967257)) (lf 2089211)) (node (node (lf 5704458261) (lf 900803494800850968) (lf 5704458261) (lf 5704458261)) (node (lf 2072765) (lf 639585914816921608) (lf 2072765) (lf 2072765)) (lf 1925315) (lf 3178789)) (node (node (lf 319523) (lf 9297942726354516951070) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 846770192460890124) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819) (lf 3195245))) (node (node (node (lf 872488965) (lf 107214598307894) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 927836087681400876) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178546321) (lf 1062939679261065252) (lf 132505178546321) (lf 132505178546321)) (lf 1990771)) (node (node (lf 87420906365063) (lf 6715326495137909162008) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538661720085) (lf 9298239993616737894484) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810635) (lf 1098981670956531760) (lf 1810635) (lf 1810635)) (lf 9445872513900345131228)) (node (node (lf 10268893319) (lf 9371873814539030609944) (lf 10268893319) (lf 10268893319)) (node (lf 12819226783) (lf 6272640657369000624136) (lf 12819226783) (lf 12819226783)) (lf 15638241445) (lf 3309873)) (node (node (lf 1026915284114751620) (lf 8855256897381701435422) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 1062947375842476044) (lf 13758980235) (lf 13758980235)) (lf 139104396091565) (lf 3539321))) (node (node (node (lf 4765048839) (lf 6198790635077291409424) (lf 4765048839) (lf 4765048839)) (node (lf 34637904994347) (lf 109957605818420) (lf 34637904994347) (lf 34637904994347)) (node (lf 134704738771093) (lf 1153025969217847332) (lf 134704738771093) (lf 134704738771093)) (lf 139104664576213)) (node (node (lf 7600842271574514024582) (lf 774702706844860440) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12282290327) (lf 14965669900) (lf 12282290327) (lf 12282290327)) (node (lf 794717) (lf 1153051258925187122) (lf 794717) (lf 794717)) (lf 9445881518900173848766)) (node (node (lf 221195) (lf 6346436652957855711262) (lf 221195) (lf 221195)) (node (lf 1614019) (lf 1153029265873731592) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 3391821)) (node (node (lf 57727112241189) (lf 9298086841542593069086) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 140753461166092) (lf 130306960629957) (lf 130306960629957)) (lf 62129856700463) (lf 878288798419763216))) (node (node (node (lf 110511187370119) (lf 6420178585559972954128) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971407) (lf 954863183003811894) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777863) (lf 7674701309857208188966) (lf 1777863) (lf 1777863)) (lf 16577781943)) (node (node (lf 5436219409) (lf 954846689523826712) (lf 5436219409) (lf 5436219409)) (node (lf 12819194011) (lf 116011093688368) (lf 12819194011) (lf 12819194011)) (node (lf 1826975) (lf 1153055657642852412) (lf 1826975) (lf 1826975)) (lf 3358987)) (node (node (lf 999886538786652302) (lf 7379472335485979164702) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 90163174998028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789388457) (lf 3359067)) (node (node (lf 15637749925) (lf 6715398561528040243240) (lf 15637749925) (lf 15637749925)) (node (lf 131405532717199) (lf 140747420860436) (lf 131405532717199) (lf 131405532717199)) (lf 9372026984762366017742) (lf 1144003925751349272)))) (node (node (node (node (lf 1204357) (lf 900827139132686376) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1144006672785342504) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 8560036937906308562980) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363565)) (node (node (lf 909820593553129611) (lf 9371765723749927010320) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11216124826914795094032) (lf 1135019264605683788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564368585) (lf 8707908131370195288106) (lf 14564368585) (lf 14564368585)) (lf 14020088513050675347516)) (node (node (lf 117108257235091) (lf 7600977376260437671960) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307647519) (lf 74770012012552) (lf 34638307647519) (lf 34638307647519)) (lf 8929278100447367282850) (lf 3162407)) (node (node (lf 1368227) (lf 918821190502875166) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 1062942977795899404) (lf 128107668906121) (lf 128107668906121)) (lf 1941613) (lf 3375473))) (node (node (node (lf 4630618117) (lf 1080973874818842696) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 1135001672419639340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080978823360086160) (lf 9002812838871671652388) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16443662515)) (node (node (lf 113810124972175) (lf 711652310450946072) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363464594523139899412) (lf 138546787582048) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1826971) (lf 1062957271447273520) (lf 1826971) (lf 1826971)) (lf 9335178535360133824700)) (node (node (lf 6715326495144419672198) (lf 9298113859841822457880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 1153012773199069192) (lf 12819292319) (lf 12819292319)) (lf 16443547845) (lf 3359031)) (node (node (lf 88859811120682653817520134) (lf 7822320294045380313118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 1044938474622779404) (lf 59928820162629) (lf 59928820162629)) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 13355786375) (lf 6715299469142098378768) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 1135019264605519924) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 1153055656032239652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 138554908754132)) (node (node (lf 26939175854093) (lf 6715398552731947221016) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499305) (lf 140751649538068) (lf 1499305) (lf 1499305)) (node (lf 761933) (lf 8781505966376422457404) (lf 761933) (lf 761933)) (lf 17249067249)) (node (node (lf 1269907) (lf 7379454321087469649950) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 140747017928716) (lf 46734412161093) (lf 46734412161093)) (lf 9076870068535266164902) (lf 3457359)) (node (node (lf 26940786647049) (lf 9298113863140357341214) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298815690) (lf 6567779561946705330196) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140203907735787) (lf 107212584681496))) (node (node (node (lf 110511187370117) (lf 711647912404434960) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458745999) (lf 1144014369366736950) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728663) (lf 801734195516145706) (lf 1728663) (lf 1728663)) (lf 1693419988264583256)) (node (node (lf 13959831694) (lf 1134990677303001112) (lf 13959831694) (lf 13959831694)) (node (lf 855787295240175770) (lf 140752455090226) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 876647) (lf 1153052359242137662) (lf 876647) (lf 876647)) (lf 3358995)) (node (node (lf 8191210140077751713934) (lf 774706003769131038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 1044925280483049484) (lf 13893181639) (lf 13893181639)) (lf 1080992019110461608) (lf 3440993)) (node (node (lf 1400875) (lf 92365419610152) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 7010609506107596963860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762097385646) (lf 878296495940796446)))) (node (node (node (node (lf 1204359) (lf 1080971124227833896) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 94564442865708) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858317001) (lf 6936741473815424745508) (lf 114912858317001) (lf 114912858317001)) (lf 132507057856721)) (node (node (lf 5167751181) (lf 79172891050000) (lf 5167751181) (lf 5167751181)) (node (lf 16308953267) (lf 113257751511118) (lf 16308953267) (lf 16308953267)) (node (lf 1007709) (lf 846774590507466800) (lf 1007709) (lf 1007709)) (lf 141304224768237)) (node (node (lf 116558434312338) (lf 918817894920978456) (lf 116558434312338) (lf 116558434312338)) (node (lf 1432179319744348190) (lf 140746615259144) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 7047258149) (lf 3326247)) (node (node (lf 29140078370853) (lf 1080950779504132126) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 103358119936012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792233005) (lf 3309941))) (node (node (node (lf 13221568645) (lf 131954482479200) (lf 13221568645) (lf 13221568645)) (node (lf 103365704237220) (lf 918829987938271278) (lf 103365704237220) (lf 103365704237220)) (node (lf 1728707) (lf 7674692301558441803812) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 96217938911367) (lf 9371657641756916432920) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638307680295) (lf 1004392885984198664) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056395) (lf 140753058463792) (lf 2056395) (lf 2056395)) (lf 14093884496544902398014)) (node (node (lf 10268893333) (lf 1134990677303361560) (lf 10268893333) (lf 10268893333)) (node (lf 17114325151) (lf 846751500763267080) (lf 17114325151) (lf 17114325151)) (lf 7047274535) (lf 3211583)) (node (node (lf 6715398561535624495238) (lf 9298059819944828796958) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947140) (lf 1062953972912341004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298240007368015970476) (lf 3506557))) (node (node (node (lf 11208417415) (lf 7822104113566684741648) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 131948912312372) (lf 61026184060943) (lf 61026184060943)) (node (lf 729171) (lf 1044926379994775590) (lf 729171) (lf 729171)) (lf 2023543)) (node (node (lf 3288473615) (lf 8855220865286147522584) (lf 3288473615) (lf 3288473615)) (node (lf 12215189656) (lf 122606552743972) (lf 12215189656) (lf 12215189656)) (node (lf 16980353229) (lf 1153029269363392572) (lf 16980353229) (lf 16980353229)) (lf 3252619)) (node (node (lf 499725) (lf 756691605259616286) (lf 499725) (lf 499725)) (node (lf 117111747322053) (lf 81367081844748) (lf 117111747322053) (lf 117111747322053)) (lf 62129453998121) (lf 3391829)) (node (node (lf 10920940892388331913224) (lf 1134993975838244894) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 61028331806795) (lf 6936723450620822208532) (lf 61028331806795) (lf 61028331806795)) (lf 132507192058031) (lf 954870333587488792))) (node (node (node (lf 110512261177481) (lf 9371657637358869921808) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664227982) (lf 927851480844189768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2023575) (lf 1062942977795948586) (lf 2023575) (lf 2023575)) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 7600878297068635340824) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126003272882405530) (lf 140751649865788) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990885) (lf 1153051262549065832) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 2080579601) (lf 9371720695450234617886) (lf 2080579601) (lf 2080579601)) (node (lf 1646665) (lf 765703198936973324) (lf 1646665) (lf 1646665)) (lf 1080992018976014504) (lf 3162467)) (node (node (lf 11745468587) (lf 7600878305864728363048) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 8707709960891962720276) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946225) (lf 819744752982736926)))) (node (node (node (node (lf 1335443) (lf 95668451147822) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 7600959372857044434988) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595473) (lf 801730896981262372) (lf 132505178595473) (lf 132505178595473)) (lf 1085498367919587536)) (node (node (lf 43433863667727) (lf 6198817661073102192664) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299827) (lf 116556286394452) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007643) (lf 882808885621522480) (lf 1007643) (lf 1007643)) (lf 141304224653533)) (node (node (lf 3691192343) (lf 927825092565123096) (lf 3691192343) (lf 3691192343)) (node (lf 2089151) (lf 738665108900970504) (lf 2089151) (lf 2089151)) (lf 6778560549) (lf 3457325)) (node (node (lf 774711505958748292) (lf 7379517371482252951582) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 129749620228108) (lf 5302231115) (lf 5302231115)) (lf 139104127639725) (lf 3424633))) (node (node (node (lf 882795696851320965) (lf 138551552344160) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1062952877763674276) (lf 1135002771931267118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 9002857874867945439268) (lf 64327135043605) (lf 64327135043605)) (lf 66528305913909)) (node (node (lf 7600770206283894702214) (lf 756688308335345688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388647) (lf 116009482878988) (lf 12282388647) (lf 12282388647)) (node (lf 1810525) (lf 7231970451485188653106) (lf 1810525) (lf 1810525)) (lf 140204310388927)) (node (node (lf 14563877001) (lf 9372026936926361485336) (lf 14563877001) (lf 14563877001)) (node (lf 2105535) (lf 140746615554056) (lf 2105535) (lf 2105535)) (lf 16577798375) (lf 3195205)) (node (node (lf 8486322024707295297670) (lf 918821193455861790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323595) (lf 1062977062656868364) (lf 130306155323595) (lf 130306155323595)) (lf 69826572574827) (lf 3441023))) (node (node (node (lf 79790579942186610048679940) (lf 9297843639466133225488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015105904807) (lf 131949449314356) (lf 105015105904807) (lf 105015105904807)) (node (lf 974919) (lf 7010609516003201613862) (lf 974919) (lf 974919)) (lf 17114783987)) (node (node (lf 3288473613) (lf 819738698689445912) (lf 3288473613) (lf 3288473613)) (node (lf 12684976283) (lf 140752454975524) (lf 12684976283) (lf 12684976283)) (node (lf 1040479) (lf 1153049060572987452) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 4228112399) (lf 9371702681051725103134) (lf 4228112399) (lf 4228112399)) (node (lf 117111747289221) (lf 1062930883167813644) (lf 117111747289221) (lf 117111747289221)) (lf 108807456308923179341512744) (lf 3359063)) (node (node (lf 11342766217) (lf 1134993975838441502) (lf 11342766217) (lf 11342766217)) (node (lf 100948774286038799349235726) (lf 846758097833033748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485231) (lf 89620399194136))) (node (node (node (lf 1006739467) (lf 756683910288834576) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 109959216627784) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973385289) (lf 7010609518202224869418) (lf 5973385289) (lf 5973385289)) (lf 16980599019)) (node (node (lf 12013723795) (lf 819738703118647320) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 140752455188542) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 1153055660998295662) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 794649) (lf 7822203200455068467230) (lf 794649) (lf 794649)) (node (lf 57729259970569) (lf 1062940778772611084) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235) (lf 3228009)) (node (node (lf 15772016811) (lf 900812290893873192) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434569) (lf 8781505944386189901844) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729) (lf 927848736225869854))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134996726899245086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1080956277062631464) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 1153055654958497812) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488242360368)) (node (node (lf 13624270987) (lf 9371729694952907980816) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795126824) (lf 954875277631717452) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510288921) (lf 8707718980185845383210) (lf 6510288921) (lf 6510288921)) (lf 2056435)) (node (node (lf 46732801155093) (lf 900803496411463704) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 666607512983797768) (lf 16980091053) (lf 16980091053)) (lf 1990851) (lf 3195173)) (node (node (lf 352291) (lf 9371729702649489375262) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 855777391849848844) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787) (lf 3309933))) (node (node (node (lf 2483101701) (lf 100066497855542) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 954857685445673004) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080978823360118984) (lf 1098968476816900132) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 7852679219)) (node (node (lf 96216999387271) (lf 7379409281792660979736) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299813) (lf 131949449314400) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056413) (lf 140750105313328) (lf 2056413) (lf 2056413)) (lf 9445872513900345131196)) (node (node (lf 10671546515) (lf 954846690329395224) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 747672308155727880) (lf 17114325167) (lf 17114325167)) (lf 16443613413) (lf 3391797)) (node (node (lf 1368103) (lf 819742001653530654) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 140749434142732) (lf 15772278987) (lf 15772278987)) (lf 132507057627309) (lf 3187075))) (node (node (node (lf 9597689991) (lf 6346364587667236257808) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 1080973869248479284) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206549) (lf 1153049058962374692) (lf 134705007206549) (lf 134705007206549)) (lf 139104664461525)) (node (node (lf 1187857) (lf 9297933715856727310360) (lf 1187857) (lf 1187857)) (node (lf 16577388711) (lf 116011093688332) (lf 16577388711) (lf 16577388711)) (node (lf 8389369941) (lf 1153055656971763762) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 10671579283) (lf 6420223629252828135454) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 1153051256106614792) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 3490125)) (node (node (lf 26940786663433) (lf 954849988864278558) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 140753863868428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438324303) (lf 107212048171024))) (node (node (node (lf 84122371432581) (lf 711647909451644944) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 1080963973644025910) (lf 105015105872015) (lf 105015105872015)) (node (lf 2023641) (lf 1153025969352065062) (lf 2023641) (lf 2023641)) (lf 1144050111280365750)) (node (node (lf 114908697059465) (lf 83569326587928) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845889707) (lf 122608163455024) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 1153049060707205182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293453)) (node (node (lf 999903581552459926) (lf 7527046288075924013086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 801730896981164044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108474212521) (lf 3318163)) (node (node (lf 128104447385737) (lf 783718700582027304) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 6936777493816350752788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762366017710) (lf 756694358199435294)))) (node (node (node (node (lf 1335429) (lf 92369916264488) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 783720899605282860) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 1153012775078117412) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107217)) (node (node (lf 3020038157) (lf 918813495263854608) (lf 3020038157) (lf 3020038157)) (node (lf 11216124826914660876304) (lf 1144026463994642508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564368537) (lf 9003074050948594499626) (lf 14564368537) (lf 14564368537)) (lf 14020088513050675216444)) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216672815) (lf 855758700151930888) (lf 69823216672815) (lf 69823216672815)) (lf 1876069) (lf 3211559)) (node (node (lf 1400995) (lf 927828389891833886) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 1098971775351734284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 4630683653) (lf 112163273048140) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1144008871808598060) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823225868432) (lf 1153019372147982372) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16577880243)) (node (node (lf 113811198713999) (lf 8855148807692109463576) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950764785684) (lf 139646433427552) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728715) (lf 140751447654448) (lf 1728715) (lf 1728715)) (lf 9445872510601273245884)) (node (node (lf 1253401) (lf 9371900836136794882072) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 765686706665242632) (lf 17114325175) (lf 17114325175)) (lf 16443547813) (lf 3424567)) (node (node (lf 96218610196615) (lf 900806793335734302) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388872717) (lf 1062952873400696844) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368016167116) (lf 3416479))) (node (node (node (lf 10134610055) (lf 7379382255796850196496) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 113256140750900) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406036) (lf 765703199339659302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134706416615636)) (node (node (lf 1140973577) (lf 7600842268271616311320) (lf 1140973577) (lf 1140973577)) (node (lf 1499289) (lf 1004393987374891044) (lf 1499289) (lf 1499289)) (node (lf 1024093) (lf 9002866895261339729980) (lf 1024093) (lf 1024093)) (lf 17249050865)) (node (node (lf 1269899) (lf 7527028273677414498334) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 738671705165299724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908841) (lf 3490127)) (node (node (lf 57727649128485) (lf 9371900839435329765406) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464516) (lf 6936714443421567451156) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192090799) (lf 819744752580083736))) (node (node (node (lf 110512261111941) (lf 8855148803294062952464) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780147877691534) (lf 7600977402648716738632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2023647) (lf 846770192460939306) (lf 2023647) (lf 2023647)) (lf 13872496543863466164312)) (node (node (lf 114358941237384) (lf 1143997876691959832) (lf 114358941237384) (lf 114358941237384)) (node (lf 1126004373065187498) (lf 855787288863948860) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 1153055657777070142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 253977) (lf 8855211861385427648542) (lf 253977) (lf 253977)) (node (lf 13490512007) (lf 1062939679260966924) (lf 13490512007) (lf 13490512007)) (lf 8855486620552901755048) (lf 3473761)) (node (node (lf 25841543503883) (lf 1080956277062271016) (lf 25841543503883) (lf 25841543503883)) (node (lf 8781650092016033906830) (lf 7231970434992514236436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372022478413690945710) (lf 878297595452440606)))) (node (node (node (node (lf 1597575) (lf 94568939159596) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1135001672419278892) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595533) (lf 7010528450110397169700) (lf 132505178595533) (lf 132505178595533)) (lf 141303419347153)) (node (node (lf 81000834017446539126980612) (lf 1134986279256850448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089971177395601554) (lf 1135020364117311566) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 680011) (lf 1062947375842476080) (lf 680011) (lf 680011)) (lf 139105067245805)) (node (node (lf 116558232961156) (lf 9298077831044803428376) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 639585917098639368) (lf 1564855) (lf 1564855)) (lf 7852630117) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 86869472083998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 104457765781516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 11074183301) (lf 10939727968) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 954858784957300782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1990867) (lf 8560136017098110894116) (lf 1990867) (lf 1990867)) (lf 64329148440629)) (node (node (lf 113811198697607) (lf 6346436649659320827928) (lf 113811198697607) (lf 113811198697607)) (node (lf 11437512784544503578646) (lf 1004393985495842824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1663131) (lf 1099008059235991600) (lf 1663131) (lf 1663131)) (lf 14093884494345342271550)) (node (node (lf 10268893321) (lf 1143997876692320280) (lf 10268893321) (lf 10268893321)) (node (lf 140200551833775) (lf 855758700152225800) (lf 140200551833775) (lf 140200551833775)) (lf 7449927719) (lf 3350935)) (node (node (lf 8486322024707362447522) (lf 9371846796239801221150) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114947084) (lf 140750239547404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 13356032135) (lf 684626314640162832) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743847) (lf 8053850164) (lf 34637770743847) (lf 34637770743847)) (node (lf 729159) (lf 1062940778772693030) (lf 729159) (lf 729159)) (lf 8523817079)) (node (node (lf 1140957193) (lf 783709906099617816) (lf 1140957193) (lf 1140957193)) (node (lf 12819341483) (lf 950362886474530852) (lf 12819341483) (lf 12819341483)) (node (lf 138553297895628) (lf 8560226102284798001212) (lf 138553297895628) (lf 138553297895628)) (lf 3293443)) (node (node (lf 761917) (lf 8855193846986918133790) (lf 761917) (lf 761917)) (node (lf 125908377215173) (lf 846758097832804364) (lf 125908377215173) (lf 125908377215173)) (lf 66527500509225) (lf 3424597)) (node (node (lf 11342766245) (lf 1144001175227203614) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806735) (lf 765693303735009300) (lf 61028331806735) (lf 61028331806735)) (lf 140203907735759) (lf 89620398997528))) (node (node (node (lf 110512261243017) (lf 756683905725431824) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695688749) (lf 8855365006862502707272) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002143725928598) (lf 1098971775351783466) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523849851)) (node (node (lf 10134659219) (lf 7822239225953552613400) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372394033306) (lf 140750105600060) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1876163) (lf 1153055660595642472) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 6509813785) (lf 783713200071098398) (lf 6509813785) (lf 6509813785)) (node (lf 57729259986953) (lf 91262686642188) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939) (lf 3195235)) (node (node (lf 11611234443) (lf 819747497601056808) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 8781496937186935144468) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913489) (lf 878301993499017246)))) (node (node (node (node (lf 1597587) (lf 10939531316) (lf 1597587) (lf 1597587)) (node (lf 59927477755949) (lf 900814489917128748) (lf 59927477755949) (lf 59927477755949)) (node (lf 132505178579145) (lf 846766893926055972) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011731837136)) (node (node (lf 81605370723237347941498886) (lf 6346391613663047041048) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 29140480991253) (lf 1135023662652194900) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 1044938474622779440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664527069)) (node (node (lf 3691241495) (lf 8855364980474223640600) (lf 3691241495) (lf 3691241495)) (node (lf 12819292335) (lf 6936714436824497684488) (lf 12819292335) (lf 12819292335)) (lf 15906709733) (lf 3178801)) (node (node (lf 1026915284316102818) (lf 7600878300367170224158) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302214667) (lf 134148203610124) (lf 5302214667) (lf 5302214667)) (lf 139104396091621) (lf 3449251))) (node (node (node (lf 1006706695) (lf 139648916504672) (lf 1006706695) (lf 1006706695)) (node (lf 129754989961380) (lf 1144009971320225838) (lf 129754989961380) (lf 129754989961380)) (node (lf 102762974726248130400632900) (lf 1153024869706203172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 7600842263877932630150) (lf 6420241640352802766872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388631) (lf 122606552645644) (lf 12282388631) (lf 12282388631)) (node (lf 6510321749) (lf 7674692309255023198258) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 972861642219094152) (lf 1134990677303558168) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2105533) (lf 7010609499510527197192) (lf 2105533) (lf 2105533)) (lf 15638257863) (lf 3227973)) (node (node (lf 1384489) (lf 9298077834343338311710) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 140753058463756) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574823) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 9371630615761105649680) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 1135039055815114804) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038938879508502) (lf 8560136018197622521894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880247)) (node (node (lf 44533509398541) (lf 900803493190074392) (lf 44533509398541) (lf 44533509398541)) (node (lf 16845873323) (lf 122606686961702) (lf 16845873323) (lf 16845873323)) (node (lf 778271) (lf 9003074060844199149628) (lf 778271) (lf 778271)) (lf 3178761)) (node (node (lf 86441664369572064459407374) (lf 6420241643651337650206) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377182341) (lf 140747420631052) (lf 125908377182341) (lf 125908377182341)) (lf 132506789404841) (lf 3408215)) (node (node (lf 15637749927) (lf 1144001175227400222) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 855765297221992468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452463) (lf 83570937323544))) (node (node (node (lf 2885787659) (lf 9371702673355143708688) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672361) (lf 1135017065582428232) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901717) (lf 7231970447087142141994) (lf 8120901717) (lf 8120901717)) (lf 2072827)) (node (node (lf 7748434236364146507923) (lf 9297978751853001097240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 140751649931332) (lf 8389107765) (lf 8389107765)) (lf 1892547) (lf 3359007)) (node (node (lf 794641) (lf 783713203023888414) (lf 794641) (lf 794641)) (node (lf 57729796874249) (lf 140748628738060) (lf 57729796874249) (lf 57729796874249)) (lf 16846266603) (lf 3309929)) (node (node (lf 8633859947400709554314) (lf 918826689403387944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 9002866873271107174420) (lf 62128917192783) (lf 62128917192783)) (lf 62129722499121) (lf 89620801650718))))) (node (node (node (node (node (lf 1106053) (lf 1135014319085289502) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 92367030583336) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395921) (lf 6272640672762163413028) (lf 53331750395921) (lf 53331750395921)) (lf 13577312604388730732592)) (node (node (lf 11476885643) (lf 79171280076816) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 1080976068271931468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901705) (lf 1153025969620500522) (lf 8120901705) (lf 8120901705)) (lf 2072701)) (node (node (lf 5704687637) (lf 9298059816646293913624) (lf 5704687637) (lf 5704687637)) (node (lf 16980091053) (lf 747672307484426248) (lf 16980091053) (lf 16980091053)) (lf 1990819) (lf 3227941)) (node (node (lf 417827) (lf 819741997224329246) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 882798990016725004) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1135007172595253302) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 1080958476085887020) (lf 59927477723149) (lf 59927477723149)) (node (lf 941365585509941392) (lf 140748494602276) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577896691)) (node (node (lf 113809185431687) (lf 7526983234382605828120) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325524299797) (lf 1135039055815114848) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810587) (lf 1062953972912341040) (lf 1810587) (lf 1810587)) (lf 9445872513900345000124)) (node (node (lf 10671546503) (lf 8855392002071987912728) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 7010510420318724866056) (lf 17114325151) (lf 17114325151)) (lf 15906676933) (lf 3424565)) (node (node (lf 30239724216359) (lf 9297978755151535980574) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 855787287454646284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 10134560903) (lf 6420151563962208682000) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060971) (lf 109959216431156) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470204565) (lf 9003074047650059616292) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980628)) (node (node (lf 9346855575561) (lf 9371720692151699734552) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841239) (lf 122608163454988) (lf 105015642841239) (lf 105015642841239)) (node (lf 761941) (lf 8560145037491505184828) (lf 761941) (lf 761941)) (lf 141304359002353)) (node (node (lf 10671579275) (lf 756691602306826270) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 1153055654153191432) (lf 1663171) (lf 1663171)) (lf 16577781927) (lf 3359055)) (node (node (lf 57727649128487) (lf 8855392005370522796062) (lf 57727649128487) (lf 57727649128487)) (node (lf 990906280989769924) (lf 9002857862773317533710) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826438094895) (lf 878288798956634136))) (node (node (node (lf 92918464454789) (lf 6715326490739862650896) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458746023) (lf 100063611977782) (lf 131404458746023) (lf 131404458746023)) (node (lf 1777815) (lf 1153051258119880742) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312)) (node (node (lf 9731948680) (lf 1080947480969248792) (lf 9731948680) (lf 9731948680)) (node (lf 12013887643) (lf 127558314950704) (lf 12013887643) (lf 12013887643)) (node (lf 843877) (lf 1153051259730493502) (lf 843877) (lf 843877)) (lf 3162383)) (node (node (lf 999903581552459918) (lf 7600833264370896437278) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 846766893925957644) (lf 1630279) (lf 1630279)) (lf 132506789159081) (lf 3375457)) (node (node (lf 15637749897) (lf 8855220874082240544808) (lf 15637749897) (lf 15637749897)) (node (lf 8191291231262545068174) (lf 9002812830075578630164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8855513644349823500462) (lf 878294296917508126)))) (node (node (node (node (lf 1597573) (lf 107213658783784) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 8855220876281263800364) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 765702099828031524) (lf 62128917192721) (lf 62128917192721)) (lf 132507192074449)) (node (node (lf 5167521805) (lf 954842292282884112) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 954876377143345230) (lf 1466419) (lf 1466419)) (node (lf 14564270233) (lf 1153051258388316202) (lf 14564270233) (lf 14564270233)) (lf 14020088513050138345532)) (node (node (lf 83572884127876) (lf 918817893310365720) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216672799) (lf 1044909887320064008) (lf 69823216672799) (lf 69823216672799)) (lf 7315726437) (lf 3227943)) (node (node (lf 1466531) (lf 954849988058710046) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 140748897206284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 10000343173) (lf 113262784675918) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884139) (lf 95663954493486) (lf 130304812884139) (lf 130304812884139)) (node (lf 696403) (lf 7010609514903689986084) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 96217938911371) (lf 711652312061558808) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950764670996) (lf 1144052852273938528) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2056403) (lf 1062977062656868400) (lf 2056403) (lf 2056403)) (lf 2089087)) (node (node (lf 1677893641) (lf 1080947480969609240) (lf 1677893641) (lf 1677893641)) (node (lf 12819226783) (lf 7010528434717234380808) (lf 12819226783) (lf 12819226783)) (lf 15369543845) (lf 3506487)) (node (node (lf 127005875364007) (lf 8855337962174994251806) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 1098981670956531724) (lf 59928820162573) (lf 59928820162573)) (lf 9298240007368016167084) (lf 3441021))) (node (node (node (lf 11208351879) (lf 7526956208386795044880) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 116554675683380) (lf 34637904994319) (lf 34637904994319)) (node (lf 9002984002601856041108) (lf 8707628905994274553894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041812513980628)) (node (node (lf 26939175854089) (lf 7822203197156533583896) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282306713) (lf 1004396186398179364) (lf 12282306713) (lf 12282306713)) (node (lf 14832804045) (lf 1153025970828460092) (lf 14832804045) (lf 14832804045)) (lf 141304291885296)) (node (node (lf 172045) (lf 7600815249972386922526) (lf 172045) (lf 172045)) (node (lf 97926681115941660810297348) (lf 747678904554258444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528037642313) (lf 3211601)) (node (node (lf 57727112224777) (lf 1080950779504492574) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298815684) (lf 9002749779680795328532) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 140203907735783) (lf 927848735823216664))) (node (node (node (lf 92919001391241) (lf 711647914015047696) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664260774) (lf 918844281589432392) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2023623) (lf 855777391849898026) (lf 2023623) (lf 2023623)) (lf 1693419988264484952)) (node (node (lf 13959831688) (lf 7379517368183718068248) (lf 13959831688) (lf 13959831688)) (node (lf 1126004373065187482) (lf 1004407183125233724) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1892581) (lf 1153051260133146692) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 253969) (lf 774706005379743774) (lf 253969) (lf 253969)) (node (lf 13893165191) (lf 1098968476816801804) (lf 13893165191) (lf 13893165191)) (lf 1049465172316979368) (lf 3490145)) (node (node (lf 10994736874783114616866) (lf 92367030222888) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1712209) (lf 7674692292762348781588) (lf 1712209) (lf 1712209)) (lf 1974385) (lf 89620801290270)))) (node (node (node (node (lf 1204363) (lf 94568939520044) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 819749696624312364) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858316945) (lf 8707628904894762926116) (lf 114912858316945) (lf 114912858316945)) (lf 141303419314385)) (node (node (lf 1171471) (lf 1143993478645809168) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 1144027563506270286) (lf 33538661834789) (lf 33538661834789)) (node (lf 1007699) (lf 140749434142768) (lf 1007699) (lf 1007699)) (lf 141304224719085)) (node (node (lf 116558434312324) (lf 9371864807339775852568) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564847) (lf 1153002877594271752) (lf 1564847) (lf 1564847)) (lf 7315693637) (lf 3162411)) (node (node (lf 95119098552453) (lf 1134993975837884446) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 107756703318028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091627) (lf 3375481))) (node (node (node (lf 13221666949) (lf 13087211616) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 1080959575597514798) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728659) (lf 8707709969688055742500) (lf 1728659) (lf 1728659)) (lf 68727597867093)) (node (node (lf 113811198828687) (lf 756688303771942936) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512780695877238806) (lf 122604673695752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056347) (lf 140753326932016) (lf 2056347) (lf 2056347)) (lf 115457101795695841518534718)) (node (node (lf 10268876937) (lf 1080947481506611224) (lf 10268876937) (lf 10268876937)) (node (lf 140200551768223) (lf 1044909887320358920) (lf 140200551768223) (lf 140200551768223)) (lf 6912794663) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 7822338308443889827870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114897932) (lf 1062957271447273484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9298240007367613317292) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 8855121781696298680336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 138546787385396) (lf 25841409253391) (lf 25841409253391)) (node (lf 974937) (lf 1098969576328527910) (lf 974937) (lf 974937)) (lf 8121147447)) (node (node (lf 26939175837705) (lf 9297942723055982067736) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685041835) (lf 1004406082002976804) (lf 12685041835) (lf 12685041835)) (node (lf 794719) (lf 1153035866433257532) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 10478164998019837231116) (lf 756691606870229022) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 117111478853765) (lf 855765297221763084) (lf 117111478853765) (lf 117111478853765)) (lf 108807751488355205487820872) (lf 3490133)) (node (node (lf 92919941079177) (lf 1080950780041494558) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 6936741465019331723284) (lf 61028197523471) (lf 61028197523471)) (lf 140203907735727) (lf 107212585041944))) (node (node (node (lf 7379454313395251101828) (lf 756683908678221840) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189333009) (lf 954873078608461896) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777753) (lf 140748897255466) (lf 1777753) (lf 1777753)) (lf 17114833147)) (node (node (lf 10403094675) (lf 819738701508034584) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 140752455172156) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1153052362329145452) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 6509813777) (lf 6715398556030482104350) (lf 6509813777) (lf 6509813777)) (node (lf 57729796874309) (lf 846767993437601804) (lf 57729796874309) (lf 57729796874309)) (lf 7315742763) (lf 3309923)) (node (node (lf 15772000427) (lf 8855256902879259574312) (lf 15772000427) (lf 15772000427)) (node (lf 44535523155985) (lf 9002857866071852417044) (lf 44535523155985) (lf 44535523155985)) (lf 62129856913457) (lf 900827138461597726)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087014964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 7600977387255553949740) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724066449) (lf 855774093315014692) (lf 114912724066449) (lf 114912724066449)) (lf 1153054011731804368)) (node (node (lf 87420906365067) (lf 6420178589958019465240) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 1144030862041153620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 1062952873400696880) (lf 1827037) (lf 1827037)) (lf 139104664527037)) (node (node (lf 10268893331) (lf 927825094175735832) (lf 10268893331) (lf 10268893331)) (node (lf 12819292319) (lf 8560027915313891016712) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 3211569)) (node (node (lf 8412490009117514285188) (lf 7822239229252087496734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 17180262412) (lf 13893214411) (lf 13893214411)) (lf 132507057823949) (lf 3473785))) (node (node (node (lf 2617319431) (lf 139651063988320) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 100062001020980) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 8707718976887310499876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 64328208916533)) (node (node (lf 7600842271574581174410) (lf 6715389545532692463640) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577388723) (lf 122606955347980) (lf 16577388723) (lf 16577388723)) (node (lf 6510321741) (lf 9002857882564526833714) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 253979) (lf 1143997876692516888) (lf 253979) (lf 253979)) (node (lf 17181425852) (lf 8560136001704948105224) (lf 17181425852) (lf 17181425852)) (lf 15638257831) (lf 3260741)) (node (node (lf 26940786663461) (lf 9371864810638310735902) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 1099008059235991564) (lf 130306155323589) (lf 130306155323589)) (lf 69826572574799) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 6198817656675055681552) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 900819987475267638) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777875) (lf 9002857875967457067046) (lf 1777875) (lf 1777875)) (lf 17114783975)) (node (node (lf 3288473609) (lf 918817891967991832) (lf 3288473609) (lf 3288473609)) (node (lf 12819259563) (lf 1044957720237375526) (lf 12819259563) (lf 12819259563)) (node (lf 1827023) (lf 1153051259596275772) (lf 1827023) (lf 1827023)) (lf 3227913)) (node (node (lf 87421577519247) (lf 774706000816341022) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 747687700647411724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108608430249) (lf 3424599)) (node (node (lf 128104447402121) (lf 9372080983420424912926) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 1062930883168043028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131407143362735) (lf 107212585238552))) (node (node (node (lf 2885804043) (lf 774698307187736592) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 1144024264971386952) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973385241) (lf 8707709972986590625834) (lf 5973385241) (lf 5973385241)) (lf 17114816755)) (node (node (lf 1220629) (lf 9371765728147973521432) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 1071986468652433516) (lf 8389107757) (lf 8389107757)) (lf 1892515) (lf 3473695)) (node (node (lf 6509764625) (lf 8855220868584682405918) (lf 6509764625) (lf 6509764625)) (node (lf 128106595147973) (lf 93461709930508) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3342697)) (node (node (lf 1417261) (lf 8855355982071061905448) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 1153025968144105492) (lf 53331750412305) (lf 53331750412305)) (lf 62129454063665) (lf 107212987695134))))) (node (node (node (node (node (lf 1138821) (lf 1144021518340046878) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 1134999473396383784) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 747687701318516772) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241)) (node (node (lf 13624500363) (lf 819734303461523472) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795126800) (lf 112158239883340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120901657) (lf 8707746001783609655338) (lf 8120901657) (lf 8120901657)) (lf 14020088513050675347548)) (node (node (lf 83418980840614172431630340) (lf 9371846792941266337816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 765686706262343688) (lf 1564735) (lf 1564735)) (lf 1597603) (lf 3309861)) (node (node (lf 1351843) (lf 900806791724957726) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 1044928579017981964) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 3285391))) (node (node (node (lf 2483134469) (lf 109964249792584) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 94566053838892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823360118928) (lf 6936777502612443775012) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16846332147)) (node (node (lf 96217938927759) (lf 7822131139562495524888) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 1144046255204073568) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 140750239547440) (lf 2056415) (lf 2056415)) (lf 9445872513899808129212)) (node (node (lf 12282224791) (lf 954846691940007960) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 8560036922513145774088) (lf 12819292335) (lf 12819292335)) (lf 15906676901) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 9371765731446508404766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 882808885621522444) (lf 1679437) (lf 1679437)) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 11208302727) (lf 684626311687372816) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994343) (lf 112156629106740) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834406084) (lf 1153051257985663012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 138554908754148)) (node (node (lf 1140973581) (lf 783709901536215064) (lf 1140973581) (lf 1140973581)) (node (lf 9076653868811560468630) (lf 17181696012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 8707718990081450033212) (lf 8389369933) (lf 8389369933)) (lf 17249067261)) (node (node (lf 1302683) (lf 6715371534432717832222) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 78068546912268) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 3440975)) (node (node (lf 57727112241161) (lf 954849990474891294) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697860) (lf 1153024868229808142) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 110620845065368920025317422) (lf 89620398637080))) (node (node (node (lf 110510650499205) (lf 7822131135164449013776) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 1135007169977778230) (lf 131403384938639) (lf 131403384938639)) (node (lf 2023635) (lf 1153055656166457382) (lf 2023635) (lf 2023635)) (lf 1693419988264583272)) (node (node (lf 114358941237384) (lf 83570937200664) (lf 114358941237384) (lf 114358941237384)) (node (lf 16845791403) (lf 17181696048) (lf 16845791403) (lf 16845791403)) (node (lf 876645) (lf 9003083069142965534782) (lf 876645) (lf 876645)) (lf 3293455)) (node (node (lf 999903581552427150) (lf 7822194193255813709854) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5302198343) (lf 855774093314916364) (lf 5302198343) (lf 5302198343)) (lf 1080992019110461640) (lf 3408225)) (node (node (lf 1044928033423917192) (lf 900812289283096616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125297806) (lf 1153019371074240532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372026984762365821102) (lf 774708756708950046)))) (node (node (node (node (lf 1138823) (lf 1080956280485314600) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 918828887084269612) (lf 59927477723179) (lf 59927477723179)) (node (lf 101553901283135817486237712) (lf 6567806592340562624548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303419347177)) (node (node (lf 42334217707533) (lf 1080943082923098128) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 1080977167783559246) (lf 12282388627) (lf 12282388627)) (node (lf 119311240331416) (lf 1153055656434892842) (lf 119311240331416) (lf 119311240331416)) (lf 14020088509751603462204)) (node (node (lf 954846693886673028) (lf 8855355973274968883224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216607263) (lf 1062924286097981448) (lf 69823216607263) (lf 69823216607263)) (lf 7047258181) (lf 3309863)) (node (node (lf 1351717) (lf 86867861471262) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 97859890708492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722466349) (lf 3482023))) (node (node (node (lf 11074084997) (lf 116561319559252) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 819750796135940142) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745107) (lf 7231970443788607258660) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 113810124955787) (lf 9297870665461944008728) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 1135039055815180400) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 1099005860212703280) (lf 1728667) (lf 1728667)) (lf 14093884496544902529118)) (node (node (lf 10330573011789929414664) (lf 83570937561112) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325167) (lf 8707628889501600137224) (lf 17114325167) (lf 17114325167)) (lf 7449944167) (lf 3522871)) (node (node (lf 127005875298439) (lf 900806794946347038) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 140750105313292) (lf 59928551661581) (lf 59928551661581)) (lf 8855504637150434525356) (lf 3473789))) (node (node (node (lf 13355835527) (lf 7600743184681767469072) (lf 13355835527) (lf 13355835527)) (node (lf 61027123601455) (lf 1080980466318344244) (lf 61027123601455) (lf 61027123601455)) (node (lf 9003002017000365523092) (lf 855775192826642470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 138554908639444)) (node (node (lf 44531361898505) (lf 783709904489005080) (lf 44531361898505) (lf 44531361898505)) (node (lf 1384601) (lf 116009482977316) (lf 1384601) (lf 1384601)) (node (lf 16980353237) (lf 8707746011679214305340) (lf 16980353237) (lf 16980353237)) (lf 3195139)) (node (node (lf 499733) (lf 7822176178857304195102) (lf 499733) (lf 499733)) (node (lf 97926681115943859833552900) (lf 765693303332175884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66528037642281) (lf 3375445)) (node (node (lf 57727649128457) (lf 86869472444446) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 1153011674492731412) (lf 1695823) (lf 1695823)) (lf 132507192058063) (lf 954852741401444376))) (node (node (node (lf 110511187435657) (lf 9297870661063897497616) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260750) (lf 8855355999663247949896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1630359) (lf 882798990016774186) (lf 1630359) (lf 1630359)) (lf 1693419988130267224)) (node (node (lf 3422724115) (lf 7527091320773662916632) (lf 3422724115) (lf 3422724115)) (node (lf 1126004373065121946) (lf 140750105501756) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1925349) (lf 1153049061915164752) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 794655) (lf 9297933719155262193694) (lf 794655) (lf 794655)) (node (lf 8486430125394151096454) (lf 140748494503948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080992019110232232) (lf 3514795)) (node (node (lf 90068884478223274941366282) (lf 7527091329569755938856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 8560136008302017871892) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946281) (lf 107212987334686)))) (node (node (node (node (lf 1597579) (lf 107213927219244) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 7527172396562072010796) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858284177) (lf 1153014974101405732) (lf 114912858284177) (lf 114912858284177)) (lf 1153054011731837160)) (node (node (lf 43433863553039) (lf 9372080975723843518480) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834773) (lf 1080980466318442580) (lf 33538661834773) (lf 33538661834773)) (node (lf 1007691) (lf 855787287454646320) (lf 1007691) (lf 1007691)) (lf 141304224719037)) (node (node (lf 1237015) (lf 7822347312344609701912) (lf 1237015) (lf 1237015)) (node (lf 1564831) (lf 6125057697579801018376) (lf 1564831) (lf 1564831)) (lf 7315693605) (lf 3195179)) (node (node (lf 125905692565637) (lf 1144001175226843166) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 127550328537100) (lf 1663051) (lf 1663051)) (lf 139104127639757) (lf 3408249))) (node (node (node (lf 13221798021) (lf 138549404860512) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961386) (lf 95665565466670) (lf 129754989961386) (lf 129754989961386)) (node (lf 1744981) (lf 8781496945983028166692) (lf 1744981) (lf 1744981)) (lf 68727597867061)) (node (node (lf 6420178585566483398790) (lf 756688306724732952) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512784544503480342) (lf 1044957718224109576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956932425629850) (lf 140753863868464) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953199)) (node (node (lf 14563877013) (lf 9298239960631389061144) (lf 14563877013) (lf 14563877013)) (node (lf 1564861) (lf 1062924286098276360) (lf 1564861) (lf 1564861)) (lf 16040927463) (lf 3178821)) (node (node (lf 8486322021408760414342) (lf 918821191845249054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 140750642249740) (lf 114912724082885) (lf 114912724082885)) (lf 1957999) (lf 3408255))) (node (node (node (lf 1122313) (lf 684626316250775568) (lf 1122313) (lf 1122313)) (node (lf 61027123585067) (lf 139646433230900) (lf 61027123585067) (lf 61027123585067)) (node (lf 729111) (lf 140748628820006) (lf 729111) (lf 729111)) (lf 8523800631)) (node (node (lf 44531361882121) (lf 9371729699350954491928) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041819) (lf 1044957720103157796) (lf 12685041819) (lf 12685041819)) (node (lf 778319) (lf 9003056046445689634876) (lf 778319) (lf 778319)) (lf 3514795)) (node (node (lf 1302559) (lf 9297915704756752678942) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1044916484389896204) (lf 125908377247941) (lf 125908377247941)) (lf 108807751488355205487820840) (lf 3539285)) (node (node (lf 128104447402149) (lf 9298239963929923944478) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 7010528441314304147476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507191861423) (lf 83570937061400))) (node (node (node (lf 7379454317793297612932) (lf 8855193839290336739344) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 1080973869248675912) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510288981) (lf 8707664936990316838954) (lf 6510288981) (lf 6510288981)) (lf 16980599027)) (node (node (lf 12013707411) (lf 8855256894083166552088) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 140751649882174) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1153055660864077932) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 204817) (lf 7379481342685233922078) (lf 204817) (lf 204817)) (node (lf 44535120437257) (lf 1044926379994693644) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491) (lf 3211625)) (node (node (lf 11745452171) (lf 9371765736944066543656) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412361) (lf 1153024868632461332) (lf 53331750412361) (lf 53331750412361)) (lf 62129856716849) (lf 918841536971112478)))) (node (node (node (node (lf 1089541) (lf 100066497658934) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 918828888426643500) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 1044925280483147812) (lf 132505178579089) (lf 132505178579089)) (lf 1153054011597586640)) (node (node (lf 96216999387275) (lf 711652307498156056) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 1080980466855444564) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 1071960072789655600) (lf 1810643) (lf 1810643)) (lf 139104664395965)) (node (node (lf 10671562903) (lf 9298086838244058185752) (lf 10671562903) (lf 10671562903)) (node (lf 17114325175) (lf 1153011673687425032) (lf 17114325175) (lf 17114325175)) (lf 15638241477) (lf 3244337)) (node (node (lf 1026913085091496068) (lf 819742000042917918) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 846774590507466764) (lf 15772262603) (lf 15772262603)) (lf 139104396091597) (lf 3506553))) (node (node (node (lf 2617368583) (lf 5829855753602429288464) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 1144014369366392884) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 8781505953182282924068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 112434676543674628493180980)) (node (node (lf 7600842271574581174406) (lf 774702705234247704) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 14160363532) (lf 12819292327) (lf 12819292327)) (node (lf 8389402717) (lf 1153024870645727282) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318)) (node (node (lf 221203) (lf 9372080980121890029592) (lf 221203) (lf 221203)) (node (lf 565315) (lf 1153024867827154952) (lf 565315) (lf 565315)) (lf 16577847527) (lf 3293509)) (node (node (lf 22542605918217) (lf 927828391100006430) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960662733) (lf 140753326931980) (lf 130306960662733) (lf 130306960662733)) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 6346391609265000529936) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015105904783) (lf 918834385984782390) (lf 105015105904783) (lf 105015105904783)) (node (lf 1827033) (lf 1153024869840420902) (lf 1827033) (lf 1827033)) (lf 17114783927)) (node (node (lf 44533509398537) (lf 927825091356950552) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819259547) (lf 122606955397162) (lf 12819259547) (lf 12819259547)) (node (lf 2089183) (lf 1153052359107919932) (lf 2089183) (lf 2089183)) (lf 3293449)) (node (node (lf 105014032031895) (lf 6715389548831227346974) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 765702099425329164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789388489) (lf 3490135)) (node (node (lf 11342749833) (lf 774711501327269928) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 1098959680723877908) (lf 131405666967695) (lf 131405666967695)) (lf 140203773255855) (lf 1134996726496591896))) (node (node (node (lf 80396297311661228071944203) (lf 6715398548333900709904) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62125695639569) (lf 927853679867445324) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288969) (lf 9002857878166480322602) (lf 6510288969) (lf 6510288969)) (lf 17114816747)) (node (node (lf 3556974613) (lf 7600959361861928157208) (lf 3556974613) (lf 3556974613)) (node (lf 1548461) (lf 140753864646772) (lf 1548461) (lf 1548461)) (lf 1990891) (lf 3490079)) (node (node (lf 303139) (lf 783713204634501150) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 801734195516096524) (lf 128107132035269) (lf 128107132035269)) (lf 16846282987) (lf 3178861)) (node (node (lf 26941055131685) (lf 927833888658145320) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1153051256911921172) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488510992464) (lf 1080971123556745246))))))
set_option maxRecDepth 524288 in
private def p23399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a627081689c1f0da4706c4170725382e0538147065a059627081649c13373c3344e0789f215a26b9c42f0c8635ca702c5390ad935fe31d8d7e8e871dbc3a14d7f885a132c17d8d7e9c071d543d84d7f8d1604146bf466b9ba619aa6efc09d014200726e0c6550cd11ea6329867309960bec31b8ddf0d151d46329867308f618d433487970f561d443d48dc09c03326c60d819b830e066a6ffc4850aa619b26fec6790cee14226fdc415078537e625284b50d5137de2cd8df68df31cd437c4df78b2a14226fac4211bd937ce2a5861c8d8b0fbc50f43358cea0cd43624df18cda1e543d9c7b509b21ecc3584d9b89c20da420b8d9a8f1b1954336443d885a10f2223c4471b2a0d4c2d746058c0a1d163cc879b0f191b4e3a287b50f2a19b2001c0030ec61b4a225c42f099e112a6f7c06f084203aa6b7c4df1add37b603780ec8eab1dbc3aa4deb8f6a1d126c6c18b1b1937a61858de08d8b137c3624de788ae115415b4de5885a11ec0828639098a10fa6cac42f1b291c2621787088d8b1b142ea86be9bc713442cf86a09ae70d4c2234b339666313c0df8c1c99ff13846b9474b89c233fa395c4d90e5a1cac3b7879b0e961ee41ed84970d6937860d282b69bbf19a4698cd310f51377624384cb085a040431a843f1bb7374c3344dd9873a12da698c7ab0f2d1c5e38b8d310501250626f86c71281375e25184a505d937562168635087d0ca627083289adf0cac6b74dd39a2a1e5a6e8c06300ba00726bdc6531af5360e3398d828e531ed439445d98bb2372a6a2cd450e51373e6c487949b9b0d9c3acc7b50eb2116a6e5c6590cba14226e4c28d0565112e245844a93bf1eec3a4c78f0e91250633a86bc916722cc4ef89409b8f18dc3344dc58632370e180833c93bf05bc4ef4dc1899610b431a868b029e10fa459c9df02f222cc6dfc11f1b6136f6270833119fd36ee2428db98a9a19b26dbc47f0812138a6dac0a91a2536961808da4833714840cd4db189c236c26d9c46b08e236c618b8cfe9b5f02ac6894dad896a1a926d5c2a3185536a61598da78f361caa377c79b0ddd369633d86a49b471ed439482b29b43137c19286bd096a058a6cfc67f0cfa14226cec4df0d020cc43614d9b81520f926ccc42f099a112a6cbc42f089536561a884469b2710541ce83c49b2310bc223476d8ede1db22b5c5370a3615aa6c7c5d90bb6142218ec5c90b9a1422093c4e1063a049c0b1472f8e6a1cba6c6c57d03f5362e3b28d898f6a1eca6c3c4d10b3e1a9a6c2c14709c233fc1768123024e0a4a6c1c4d90cae0c3435841ad835a0b1a6c0c7ab0f5135fe3d68d7d087d1d4e3a9868b0f361eb26bec79b0ea50ca6194812719fd35ee26c86731aea1ac46bcc7a90f561eda37fc76f0dfd1bd63d586f49aef1db43b7879e9aeb19cc3454d73823e33fa384c4cd06a2112236dc05b0e121e8c36d45478a8e15142394d718b06178a6b7c6810cbe1af26a4c1890a8e3522378c76f0de135b629484450c9d35ae28e85689ad30a046b3cd310e05359634e8d638a4616ca1e6c5430b060f340dc4d618a52191a6afc17b116d35760bc88749ab714dc2f1425580fa09540f74d598e2a1c026abc18d0c520a4a39fc7630e7d355628d85af09ee15a26a9c36b003935460c680110525095e2bb82569a9f12242394d4d8a3615a26a5c035088a044a2b5c6070ad5352602981b68ef31e4c3bc4d478296052400e4d458f6a1e526a1c31f0bc5350627f85e29a7f096c02681fb09ee06e269ec0c9050134ee0a482ec9a731c243d18cfb8e360a02367c6cf00051e4629385ac8de7349414446d9830e33ea1e0c3c1077612da36ac6d90de51aae36a87908d471a8c25186aa9a6f14f42b4436386820d8a69acd310f0116d62ba818300f60ebc2da4d33809a06d2698c7a50e3934be2958d2d830e066a2dac5b503dd34ae3d187089a53061c01b852d033d1c3629b85688da31b443864d278506349638487a30e35348e0c3852b0c52068400482929a4318a43234d1f8f4a1c5a68ec341006e14b41af46ed868200dc29683608dab1b5437647158f461c523c1c57d0b5d0f3600781fa878f0f3425083c68dc71e0c3b186e28e771e4c39d477f830e00dc296819c8e0b1e4c38245b58b261c543d1877e8b6316c427785b48df7060c01f8255034d02fe3da86fa817b02f400780be99f318a43254b25964a33ca596c03d0a62069a592ccf70bde33e2590c857108e18e442849ad935a2c845958247165926b64d68b2504822c8a4d6c253047e2cca2e7c5090b9e16ba2b8c571129226bc2a789ac9a37228c455854d115915c62b889550a9a254a2b8c5510aa627522b7c57109da15ba58ec1c5037a2c72686c4dd1a190e0e12e858486fb0e0c1be84728b0b160c2f245818b0a07ea1cac14500390e3e1ca8461071d15fe2c0857f096d346631286cb0c8d345e3b38d158f561d4237bc7530f361bda36bc6d70e95344e26e8369073a10441f24d1183e209ba687c67b03e20c0c1774d0d86d20fa2685c6810d7d342633d86a89a0f0b3c4a2474d859e25522f4c4f909fe18b42f286c28bcf17a427b85e685d71ce43d2874c85d30bac25a82e884cf099c0dc4d058a3a159a681c5970b4a1422680c5990b4e142267fc14702c533f6243866899f700cc0d042578306095c0f6419381ee0a4a0bfc17f0325) (q (ReplayFast.packedGroup 6 0x399276ac105098a11ec31c82c9059e3a4c7204ed3862e0cf2768c1e516892fe61858bf89d9f0c8405381669b43118c2328da08dd31ba433647a18f420aaa766c33d0646179271cc4a509460c9471c8ecb864a1af26e6c4d71b9919ae23d866b087d3b2619e861705ea16243464ec78b421a8a762c0b502c93b0e18585c117f13b0627f85ae9d7f0e9425b4ebd8dfe1cb275dcbc3196e08546244eb98b221a3275bc56508420e3a75ac6370c6a2932759c5a104753ac67588eb51d6631ac10f8b7c9d6b07fc10a821317013ace103820917213ac67588c1b16c208346064eb19d622d7c10c8c109d63080c1008b649d5f07fc10a8b8a9d5b03cc0944eab89f2192a754cca1173608346394ea780663a9629581a09d4716fc6744e9d89023a72750c03506c53a7e32b88f89b171acc6c584e29d3b11ec24389229d3714ec29c84728907249c2418a989ba7374c21f4e7d8a3a39f26d5c207042631d2661ccc31d3636ac65f4e9b85320a7461d4cc39892330c6704173890224ac749863902e5045608a84e282e712ec720417182e205ca74cc6551c81380e7018d749c1319cc70486b09d2f19a474acd7709c53a4e329865511f905d6329865514d105c60b888ad02ea24ba0b8c17d02e2273a0b9c85710da05cc4484e91946e0c2c5324e8f94720c2c5334e8d85da16041744e8b800e07ea744c2cf02212ba656c8af5052a2ba2661c29519853a1e18a87bf83e20bba397c72f0f7d1e8639387a09d0b18e431b89289d0711940b14da98cae36a43dc4ddd9a3e1c7251fc75111d628fc3d9c6551bb916ee2ea86c08b73175435f41158f661d92088c115001204420a0c6350cd104fe08286391c81000e24c813f000616ec35740038932050435780030b713a062df86b29cff020400e476f81021dba73ec51b0d4539ee05a83ea8ebb19cc6bf45b98b721d723c8c57d0f2139e61a284b69cef0c642ea8d0a9ceb0d9c04b83dc9ce7174c1f14e7188e205a2737cd9f0d7539b632986688ac715742b185088e7f1d7439f834a9cd71a04176435f8a4a0d7a1b7c36f08e539a60828bf69ccf18ec0828e6585f62fd2374c6e90f3d398e28e8d051cc313e43234e5f87420f2a72ec6270c8d396e34086c29cb3125c1d94e5784c2161272ac3990935394e2318471027539462cf841f0c3d34fe1b3879886c312ec23b83ff069234fa058c3610a4a0f22056c0ad016200720f7c04d03dd393e2a9878c9c9b0a443174e4b8cae2c726e2c4211b891dae3a4876a9c9310740734e47868e10f2722c351078d390e3a487bb0d6539066ed843e9c7f04640974e3d8c5a064a71dc3d713be1aba71cc47102c538de25883ca9c5f19cc3298e2e9c6b0cc47184e3380220432718c6810d791bf63a486fc9c5f16f43574e2d80620f1a715cd03073e0f0a714c4970d5d389e0fb82ee9c4b01ac1aa838c9c47121c3d44e218ae614342ac85930ec61dda70fc6731c3b194c3574e1b85ce12da370c42d07260e3c1b283470dc2345421d4e19802a043236bc6d70f610f862bf83e10749385e1b483e48eb70e841e245578aae1d6c3bb4de98a4616b26e2c07101d9359e4ef83d68f5712ec31c87aa9a7f10f468a876709c5345e091801c965b194c58ec6730d6105860a381608c9f14a41af46498c9e13c432447b582fe359c14547ab89c6345c21f47a580061d723d1c65f0d791e6e01b852d03411e661cc83d68f27125c346478f806a0d7a3c3c39d07c91e162df830b0d651e061dc84b68efb16f41eb45cf8b9e18723bac02d00621122024c04908e5111e21784468b9f15e42e745e98c5617a23b9c6571bd116d610885b48ee31b1c6e2476f831634fa12ac18104a90f360c583cc8e6b070c58e4267838e2cb20f7c18904cd069e0c081a68307060c0f741ed830607b21a5c33f06950d3619f834c869f0cfc1a743d989ae0f6221fc42d087d10ee216843a89c7135427146b189b21ac20adc4db02b51abe26c86ae8d6b136435a43dd89ae0f721ebc4d707ad0f6e26b83da8e4f1cd439346e98ede1ba236ec7930db91d6e3d2875a8d9f1e9436747398f4a1ce2381c7a50e051d8e3d287808e331e3c38c47138f1e1c4a22dc79b08b51d863cd87988e4b1e6c39247418f561d02391c7ab0e45126e3da849a81e31ed4078407f8f6a01fa399c7330ef91b9e3b186e68dbf1d8c36f46eb8f0e1baa275c7a309d51d7e3d187848dcb1e8c37244eb8ee213aa3aec77509d51d6e3b984ea89371d8424d445b8eba116a374c75f08b51b863ad845a81e31ba4078407f8dc201fa0d4c531030206a26dbc4d51b6d385631480f905760a4a6cac489099a3652709c11f02c51ace26c86b299fb195467e4d73899e35ca699c1891a6533e62958cf88707150c1c1458183161602685c4df1a1506860c381a0833f061c0cf436186820d82317c4330c5d03ee21a80fa833b061c0ce4199830e06620dbc189036d06e60c481b8836b06240da41b3831206ca0d8c1890361113e217844e889310bc224444d885e11321d2c34507490d761a0835c86bf0d041af43e589ba0f921b7c34306dd07ee0c581fa87cf13741f343e389ba0f8a1f4c4dd07d10fae26e83ea8d87137c36146bb89be1aea35fc4df0d7d0a4e0c68292832706340c9416789c2059a0b0c4e102c1058e27081628d7b137c35e46c189be1b02708c11d0275) (ReplayFast.packedGroup 6 0x238425d86d509c636dc20183fb11b6237446f80710152392236ac12508de119446c86550f8e1da43b08db90cda236c2a581471b0a01c40b284f109f20e4c1c880a7083a0d8c01b81b903cd1b3e6da88de8ce30c04769463d82f6211a2b2c6cb059e000c19a88e306023b4c21ec16f113d0d261f683f107fe237c46d85d30aca187219ac00302f20b3c5298e9d149a131408086cf0d9605ac4c783350f6e362468a8e4706910cd636786cb000605e452682c9147a04645298655085a0b3c74e863d069219c419a8a5709b21d643e88365064214d40538a4102ca0d9c2598a4b0bae0faa1a4c101098a1d3c21f843d02ee18c4442853514820d2452384d10b3e378c20f84b1078519c60bc8003145a293408082c9147a046452986551d121ca43b88a5706160acc15b828d062e2f6c12586b50ce20c043e7463d8d96293408084c50232207440d8347087a1d3c3ab87290daa04bc0bb8057110a039405380a9145a292c4938a570cea0c9476586bf0c7a197432c85c90a521422493c5c506161ad41598671051a0c04460c3170f9f051c17646cf800605e45268101098a0b2451e82cf14a63a743e786cf068e10f43a78d8902d6263c0bb888511820c9419087d71459230640e881b0c7a1f5c76d8a2c8fb3051c0b2463d8d8e19d431e8ecb0d7e15e42928dca8faf294432a878514ad1b3e00181790d9e291c5268101098a294c1648a3d0caa0b3c74e817702d622144c788c10fae29041a4843d1a2a1e5c33647d780e21f5c1908ecf014e11c43ed80eb1282076c2ae841704e209ac2c185e08faf01c40018a51059228f47448a2d1b6211942378471071a105c52585c10fae25043ec47d7866e0ce43eb48c180062944529854b0a9a29040388db10fb7119423783908fb3295c51685e717f11f5e600833d064a0c842f347cf82f2000c5268101098a0b2451e8a530caa0b3c74e86311c811b3e0bc800314a2293408084c5059228f452986551d121b3c318866b02ee152c2a68885148201c420e838e8d9f1b3c19c833b0d8e295c3e7830b061a28b44c7814702ca029c3e8c17711091f3e0808be902a22d52367c4d11b4919461e184b11bc518f633a86c71c721a82052c36d014a0f92319c6c71b8517a627f864a8a6b01c475b41438d96361a091c1430246058a26ac29905650e6e2c8811687070c5c0b24173824636c208bc6691a621a3a001c2c9022e05cc1678003070605d474e816b1dea248a1c1c77102e60b3c08b8e9d00060b240b5892311ea3a14120c4c5020a3a620b9c16f000504fe0f88236822f000c0b782cf000601060b5892e80073a2416782c9027e3b8c001804106760cdc0b989cf14ca0c0454c8649155218ec0bb8bfb1122045c7808aaa82e705e40014041800604fc0208179139d01060208e89027e0b3c7718003062e05e4419833d02e60bec17b8aa9144e1b1c36581470cf636146878aab154613e427f8a370b7e178c5fc417395322fa40bb8891022e2aac363864902e62aa208bc30b1db628da078c17711210106164813f0082000a03fc4d10b521a9a020c17914c9000e167813f115a0c5c0dd82cf1d120b2447c892f00063b8c493833d0602192449d863b1805000e493847709aa131421687d90fba1f5c3ed8ee30676090436386cb127a24d432b83830eca1d9c3948d891a2a10fc319863d1b62051c33d8117024a048c0b282ed05de1d6404a828d03d2020415982b5003a0c2c29a8041003e234c0d38003014e3a1c05a870b01e22c84460891d0d9e022c1cd807e8707138c6db817b07f6100c4818857123a36d44884241924e3b8c76b41738c762fd209fce89059e0b2474e813f06720cec120838312461f3c45384e102e61b246d981470d0236740b28d8505da0bbc130817b0bd202a4428417385920b3c744833906760e0c0b987d10f9e248c4798e9d12563bbc6d881470cf61b2c092812302ca361417682ef124a13e427f86290102007432888cd1ae207ec18585bf032a339c1538c3e8ca3029c77b4173924623cc32886c70d9605cc0a381651dee249405480a7122e179c76188cc8ca319244948e851cc90e0e74e8639098a37940828e411a2a195474987970ece23d436486c70cde138c47b86490bfa2f7a120c0ff048218e42628e410caa05e40ba86c70c923994533424182f2270c530814702ca03fc77980a9014e28cc120815105f62a6c3638a9d06162d52120cbe917b20c2c1278241048e2a745f98bd517a21b241c1413f8ca20c64328831705920b3c328813f1daa05e44e14ed585920b3c3288ef9027f3a7418c8e93062e22a445384c1027d19461678e9d1d120cf477f8639098a04143288f03067a0b3c76a8efe9e0b156402d877b8dbe1dea781c33d05920b3c7448eff020a18e42628e9d0ca23be2780c6811b661af277cc1050c7205e40ba8ef89dff3bfc780830102f22a747118a9a9e033a741808eee9dff1a0435e8db3138605e44534efd87320f6a328ce41180619444a086489df705dc0bc88869df33a742628e409def05ec4284ef58c7213140828e409de705dc778c17911193bbe49487a912553bb62d086a69dd704145fa4ee983e20ba2773c67b05d93b960a482929dc703fc08289269dc318b41494d17824a345a3bec40107320d9c3be4edf862e3b7617f833c9db7051c76cc0a702c93b5e324893b0c76))) (q (ReplayFast.packedGroup 6 0x1f5e0e081c518391c9e12e81b28b9318e42e446c19cfa15a2358c223182118f600182d08c33025c16845c99bca04143ab8727055915965b68c45043a308a2b0cc2516de087462345399d2a19b229ac16d131d106e0e38c06881b0054089440b82f222ea202cd9102250ec61d88b6303fe2e3a1dac16f12d90ec6104820318310e5e5bf8c69042a303a1a4c5271a5907be264809102a905162a181ee822b14e433140af8d5a3a4c74f40a181421014206890e81432154201884c812f000c16782c901422f7c60188e711b2227c2408655012e0ce419d8123015e1b2c36488e911d612fc339811507da0d243188d570cd21f5c3cb85b71b021a1c2c4814705da18642b08e5c822b300c1678097015e1b2447586cb11d219cc05084bf17be227c16488d911ce195424087c90f8e051408a43498f921f1c1f6834911ba365446d840b07ee211c46f82b701520194075434987da1f243e383f107fe101446f88db108e0da42448e25056d02be04b833b06720b3c6018bdf113e0b243e487c70006239405786cd099e048c0a3867b05da0bbc6d881651aae020423281251b2e364401a801c815f025c19c8bdf059e300c44f8123059223644738655014212043e487c700061b1c47484bf072e159425184a5099a1d943b4816502c623746f58761012a11942378471024a100c6dd86c311b616dc77e88df015e0f7c712801c812f0b3c6018bdf113e18f44758e3917be0b3c601889f0c7a23ac19280a10d8223a425f88e70592236432a84810f921f1c001839711ca17242b0834909c61d943b48deb0ec219a431880970a4a36846c840978c2e187c2db85d30baa237c463809711ba107c20d88471cea236a04bcefd0732025c1eb884706ce108446d43498a6a0d221cbc4bf090215943b387690e821d843348dbb0c62236c2448d951b2223741a384030b160ec41da83970732237c6cd808d108d18f61678c0311ce028436088e90592236432a848117be227c339863d0eca1da46c487610d5e1ac433685b7060e0c2c4638ce911ca38bc6dd85f30bea17bc46f88db195632d420880b51a2216c2674cc03059e0b2446c88e70caa028436088e90ce618f43b28d890d6212043b487610cda152c18386af0b6e1d9c6c084bf1d9118f660182cf0d8223a433980a1097e239c16488d90caa12045ef889f0f921f1c2b284e311ca0fb418b833d05ea33a435881458616231c0a2863c99d31edc3dc8d810ec21a3433685890a96187a2b2c56509c51b061678c0317be19c444f45c98b921afc360865d1b3d17262e485cd1b96367c7654ce7897a138a642c325056d30fe25e840309c5300e0bc80a09803187c1ef861697f706240c381e697f300cc2274bf3894a3a0c2264a49932619544c24a13806600dc22447d189ea002c282810d0c8e365a0dcc1b90cba150c36143498692237229ac7c70f921f4446f83f707fa236c42383510a691f4620987d0941f284c2c6858b141d284e524858f14252f7e0b780a08927124c1eb4497892e0f5a5edc62917af148c3234a3f9b2228fc6cb4b559aae2c82595c6470a521122590cd971b2203dc51fc035021926b625184a505dd1f5e33987098cd2373c35746d39bfa3972213c429084e0f662448708866b16bc27b85668143294c1648a3d0caa0b3c4718487103a206c19a8177110a01940b5898f028a28b40508a4701ca03b404a80a907da107c20e8a4b14a229041b385c10a9a1b4c1ee40a18006206c40e8335059e238c0508177110a05ac4c78145145a01945298487059228f407280ed012a02a41ec8a4b091210841aa8399147e1d1c3a487610f761f5c192878d19fa152c31887db1b2212940b14145864205121ecca41074e046432a848707da26b4525842309ae0d9c1cc80e5012a0f643a3845b092a2c8452b86c9064a0cf2590c30b0d6926b605480e4866b0b3c4718177110a0cd44d646b58b8a0d9c1cc8d670d6928fe1f683db07b217041b38a51084229024d6c2cf11c6207440d816b131e0ade09182b6866b0c5c19a4941965604b45e948e185de38f4174472b8a36079a15bcddf0729028619b82cf11c605ac4c7812302ee221419d82c9147a04645298655103a206c00188e1028a28b45908b55012a0284054809d147e292c00e806501da0fb40a3816308ca11c44a08a570b8a1cac15b81a3135a04b45ed823f17ad250671c8ecb128211246cb867d06b6191a5aac0e500ca0e5251fc09d147d0e56091816702ca04941ca414582463b3c053812502ca03940a28065003923860918885021a001c01680e5014e28b44708a3f16430c2c7808a56947f02a452580a705fe28b40fd8f010b06295c493c5c519d123867808edf14ae284418587b3976632141018ca68dab372c3604377813e028c00e405f80ca017c00e433582d6263a001c0030daa0ddc5298a4d059228f419a87b314a91f462e9839d0c3a0f8c2ad856108da39ba3e7cd9f0bb31af42ec86be8dab05e41bb46cf80e203aa1bbc3350c92000c16782c911ce238c47088d911d23a7425d86550c6a19a43cb879f1a2a1db421d84e302de227c2b288e506ee1b2451f4377868e32dc07088470a6a236c1ba83771da233ca2b2cdb7080610341fd88db11ba1b3c423433580060b3c19a88e3087a0b3c001833511ce238c2b288e505923a743388339067605ec423874b0cf6) (q (ReplayFast.packedGroup 6 0x62c1184f73861e0c3451746758d8e19d27b8c5ed0a9e279a7b7c0f705d9375623d8dd49edb149c0cf4f6b8afa16aa7b4c51d1cc215a27b3c4f70b553d9627784ff0c8d1e8e7ad8bd6863f0c7c3d14f638caa194c4fb427f910a09fc4f44f6188be12da7afc6291e6d3d762918525089d3d6e27884ff0b553d661cc83f10b8a114c3594ce787e2339a7abc527034139de3648e769eab07cc1774f538b220be43444f518a56067a7a7c58904753d3629186449e97320463a8213182d3d261b683ea8ceb19d4353439b8c6e0e6a7a3c5d701560f9a7a2c6c906793d0e0f8826c9e830c646854dc99b4e372279fc7a71b12360a79ec6c91add3cee18c8e309e73164404783b291770ce445d4f378a56191a79ac2e9057209b2527c6350c6e293a2f4c4ef0bd13cce35484478912111a798c5c11df93cbe0028007016d1816302866c9cb3124472c4f2d8c6e162c3444f2b868610c42394e11891604247084f2986da108a5cdcb9b08722d42793cf27043a080c6434f27995208446374f25823a03ea350c3491a5a14ac3504f17969a2c0c0e18b5099333264650843917b101561b580549e2b01bc78b8f148cdf0e4c1c6851f06c5199e33384550cdd277e32987f38b7a1acc4ef8efc8fe31fc43f9801c9007200c402801c80c30484030813a9c2f105c70b4f238cbe19641494f218b1616444b54eb783123ada692c1c51a4936e623f8db88f5712043d54a73840629ca461ca6b118529b61fd8a6c8f0b195c3c244839d3a120a743c2ff1d0d3c7e243878c97bf14dc5ef47278a861c9a1e6c25d0799376e31584ff09f2179431686c29ae712246b94d4f8cba19646cf831d0d7d10ee2178d4e87c318d46ed843a87af0fdc1b383d6810712dc04183e09e3b051c270867b09a212da78dc3eb08453c5e27d84f30ada30242b447538c761d4c21f4c518682140c279848b0c8e364259ac5e307d51a3e25a86a6817f0d141a18f0d1e262cd40378f170d8e1b2c628816f106220d4413883d027a121432982cb1042046c3c6830d0f2a02fc6c4815b0d6602542db85bd0d1d3c5e7868f13166a01b478b84f309f601bc2b6800d0a0610c41a18013033e0c0419e82cb027204cc0db81c108e60c643314b359e1a0b3c59a4f19897a300a628c16f11d323a44184b359e263c3400684fb09e6004c78b8b35033e30242b68735059606da604c42118a12cd678b8f0d001a13ec27980130ad20b2c0db8b27833e1cd620d8b350e6a30240e48b269e2f05bc4064f1586820d0c24683909e2705bc0b687c29e1b05bc7864f11831e1ac411082069e1f0b8425b4e738cf61a9a628c341068601bc246838c983f10641a283431ce52cd620d8b35183e06fc6284f0d82d61f52785c31506791a3e1f5882c8d131a24248868e9bbf02042c18dde90bf05bc42f4f099e12226c0bc89689e1305bc0b588be9e0f17442e585089e0727342de89be9e0321ac0bd89cc9dff001400380c0956b05ec41f4a81831a062c1784267807e2a020c0c18104cd2ac65588ab49df313dc0fd4ef780aa007277ac2bf15c714f40d94ac595aa2b04562821315752b565718ad104322b52571c215043e2b8a777c80d10163742771c52103c600bc0ce404783ba011a56bc4f70b5d0a161018284956f12a425387be95632ac455b81c915ad2ac60e58ab095cb14f45724edb93a23b660b5893095cb183c6a64ab595a22ad40e68ae49daf14f40db45b58a2a16d2023c53d008e06da0c1c57503052ac60e78ab095b7150c0d94acb809a06c2559cab315b62ad40df8ad095672acc0de81c315612ace55981c915953b562b985929da3011c0da4add808e06c20e0c1c11da22b2c0e58adc9da307140de8ad683832b4457281c115b53b26062803b00b13b0e0f882309d6f06d400985089d2b00f474a4e9f8aee060a2acc5f50a5e156274cc4ef0ad13a5629981a69d1315dc122807d1bb91cce02d86dd0e3d1c462ac87330e213a0e5038e7582de255a732c16b1cc939be4a88179113139960b788b69c9301f41218ddd9bba0a02723c08104b607ea71ec02302fd0a1603d82849bc7009c0bf42858aee09141428ddd9bba060a692c03f1a49377e13081fa9a4b14c4540c249050a34940d34a7380f608fc0c14a6f86423b62461ca7314de0fdc54042c582f2230a07cc0f9058a0a4a535c40314d529b61f983f914d929ae1fd840914d529ce1f883ff14e536d62bc85aa9b6711fc1fb84e29b3711fc25f84e28f7701340dc474987f616f422986af08aa1164271876b07ad114e3dd87bd0e921db41eb845309c5361e2458063021604ea6b3cb911836088c64e4d318afa149c11585ae99d3153c2a689f8964708ac1a44b1982f222c258bc1791155010658b8041139d2c5e0b7817911591c26329870893d709dc0d28c508a53149429486a293cf27ac2a689e68837106c0e581c5039e2c5a20dc41b039a0704591441b88362c62623cc25043e2e72622cc23043e2e6a61ec52b0c9530466088c331752085464d4c1198222e5c1098b689823087c10c8c1e981f28540bc88bc913b25ec0bc889c8d63303c3588b8104162d92358c2110d61303e5d58c35041231f2103c207041a087c60a42079712081c5b54c038902100c74b4bdf8c0e3532474c8350a9a209a45dc8bb11d230f410d8c2c91d3084c10b8cc6917730746528221192d) (ReplayFast.packedGroup 6 0x3af41b1436b80de13f416780ed082e03946fa82ff1b7e0b2c7e6848d01ee064c27884f90ad23a841c8836b0226001c0198ec30181389e1f98e2693bf0fcc4ef4eeb8c763baa75ec0071d8638460378dbf1fa520660408fee8fe705bc4a347e382de254a3b9c06f091a11bc3ed8faf0ad113f63b984fd00de1fcc1678dbf0fc61fb60b787ec8fc70bfc3f1480b82de1fc23f1c5050316061c0c484f5031a08cc2d0864702de1f8c39a860f19851dce27e8def012a1fcc167880b0596207c3b98dbf0ff51dce0c5818d027a046c17f82e906320c1c18a883b02b6206475e877289fb01bc3f982cf1c22061c0c484fd09ea202c2b487349c2336fc3f98187031213f427a806f059e15a439a816f0fc51fce3f982cf1e2935ce3298f189a9b13242658a888a73120429c49f78c6e19547d049f585f627ba4f0c27d036614f455847f380de38447e6848d1bea03943f982cf13c20bfc7f780811aa627c411d857d0b560d4c7b38d4d072127c6694819f0a420e424f7c6371f912786037848d06aa361c085844d1ed21f6a4a6c6371f411fce03780ed082e0fb40728df51c223f342468d73099e00e41bb8305012a384421782cf0596067c11d8231010236fc3b8801d024201347be89e10fe61d344a1c16f14091fce7b1894312a228244fd8a0313fe0c343f9494382de250c4a5895912a6253418587f293c33dc44fa89ef13e227844a38f7913ed3df65598f7d0e693dc6532816f134505a619881471c62342c2388ddf02d139c623d84811499313e13b8c4e8ccb12042a68db71aee19920a0c7ad0ec2050261ac1871f56067a521c02f0a42067a4f3c09713d11ce67b889e70aa6290a062c03b0042031402d470b8a1e06041a587390e1508861108c348373020c738412583721eec092816892b7282c0b7895a965737ac6c48ffa87cf122c2668b2b1b310f8e2be857b05dd0db61f183e706da02da6b3c1cb1bc500fe01f8249034d08861108d67042608545d54d6784422e6410f8d66844308841118217172130d661a8fed16c208946b34fed84363fb261acc2116d6086461a413f860604fa07ac0f50219193621784330c993ff632a8de09ff70f741ed84591c513fe60048005052613e40db4ff784563d5a7fac10505ee2d4a7f9c58703f53cc66a38dd89c9b02cc7a44d9f9b3e0cca3e8c3f31e61050e18081428b730c8c2dc465b8cb63932030c48d00c1006600c87d09ddf01b477746b587de1ad26c2cfcf1b09185630a860f078d0cbe1978e5a9fe314ac3264fef846e3db41184fed843a2d927f5c63b1f613fa67538f7f0d510d5e752835703413f9e1a2834107951a36339868c828719ec0a14435886a10cc149408983ee02227a4c39d1e9116e636485b89fcb16343464fe38a7e198a1d9c591076539e62188e789fc3083463a4fdf87960f1c1ce84288d77184c35d4fdd815610541ce83e69fb716a4354473d8c723702375c6eb0e79376626e8dd89fb30d642244f59873a213a3bbc7390eed390e35386a50b36192a71dc6391c75310e0c88c429c77379468a87970ccd38ae1bb80e4848318e423d824083df0bdc0f74e278b7a390c3cc4dd3897a3d6225dc481097618e46e9478d9a8e389c00e45638a9e1e320d6c3270359002e0058019021915760388fcc871f134420e80711b2a0d44320838f0aba38ac2b1477d88021df42de839906ce1d1c71d849508b53f5e6cb844f091234726a7cd4f0d793ba61818ee88c9f11243278d969a230c9c6884df18ca637c21e4c4d10b520f227eac03303313f4e07280ed082e030201cc48d021600e274ac1c31d293f462fa86b29f9f06340c582e89f9b10740764dd38a9e374c3334fcb8b4608ea052c0a51a8d3f2678f87971b023cb2137c26f1f8f01340db4de182360c246f04fc58a4a148c6c84fc38c6e37027e0c4870caa1ba27dfc05701d91e1e20a87869f7b13dc2d64fbb8236056a7dcc7610cc93ede03680ec9f6b0be42c68cda9f670d641e24fb185f23ea23a9c4c30ea53ebe210838c9c9f12147274fad883e03b2058c0b107891b8e20f83c68127024c37185929f5713cc00e435786ae113a1e4c39d082a0f220a0c47b02813ea62c6868880730d543ba8a13007134fe1f78d3e8667363c1994dd5898637527d3c5530ccd3e96242854d06ce10b43744f999f321eb20f2c1e501d93e8e32484b1094639741ab852307853e8625f8e9789023a5a6b0c4491ac2365a7cfc4210c3d3ad60908f768cbf3e7475a8a548657197c1958e5a8cdf195408b436986d2105c3374f9d9d6a18e454d4f9b8bae0f9a7ccc7611e3f153c3334aa18b0e0e9252dc54d1e3d293e5508a4f14b5354e1a18d528667197c19986c28ea7040c3a94f9783fe30ea7cac51b0acd1b6e0c0803d0db53e4e31a868a9c1b19743614d0d882e343237ec3f30132056c37e8f308e8b122470645ff8cce1d142ff4f9181da0f7c0724e6189da39827c7c4f30a06191a550ca4f0c722a827c6c4f309f615a27b3c4ed1ecd3cae27d85030cc63caa7c5ce9b0acd2cd627d83430a020d1459a4f8981ca02ac2114e4188f639027c3c043016d3e1613d8cb08d77182c35d4f838066067a7c0c3870add3dfe0198f569efb3a6c6a64f7b8c4a191c276866284fb06c40d980510a8d023e2c7827d011e2e627bcc30f13bd3dde1b5843a9d8313c47604f75830e)))) (q (q (ReplayFast.packedGroup 6 0x5dc6af47f99aba21023f8c4f11c0d0fde18b80a90fb102fe1fb80bf07161fc43fc816f107220f440e84cb0ce618dc17d868b0f4e36246c182cb10411fe61fb816f103a0fdc0b787f90d9202fc41c8f130fe20e2c31b82fb1f1e13ec27982cf06763c542b488e919ad1fe605f83f702de20e478987f1071613ec27982cf1f1e207478a880d0c6e15b4413855319e51fc678683f68fd720bc41c40bf817e0fda3a3c7470f72125a1fbc3f70f8b36fc3e247cd8caa04643ac47c5865218f46d884650f820d04006801b021a3e3c22647c1899e1fe21fec3fd1b3912f671a83fd88e236f21fbc7eb100e0fdc3b8880487ef1f343fe84bd0f8a0fdc00d800d0026005c40087f10716120425f84e30ed21d847e187ee87ef0ff41fb87c118121fd23f5c7cd0ffa12f4400838b0036003400980170fe219543f5880509021ea43f747eb8036003400980170fe21b2c0a187f71ba63c2c3f5480185961f163e281790ff91f962608538897b1ff43ee838b0f9a1ff43ff83fb0902130427187690ec20b2c3ff87fd0902003400d801700261fc42b182cf0fc911661498dd688ab01bc1c84453897a0e6422984590d5e1d9422a84e28e9312f41cc86730e911f760bc87c487170e2c400883502f236fc3ee4f8d8b5204fa1c5c16f10690e0e0a3838280e712341a0834307160e340398f8c905f18d44174d3f899e0d04006801b021a112261fc17b10a120a6001856c901320242a6855310212026414854f10111dae61f876b1a7d3c4608c8fc09cf33204651820519b906de20f81b698a313346284c1d817e1ff2609cf130ffa05ec3e042079e22081a416d00d183a304c1018b669017003400d80170026202a3fcc67b09c2051c73c47cd905a05bc0bc87f91b7e1f3280ac3290c79290e0f18a42a02712b42538472a023127424f8e9aa01f019c076500da01a08541048c6ca01b2e4c0ff8b82a01715f4723468f894a1a3a804c4cf1b21401e18082ff0b611a1e0ef8f50828305043435005890a1ea2746ce8d03f63b5e27f82929c3b36fc15782d096af05440a78b5696d32da40a88c329ba70c2c6e9449786ce0fe42de84971c3928a607f84c51d8925be08284c51dad0b1651482c51b7e25bc0b78a28a00711ec31a866ea00318dc08b46b58cae0c2c35a4fff94263a927fdc16d10f93b46314819286370c6c7684fed84ca2b6a785c3011e153f960b3816508e212d47654b0b83662b2c0d884fb000a0e5250bc16d10a11dde27c856c8d8b2c2c5b381c9172517ce1a48d2f0d4515562aa83f70d89155650d83f1142d0db628783750be60d2c3bb8554869f0db405e41078872145407781070b220d3a7e9c48b1b213f460e387118a620de401285150e1606042c787109f9313345fc4fbd80620d7a426c08b012221327d7c69d1eca16ca7d5c4ff0b653e862d08b749efb1dfc2264bf9806e2fe2776c6cb060a3bb27bcc17711c53ce603680e49d730e6479c4e299b4e379a704c6350ca63822531c4cb05fa3ae21ebcdb30b8a1d946f58d891c520f5a4d0c4d10b522dd247bc9a114c623da7b8c0a7056e1dd407241b59b7a0cc43408471036a0592531c17914c53da626784b69ecf0ba41778f558292355a4d0cdbf14c605bc4d04ef187be179a37dc52b1f0513a60a3868106620bba12acd2b0e2a1bec27482549c1b06cc56d8e0c878713341a883c29daf194c762462d886a064c31684b684bf02b412f8122809b013412d81b09d8b18e47204e999b123f42065c0cb1d313af60c6818b05e53a8606589929d333a644ca40cb8196276431d89c6819718dc31c89c8818f032c0638b089d3318d44c64c0d824201225a3c21118192c4e2768fbc955f2c4c0698b46953f18d431b898c949f293c5578a590c762a7a6f1c16d110132f613e8c5e98c725ec0b588ce98570c4c0c94c29803a351c7aa436f80ba01bc099836e97cb076c76b47998a2e088c6f144599bd636243cc84590d5d2236329866490a32144446486789960bf47f2485190ce21425f1c1f30039219e6df886697a314dc74c85e290a33bc44284af795ee09f4631486782de219a5e4c3370676329a361c147065a343a0dac0830d85014e02981b496eb19ec18186a6969b1dd4327473f867e1cfa5a5c31503f5255612d853d1a65250e0fe85ae836f168c1e340519a9206dc0288472854f0e143ad42a5854a1ac40a6814f16ea06f45c842a5854a2d2c0a88bca854b0a940a88bd9037a2f42152cb51037a2d32150c2a505420a9c151829517c91ac60a6814f16c90a9635882a518720a7c61342a5852e0a9461446b197922f2c14c8bcc854f0a845f1829d17e90a8615382a1053632f2103c6b1040e08941078b5e917317c476a475b8a3e15b2375c3211d891aae50286ab02f222e2355c9431b7e255231fc3250c6500e6037848d099a0d441ec841d00720e34084875b1aa5041e07784390c46041c355863e869f041c375834e837f06fc0e48c5697cf3a845f38bcf052e30aa5f3c2a1052a2f9a750cc3b17ee0a6c65f4e11967e0de46684cf58a3a191a27ec5f50bf233d21b5c06f09fa0b3c6df82ff06d60cf418a80e5103201847e94819800e20623b9c7351d361b021b5c36b05fe13f419c82e903e607c47088061800a0044089806086d70bfc16782cb09fa01bc7e6848d06d6018409d811d052613c427c87731a52) (q (ReplayFast.packedGroup 6 0x118623084630a913e5e3cd86cb0d463dfc7cb50518cf60bc27cbc55b1dc740dc00143e5868a0f922adc6cb0be507962ad8ee303c93d2e7a58c8104322e327a5c20304022eba771cee301d907960438dc31d62303c2ad81e48b8f026c373872089cf139c2e34dab9e9636ac7cb8ca29b5736ac1008c24a09f303c826c0031e0f133c7394c0f981e3c222adc611083202fc0438dc3041e156c0f082d08ab71b2c31e8e7d099e1a9c16888130ab5021e0438dc30d9639cc267863c810f0c040434c7d9b8e07ea043c6cb067a3c1c2cf85951696020404380e90842413c00184cf18fa1a4c826504f9696003c003808100ee03925c9cba51726084c5b3504d800e021470c840f0c9d39ce1808e729e0f16843658b75099e370c31e4ea98d0e3d4477f80e49bfb05ac4e14a1d8c3614dc30f4a19899e19dc32086a48aab15545108a1d07fe28621f2c34307ca02fa623cdfd188e084c10c8b6e9bfb2ebc61d8215194531f670c8015000e133c51f903709120d7a409c18d1026002c5f34b8b8bae02fc7834b81861e24ca5bbca33061e2a722e7c4190b9d2c367548b0d175a080c63f4b0d843208045c5455b8ab637f2582cb05038a070c5864b05960a073c5bb4b6b96122dcc0e38b96841f083c5c08c7d04062daa63ecb8118fa08645c44b81843608741028b80a09722dc0b589509b870c4c6e14f69885e3da26e1c6cb1b8541264539047938605ac49148a782f205bc4535045833200bc0724b1982de2c621f2c41907c91bde0b589d283df04146f286f703dd410e4a2816f13d100460088005022541060bb8894872b02b41ca503f891640e281ec4171bd940ee4c6816f14993026604899696bf26240b78a46968f2d7c5a35039899e1e6c7ff9008a06f133c22741d5805e07540cc4c8b843a31a2639cc73171608746455035a06a080c1088bdca06b2d441028b58a0673ffc6c84d5b83fe08545c64c21984a31d41048b9c96c315e43038d5a968f30845b08223168d2d865b0820b16f9060e03d81830f311036003840c982f2dbc6128203182d40c6016810c8db3148436c502f805e0662816c561042e08545df4ebf9c3203d475f502b8caa199232ec3190ad21c3432e8e5a8bb7176c32e832ea053051c177502799d2280a6a0c4f91a813b861748ee105dd408e33d8fdb89a23f6a42ed02310b94096278819e90e721cc0b6894490bb21740bd8950a04705b40b78874a043041421f501f8fe627ca72fc4cd1cbd17362468e0e854f1b2430d861f0b9a0a9a800c58b200137ee05480e88e130e746fd449189221c22610cb5f184231c41048b9888ab11b4231845488cf07ec6c3814b096d06e623381b89cd70cc47354ed584c2010c1ef80e3203d17be2f78ed486971454014834a9c4317bc710501f810202ea80ec511039a05fa80dc6dd01ad2b5e2768ad6a033137c26e85e68db7008436d451f899a37621bec51f06fa159a80bc4d107891f3e05f85e50f9e1782117c527045e1b62241c4751ac211f62418e9d08ee11f449746d5921a24b44f788b68cff096c072467d8cfa19fc6c786d49fb305ac3e9475388fa1d4a155c63705553f067ec8fc09fcb3f94454500f82f205ac4e64e1d8c6e0102607ce1d181d40360c4818b04d90c7633e867f063a1b52719c0051c653fce0b58fe582de05b44294fd982d605bc4714fc1913e05e44c74f8f82ee21a27bec17b10d93de60b688849ec305ec4314f3586ea2fba70cc0071c313cce6a28ffc9e2b33ac19d8cca9e2704ac30c4f0b9f8a3c2a787c17b10dd3c2e30b8e9f8a3e14746c84e9582de22ba734c17b10b135662458d608e57149c3954c9d9a52112259dcc59192e06f40e281c3185a33145218b3a98d704447344c158d3a37a2133c0c904cd164e2f88573075e164a5c8c1c5007d060e6ac8182857f15e429186950b59098e15f826315951c2e1228e9e807f14c401f464d84963a52255c3790e15117601d80cd00b50d7634e864c816312ac217849f01620d72207c45d1ec10bae1a582eb081d2dae1008baa841f2dac60a8b7d041e2e4260ac225042231aa5b5cb9918e2083464e4b5f96be085410e820318292d7e5af8b6b03fe2e225afc205042e2d7a77acd1d0df63642326c5230c993b2627684ef0bc533ce6338cf3038e2d1275cc51d0c950b8e1718f0e81af008406b805a97372e6c5ca4e6b828e39aa1a6c37906991c2e012870a87c3130c1f044c780423b221fac4c707e9391e20e900e9c0f0c947f24dc78d963c2a6b3c2151acd1e4611587909b3b076c77a4cf58c4a33d26a6c4c11a992cd659a80be8d0f00bc3434aa1810e2a826c3c0871fe5307e60f80be89ef096c69984f71c8d357e2678f328efb13643be473d864e3cd21f0c47b07c10d5e26683568767131c1d94661890e371a18dc47b0e7906b633081ac83bb00cc08640478a7a077418d8046823f047c6c382b6981305bc52b465b8d06196a38bc1e11ea115de6978f7c83db15dc122871703d920060bb8c0882fb05f44478177125905f60be817b10a905f60be88009abb28e40bc88d4981305e444948e991d222140bc884691d305ec7bc4841899a3f62417c4e1096e11a40b148278afa3592203c0a110a624b4203890c9043062c003801701020e52406c17702f2222a402c5171c7920060bc888e87eb0fd475c4069891a01a409d47f98ff2) (ReplayFast.packedGroup 6 0x1a3c079890a8d1f021c34784b1810e36fc25887490ee2021c54e8dbf13861b4c530830d023604f454b809f0c9e29340018a011532229c51986fd10a22a32453ca990ee22a7432b8dbf13860c3408d8301062a229c5118ee906d60a3453a82b31a8a393a453c27b05ee325a428c6571b7e270c186811b0f0a1ee43de87610dfe36ec0ad8a75012a01bc20b80ea8eef163c1624749813e193c0018a9715362a6452689f514011b4e16580868cc710647a344b190a205ec3bb41b9896212cc743408d8a9e1b4a043c1b9010e198c491809f0c9e412419488cd11e5021e0bc809f0c9e06e4453808710a202343658749062e1dc454e8925146624a4530830b176524a60dc8749114e021c04f864f10a202344928a330d960b240888a4d140203fc13a8be0924b214436586c31446000c4bc8b9c914f05e445349178cae374a453c1b90e92027c3278a971de61dc454e8317028e29bc3ec832907ee28cc54c809514c22a3418589de8e93229c6fe41b9813e193c2699049143a06e4491892911e61d2454f89248e9330fc18b814709c2193c3ec816307ee11a448b874912561a0404183fc837306e40bc8a9a8373412404f84d3142e06e40bc8a4d129e2a7250bca1d013e193c0bc84c9149a298454b82fb0b16285a54fc1b91256233632b8a9f119a374c48b817b07ee214254fc14714de30fa541c0ed0c2608ea0dcc6c9037128761949048936b12c425982ec8cf3128425886a4813f0e9c33c89b5013e050c347ca991536293417d84cb1b7e270c32f8649059629843478a3306123c5418c8a9d1e7e35d2347c3151cee3c541868a9c813f26d41d38679152e293404f8a990ee236fc4e1868f16ee28cc54e813d0ca63a043dc87bd0ec21bfc1658a610236056c6dd8095013229d46898a8c8d1f0c543b88a9d060236fc4e1868f14460bdc1658a61061a000c500827b192d027e1d3867915320e9c33c8a1d146626d45268a9b05f62a5c6df89c30cbe19241658a6106123c5404f831914461b3417f8ce0943b0e9c33c89b515320c545268a9b05f62a5c6df89c30cbe19241658a611e2a0c3454e8681013e288c17f81f11d0e000c174814914020a4c2a787f119ad027e7d887ad0ec23c7c04f44bd8d9212f24dad0151369285e54c8e9d0caa197c08b49b5874e19e4823497984f2280218ec31d1a9d259e2db8e1e929f388c54c490b942e270a409c99d1352393c4a7477782da270a04fc003140102261d0814b013e022235cc303204506de0db8d291f9519e633c864f05961ae2388c5b71e850fae1f580be8d7336fc388816f133a271c4e5877113921ddc73b89c50caa130454f86b88eef36fc4bc877113920c644ce89c70caa13044c68649153e0bec78a8777138a1ae633286b913511dde34083190d9232dc00182471c1a319a388cdbf02de26746df89c709021c444e487a920751c466df8143138a0c044e3871112f20c5434789670006253c4c6854f04f6064417b8e008e2312043c287b90ec2158c369c003129d1ae60bd8851083a37b2349c3fb16551a3e18085a920463ba40f88cf9046519e631e8329114d19de23781668ceb391c15b46638ee224aa328c0f3187d193e541816f136a36fc32741b98d02051c27083311c6a06e468545cd80de1732327c179121517ae11d82311f8a3daa2e7cfb90e8d167e55084b68b2b284c77a8f511fad156e0c5818d062a0ba229dc4191bf5129e33d8da505e3129417840f3894e156c30880f301d90ec665b8c4903922d12079c55b010e0c0416780f3094e166c2b6853b09f238141d886cb00c604d409981392022404c3278e428ab7371c0438301059e129c2d0855b11660d2416583a50e6a04d4152455b894e16840438301059e1b2c1a48c468a9315242ad8213042a2eb22adcc451941152661c8c2304322db229fc2cf0d5512b624581351699129e043830105961b2c19e86a30a92187c30b84190a7e129c24e849f099e17a4256836f01ca09a418c85ea895b1ae43128662894f021c3658301067a0b2c2a4861f083214fc30b86a70cea12b425386770cf217ac331826901ca0dbe09c836e8a7f1b2c35184ed0a7d152636583010d46021c16780f31cfa15b429fcf071d550ec604382cf01e61b2c20f8e510b3e28741d8440f89e21dda1d8c4d10ada1d6c28e865081e737d4043c0f3010e0c142d0823681e70c04079439787620e5a1d2cacb15ba039216fd03505be0e941028b0916e62e545cb8b6b0e210e965de829f17410b7e101821119260a7c65941e5843a2f4a01fc2490de600fa094c03d0a623c12079c1e5010e370c36585491d620b7c2ad8a190326103c04b88131c32330c32184411a7e04a434986d30a7e185c079854302bf017c0f341298d9615240438eb105be370c0f2855b1432064c207809715d2330c2208d3f0c86386440984cf085e394435385950b9e37dc1d28ebf096e0014004806503ce151c094815f067914fe34986d30c2e150429f9012881f370c2a480871d62303a16fc6cb0a92021c7588dc303ca3944347855b1026286426785950b360cf430c82d117ce371414982df002a002400d867b0c9e173c1d2840e8d1f021c2a48eb11b861b2c827455b8006303a2a4c6cb0a92021c6e18f971a461a3c82845499f2e14ac0d0802f001a156c0c381e50d961654076800303a6182c50c90390a12))) (q (q (ReplayFast.packedGroup 6 0xb4415981bb1b4e07b43dc86b288b70c3408d86530f0a0c143dc87bd116e1d8437f8dbb02b6240404a80990d9e105c48c442185fe285c31b830d061e29d447a88cf0f4e07c46c489670e790c1632b87850e5e378215ac78b1fdd068e1868a1680bf068c02f898f05530ca4789405f8346108409580ff0e2225a4182805f0552287426789cf090e0c1416489cf13a60c4c7d08da50c621e841468ee905690aa602f830513a61ff43fd80ff0d96273c4e684870ca60b2419c89510a9e19b43cb8723056a07c47748a010e7a0a3415c84ed0e1a0aa462d81bd19350ad64e789cd12a2153c4e9897b04ee16fc64f8bd11935017e18289d30ffa1fec07f812b133e195c33d805f15ea28745788bf71432133c7198ead03263bb45ba8da5139e32fc4e68d010c621104651854719fa3a6c62f879519b20ac474c405f93a6267c33d865702320c143fe87fb01fe04ac36589cf139a121c15a8087099e0ce4168817710d2116c0f88e871f1a229c0a58149136e190402f8a3f091226ac3be89bf0156039222dc487139a274c32b811909b225ec18587850b7e2bac3dc8cc90ec21bbc22d85e714b619b471f83651356152c02b87448e230ca40d1842102560c5c33d8301028e0bb431e84cf0d051ad633d8317028e0bb4341cdb102e6119470a8a3e87870e741e1462d8b7a0232210c1a30842263c52b8a1106520c5c51e82ff012e27a40a385a314de24ac516862b86162cea2d1c12b11d110860d1842108af27444e98e23139d1086095817708420b144498aad08ae124e3668ede88af20dc41c82ff062e382c1fb83291dbe0adc51c8a9314ce0b442e2830b032a3324304823a884305dc21086cd0926388c76f8a26884304ac24986731c461d4c5138833106a22440438457150e168c53c842109120c5c6d88329056e11bc71282d08b47382c1fb8329146e2a4435a8a6488af20d441984568927132c0958a2b107620f45558895090e18dc19482d105fe0c5c19482b702ea06547a7811688af3eb42d1841f1c5a0c5c15b42b58ca628a20d1c1a3056a36fc4b489d30596273c32983050ffa263c3fd899f0c06021c33d848b099e3bb44e6845712f6120e0f883151dd2343c55b88a709e218ac32086b91b2e4024085890b0f1d115e4e7830b0f0a1ee43b08da709260c9e167895086230b3c4f442b5834622a445f8933125e194c4718a61062e19ec182814705da133c6d8812702e611945aa41a3834622fc6df896884af0f6403a41a39466068c12b82cb1151095e51981a305fe36fc49988e31262095c49741a383e20c5417f82e9051a0c444c789d113a6267c4e786570c6e1ea453a84570f4e1ca46c482b51c3e068c388431183e20c5417f82e9135a2adc0dc81471b7e0cb431689331262238c497868309061ea212bc6530ce60c9c0f882e905220abc11e8a170c6e0c4453a87310f4e347c6c486af04ae31fc54bcbd7046d2a3631d8a75899635d2530c603010d28ce51982cb065222a2519ca331b7e263c4e889d312f6267c265830b1c961edc6c08d750c6e273a519c93311ea24c447188cf0cae132c1858b1d0f6e36046ba8637125d285e31b8a169447290c59f4a1d98d6021a50bc4cb1af5284e1118cb494030c9c18181f11dd20a44680823693bf194c7408dcf0ac5272e21c8086939328247fe8a68938f122c13e49c58aa637c21f2c0bf01520f9459a41078a9e38ea015c02b020d1e1e045878693870d7c11d49a9885e3ddc7948472933b3a7c2b446938b7a1a4a24bc3f90a9a125a3c4c7f102291b4e23d86350da5180e26281051d89125e2de86030f1237ac6c484968f431e84736445387e2114a065c0cb1d4117be28685ee8307082c0c1434d8a1e0d322bbcfd50aed263623d8e088cfb0d0c33e43318d020cc2413c02320390d2e1d7834a857f182415f422d845a209a4bcc5111acd21062458840929f2be457b478d9f9e1e323e6c4c320051dae24387cc88ff11fc3b5492b83122c2a494c5231f5d097e0c5825e8207040c76249258a5e3882491cbef029a2ea2485ceb51a8d23ce3148d589027182411941ab8292351c1bb81ab04e11e2e50982308baf17e466c41b5828e06d2250c0a710263dc21d1c0ab08323e6c2eb83a30942344478585b30c3519f627985030f15176633e85d884df07c413748cd9ba238aa420c10b1081229e1748ee505dd222e1aa844c90a323dc51a81a514050d4e1a9844c902706240c5826a8f7f02fc1bb479389ae395209fc5a1027d1e2e5c583451cf602fa3c3c09111151d262688d9280a711cc2a38052865b051c19687be8da7380c21f466f86063b1a328c63b155109be1378f4280d701ac0f3464f9e96328a198c331028e0bca1b6c52f06d9132627c84c88c03177c05f8d8e899313fc2f244b181521e1a041c4d30105124e0d28de70ac50f6e05a8d12813f18043c4878b1bd636043c983da811b135c32a854d07f236ec1b387951e2237ac24940878962023432884b1187e021c6df87490da612c44e389c9011a027c3278df513520ffc6cd87690ec2000c409408d8962021c6df866f0ee21d244e5809f138a193c26486d3133a271c32b84031b7e023429c4369891a01bc1b4466f8962021c6df809f0c9e13243698749138a27244c6899d0b160bec4e489c701961204337474982de12c2347c54b0b9912c60438dbf0962) (ReplayFast.packedGroup 6 0x17c045807f015a36fc07e8229010e0cdc07d84828a8f13c47d54483859e0cec241453f861a299c532900514b9120e5d98b6f061a06444f941a3903e20cc0d188368453131408282290cae180c1868aa9151a35e4725422994ce1b4c53240fb80fe022c0568dbf01fa017c048843b03fa10bc2668229057a120c7e7833d03fa133415e8c5110821b3420f8fad1d6203a4099805d026a1dbc0408d47057603ec1528eee89070c540fe8ad51d6211e66c382e288772a2452f81a3150d08a603f808b015a36fc07e805f03fa133415e833b066e08a41868a6714ca207c3d48039090a2972114cc41042a2f2207ec08b00fe27444e786370f5229d424287a7135636246fa903d1e06387a056c92f126223d450b830b061a233c70588a8811702b416582291ef208a407e80ad00fe017c0458301175e05b4443830d064f0ce45d2408b83fa022c3c38891110e134432986030602050c1868087057a0b3c43a843b03220c54616422980be11e43c381fd01fa02b403f8229131e273c3298603010e0c04267832688f302b423c8dbf10d111e605682ad00be01fc05680fd011613440fe8229139e194c301808706020c9e15e82cf12a206445b242299b7e02b207ec0ad00fe03f4114827982da224a114c16d1122221423c8a1681fb02b407e8dbf13a103f603f867300be03f43c380ad1b7e21a44c789b70b22298c3d78719059e25440c88279045103f6056807f064e22444428893142e03f423cc30d0596221a07ec0ad064e221407e8892864f02b41938dbf02da2742193c0ad02da03f4156cdbf131d03f603f805f1b7e273c3298603010e273c31b87a914ea12143d689ab0e4a0f6407e82ad03220c9a210c63714e90af6245879b1ffe3f4a056c85302da22a4056892f00fe194c15e83f5899e0d42056c8a9015a2434429807f00be24c43398a630f4e1ec46c4874307ea24640a383290dd623d4467830b1c9502b6429816d115201fc4978653015a0af615e8086815b24bc056893109a20d4618086b4815b01fc4718a170c6e29d43d887ad0eaa1d846f28087015a0ca447a40ad860e048c26688e30c6e1f4c3ea87a9061611d42428667119e36c43ec89010a9602b41a887750fb5029620a839d014a37621abc61304410c6e19d8baa859b0b3449b8591121d0b362c6858f122507be31d8e85127507b644f875d115d07461108eb11f8a1e0a03fc07f1266295c55581d1010e379468a879706360b320e8c05f03a207bc0b6889503fa122c81c8357151602441808a5716ca06440f6435783fa122c81c883b14ae00e4167835706762aac5538a7d0a9a28242b78c4286af2aac5538a7d0a9a28242b7819118650b361658a6883df03cc21041d19556295c09e805f03fa2ab4265863702da22540e880870c9204140f78de515161d5c6be86f90f5a05547f58689154e162411186e30f3615920e8ca5715562ab431b805f03a22a9c7d887ad0ec23c7c0f6c2cf1411074652b8aab155a18dc02f81d1151637d47a98a7d0f5a1d840f641d18916295c5558aad0c6e132c41d805f03fa00e42668841083e29f40e881ed0f2e1bd46c081550d1203f42c48d5908920d5c16784f90eb628240c8855318660cec30f41ed890a3e9c6e08a09059a29a20e8c41f0c6e3eb47db8057141206447d385530f2e1e746c087130d1208740e8407f93a636fc499405f80be05ac02f807f145622fc1658a270ca6284450a830d0c06285c04382c50916133c180816d10fa03cc51282cf1166153c18281ed1416267418a853d167501fe03f808700be0bfc23c82cb1266238c4b7892e88f3000c043863d0906294c5328aab140a0c340b6889106d629e423c875d155203cc551856f0aa207b2241c1750c06295c51e830d131a05b452a888501e60dac5288ce90ade07b222dc16d11210c460b68886857b180c47141ed998a0ce466c41b984ee326a03fc05f03da0b2c0dc816d06220af4267867b1dda01fc5328a3708372a8c182853e80ff0af47b984cf0cf63bb417f82cf00fe10ec443407f859e133c776848b085e0dac2b7807f06722bb4662827d19d2214462c407f899e122c217807f15ea3364256859504fa106c813443b82ae223c440830510b90c460dc82ff06220c540f8833d135a0ba416786cd05763b440c98fd309f234a4409826e862305b47b9843b14aa294c51e8885165a0dac3dc8a410ec2393c188443b9ee605b409e843b1552299451b88910236195c6c187b90f7a369c37f8de102b61aac04a8f3888773dcc3298a171126299c51c836b14f60b3c50384239bc235146ff42bd8cf60bfc18a81f10ab6108c28188a68577122c15d41b9859606e4267867b1dda2a9c555883d107605d42118a3b02da22541b58a7d1b761e5439482bc884719ec267848b05fe120a0dcc2cb037110860b688948373295c5558aad0c6e132c17f84db14d205d408d816d112a0dac53e84851b821e543cb87291b021a2c24a875906ce2a54210831503720cf433186cc884328ec15ec2cf13910aee4798d9683db0bfc02f813d0faa24cc47187d3125e3fcc0b68421126203cc49681ed06260b2445b854f08b6233c0f88ee9156e3e34500873d05760af448684ed0bba1c342a0891908760fcc2118cd288b70c3c13b8c9683db03cc496892f0ca60bfc47a811b061a116c467831503e23ba464b8c79051a)) (q (ReplayFast.packedGroup 6 0x12647c9400b81e201b400580890116017c0798a5101f6328a080cbf7029a2eba078c0f100db017c045800b00da022409580ff17ee044426781fd06ae3dfc623400b8112022c036812b00be002c0d68a570d96294415481ab149a044408080fb17b106ae0fe81ab1efe1a643658a5114a60cd456b80fd091229047ca854d18210cd60fe81ab1efe1a543658a5114a63654520854d1822025c2b741ab8d2a1a4434c86cb14a2294c40d881d03fa3d7481b8d970f36117c2318465091229042a68eb1182215bc19a842f0b2e0d641e0846705c20df429b81aa855304ac1548a4d022204045f88b53043a2f62154c4cf06ae294c24386cb14a20d441548a4686a3133c529865314a207f41ec8a410a9a08843cd90370e1218c42e78a4a855302442c78baa835b002c078c5a300d9002e154805f03fa03c4036808b01120e3c7bf86950d221b2c0958111099e002c70c8ac51d6215f46c68b4b1abe0d441ce8009001a00b401a8a3f08c611940768f890d2a1a44365812b0e920ee47b482e50c5e340c0d6816b0082267c4e689d3137e18b44d5439d821a03d47b7438f811201b40958111099e022c1ab805e864f0e7c5a589b48553017c036808b011203fc1938bd901fe021c154869517ea18e43658aa304f6000c502432783fa2f64193821d16a50aa61548bf081e301b407f8089011604ac02f838f0222021c5ec82a917e21a545fa863901e10e3e036808903d20d46267812b06a10d5e0fe82210cf63fa2193cbf10d2a40dc3cd8b53042a2f2a154c21d1fe903ee13d89e6811303ec0368089011604ac0c7ced31f8103ee036808b01123b4c0c7408980da02240958fc100da0aa4044c08b00da03fc044812b0222021c3248bf51dd63e7455440a78b1a164454240898112017c036808b02561b34053818f01f600b4019822986ae03b207dc1730219029e036816b0112017c04586cd01fe03ec4e880a7064e2a22053c41f014d03ee02f806d011603fc07d82291c462a1c193c09116a508a60fe8aab151618dc2c88bf517e23d946b140fb80da05ac044805f01161b3407f841f045203ec053cbd903fa2d4c0748203043a029c04e8bd51b1a2fc2114c41f17da0f644e9883b107a29f419c82b706b22fac30a8f34844f02445d5408b860201b41138087020213140458a5714aa1b4c5294227811601b4095822706523f02113c08b00da04ac7e0806d0256017c0b98db108ca295c52a8a3d11d219cc32b83f71c16292c51685c50d5e1edc6c08a7514c618c452384cd147d022e180808b0652063c036408b8602022a0f4c16b1f1d07460e18c0a811701b4045818f8dee03ee095816b008202b671189d0811701b402f81fd01fe04ac18b81470676022453781730fb2027404580ad17fa329c3d981dd1b1a40b2056ce911c463a3a045c06d00be29a45558aad01162a9c32a8487099618dc2c6811681130224036408b80da03fc02f8a6915562ab432a8487099618dc33081170f3e16443788a8b1c7e107c7df408982ee41044008e23112101fe5ad821d17c101b604488e3059602b404488e31b7e263c045807f00be28f403680f314a2063c07d89e8831f022416788e281f70c3413d8c970672328a056c08911c636fc18082cb00db01fc0448a550ce6263c09e808b11c6017c51e811b061a360c3db87b90f7a36043b086ff10ce298c0ad8a51148e025420f8def01d6290403690431c9e294a044c08b00fe017c0568089059601fc497865314c2022c02f807f015a022433d830103fa133c07d879b1fd240dc1648d2e81f7022c05680f3125a017c03f808906020b240d188b681130c040fe80fb1b7e02240c7903f010e04142e489cf14ca0c340e88a37062a2fa41678fd483a303cc20d4089860203cc044808712de0742044c30101e602240e8caa3059e28140d1c19104f6306a044c48b099e0c04079808901fb07f40e84089899e10bc180847901e619ec26782cf108210bc18081fd1f9e00e42b78c4704422b147588c110b2e1a5440484670896022408488cc81f723d4057892f0c06021c1fa88a9061a0c0407d890d01220c9c5d740fb815e24bc3018087099e10bc079892d0fa61f5433d82d1071e24046dd87610e8e246420a80a5073a3eca056c0ad059603ec056832900fe017c0fe892f126222a450b8421061e1e9c3d887af119e36243aa87191c3e37942db80870346243426680fd0f360b247ea8d2f089d068e048859105921cf445b81e90322089a07ec07f126224bc21087a71b12387c2db808b015a0ca44548a17061e233c09e8673099603ec26c805f1fba2464717892d083e0b243d488b708a2064424d83d1186103ee05682cb125e01fc498863714ea1ec43aa8de5010e1e9c50b808b015a0ca4454830f119e04f433984cb01f62434164833b0f521b5423a845107461e4c48c40fb8c6e29d43d38d891c3e16dc50b832911520c3c46787ad0ec23f7448c8e2f125a107c19d8df30ccd02b6045807f015a36fc07e8229010e03ec24181a3087614fc1678ba5061a299c53289f30f5227d424288f71bea297229fc339175d068e241807f011602b46df80fd034608a4043805f03fa133401c82bd0ab60b3c29f8c2d0322281c50b8a048ab71334217847983fa0c5419c8dab15ea11e2241c07f011602b46df80fd0452021c245805f03fa120c16785768907) (ReplayFast.packedGroup 6 0x9661b8837f08ba009466841ab8af22d8429b85670bca344c20b8db5110218cc0b781aa849f2f1c10b854b18be328c1248b3f019a008439581bb007a0b24127857901f614dc2b385e106e2344c1bf85af19a207f401287330501093e5e38c5f19460924066803d15de2bcc66f82710c9a0c8c3878d2b175e1b7c373871b00f2131c04d828902f216f41ea8a691e222aaa10bcc5f1946092459f80cd0376008466c81e7175e016436d8d31077a384202cc24919023d2c02c420b84c60cf20f1c22b201507662318f0a8087150c12e80428397150c7f682651a8506b6012834c8353230c53b8a8507de2a3a0c1c02f01d903262bc81870a4e1f3a049ca6b035901ee28880230f6901362be804c80b72b4c57082151585013633d8466808f2d4c5d3843917590086010805b03a6008402381e30042016c0238ca319ba337c2f88093019201ec5e3825b009a27941278313199901ee65185f104a201ea064c021008e016c65180c9178e096c4aa8d3319b213b40e78b3f005e067a064c05b19ba337c5d78ca3019234a4668417f82f22342064c51504a217c410e80c90b2634d4143409399ba328c66f85f10c2e186c4aa856d178e09445d780c9050e1c7c38e86d10ec6024c59f838f074e0e02049c3870305016e023802100b6024c11d82c90799024e11d8021008e30ec66e8ca3042e016c66f85f103b6185c12c8a0d049e09446668bc706261dba02dcc3b19ba328c10b80470042016c1a5407b84b2279202dcc3b1946072c0d48cd8808f337401080470bda016c65185f907a2336202dc0470bda320466e80211876082c65182330bf617e466a8cd903b622cc0e48f81167d011e010804703a6011c0dd8cdd1902008461d820b0a2e328c03d805b19bd01ee12282830e3e1c6c382871502fd016e0ec81bb167e016c1648145178d011e66e8c81008e328c73c82370aea1dfc4598cd10a2a2ebc03d85b5075e00a413a8092808f337464080211876082c6518233116607240e58b3f19b2011c19e42558c4a3cda11fc53d0d8107361d18c1b1662073464d41e986260f320f1c72703af0c4c19e41a9873e0cf20c1c1d706ad010e21d8d708043010c0dd8cdd18be328c0c18baf043a078c66c850d0bf206a45e3802103d1078e66e8ca3175e06ec0f18bc703c207a666e8ca3175e087461d823b0f32377c3818cdf0e3a17c4125828283c708740dd82491a7a1c7c38287990389060e6518c5f19ba010c0dd8c811cf208fc2ba8baf00f629cc0c18ddd0e2a30ec06a871b167e0a0c0f185d68043077c57a8af1167e0354010828b02521c7c1b88e1106f61b443768d1d19aa060426683b705c5016e6518cdd190239e42ba805a838b078461d41ab862e218203ac6f30c99016612a8cfa809314dc1ef85848087337462f8ca300b2012466c85f9038a06ac19a802f03d222cc5d7823706e601d45e38ed50086337c1b882a912490dce65181c5175e33742fc833519aa0eb44fe83c70a5a136219acca3038a0cd466e41ab9946071466e85f91022203c2868b3f0b2a07a445981ab19be2ebc11b80d50042160c6928129178e0dec708826119aa14b4133cef11b963cea0f4cca30ada3372024cc5f00b2012202dc0cd1c91012666e8ca3009215bc02d8b3f1f020e1466a8cd10bf60ea41e389fc80b715bc1b88cdd194615b402488b300b60fac66f81ab8be20ee202dc03d1946337461d82330046201438087071a561b7c326805b08ba337c06f8bc70a6e07a466a4049837a070c61d8b3f0a421a1c7c18bf719c215bc1c2838919a211344e54045808a012202cc5ed194633740d58cd90c3e185c29881c500b22ebc10e88b3046e3b541338bc6835309246938b9080b3328c0d58cd9038a3374286861f0bda2cfc2ca805901863e7c20f8d1d19a238442ad40598bda06ac66c861f1946071459f803d07da33742868aef15e62ebc06a8021043a21e443a81290516130424083730e3e138c36886dd0eca06a43b580588b2b337465183359876085c1a541ab994633740d58335167e3374651856d14860d2e11d88b2866b15b42f6803d0772337c3068cd501be0a2c38f8705100a30ec19a834b175d15b610e8bae835706ac6514565805e3d422adc025025114fe7928dd089b33e0c0a68bf6893734b40cc84ef1d15120e2518e3688f31ac45e5445182f605bc430442988523d24215443b9ade1c9a1a1c503068a18041a14421836206cc0078ef8883713343244077801e001c03b43f5899a3a7a1f5c5210e190f666b783cc84d309a419e43358a6e0cd21e5c03707950f460f085211a6d0d5e2908356877319341258d2684b3096419e43a387462c6c0e78c328747072c0e48b3c873f09646ce434386860faa1a5c3710e761b741a580d719a20dfc66a40cf8076033c04d407581923492021c04300e90b8e12382e2871f22e432685ef0a2a317c66c8cd10a7a075c1bf875a85c70b8c6664381875e33441bf8d1c86fb17f401f417f8e1600040bf40e3967e334470880250a1e11743bd855880eb038c03a43578a7a15b21a8c1fd104d0cd6290856c85530eb41d78cd5070233420f4c3df1cad06b65368a71080229fa0d5c1c5037a070c66c8a23187503ee191833c814f029c55287771511029e0538a250b16287a078c1e91fc901b627884ff0b59017e2628dd50eae35f437c87ad02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc2c6805901922482133cd5d0816235c465858d0d1a1a4c3d3409f91f622f447b88fd119223c42c682730b7e027a132ce8d1dc1098e68e89c284bb12946d6405980b21e1212ccadb15c6185a128c8c911e223bc2e28452828b0c84767814514dd010e19283fd008613a20f7c3a1064d06a621b81ee80570a7c0154093812606a2024c2610091076e32181da849f141c33e4129838e04a20dac4e10369092e5828b6a8493147441442458602129a121c1c70db5085e3188d5e81430fec20480a1109e0f6c425420b87e2246a0f4c30b13bd078e49c830b11a1076e1ad903683b3116c4e741618622267a06fc3ff01bd02a605484b108de05820e5c16f02f621c20e4d02d0ac2284c5ce41c59842356c60b41c382f205ec42d41ab99ce36cc48a8e47120d069e0bc893e830305bc58b417f97ba32a421c8cb2828b129423284a082073f643fd410182de03ee0bc8ab481cf05e474a40e38812153429c40df8b22024426584e30ece1d046c08e5914c5035e0b78f0e81ab05bc7be40d18912222a067c0a90cee12c2066c3f307320eca064c5c1013f0fec04f40c78baa0c8c80686c90baa16e419185bb0bb2128c0ec40c58406323204dc48906a501f62c58116807f046c01f407b9e5a1b5c77e4079890e194c0818639092101d603a80c7155d01d606e80d101b22c0202ccd790d19010e6ef87d8807f135c7d2403b82460e52011ce610bc9008616d859e80032cfc0108ca3004600040e48c3b0a4e3e0c08040018046000401d820b178d00ee011803f0bda328c0008b3f004203340218cdf04a20324144871f0e361c1436e86e5007633640718059187606ac413405984561dfa01dc03b0042184466a83d3013601e45d74043819a00ec2f680210c16181c66a8cd906f6033c36f872105120a2c126824303fa33340f48c808047328c59f80d50086337c0008023037600fc2f68ca3167e008402c8cd900fa01ea021c02301f60002011c1bb007e17b46518001167e2f1c06681db19b2008c66f825105121c7c38281d3187625e45d74023978e328c06681db19b206ec2f680210c1633541bd802319022ebc06286df0e420a24145824d03fa07a46664023978e328c06681db19b200843058cd506f606ec2f6824305121c7c36e845d0046074c61d403f800200fc105803f19462cfc03a8cd9039e00040108bc7019a010c66f85f501c6094443b82890a4a1c7c38280c901ae0ef407340d783860082064cca3190201f61428bae8087328c066803b039e00842bc85430086072c0c08c8100fa037c651802101922ebc06b83cf034d00fe000803f19462cfc03a8cd901ba328c01080fb19be17d40e7814502fe091403dcc812016078c0fe807b187505fe51a82cf02fd051665181cf047a096c144871f03a61c1461d8dab104d03ee1648144807f328c59f807519b2073c0008bc7019a03ec66f852f0bea038c12882890e3e1c6c3bc875f007e33541bd83d309ce156201fcca3019a073c12885f505121c7c38280210a4a0ef401f81c38afa34c42d78351187500fe0e9803e81f7328c59f8bc700ea0004010857901f606062a1823d049a07142f140fb8a8600842bc8ca3019a00ec66c81cf01f617942f183cf03020f645d781fd00f2069e2e38d3c8303328c640807d01361b9438d8f4b050103ee6518cd9039e09740e980df9b5630ec6b4882680eb008428d80010a7a15a402cc1db000100fe6518c811b563a22000c0010bda317c59f8ca3038600fc66f824b0c9a34ac38d80dd051100fe62f8b3f0002328c02c8cd9038617b401e80210c16335406f837b007e2f1c07d821680b3070c01086070c22337c03a8cd48003000462f8b3f1946016466f824b0a66328c0e1803d0302035e131802080b3317c00080d7167e328c0e1803d00b2336429880fb034e335406f824e834f070c01e81a70303060406ac0d5175d069e11e8247038a3bc20c0cd39034d016665181c3007a008428d80590ad633541b880df0302033c36f8721050208f432e8b6081af2cfc65181c300422f1c066824904b2336406b8cdf0c9a34ac38d828104c7193c5918c4684b3328c1248b3f019a070c5c8870f1a561b7c38d8281035707f459f8baf188e03143bf8e1081af2f7c01040cf81ae2eba000c00103762cfc62f803d1946033c66a80df00ea337c0c081ab19b2093e2fe837b042f0a2c5d7901b0e3d01d606f824b00e906ae65180df004209a45b081810356091c0e2c319199906ae65181bb007a0a0438f87050da2069c2728e3d0389060665180fb83fa377c7a540cf80421cac65180010376317c59f80cf19b22fec5d780d501f6337c125864d0bea1bca07dc0210af20f7c05f826719462ebc06a823d04c206043278d38819f328c010805919be092c3268d2b0e36328c0dd8baf01aa0a040f08c4680b315e41ef85371d9a1782000cbc70376317c59f802119461cac066824900b2335403a8cdf0af20df466c853700022d842f285671a261dc46da400198be06ec5e38ca3167e033402c8cd506fa3364124807519be0084395800080eb17dc03a4001819a15e407d85370bc2159c1e783711a2616bc0fe82810e3e1c6c36e86e508ba00040674059978e317c6518249167e0334010872b03762bd45788217049e06ac66f864d0e1e34ac36f871b050207f412c8f9516262b5c268804d00b1) (q (ReplayFast.packedGroup 6 0xc2446781f105163a1c5e2814906ee0654118428992623c5464b8e610512331c08b87a3090a15744804289925a162c2fc890d198a15746824283859e025c0118283054e0c6414442a78506008c167809705920bfc0b782a900460a9c171ce1d01cd0aa67a28288854f008c260817902f6060402088a1107e195478c8665114a1574451428b85fe07c47438f5505d10a2607382858082051458c428380460b3c1648003099e1dc433d8eed02de0a14318817902f60a0c144855d107d0a160b782850006133c33d8eed0ee20b3c16482ff050e1224144c023098205e40c080411d26038c4514287964234ec51f42858006133c33d8eed0ee20b3c16483391b4a2684318816f0507008c2608179030201044528e931805057e266823b0a46057a140cd290df63d4422480091aae375a13ac48b099a375c13a844d03263d6c11d4275847614940af4271891634a47e9844d1bae042c812819284d307c417482670c522a5a133c9ad1fa634a411840f5935a06547eb80f511c1085e0f889ad042d094639c89ed14b215445224217889e34a4761420b85fa3ea20b9c56f0cba13b40b941e39aa626741c841ab9f9e30a2049c3e9012633bc0e78caa82e719746b5809a82bf08c411d81f50b55055605f80ab02e5050e2a983ff0a71033e4c387a9136503260bd80c9010e05bc011886310da09040af40c982de021c23b80230982078c0798649019606ac0678143041604143ae82fb1afe10fc24c87571a2a35f437c87970ece1eb40aa84e30d120fb42c483ad1bea3edc0768217048203247d38946842f276c4dc82a70dc5082e01180f30356050c067820b132e1b2473b831919d63d0465b8973059e2b6c1238c668417008c3a88992835703cc79e82cb0355078e04380230982078c067820b020a085c3b882510c7209043d588f7134e0fec204865313360324347866a84a31dc40828023098227544ed89a304a20bdc4b6836b135e36dc1b08765137236247c6878512fd094618089d50e9a0b3c128836b135e15bc2b88361193626e413b8f8d12fd09463a682cf12da064413d8bd91faa306a10bc087041604140f180cf08ee008c2608649019610fc68a8d7d0f2e1d9c3d684e307da050c10b82fb05fe2fd409a80ec842f085c6e088f71f62257a10bc9d51f6225b20a1c14313b1082e04381e3019e008c4c989911492082c3b889971a0e008c4c284770982158c2a7879501c614e46c480c907f6100c3c2898b131236bc4b9420b804629244c28993010e033c26080cb02861994064836b12ba0bf42c687cc819f008c0bc80cf0081078e16581e283db275c6db89b083c7021c0e18003020a008c0bc8181008212ec44c41c380463f020d5c477004605e40f68b1883530fb420c8d8b0b8a27020b9c4f30685057e0bc8865059620fa0a1c99504822692067c89f04822282064c98704822662057c2fb1e5900ee190803a814300bc61a40239b7e008a04fc4b5094a1a84697834906761aa204ec6fb1a5200cc2024083829e05445ad402382f2008a02cc4630cb23582011c023003201640bd84bd10a901660bd805880f710bc28f40598bda0ca4011863f0032130442c884710ae212417d84810caa18dc1208665010e253408b884b07da101c2c48e44804700640e1817b065202bc18b814700460c0433d82ef00321384260884710ae21242408241010e133c7b4858700b2343c42182f700f621540a186cb109a2eba03dc67b0bda02840718e97042e212a02cc8451b0e0c2c77688550b7e362c20383fb1eb1008e00c81c300460064734801902f6051442b40498ca636e2011c8e90033016400c81790045006619281230c7e1a0460f85b90d9238e418f8ecb1c0e3684168863d0cb202743dd8a3f00323cdc67a815e80470ca404f8059064a048c31f868109c21304011814707fa36f41fb8e0b0fb23af42db846508d211bc05f80c9012a3214041807b02e6033c1aa80670fb60e3429b80490bca3b5c1984173926a27dc49b40cf819e05cc32a894d01c624120b9c90308fe2442067c91f123a23fc31b902a80f723dc47d88f911e223bc17d807a80470ca402c8325024618fc27080cf028e0ff46de8e0b08ca11a431e84cd0afe008c51f40c98192100c10540c9921e0fec484409f80b21a0404f88e50d920c7c30c409f80b20c94473848109820ca446c83fd07ee382c3ec85b711be231c04a83fb09c61d943b48deb0ec21f441ee856311ba0d9c45a855d11b501660bc8e0b013e016429d80f309820f941948317019224fc47e87e112420adc49e84811f8635dc0d540c99b6211940b983170a7603cc26080af0352078c18582510b8a245c1eb86b30f6e34546c080c904ce1f7c48986751209099e17d8d750c6218dc51f84cd1221094648f81451239078e46a814511a506a63e588c911f623c415b83d70ce623b47238250828b12043d440c98982021c23e81a92041027e70587c711d61f2426088c70652236432b831707ee0adc46f891707ae237472388da80b30ca402c809f1d9e119431e8d3f0289027e194805909c2051c18083170cf60fdc0b98ee11b0a0bb4410862904ca1ae45508f690c79016626086cd028e0c5c76f832907ee382c0b98165012a027413282f502f2179c02c893911ee23440f18927123501662f3809f04ce032449f8059118903261858ea280b3) (ReplayFast.packedGroup 6 0x137c245815f024b049400ac28104e1003e0078007002a06aa0afc84102be1cd47a8827082bf2104245842f026a303412b40f1817a02fc01f86c900ae0c643408e0d00ca032472d81710cb211b423884630d920bfc18c8fcf0d02015c45381f303ea372c07881250a5609c2092c5eb02be09d2078c84107ce042409a8ef6813315bc244812480cb281455189cf14ca019451b403f807e0ca402b808d9b7e0b4201fc681011a3a1c0a482ff063207c417485db01323f3c3248f231cb6177c05f80f1007e196c15c8d9f02ee09aa01fc0f1011a0c643408e8702920bfc0f882e91e46396c2ef8e770132021c02b863d06d600fc0cbc0c901f500fe04380c9007e23dc0838a3c807f19541208a51131e292c01f8a4081e3023418c86811d0e052417f81f105d2026473b805701e20586165807c81e30a4c3f8885d010e032432f8161098a19541208e4114a209fc0a7854f1935023604680f082970ec42908cf281e30c6476e408d811a015c078885c81f727a412089f281e30bfc36480570132023407d83190d021b2403e82cb1c1a192404380c9029623dc07889cc80fb3fcc03e41198192412a07dc65d0a42146c11d408d81321a0418c805705fe046431e8e0d06d60cf4364856f032e407c04680fa832f18f41b580570ade021c17f819711ee195407d816f0c0629420cbc0570ade192404380c90297153c32f8667195e1e5c13b8d151bca28b208cc09900ae0b2c79e8119029605667328e6e82330cac79e8118829705cc32480c90a9e318c32f8277195d026602b8099017336fc19482d081330bfc18c8fcf0d02015c04c832b02b207c42ef8e8705d202fc0a5814905720a44135833302ee02e40028fee82ef0ddc0cb8ec282b3015c04c82cb1e7a0cac08c82ff02b239bc0bb900f115505de2a7889d04ee326c0bb8195931e0bec4e8417781ce0bec7e0415981320b2c79e815902e70604807892c82b30bfc02b809905963cf4195811902b2153c0b78c6304ee326c0adc2a71f8105661658e6482330bfc32e852117be08ea04cc31900ae0bfc038826905fe0c647a282ff00ae01c4245812506321a0470680990232261447b89a512ea251c17d854f0371046602b82ff01f6217408c8f00825f05ec43541198a9e27ac228897a81f719541b58571023203ec4eb897d1322069417d8c5a81f704bc4c7897b01f62742097c6550902158c3cf876d0982038c0f6898701f625da08cc95712a625144a88949098218dc3324099813204640b78310824b0c643f881730cba064c6eb8e9e8233026447b805700e20bfc1b5856f203e153c0b78a3d14ce28bc07dc2fb0371026618c868100ae3834038809901e30c6442e80f101eb05bc0b6888e81e303c40328de281e3120422880af9e66158a04cc3190d02015c70682ff06d615bc046809902de29444288aa5146a0bec1848c588133153c032816f147228b431b89f505f628c466b8c9b18b621047a881bd16d102362b78319011a05bc501408d82de27a45038ce905f6331418489e280fb03ec078407180ae0b42032c309034a313a02bc00300ae133c33d8eed0ee201c414182cf012e0b2403e8315062e273c032800a80fb01f417f800300ae19ec16782c901e901f60018057099e19ec776877100e20a0c16782c905fe01f45518a371556273c4978a650f0a195c185814702321ee46e482ec80fb015c3b882830016000c267867b1dda01c4167809705920bfc032814705da0b3c341800280cb05d4454899f12f6274c4e6811906161e143dc87611b4e135467e405780e20a0c167809700ae0c5c18c84571151015e17f8fcf00e20a0c167809700ae022417d89d1126220e42498801067a0adc0ca80651505015e144868100e20a0c16780970592000c17f805703e2176c145832d135a229c14389cf13a22734278848905f618dc4d585670a9a335a02bc09900e20a0c16780970592000c17f817700ae010444880af1cd5015e0bb82ff090e015c25c84cd1bae0234057817d11263bec40682fb0c6e195403e408d933e195404640af8d0236141fb8dda811b27444e689b705f6400202bc681085e0bfc02b80f1028e39ac6c281b500f6376a02bc42f05fe02347308057133e13a41fe83f70b09015e318848701fe04646e087970f3e3604378812f00ae04940da89d1139a02bc4db41259cc23d94340855d1cc6039407687bb082a079c2f282551cb5023607f8681050e118c23284891cb636c42db899f13a227344d582fb0c6e02345fa89bf073a00b47c840998d0201c414182cf012e0b2417f88a9126224bc19681471cd6049417d8637119e36f470a8ccb1942091c62e407185060b3c164800302b2133c3b8867b1dda02641838315067236944d0863102d604f4497892d11ea24cc48688cf1d263a0408d816d0dfa1ee442989190ec219a43338dbb08ea152c48080711c1d02660b582ff00060564267867b1dda1dc409e815705060b3c164892f125a23d44998e9301e2026446780f59f1a07c414580f504610266186811b0f0a1ee43de87611b4e1bfc6dd82b302b624041468095013226d470b891882b30a0c167809702b20c641544159859e05641448283012e0aa604482a785f63b62144c2ff1e89056617f833d0d9a05ac17f8fcf02ae0a0c167809705921a04078893100823c3447a84cb05f618dc32a828902b2))) (q (ReplayFast.packedGroup 6 0xca401f80f30ee2021c06480b702d6274c4c789cd12f601e44e740b791c624bc083892c8167403c631854f04ee1812056cfbd0e6902860b5900f13a607a44cf4065807e004417f867b1fb603cc3b8805705a236fc1b580a100ca2b6c56e8acb1a9202b407589b51e35028633d8fdb099e3f4c225803504c501960438171019203ec032409382a2053c5ab8b51039e2c0a046c31700f9012e09280f1037e0742008c01106520582008c03f0cf61dc402b82ff00221b0c18a8d0f03e23ba414582d1001e05244538267027e13e427f87f104de1784025826b0166217411880a100d3092c06481510015012e7fc8fee802300fc33d805705fe004436585a11dda19bc02580091aae375c18b805710ba00fc00882ff0b421b2c337805705a20234000825900d204c40a8814f1e2d01a601f867b00223bb417f85a10d9619bc267805705a2023400082591d66015437d8c3d00d213e41248151049502362b28eb28023015c00882d11b7e2172008c057011a004202ac6a300973d4411d401185fe015c0088819159600fc05b80bd1f0e013c02584dd00aa26847978acb1f0e013c02580bd09ba01543b882d1022a15bc0498136822b12340308eb513e2286408a8734826f3e1c797856f08561cd41a78f510cf101563b8833905a201540b840939d922c9a02ac42f0916005423987890e6900461c1803f00aa0ce43b88b3500ae0bfc168801120322b6c6a08ec91fc61c34049864b085e122c2678b751eea34042a08473026604c464e87348127015c01f87711d921c346a08fe315b64064168867b05fe09743518a811a0215040bb8245045604da008c03f00ae0b4402a833913421dc417f8011032a056c24584cf0569004611f81b315ba06c46a484ed09f200140cf8ab1002210bc4e34011800a021c03080110c960d8c21480930281065602a818b007e015c16883390ee22cd417f8195085e122c2678a1916ea340411582a5026204d439a8ab31d35065601f877102b7021c064815b03b104de01f805705a20bfc6d2849d093e0a9409b8131026a1dca0bbc4350526002408e819f08e604e439a405585fe0cf402b803f0cf60bfc0bb82ed095e12a41688195091609f40a48771166a06a4245867b0b4e16a434a844b201204c409a810b0f1e01540d541a980ae0b4417f801504750656043803f0ee203240ad8a651556273c51b8305154505de17f833d00ae02b416882ff007e05dc00a823b0d2a112c0c981350fe21cd20bbc057015a00fc3b88171810e027604e815b88f603240ba8603145a28f452b81e914a101e62df80788287184439a4141968a2d0421c8b14824b03c458f81bd165103c659c81bf1849033e6e58e30816f206405b40ad836606c427c8d5080b321fc1878864807f00fc1948057011a00fe01f812500b202b205cc6530ce6033a02cc2ff007e01640f88125062a0ba414682cb01e2021c0a080b91552274452a8a670ca6379408d830d1b461d3a05cc08905f6263c05c8a3c8283295c53482411555049601f805901920494078c2ff062a07c417489ad00ae0b2c00a82bb0466064c19e84f90d9a182413740cf8c6a050205cc11b061a36a46c1405980b203c402b82ff03ae0b4202cc03f00ae0b2c02c81a901120654044817106d605b405c405980ae00fc0bb82ff00ae00fc16584c101e205bc0ad80cf134a26044ec8657061612044ef89d700b227641b581b71362050c4dd40cf82de06d40b780cf12fe05144b940cf82de0324245842f034a0c2c72587b90ec2369c6f380cf13260bec57a8cbc819f393c02c836b019d056e4ee89a71306265c0d282fb18be2b7400040f1807e03c40dc80ad8112079c0f6815b015a273a0f6c93105f6238a0f3caad05f6295a0dcc03f01e2049658c80411f82051407340f181e20ce401f805705fe0dac36681b7024a05dc0d4ca0702aa27a20bbc16f0e9a25644a2814512ad04961658125011206540b8c08902e22aa45338a3914f605d4211417185f630245298a2d148219cc18784851389049616580c9098210bc2458015024a05bc0b889dd134a26044ec89b11376195c0d2830b09020ffc0d48c6082e305c40bb81b5934605144c241778cae05dc4c9897f05f618aa0bbc4c109021ea4067814316bd05c64ed8c09134e26cc4de865507fe2532078c03f01e1055617d8088815b02b44c740f181e2035606a81d8824b2b744f040f180b2022405c816d032902e644282fb1125016624081cb01ae05ec0b787a910c500fe18c8edd00ae02e401f80590596010204cc02d0739016617f83190d02015c078805903e20a2c10b82d102163fba02cc03f0082015c18c803f0d921a0470680650d560bfc078809900b20dac0b789d5134625fc2b889ea81e3016401f805701e2010418c80570d023a1c0a482ff03e20ba47e781550516003c01f836b1ba2229c2788fef1ff204940afc0c91409049636480570ade021c01f82ff0e6a3e0c0648aa91cce294a078c6c90d020c64706809c80b30c6402b82ff02be016413482d080b3015c0af83190d0200fc70686ab01e205c417f80570d92026418c848b00b204920afc03f0192076204ec0c900c9003e00b800e802b122c00a405989161a0426f84cd00f6057c02c8149026a027439a40f180ae00fc35586c906321a047068065019203c435b817105fe015c36480990632) (q (ReplayFast.packedGroup 6 0x20e417e88350fd6021c28184f30c8a003400d8113103a06846f281051afa2f3402f87ad04461a22047c12502660d142188137004600fc3e18f1d004620ac00780570a0213cc33d8119106216bc047413787ee02fa08ac1150c9d04ce31f81258192307208cc00f0a02005c12781fb062e40a208acf4b1fc22e72083cfe7078a104c2d641018442015a07fc20f046e015a051c6950c91025611c820700ad020e04980e480e30c5c132405780e2015c1628101014601c45138a1102d622fc041808704820252041c0710146015c0b588bf0d02020c04ac2cb1429020e21782c5144e28440b588bf05f618dc40a88170996046c32a80830b72289416788b313de3c7c50f87950f2e21042668d810d16125404a8a1b090a373451085df1c9a3cc204ac81500723fea041ca11144e0b1418c82af0c6e055c4ad83091e2a020c7b382cf08422cec4594083855e055c4ad830909160cec18c8f3b19ea09541678ce311661f5c4a740578ee201c4051816b117e0b3c0518071144e28440058a2b01fe2854186816b117e090404384cf057a046c3298157116605b40a8887d01e6289402b895b062a041c159872d0e52369c37f87950f72020c72786b3012a286c2db85bd1a1a2882083c29516cd03fe03880ff059622fa07fc16b0147028c038896900e20ca450a40a380e2289c05182c500e2041c508865512d20c9417d8dbf0fb20ff445f8ddf01fe19841988797051a1c8c1554107858a04060aa8a10814701c45138a1112d2090431f8087007e133c6df86b480e3008c06480ab098204040b7895f12ba195403884cf0ee225c433d8301014618c435286a90d9625ac0718961088e13fc2be8339114d028e32a80230fce130406481791136028c079896b111a3c644b0803912c501c6055802312be19543f387e90902130406482c50f520bec31b894d12e23c2408b83ed0632122c2c480710d920c7430f8f410abe0fd42e9855480e316244b58f210cca0fec4b1896100e22592080c023076903ee011800a81e3059403e40eb84022d3c21c8b84816708641068bd3087231ba055c2c9015602cc00781991a5a3f540ed80c881570b2c194800f1e120b2c05580b301e60ca41808fc105ee06040d18158816702cc19482cb01cd02de1128cb481570ca405540b3865202dc79e82cb0165035e1088c74816f0ca416480b6817b1e6c81940b78596003c78482cb0d0a06047e0804105c605647cc8fb081670a147e040ad899a3f12055c2cb0201028e0bd885e814305bc4ca409d899a3f4a049c0ab0f7d020e09e8fba80cb3a54498402d805a019203cc023126501c620883c280d3197c52986511531014e06b805280cf032453382411551016657f8afb08722b22016c02d10c20c2c02c4065911221c4184888280af06943c2830b03d238a43dc405384f2274201fc2f5011500b61868058802b005416482cf11e9005645b82cb13e5004614b8c94801f015c00a802d065205640168313001e00fc17f801103e208dc34a833c80230bfc0168313067a003c01f8771002203cc00a802d0652014c02b82ff0d2a0194005823b1ea21bec01780670ade024a032c63102f205bc45688a5116235cc45540558fe23ae2029c011005a0ca4007803f00ae0bfc2d483c91d5208ea016c071002b003c02b82ff00aa00b47a886fb005e014c1658339002a0122016c03f002203cc02b877100aa0dac1658dbf001e18c417f802d062a0ce44d08049099e12b45ba80010b121aac0a9806513c6282450189fb13f216fc67484010bfd01960b789530e9a2524446895880ab00fc00880f300ae0dac165800f0ee20bfc0348315067201547a886fb00c901564d0856f00aa06cc56e81b11596151427684f915620484074864b091626a202ac9a10ade070439a813500c6017409c81331e5601e402a864b099e12b202ac0630b4e015203cc5050c52351c7928be320a101a6008803f059636fc00780f30cf61dc402b82ff051600b400a8087074a0272016c00f007e0bfc19e86950475003e016803f001e0ce46d284cf062e0044079877100ae04641898317062a11f402080c918c60284496893303d223d2016c03f001e0ce46d284cf05fe1a8c18983150022015c1d28049005a3db40198065805e014e041800080930124043402d802200fc19c80f300ae0dac2b7867b05fe09745408da5093a0c4c3b88735026a04e40998f2b005a091479281f31ba100b616e8230801f00fc33d82ff00221dc402b802d0d86343c0f88ee9094a05246fc800f05960ae439e826b17be02ac05180bf0f1a3b0c5fc802f00d20562007c05705a200fc17f802d1a1e37e42cc814903e219ec0078fcf002203cc3b88057114e13e4281826f0bc237447c84049819203ec502402d80ae019419482cb02b2019432d82cb00220ca401f82ff067a19ec7ed80f30ee2015c03c82c105720b0c6eb82e905da34240fa822b095e12a40a485890b4e2b9475b805309f606bc23a81ab00ce123c01680ed039a0fb4020815100921b1463180ad02d602cc32989d2815b2e0445440498982138c3b4876102f2060458c816f0092228a016c02d1f7a113a033c06701ca03b420b8efe80f30194165803f00220bfc33d8fdb01e6015c03c84cf050e3424231846509120b1c2b7828f015a043401980990e6902b67eb80ad089d01e603282cb0022) (ReplayFast.packedGroup 6 0x40bc0cc83491a5a126c729800909e20c5414980e5067a375c6ef8d091cb61b32015c021002606ec0078057182200ac39a84f701c900ae0dd806f026a09440c882f708f100860dd800f00ae00c475840138596004c007805700423ac4010800f00ae004c19d81c48043004c6df81bb0256003c02b879b033200c41a48d2f1a5a066c7ea9045205e0014003800909da13c419b833b1f8e3004371829304960304793823d00420b7c63980d9026e00ac0f2402181222d7a009cdbf01e606ec007802101fa1e6c24d8b2303363f54697902f062a39dc08d82710496019c086801280cf021c00780570196019c17c8cdb043a3262033c067010d03f601081bb001e015c07e833d0452088409a861301d213dc152410d801e015c17e80c90015032e0a980ca81fb0ce402cc00f188e015a010c2d505b2028401081f700b20cec0dd800f01da039427b826101fa06ec1a4814281fb06ec00780570c2e066c0e44059801a04d429f40218376003c210800f03760cec6fa849b05b203cc07e8d8d000e020407480e50832107c3088135027208b41af81c1089a021c2698059004103f60dd800f093603f201ac10d022200d4804415382de005a0a8c23b0201053e27f84f1001e16cc2d786cb1431041e0838aba8283048c1948293066104fe17a80c9011504f656c8ac7042a2b9a09dc4cd17ae113a096c7d9105e05743a5410784062b42062cabd159a085456f407f818a003c02b807f020e0c0416782cc820f0c0400780c502f2029a03fc0c5001e041c7ea902f067601fc00781071faa04b4062879b00ae04ec18080c9014d04ee81b844d09160b3209bcc8b16fd04b6083800f1d4e3a9469782cf005e031402b8301059a0cec03fc00f00ae01fc0968b11043a2ce2099c00d01420c647b280ce824b3c9c1018ca518a62cdc656825301a6047206ccc71190e320c6268b2f191203645c4411d86f2090a089cc931742080c63b40c58226041c803833b0189046e0ea867e818b003c3cd8ced066e32d4672811d19ee0314660829f17fe3f5436c81df0235031665a800f00ae0b54062411d8f3633b4697868703c2046e0e98bbf168633c463280d981b20de41238242818b03145df41199f3a1942089d007020e01cc19d800f00ae0c045078cb5177e080c646800f00ae32d413d811309fa33c404b819a8227003c1698ddf05b2059404b904510e5041e8038105801e015c081c33b039103f60e4805681f3003c0e28056817f312c10e8b7081633c9c5c240a1815e0cec05783010142003c02b85050316061c0c484f5031a02c405f882d072e03e4158829d0c8e3abc62a40f98316061c0c4818d105a0e5c1588c07180a080c5ae40bf866e02ba058c00f00ae02c4412850509ea191c05f882281630b2c05840bf8316061c31b8cb7191e07fc62440b181560ca408140af9f9e003c02b818b030e0ce46d540a19036008c3f6407394a2008c0b7899080ab00340c58e7e80630d2407f401b859e00c402a857d0316003c02b830101e6006c0648349099e122c7e285af007215bc1288c1080ab00c4007805706020b3c1a48eb08063006c00780570602032424590390441006e00d80f314a1006e1568a53001e0c0400d8a410ee219ec52b85ed059628f432a881b09b6046c1868031007210742688061010e39c421684c500aa1aa403982cf069101ce1658a3d0236136c529865500de12340078057059e27a413d854f015e1ba45168365062a0e4c5f28b3280ab01bc24686310dc20b3c02a403194a6006c52082cb147a01bc3b88a57061a003c02b83010caa1234523858f012200c40398bbf01420b3c69688ba8143133c252800f09de13c4047840d0326375c5a59050811f04ec08e833908b101ce2528a4700de123400783010bda1a64760869b00e616bc2948e7d072217341b28e27149501ce2be83e3048a03e4615813a8063003c02b8a470122006c52082cb147a1dc452b830d023604f4180867b0bda123401880731d82023c2d7857d114e0c54516903d0dfa292a047c00f00ae149c19c8b9280e7006c520848d001e015c18080310cf61aa4039852b117501ce2f6800f00ae0c0400d8a410ee2291c04882cb091a00c402f867b0d5217a4030864b00e60ce47b34073801e015c523858f00e6001c5a58bb080e7003421984f914ae17b440d83691a8e292c55085e10b7a2bf425b405f891a003c81c800f01fa015a018c67b001e015c18085ed0d4e369476085230b5e192c2be90391b55006e02f83711036003c02b87710036292c20a874900e600c4076401b8016295c52983f9092e086c00d4073801a19ec26880a5082a02c43a4405f948e100400780570b1e1dc400dc00f00ae294c2a6848514ae194c167860504f627a2009ca5500460282006c01b02de017c00684cf0682023c7e9863100361304011877100260e2c40387ff0ca6223474b87f507da01ca047c01b02de006c01187dc803700343e28c1c802f0bdc0054013801a03cc006805f0f82304a006c013001a003c02b850109e616cc41c882b05fa1644048831b177d004e00780be801b003400d80170026023c011816f100502fe02f80bf06820d1428084f30209023e007805f017e0d041a2850109e6023c082c4cd020d023e0558023001e015c17e84bf071612040b7880b0fee1fbc32a839a80bf003c02b808f0192)))) (q (q (ReplayFast.packedGroup 6 0xb6408f802f003e04e40a181d30592078419b803d00de027c5878bb516f22ee406e8128813f081405f80b117062e1c04f8b06807b047c017813901d600f40898f27024a08440778c6c824b049463840ef842202fc1d78941056223ba037c21d00dd022e08f84a509660f2c03f403d823e00bc58480eb16a2007c003814302722e5419f8b990a2a05c427f86210c522e3c0c280ef03c2074c5cb8b73011600f4298823d015a2df42ba81eb0f4905c679b86971739036e0ef815e81171a1c09c8b091fa22e52044c4410c91009e06d80270a321ed203bc3bf0f01012e025832e80ab042400e402180420bd402a807700fe3f0404588e880ef01dc01086c9007d01de01082f5060202246b7861900ab008400988851b7e14d2010c16f0046008201dc41d00ed00864c78f6100263f0200cc03b0ce2004c00c802080770cec19c818700aa048c003803a822731a40898211171d03ee17a80fa82db060c08b41298a1e0de409440a597462d6c14f8bc280e72f8464a829f196d00ae052802b004601ca052c02b004605e405288aa806307f401840bd83fa151a02bc1fd0179003e0078056809b07f4026416b83fa07ba036c1fd00d905a60fe82bc82c307f46c6415f83fa40ba0aec1fd18f9056e0fe846682af07f481c415583fa30520a7c1fd057d052e0fe8fd4828f07f40cd414383fa34ba0a0c1fd125104fe0fe8d64827307f43cd413783fa05a2097c1fd1b0d04ae0fe8fe8823f07f4752411b83fa37a208cc1fd1abd045e0fe8f56821b07f47bf410183fa3b0207ec1fd1bbd03d60fe834881d707f475340e383fa1dfa06fc1fd1a4503660fe8580819f07f40d040cd8606015a065c1fd0339031e0fe8198818307f42d840b383fa16ca056c1fd03f502a611a8056814f08c402b404383fa16b2015c02b154a003c02b82fd008601fc54285b1014e089a021c02b154a02b40b9817d001e015c17e808b0086008600d80208117003c04583190fb202a470583fd1bbe13240a040ad802603d46df89cc80e705cc00980f48057003c02b802b00e502ae0078057089a023a052c013025d027e1238fd0812701042a7817281232c445db8b7b09562eea047c08700cf019c048821904362ed45de843916b1011e586808f1932011c1018bd5087231ea048c17f044a2e6a038c09100e20c040078d2d0332027c278800905263b9a048c00f06020ce42f9408f816603ac5cd407990ba004c0ac4071801e0d240078d2f060237e4093807105963f02038c301001e015c2f98d2d03321b1c278800900e20a4c055801680e3003c0cc80071a5a13bc6978349060203fc5a58dd71a1101be10180d880cf3264023821d17e2333c21c8cda8063126c018403b801e382c194814700e10086554800f0016015a00dc01b00410036006803a80cb00340674063801a031a030c00d1a2d017e006825e80bb00346a34055801a0ada025c00d1b9500e60068508803b003400e4021801e015c010800b85fa002a010c00f00ae005c52a401b804605e4009801b087a12043d480648037006c5568013034d006e00d800f00ae0bf4044401b802605e403c8b18802b00540078057002e291a00ac17900262434011816f1149004e16780150042004c01187e30026008402580150192006c01187710596003c02b86ab1ec6133c26080a101c6054c4a4803900fe017a025c0130d56004c01080151b7e1f8c00a80131b7e39d400a80131b7e0b2c00780572086163417e8481098218dc08b86550fe5005602580a10042004c095800f00ae005450189e9140a281c2c682f90caa18dc26587cd0416045c04387b10f5a11d424287430ec227e4333806f0072152c4fd8e0f012203344ff404b801e015c00d802b8ee2005a010c00d004200ac364841f0142012c2458319063a16741fa861e8097004c0af80870596065a015c02b021a02840068021099a2104245842f083e03cc00780571f5a03a402e82cb026a15dc6cc82bb1ef63e8c7308d47014a3c941b78055158a012619b82f2805703cc0098a07004639d2010c2cb0042004c0244021801e37d424580f3059602842bb802100560d7c025854717ae11347e981350212064c25184a505e6039404080931b19012e007805706720cdc623402b8042122c0078577059603cc02b800700c6042c025802b06720c546c68daa8097003c02b833b125211341ad85b30afa0712015c48b029e0cf40478d588043122c007857700ae0884006800f014237d40798d4d002604ac02b82f5066e047c74186ab208618dc010801513f627e432a8591090a045a010c16f1296252424080de80270084180802b0026008403f8061001e01b45eb833b00ae06ec1a481c50afa16b4292809d027d00ae0068061001e004c0368bd703760d24165802100fe0cdc19d802b05ea028434086bf0d7a15e42318dcb0a4a02b422a80870096003c02b81910192172408c8aa304f6308a030c0210676003c02b81c900260b2c0108061001e01fc19d802b0376015c3bf8d2f208a40bc696809d09da3f1c0a58a4f04f62ce462b81c71961018619d807f0376003c26881050efe120c350404b8376003c02b807304a23e12015c0a10376066c2b7806f007201845f2804a8043004c0dd800f004215bc037802b1f9a3552015c00f037600840cd81008043008416580130376003c0158fd51a5e) (q (ReplayFast.packedGroup 6 0x434771405f800e04e480b40538c2605b2028c6cb0d920cec078805301aa014422285490c6e002a028c6cb0d92021c1a3833b0006038c110858901e2014c06a807d01520f8416581cb02e9013e007804f000e014407a811700b73f24001405181d618a434a8ff1027204ea027c33b009e054434a8bda809f013c003805b099a10bc028800f0676017c08f806305ca0eec5628e1a80c70b94266842f089e364407b845f206201f4173807701d9017e00384cd001e01bc172831702ca058c06c805f08ca0d646c8405b810e0144007833b00de1524172800300b6049c168405b808218e47e0403b8102208403e80e90076039202cc00f0676152419c8e1300a9014619d806f05ce0cec027800700a2003c56280150a920f0404e8dbf00ab021c00980d50c7202ea028c2e5023d013e19d8150807b003c19d86c70d9202340978fb502e500be0918dbf03b900a60178116804b03cc00d401f8216015200cd02d004a00645df805104362f045d780fd05a600145a48bb30272013c01e824d176e033c2908bbb01b6074c00f8b10804b087410c820319ba3234010800519ee009401982d50051009610e813919da033c063852119e2036c0e98b43004a3192028d02d00322efc2f8857304362ebc010800502722f0c5db8513067e013c0dd803d019e148416a8bbb174614bc0c286230aae13ac0ef86390e6e06b4588403d804200cc01e404f8042052c01ec2d5014900ae0648068804f2c94015402383c2051a00ec01d019a03ac34b869d0392033200ec01d0046192403180fb0091008e7b2808b007e003a00ec649088639846b68f650112028409a810902160074045807f00260b3c72f81e31fbd00763248109004614743238cf502161c5c050842f1cc20224007833b066e0b2c167840f004e07dc00e813d1d69008e324810b014204d40418131085e3984044800f06760cdc031800505960b3c7bd802703ee007409e847300a2013c39a80750045009e013809f00a209b405085231716189c2e885cb007a01ec305833705e6129425981491a960f12025c1870316025201fc005020900b60c581f9009500a6660829f17fd008e011887a802b005402d8219043e2b3a011c029005a008c180808c805b00a4011802102de051443640298d5a00fa012c0d3023a09cc0124015802a016a013c0c5020e08240ff8ac0802b2afc1098ab8800f003c00380c1005a02f42be80b30bda149c29280590d92182430985230a360cec2a48c110016142c00a82e705ba3614097801302250056007801503220a8c14e8cbb173e32440138cb8802b003c00a8c19184e08645b14015830a0a643118c37183630c46178b650a5e03841ba802907561cfc175836d0c6e00542e1889680b300b404c8007001e0b4c16c857d0166146c29380c1031601644108cff02ca049c030816101fa096c05a8e0b0c3a109403582d080b300b404c8007001e00842be80b30a46149c02c805300fa0b3c03c80d5032218dc6244059801e008429185270026016470e8eba813300b42be800f000e02cc2938c46811b014c009805981ce3b6a003c02d000e01fc02c800f005a15f400389430a3634c4080807f0d2230440468093062e3612049c093002602c2046c00f158a1a4434c85250a4615f419c82cf000610bc81b815b01323614395867f00f901666988058800f00b42be80ad0602001c2cd812d0d960162016c129005a03cc36580f9017e0b3c046833c817f00b407c807100dd00b607c802d00dd00de0078dbf017d00b600780bd01f2149c09680090c8e00b2004c527025a00240078293059203d2016c02d006d04b6067800e81f3003c19b80f901ea045c096800500060b240048bf909fe15ec252829305e503e619d80f8825f0b8c02086371db504b603d800f045e149c07a81391dc602ca094c00f00fe030403781150a4e1a6434a80cf006f01bc0078bf9006e00cc0238086824b0a847e0411f867601ba024c04900f9044e029863701a903c600980488127024c0ac40d9825e208406c812c81df217467f87f881bb2fcc22740618e96208403040bf85ee02fa05dc0bb01922212061c0710f2102fe05d888502de0bf443740b181aa21742a7802a801702c400580bb82f614d205cc161000e3fda05bcca3016e2e72058c00b018636fc474400b816203cc00780b90d9202ec0058a548177004c0e140b9802600840c740b18162218c0118884816305bc4424027842a009a056c15d001d009601281288153130c05c40a782d6003a04fcb470151022e0aa800e80f704fc007406f9d62029a01ec18d0c5200e2016c4a305e1007e7e88b7a80332e341028bbe800b007c19d80050d3e39ca002c1430592037c075800500060cdc19d81e1005a007c08f802f000e04e42958e5d1eca04cc17980ad007a098430b807f078e01ec21380190093006c020403d81ca03c2016c2cf0285007e34e801f005a00f200fc01f005b1a7420d8140803f0cec34e8005023e00bc79b806d017a3eb4313852b1a420d740038143003e01240b082d303c2187413080f0803f01dc22f80570005001608f802f000e001409c8143094a12cc25a801f0d3a0b6479b8625017a01b41e286bb0c26182c20f8413066e074c164800304da015c05d846500ea059c01687b2807b05a4324401f82860b3c04585ed023e129425983cb05ae) (ReplayFast.packedGroup 5 0x9a00ac33b00422e8c5b7829b16b5004e00c80b6801b0054009833b001a05440af800e802b004c19d800d03be0542009c33b001a054400a833900260cec006804b001e005c00182c9027201846d8803308ca037402b80df1bad005e19c833b001a003c07181430296037400f401580260034007833b002a038c0a1814b003e02ac231848b00fa039407e800f00e200c41978048802b003c001833b0592078404b82cf002a0ce4009800d00fa010407280fd005a03ac06f8dd700ae118c72d8025001e0cec00b82f702a605e468d8922805b003c09c8003012e0b3c19d803d0092133c81b867b0255005619c800d001e0cec00a8003059e025c244805702ae375c7af803d00fa37143664015801e038c0a1814b002a026c00fc08f001d005600780e30286052c065806701a2021a009c33b01fe0036007833b0026021c001800d00de149c7c180e30286011a006c013000600340278007001e0cec053801f0d321b2c348869500e2005456284b71e3a052403e81250126043c6088e470add007e003804f0676029c009800306720034007803b02c2375c016801f0186038c30983c4805b013c007833b029e148c0168f4d0092189c460401f801e001c0098003001a0ce401d8161009e0cec08882a1024a382c47440138026001c266800d001e0cec00f857d006e00d4021811b1f8a15242328db1025e3f0201ac00f067600dc5628007009e007c053857d099a10bc00680af0d8e16943488695009a3da417088c102920104092807d001e00d47e0903108c6119407680e50cfe18bc1f680fd058e00e4230854b008a1f9400b40459d2605e40ba4037800e013c19d801f014e004c217800d001e014c3c88f1d00f9007e0098007001e0cec0378527022e3f2434a8f650085004e006833b015e013c36486cb0c26004c02f80488027001c26680a7078a0d64024831700c1003619d80af009e001c007801300aa10bc266816909163f14420806f158a029c00686cb0c1e007c72e8d19096e230402e8037059e01140e6885c803f001c02a84cd009e0cec007816900de029c0068613078a122c6cc8dbf00a1003602a848b000e13347e2833b001e05a4037857d158a21042178013015e018c02184b5010a1a54026844b0232003400f8121059e3e2c0588c1080ab015434c864900d20154252805880ab003c19d8069009e01ac25a88c100aa028c2a4406b800e013c19d806900de029c0078ac5002a018c25b86cb0c263e8c02c4069801e000c07a40638676001c027800f00de005456280a7096e1a0434886cc80bf0c5c17440258d920092029c04f000e0cec05380530f22030c34a805f077a))) (q (q (ReplayFast.packedGroup 3 0xc04324802b06760ec403c401b802e0054086833b027a005c00384cd085e005419b82db05b215f419d83c102b60c0400e8fd31b22118c23286bd0041005619b801705b6001c16c833b002a0b3c001801f0d7a006c003845f09c2366434e8048803715f419b8007099a3d7400d842f05b20f04180844908ca00860b18048803f1334217846308d60f04224401b81420cec03240158676005400d813700f1006e18083370d56006c077401585aa005c07a833b004206445e7814d0029005e01f8103001e0b5419d8021002e00640394017801e008c06d82d3029600bc167807d002e03f4072401786020cec0108617025e) (ReplayFast.packedGroup 2 0x1c014810d074e000c81b86410d2a00040048023012e074c08a80b9047a024410c801117c1000e0018070802f01c4006904c802700340094015988e00160078017002a0cec0e28019000a03d402d80068033045c00bc0150676006465a80d717390056007801705b20cdc00a810d003604440018e13026a)) (q (ReplayFast.packedGroup 1 0x60028001001e01a40094001800a003c00980050006003c09c80070052043409d806d00160024006800080130bdc0074003800a003c09c8071002e) (ReplayFast.packedGroup 0 0x340008015001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23399 : (runProg 6 (evenMask 217) (s23399,get4 s23399 0) p23399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h70 h78 h88 h90 h92 h93 h96 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4244 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1097,(R Z5403 u112 112),Z1097,Z1097⟩,⟨Z2061,(R Z7291 u64 64),Z2061,Z2061⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4821 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1222 u32 32),Z5819,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2248 43),(R Z7604 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u14 Z472 14),(R Z5024 u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u96 (R u93 Z1549 93) 96),(R Z6713 u70 70),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u113 Z2516 113),Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5233,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R Z6962 u70 70),Z1876,Z1876⟩,(R u113 Z2719 113),Z3811⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4496 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R Z5489 u112 112),Z1113,Z1113⟩,⟨Z2094,(R Z7430 u88 88),Z2094,Z2094⟩,Z2893⟩,⟨⟨Z331,Z4925,Z331,Z331⟩,⟨Z1324,Z5858,Z1324,Z1324⟩,⟨(R u109 Z2315 109),(R Z7658 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3205⟩,⟨⟨(R u107 Z547 107),Z5041,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 Z1606 96),Z6793,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2552 113),Z3550⟩,⟨⟨(R Z934 u90 90),Z5254,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1925 109),(R Z6988 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2775,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1150,(R (R Z5620 u90 90) u112 112),Z1150,Z1150⟩,⟨Z2197,(R Z7467 u64 64),Z2197,Z2197⟩,Z2978⟩,⟨⟨Z352,(R Z4963 u124 124),Z352,Z352⟩,⟨(R u92 Z1394 92),(R (R Z6056 u70 70) u88 88),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7729 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3262⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5193,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6868 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2613 113),Z3672⟩,⟨⟨Z993,Z5296,Z993,Z993⟩,⟨Z1986,(R (R Z7035 u64 64) u70 70),Z1986,Z1986⟩,Z2797,Z3984⟩⟩,⟨⟨⟨Z176,Z4770,Z176,Z176⟩,⟨Z1190,(R Z5693 u112 112),Z1190,Z1190⟩,⟨(R u107 Z2228 107),Z7540,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z373 16),(R Z4985 u90 90),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1506 93),(R Z6458 u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7796 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3361⟩,⟨⟨(R Z772 u80 80),Z5213,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1781,(R (R Z6934 u70 70) u88 88),Z1781,Z1781⟩,Z2667,Z3733⟩,⟨⟨(R u92 Z1030 92),Z5328,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2038,(R (R Z7237 u64 64) u88 88),Z2038,Z2038⟩,Z2834,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R Z5411 u112 112),Z1101,Z1101⟩,⟨Z2066,Z7406,Z2066,Z2066⟩,Z2868⟩,⟨⟨(R Z244 u70 70),Z4848,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1226 u32 32),(R Z5830 u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u107 Z2270 107),Z7623,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3180 u64 64)⟩,⟨⟨Z489,Z5029,Z489,Z489⟩,⟨Z1589,(R (R Z6719 u70 70) u88 88),Z1589,Z1589⟩,(R u113 Z2521 113),Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5239 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1883,(R Z6967 u70 70),Z1883,Z1883⟩,Z2734,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R Z5501 u112 112),Z1121,Z1121⟩,⟨(R Z2100 u112 112),Z7442,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u113 Z2928 113)⟩,⟨⟨Z335,(R Z4932 u112 112),Z335,Z335⟩,⟨(R Z1328 u28 28),(R (R Z5866 u112 112) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2321 109),(R Z7669 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3209⟩,⟨⟨Z559,Z5045,Z559,Z559⟩,⟨(R u93 Z1610 93),(R Z6805 u64 64),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨Z960,Z5279,Z960,Z960⟩,⟨Z1955,(R Z7004 u70 70),Z1955,Z1955⟩,Z2780,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R Z5630 u90 90),Z1154,Z1154⟩,⟨Z2203,(R Z7488 u64 64),Z2203,Z2203⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z356,Z4967,Z356,Z356⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z6230 u64 64),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7773,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5199,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1742,(R (R Z6900 u64 64) u70 70),Z1742,Z1742⟩,Z2626,Z3684⟩,⟨⟨Z1001,Z5301,Z1001,Z1001⟩,⟨(R Z1993 u70 70),Z7191,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2815,(R Z4072 u90 90)⟩⟩,⟨⟨⟨Z182,(R Z4779 u112 112),Z182,Z182⟩,⟨Z1194,(R Z5701 u112 112),Z1194,Z1194⟩,⟨(R u107 Z2234 107),(R Z7567 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4989 u90 90),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1513 93),(R Z6532 u64 64),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2495 49),(R Z7816 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3401⟩,⟨⟨Z776,(R Z5217 u112 112),Z776,Z776⟩,⟨(R u107 Z1815 107),(R Z6941 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2676 u124 124),Z3760⟩,⟨⟨Z1042,(R (R Z5347 u90 90) u112 112),Z1042,Z1042⟩,⟨Z2047,Z7257,Z2047,Z2047⟩,Z2838,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z5438 u90 90) u112 112),Z1105,Z1105⟩,⟨Z2076,Z7414,Z2076,Z2076⟩,Z2878⟩,⟨⟨(R u14 Z267 14),(R (R Z4895 u112 112) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1293 93),(R (R Z5844 u112 112) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2300 45),(R Z7634 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3186⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5033 u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1593 u29 29) u32 32),(R (R Z6730 u64 64) u70 70),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,(R u49 Z2526 49),Z3506⟩,⟨⟨Z894,(R Z5243 u90 90),Z894,Z894⟩,⟨Z1887,(R (R Z6973 u70 70) u88 88),Z1887,Z1887⟩,Z2754,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4696 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5561 u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7455,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨Z343,Z4936,Z343,Z343⟩,⟨Z1371,Z5972,Z1371,Z1371⟩,⟨(R u109 Z2325 109),(R (R Z7681 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u92 Z594 92),(R Z5049 u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1614 93),(R Z6820 u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u49 Z2579 49),Z3608⟩,⟨⟨Z983,Z5283,Z983,Z983⟩,⟨Z1964,(R Z7012 u70 70),Z1964,Z1964⟩,Z2784,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4745,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R (R Z5643 u90 90) u112 112),Z1158,Z1158⟩,⟨(R u43 Z2210 43),(R Z7507 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2999⟩,⟨⟨(R u16 Z361 16),Z4975,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z6304 u88 88),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u109 Z2363 109),(R Z7781 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3322⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z5203 u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1768,(R (R Z6905 u70 70) u88 88),Z1768,Z1768⟩,Z2647,Z3708⟩,⟨⟨(R Z1015 u28 28),(R Z5305 u112 112),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1999,Z7206,Z1999,Z1999⟩,Z2820,Z4100⟩⟩,⟨⟨⟨Z186,Z4783,Z186,Z186⟩,⟨(R Z1199 u88 88),(R Z5797 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2240 107),(R Z7574 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3105⟩,⟨⟨Z429,Z4995,Z429,Z429⟩,⟨(R u93 Z1517 93),(R Z6598 u64 64),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2508 113),(R Z7845 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩,⟨⟨(R u16 Z782 16),Z5221,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1837,(R Z6946 u70 70),Z1837,Z1837⟩,(R Z2680 u124 124),Z3765⟩,⟨⟨(R u93 Z1070 93),Z5356,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2051,Z7261,Z2051,Z2051⟩,Z2844,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4402 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z5474,Z1109,Z1109⟩,⟨Z2085,(R Z7423 u88 88),Z2085,Z2085⟩,(R Z2889 u88 88)⟩,⟨⟨Z320,Z4921,Z320,Z320⟩,⟨Z1314,(R (R Z5854 u112 112) u124 124),Z1314,Z1314⟩,⟨(R u45 Z2311 45),(R Z7653 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3198⟩,⟨⟨(R u43 Z522 43),(R Z5037 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z6781 u88 88),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u49 Z2532 49),Z3531⟩,⟨⟨(R Z930 u90 90),Z5249,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1892 45),(R (R Z6978 u70 70) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2769,Z3860⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4704 u112 112),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1146 u70 70),(R Z5579 u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2175,Z7459,Z2175,Z2175⟩,Z2962⟩,⟨⟨Z348,(R Z4949 u124 124),Z348,Z348⟩,⟨(R u92 Z1388 92),(R Z6042 u70 70),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2329,Z7698,Z2329,Z2329⟩,Z3255⟩,⟨⟨(R u92 Z611 92),Z5053,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u96 (R u92 Z1658 92) 96),(R (R Z6828 u64 64) u88 88),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,(R u113 Z2603 113),Z3633⟩,⟨⟨Z988,(R Z5289 u124 124),Z988,Z988⟩,⟨Z1972,(R Z7027 u70 70),Z1972,Z1972⟩,Z2789,Z3883⟩⟩,⟨⟨⟨Z162,Z4749,Z162,Z162⟩,⟨Z1185,(R (R Z5647 u90 90) u124 124),Z1185,Z1185⟩,⟨(R u43 Z2222 43),Z7531,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u16 Z367 16),(R Z4979 u90 90),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1500 93),(R Z6348 u64 64),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7790 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3339⟩,⟨⟨(R u16 Z732 16),Z5207,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1775,(R Z6913 u70 70),Z1775,Z1775⟩,Z2651,Z3716⟩,⟨⟨(R u92 Z1023 92),(R Z5310 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2018,(R Z7229 u88 88),Z2018,Z2018⟩,Z2828,(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4796 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,(R (R Z5808 u112 112) u124 124),Z1213,Z1213⟩,⟨(R u43 Z2244 43),Z7597,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z446 65),(R Z4999 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1537,(R Z6628 u64 64),Z1537,Z1537⟩,⟨(R u113 Z2512 113),(R Z7852 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5229,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1853,(R Z6955 u70 70),Z1853,Z1853⟩,(R u113 Z2708 113),Z3795⟩,⟨⟨(R u93 Z1083 93),(R Z5385 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2055,Z7269,Z2055,Z2055⟩,Z2853,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4246,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z5408 u112 112),Z1098,Z1098⟩,⟨Z2063,(R Z7292 u64 64),Z2063,Z2063⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z233 65),Z4825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1223 u32 32),(R Z5823 u112 112),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u43 Z2249 43),Z7608,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z475,(R Z5026 u124 124),Z475,Z475⟩,⟨(R u93 Z1554 93),(R Z6714 u70 70),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2518 113),Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5234,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z6963 u70 70),Z1877,Z1877⟩,(R u113 Z2720 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4502 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z5494 u112 112),Z1114,Z1114⟩,⟨(R Z2096 u112 112),(R Z7432 u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u49 Z2902 49)⟩,⟨⟨Z332,Z4928,Z332,Z332⟩,⟨Z1325,(R (R Z5863 u112 112) u124 124),Z1325,Z1325⟩,⟨(R u109 Z2316 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3206⟩,⟨⟨(R u107 Z551 107),(R Z5042 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1607 96),(R Z6794 u88 88),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2553 113),Z3564⟩,⟨⟨Z936,(R Z5255 u124 124),Z936,Z936⟩,⟨(R u109 Z1930 109),(R (R Z6991 u64 64) u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2776,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4736,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,(R Z5621 u90 90),Z1151,Z1151⟩,⟨Z2200,(R Z7482 u64 64),Z2200,Z2200⟩,Z2989⟩,⟨⟨Z353,Z4964,Z353,Z353⟩,⟨(R u92 Z1395 92),(R Z6066 u70 70),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2335 45),(R Z7732 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨(R u109 Z657 109),Z5194,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6880 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2614 113),Z3677⟩,⟨⟨Z995,(R Z5298 u112 112),Z995,Z995⟩,⟨Z1990,(R (R Z7036 u64 64) u70 70),Z1990,Z1990⟩,Z2801,(R Z4032 u112 112)⟩⟩,⟨⟨⟨Z178,(R Z4771 u90 90),Z178,Z178⟩,⟨Z1191,(R Z5698 u112 112),Z1191,Z1191⟩,⟨(R u107 Z2229 107),(R Z7545 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z386,(R (R Z4986 u90 90) u112 112),Z386,Z386⟩,⟨(R u93 Z1507 93),(R Z6460 u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2456 u64 64),(R Z7811 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3378⟩,⟨⟨(R Z773 u80 80),Z5214,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1782,(R Z6935 u70 70),Z1782,Z1782⟩,Z2670,Z3756⟩,⟨⟨Z1031,(R Z5335 u112 112),Z1031,Z1031⟩,⟨Z2043,Z7239,Z2043,Z2043⟩,Z2835,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4294 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z5426 u112 112),Z1102,Z1102⟩,⟨Z2067,(R Z7410 u64 64),Z2067,Z2067⟩,Z2869⟩,⟨⟨(R u14 Z261 14),(R Z4878 u112 112),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1227 u32 32),(R Z5831 u112 112),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u107 Z2272 107),Z7628,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3181 u64 64)⟩,⟨⟨Z500,Z5030,Z500,Z500⟩,⟨Z1590,(R Z6723 u70 70),Z1590,Z1590⟩,Z2522,Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5240 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,(R Z6969 u70 70),Z1884,Z1884⟩,Z2748,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4632 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z5502 u112 112),Z1128,Z1128⟩,⟨(R Z2101 u112 112),(R Z7443 u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u113 Z2934 113)⟩,⟨⟨Z336,Z4933,Z336,Z336⟩,⟨(R Z1330 u28 28),(R (R Z5867 u112 112) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z7677 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3210⟩,⟨⟨Z565,Z5046,Z565,Z565⟩,⟨(R u93 Z1611 93),(R Z6806 u88 88),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2557 113),Z3575⟩,⟨⟨Z968,(R Z5280 u112 112),Z968,Z968⟩,⟨Z1956,(R Z7005 u70 70),Z1956,Z1956⟩,Z2781,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R (R Z5633 u90 90) u112 112),Z1155,Z1155⟩,⟨Z2204,(R Z7489 u88 88),Z2204,Z2204⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u16 Z358 16),Z4972,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u96 (R u92 Z1445 92) 96),Z6296,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7774,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5200,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1754,(R Z6902 u70 70),Z1754,Z1754⟩,Z2628,Z3686⟩,⟨⟨Z1002,Z5302,Z1002,Z1002⟩,⟨(R Z1994 u70 70),Z7193,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2817,Z4074⟩⟩,⟨⟨⟨Z183,Z4780,Z183,Z183⟩,⟨(R Z1195 u88 88),Z5789,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u107 Z2236 107),(R Z7569 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4990 u90 90),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1514 93),Z6569,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2505 49),(R Z7817 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z5218,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u107 Z1819 107),(R Z6942 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2677,Z3761⟩,⟨⟨Z1045,(R Z5348 u90 90),Z1045,Z1045⟩,⟨Z2048,Z7258,Z2048,Z2048⟩,Z2839,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4318 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z5441 u90 90),Z1106,Z1106⟩,⟨Z2078,Z7415,Z2078,Z2078⟩,Z2880⟩,⟨⟨Z270,(R Z4896 u112 112),Z270,Z270⟩,⟨(R Z1304 u90 90),(R Z5845 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2306 45),(R Z7639 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3189⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5034,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z6736 u88 88),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,(R u49 Z2527 49),Z3512⟩,⟨⟨Z906,(R (R Z5244 u90 90) u124 124),Z906,Z906⟩,⟨Z1888,(R (R Z6974 u70 70) u88 88),Z1888,Z1888⟩,Z2757,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4698 u112 112) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z5572 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7456,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2956⟩,⟨⟨Z345,Z4937,Z345,Z345⟩,⟨(R Z1383 u28 28),Z5976,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2326 109),(R Z7683 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u92 Z599 92),(R Z5050 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1616,(R Z6821 u88 88),Z1616,Z1616⟩,(R u49 Z2588 49),Z3613⟩,⟨⟨Z984,Z5284,Z984,Z984⟩,⟨Z1967,(R (R Z7015 u64 64) u70 70),Z1967,Z1967⟩,Z2785,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4746 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1159,(R (R (R Z5644 u90 90) u112 112) u124 124),Z1159,Z1159⟩,⟨(R u43 Z2212 43),(R Z7508 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u16 Z364 16),(R Z4976 u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1494 93),Z6314,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7782,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3325⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z5204,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨Z1771,(R Z6908 u70 70),Z1771,Z1771⟩,Z2648,Z3710⟩,⟨⟨(R u92 Z1017 92),(R Z5306 u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2006,(R Z7215 u88 88),Z2006,Z2006⟩,Z2821,(R Z4102 u112 112)⟩⟩,⟨⟨⟨Z187,(R Z4786 u90 90),Z187,Z187⟩,⟨Z1205,Z5798,Z1205,Z1205⟩,⟨(R u107 Z2241 107),(R Z7576 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z434 65),Z4996,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1518 93),(R Z6599 u64 64),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2509 113),(R Z7848 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3439⟩,⟨⟨(R u16 Z784 16),(R Z5222 u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1847,(R (R Z6947 u70 70) u88 88),Z1847,Z1847⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨(R u93 Z1076 93),(R Z5358 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2052,Z7262,Z2052,Z2052⟩,Z2846,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4450 u90 90) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R Z5476 u112 112),Z1110,Z1110⟩,⟨Z2087,(R Z7425 u88 88),Z2087,Z2087⟩,(R Z2890 u88 88)⟩,⟨⟨Z323,Z4922,Z323,Z323⟩,⟨Z1315,(R Z5855 u112 112),Z1315,Z1315⟩,⟨(R u45 Z2312 45),(R Z7655 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3201⟩,⟨⟨(R u43 Z531 43),Z5038,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1603 96),Z6784,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2549 113),Z3545⟩,⟨⟨(R Z931 u90 90),Z5251,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u45 Z1905 45),(R (R Z6980 u70 70) u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2771,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4706 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5580 u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2176,(R Z7460 u64 64),Z2176,Z2176⟩,Z2965⟩,⟨⟨Z349,Z4952,Z349,Z349⟩,⟨(R u92 Z1389 92),(R Z6044 u70 70),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2330 45),Z7699,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨(R Z613 u80 80),(R Z5054 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 (R u92 Z1664 92) 96),Z6848,(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,(R u113 Z2604 113),Z3635⟩,⟨⟨Z989,Z5290,Z989,Z989⟩,⟨Z1975,(R (R Z7030 u64 64) u70 70),Z1975,Z1975⟩,Z2792,Z3884⟩⟩,⟨⟨⟨Z164,Z4750,Z164,Z164⟩,⟨Z1186,(R Z5648 u90 90),Z1186,Z1186⟩,⟨(R u43 Z2225 43),Z7534,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z369,(R Z4982 u90 90),Z369,Z369⟩,⟨(R u93 Z1501 93),(R Z6356 u88 88),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7792,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3351⟩,⟨⟨Z750,Z5208,Z750,Z750⟩,⟨Z1777,(R (R Z6916 u64 64) u70 70),Z1777,Z1777⟩,Z2661,Z3718⟩,⟨⟨(R u92 Z1024 92),(R Z5311 u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2020,(R Z7230 u88 88),Z2020,Z2020⟩,Z2831,(R Z4111 u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4798,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1214,(R Z5809 u112 112),Z1214,Z1214⟩,⟨(R u43 Z2245 43),Z7598,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z455,Z5000,Z455,Z455⟩,⟨(R u14 Z1538 14),(R Z6650 u64 64),(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u113 Z2513 113),Z3460⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z5230 u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1856,(R (R Z6958 u64 64) u70 70),Z1856,Z1856⟩,(R u113 Z2712 113),Z3799⟩,⟨⟨Z1091,(R Z5392 u112 112),Z1091,Z1091⟩,⟨Z2057,Z7270,Z2057,Z2057⟩,Z2856,(R Z4234 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R (R Z5409 u112 112) u124 124),Z1099,Z1099⟩,⟨Z2064,Z7398,Z2064,Z2064⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z4833 u90 90) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1224,(R Z5828 u112 112),Z1224,Z1224⟩,⟨(R u43 Z2250 43),(R Z7611 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3158⟩,⟨⟨(R u14 Z478 14),Z5027,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u96 Z1560 96),(R Z6717 u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2519 113),Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5235 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R Z6964 u70 70),Z1879,Z1879⟩,(R u113 Z2725 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R Z5499 u112 112),Z1115,Z1115⟩,⟨(R Z2097 u112 112),(R (R Z7433 u64 64) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u113 Z2921 113)⟩,⟨⟨Z333,Z4929,Z333,Z333⟩,⟨Z1326,(R Z5864 u112 112),Z1326,Z1326⟩,⟨(R u109 Z2317 109),(R Z7663 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3207⟩,⟨⟨(R u107 Z556 107),Z5043,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1608 96),Z6798,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2554 113),Z3566⟩,⟨⟨Z941,Z5256,Z941,Z941⟩,⟨Z1939,(R Z7001 u70 70),Z1939,Z1939⟩,Z2777,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1152,(R (R Z5622 u90 90) u124 124),Z1152,Z1152⟩,⟨Z2201,Z7484,Z2201,Z2201⟩,(R Z2993 u124 124)⟩,⟨⟨Z354,Z4965,Z354,Z354⟩,⟨Z1398,(R Z6068 u70 70),Z1398,Z1398⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7771,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3292⟩,⟨⟨(R u109 Z659 109),(R Z5195 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6883 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2616 113),Z3680⟩,⟨⟨Z996,Z5299,Z996,Z996⟩,⟨(R Z1991 u70 70),Z7143,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2807,Z4056⟩⟩,⟨⟨⟨Z179,Z4772,Z179,Z179⟩,⟨Z1192,(R (R Z5699 u112 112) u124 124),Z1192,Z1192⟩,⟨(R u107 Z2230 107),(R Z7563 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4987 u90 90),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1509 93),(R Z6476 u88 88),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2490 49),(R Z7814 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3382⟩,⟨⟨(R Z774 u80 80),Z5215,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1784,(R Z6937 u70 70),Z1784,Z1784⟩,Z2673,Z3758⟩,⟨⟨(R u92 Z1035 92),Z5336,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2044,Z7246,Z2044,Z2044⟩,Z2836,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4296 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,Z5427,Z1103,Z1103⟩,⟨Z2069,(R Z7411 u88 88),Z2069,Z2069⟩,Z2872⟩,⟨⟨(R u14 Z262 14),(R Z4889 u112 112),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1254,(R Z5838 u112 112),Z1254,Z1254⟩,⟨(R u107 Z2277 107),(R Z7629 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5031 u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1591,(R Z6726 u70 70),Z1591,Z1591⟩,(R u49 Z2523 49),Z3501⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5241 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,(R (R Z6970 u64 64) u70 70),Z1885,Z1885⟩,Z2749,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4656 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R (R Z5516 u90 90) u112 112),Z1130,Z1130⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7453,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨Z340,(R Z4934 u124 124),Z340,Z340⟩,⟨(R Z1333 u28 28),(R Z5868 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2323 109),(R Z7678 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3211⟩,⟨⟨(R u16 Z576 16),(R Z5047 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1612 93),Z6810,(R u93 Z1612 93),(R u93 Z1612 93)⟩,(R u113 Z2558 113),Z3578⟩,⟨⟨Z980,Z5281,Z980,Z980⟩,⟨Z1959,(R Z7007 u70 70),Z1959,Z1959⟩,Z2782,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,(R (R Z5638 u90 90) u112 112),Z1156,Z1156⟩,⟨Z2205,Z7497,Z2205,Z2205⟩,(R Z2997 u90 90)⟩,⟨⟨Z359,Z4973,Z359,Z359⟩,⟨(R u92 Z1447 92),Z6300,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2360 109),(R Z7775 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5201,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1755,(R Z6903 u70 70),Z1755,Z1755⟩,Z2645,Z3690⟩,⟨⟨Z1005,(R Z5303 u112 112),Z1005,Z1005⟩,⟨(R Z1995 u70 70),Z7200,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2818,Z4096⟩⟩,⟨⟨⟨Z184,(R Z4781 u124 124),Z184,Z184⟩,⟨(R Z1196 u88 88),(R Z5791 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u107 Z2238 107),(R Z7570 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4993,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1515 93),Z6572,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2506 113),(R Z7829 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3418⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z5219 u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u107 Z1828 107),(R Z6944 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2678 u124 124),Z3762⟩,⟨⟨(R Z1064 u29 29),(R (R Z5349 u90 90) u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2049,Z7259,Z2049,Z2049⟩,Z2840,(R Z4202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z5449 u112 112),Z1107,Z1107⟩,⟨Z2079,Z7419,Z2079,Z2079⟩,Z2883⟩,⟨⟨Z300,(R Z4897 u112 112),Z300,Z300⟩,⟨Z1312,(R Z5846 u112 112),Z1312,Z1312⟩,⟨(R u45 Z2307 45),(R (R Z7642 u64 64) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3195⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5035,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u96 (R u93 Z1600 93) 96),(R Z6763 u64 64),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨Z921,(R Z5245 u90 90),Z921,Z921⟩,⟨Z1889,(R (R Z6975 u70 70) u88 88),Z1889,Z1889⟩,Z2762,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4700 u112 112) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5577 u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7457,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2958⟩,⟨⟨Z346,(R Z4939 u90 90),Z346,Z346⟩,⟨(R Z1384 u28 28),(R Z5984 u88 88),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3237⟩,⟨⟨(R u92 Z605 92),(R Z5051 u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1618,(R Z6824 u88 88),Z1618,Z1618⟩,(R u49 Z2591 49),Z3620⟩,⟨⟨Z985,Z5286,Z985,Z985⟩,⟨Z1969,(R Z7018 u70 70),Z1969,Z1969⟩,Z2786,Z3881⟩⟩,⟨⟨⟨Z139,Z4747,Z139,Z139⟩,⟨Z1160,(R (R Z5645 u90 90) u112 112),Z1160,Z1160⟩,⟨(R u43 Z2213 43),(R Z7510 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z365,Z4977,Z365,Z365⟩,⟨(R u93 Z1497 93),Z6316,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7786 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3326⟩,⟨⟨(R u14 Z696 14),(R Z5205 u124 124),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1772,(R Z6909 u70 70),Z1772,Z1772⟩,Z2649,Z3713⟩,⟨⟨Z1018,(R Z5307 u124 124),Z1018,Z1018⟩,⟨Z2015,Z7218,Z2015,Z2015⟩,Z2822,(R Z4104 u112 112)⟩⟩,⟨⟨⟨Z190,(R Z4794 u112 112),Z190,Z190⟩,⟨Z1207,(R Z5802 u112 112),Z1207,Z1207⟩,⟨Z2242,(R (R Z7577 u64 64) u88 88),Z2242,Z2242⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z437 65),(R Z4997 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,(R Z6600 u64 64),Z1519,Z1519⟩,⟨(R u113 Z2510 113),(R Z7850 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩,⟨⟨(R u16 Z786 16),Z5223,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1849,(R Z6950 u70 70),Z1849,Z1849⟩,(R u49 Z2688 49),Z3773⟩,⟨⟨(R u93 Z1077 93),Z5359,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2053,Z7263,Z2053,Z2053⟩,Z2847,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4452 u90 90) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,Z5481,Z1111,Z1111⟩,⟨Z2088,(R Z7426 u88 88),Z2088,Z2088⟩,(R Z2891 u88 88)⟩,⟨⟨Z328,Z4923,Z328,Z328⟩,⟨Z1316,(R Z5856 u112 112),Z1316,Z1316⟩,⟨(R u109 Z2313 109),(R Z7656 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3202⟩,⟨⟨(R u107 Z542 107),(R Z5039 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 Z1604 96),Z6788,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2550 113),Z3546⟩,⟨⟨Z932,Z5252,Z932,Z932⟩,⟨(R u109 Z1918 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2772,Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4708 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5593 u90 90) u112 112),Z1148,Z1148⟩,⟨Z2177,Z7464,Z2177,Z2177⟩,Z2966⟩,⟨⟨Z350,Z4954,Z350,Z350⟩,⟨(R u92 Z1390 92),(R Z6052 u70 70),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2331 45),Z7703,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5055 u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),Z6851,(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,(R u113 Z2605 113),Z3637⟩,⟨⟨Z990,Z5291,Z990,Z990⟩,⟨Z1981,(R Z7032 u70 70),Z1981,Z1981⟩,Z2795,Z3885⟩⟩,⟨⟨⟨Z172,Z4768,Z172,Z172⟩,⟨Z1187,(R Z5675 u112 112),Z1187,Z1187⟩,⟨(R u107 Z2226 107),Z7537,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u16 Z370 16),(R Z4983 u90 90),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1503 93),Z6384,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7793 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3353⟩,⟨⟨Z761,(R Z5209 u90 90),Z761,Z761⟩,⟨Z1779,(R Z6932 u70 70),Z1779,Z1779⟩,Z2664,Z3719⟩,⟨⟨Z1025,Z5312,Z1025,Z1025⟩,⟨Z2021,(R Z7234 u88 88),Z2021,Z2021⟩,Z2832,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4808 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1217,(R Z5810 u112 112),Z1217,Z1217⟩,⟨(R u43 Z2246 43),Z7601,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z459,Z5001,Z459,Z459⟩,⟨(R u14 Z1539 14),Z6692,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2514 113),Z3464⟩,⟨⟨(R u16 Z795 16),Z5231,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1866,(R (R Z6959 u70 70) u88 88),Z1866,Z1866⟩,(R u113 Z2714 113),Z3800⟩,⟨⟨Z1095,Z5393,Z1095,Z1095⟩,⟨Z2058,(R Z7271 u64 64),Z2058,Z2058⟩,Z2859,(R Z4236 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z5410 u112 112),Z1100,Z1100⟩,⟨Z2065,(R Z7399 u88 88),Z2065,Z2065⟩,Z2867⟩,⟨⟨(R u65 Z239 65),(R Z4844 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1225 u32 32),(R (R Z5829 u112 112) u124 124),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u43 Z2252 43),Z7614,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z483,Z5028,Z483,Z483⟩,⟨Z1572,(R Z6718 u70 70),Z1572,Z1572⟩,(R u113 Z2520 113),Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5238 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,(R Z6966 u70 70),Z1882,Z1882⟩,(R u113 Z2726 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4604 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,(R (R Z5500 u112 112) u124 124),Z1120,Z1120⟩,⟨(R Z2099 u112 112),Z7435,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u113 Z2924 113)⟩,⟨⟨Z334,Z4931,Z334,Z334⟩,⟨Z1327,(R Z5865 u112 112),Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R (R Z7666 u64 64) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3208⟩,⟨⟨(R u107 Z557 107),(R Z5044 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1609 93),Z6801,(R u93 Z1609 93),(R u93 Z1609 93)⟩,(R u113 Z2555 113),Z3570⟩,⟨⟨Z959,Z5257,Z959,Z959⟩,⟨Z1943,(R Z7002 u70 70),Z1943,Z1943⟩,Z2778,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4738 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1153,(R (R Z5627 u90 90) u112 112),Z1153,Z1153⟩,⟨Z2202,(R Z7485 u64 64),Z2202,Z2202⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R u16 Z355 16),(R Z4966 u90 90),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1412,(R (R Z6100 u64 64) u70 70),Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z7772,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5196,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1731,(R (R Z6889 u70 70) u88 88),Z1731,Z1731⟩,(R u113 Z2617 113),Z3683⟩,⟨⟨Z999,(R Z5300 u124 124),Z999,Z999⟩,⟨(R Z1992 u70 70),(R Z7144 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2810,(R Z4070 u90 90)⟩⟩,⟨⟨⟨Z180,Z4778,Z180,Z180⟩,⟨Z1193,(R Z5700 u112 112),Z1193,Z1193⟩,⟨(R u107 Z2233 107),(R Z7566 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4988 u90 90) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u93 Z1510 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2491 49),Z7815,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3388⟩,⟨⟨(R Z775 u80 80),Z5216,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1789 43),(R Z6938 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2675 u124 124),Z3759⟩,⟨⟨(R Z1038 u88 88),(R Z5343 u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2046,(R Z7247 u64 64),Z2046,Z2046⟩,Z2837,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4298,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,(R Z5435 u90 90),Z1104,Z1104⟩,⟨Z2072,Z7412,Z2072,Z2072⟩,Z2877⟩,⟨⟨Z263,(R Z4894 u112 112),Z263,Z263⟩,⟨(R u93 Z1292 93),(R Z5843 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7632 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z507 u78 78),Z5032,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1592,(R Z6727 u70 70),Z1592,Z1592⟩,(R u49 Z2525 49),Z3505⟩,⟨⟨Z883,(R (R Z5242 u90 90) u112 112),Z883,Z883⟩,⟨Z1886,(R (R Z6971 u70 70) u88 88),Z1886,Z1886⟩,Z2750,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4676 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R Z5527 u112 112),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7454,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨Z341,Z4935,Z341,Z341⟩,⟨Z1360,(R Z5869 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z7680 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z589 u28 28),(R (R Z5048 u112 112) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1613 93),Z6814,(R u93 Z1613 93),(R u93 Z1613 93)⟩,(R u49 Z2576 49),Z3579⟩,⟨⟨Z982,(R Z5282 u124 124),Z982,Z982⟩,⟨Z1962,(R (R Z7008 u64 64) u70 70),Z1962,Z1962⟩,Z2783,Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4744,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1157,(R Z5639 u90 90),Z1157,Z1157⟩,⟨Z2206,(R Z7504 u88 88),Z2206,Z2206⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z360,(R Z4974 u112 112),Z360,Z360⟩,⟨(R u96 (R u92 Z1456 92) 96),(R Z6302 u88 88),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u109 Z2361 109),Z7778,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z5202,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1756,(R Z6904 u70 70),Z1756,Z1756⟩,Z2646,Z3707⟩,⟨⟨Z1008,(R (R Z5304 u112 112) u124 124),Z1008,Z1008⟩,⟨Z1996,(R Z7201 u64 64),Z1996,Z1996⟩,Z2819,Z4098⟩⟩,⟨⟨⟨Z185,Z4782,Z185,Z185⟩,⟨(R Z1198 u88 88),Z5792,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2239 107),(R Z7571 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4994,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1516 93),(R Z6597 u64 64),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2507 113),(R Z7836 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z5220,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1833,(R (R Z6945 u64 64) u70 70),Z1833,Z1833⟩,(R Z2679 u124 124),Z3763⟩,⟨⟨Z1065,Z5355,Z1065,Z1065⟩,⟨Z2050,Z7260,Z2050,Z2050⟩,Z2841,(R Z4204 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4352 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5473,Z1108,Z1108⟩,⟨Z2082,(R Z7422 u64 64),Z2082,Z2082⟩,(R Z2888 u88 88)⟩,⟨⟨Z310,Z4903,Z310,Z310⟩,⟨Z1313,(R Z5853 u112 112),Z1313,Z1313⟩,⟨(R u45 Z2309 45),(R Z7652 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3197⟩,⟨⟨Z512,Z5036,Z512,Z512⟩,⟨(R u96 (R u93 Z1601 93) 96),Z6779,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u49 Z2529 49),Z3519⟩,⟨⟨Z928,(R Z5246 u90 90),Z928,Z928⟩,⟨Z1890,(R (R Z6977 u70 70) u88 88),Z1890,Z1890⟩,Z2768,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4702 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5578 u112 112) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2155,Z7458,Z2155,Z2155⟩,Z2959⟩,⟨⟨Z347,(R Z4947 u112 112),Z347,Z347⟩,⟨(R Z1385 u28 28),Z6012,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2328 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3242⟩,⟨⟨(R u92 Z607 92),Z5052,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z6825 u88 88),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,(R u113 Z2602 113),Z3632⟩,⟨⟨Z986,(R Z5287 u112 112),Z986,Z986⟩,⟨Z1970,(R (R Z7021 u64 64) u70 70),Z1970,Z1970⟩,Z2787,Z3882⟩⟩,⟨⟨⟨Z141,(R Z4748 u124 124),Z141,Z141⟩,⟨Z1163,(R (R Z5646 u90 90) u112 112),Z1163,Z1163⟩,⟨(R u43 Z2214 43),(R (R Z7511 u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z366,Z4978,Z366,Z366⟩,⟨(R u93 Z1498 93),Z6332,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7789,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3337⟩,⟨⟨Z724,Z5206,Z724,Z724⟩,⟨Z1774,(R Z6912 u70 70),Z1774,Z1774⟩,Z2650,Z3715⟩,⟨⟨Z1019,Z5308,Z1019,Z1019⟩,⟨Z2017,Z7219,Z2017,Z2017⟩,Z2823,(R Z4109 u124 124)⟩⟩,⟨⟨⟨Z191,Z4795,Z191,Z191⟩,⟨Z1208,(R Z5807 u112 112),Z1208,Z1208⟩,⟨(R u43 Z2243 43),Z7584,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z440 65),Z4998,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u14 Z1536 14),(R Z6626 u64 64),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2511 113),(R Z7851 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z5226,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1850,(R Z6954 u70 70),Z1850,Z1850⟩,(R u49 Z2694 49),Z3794⟩,⟨⟨(R u93 Z1082 93),Z5362,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2054,(R Z7264 u64 64),Z2054,Z2054⟩,Z2850,Z4224⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4494 u112 112),Z35,Z35⟩,⟨Z1112,(R Z5483 u112 112),Z1112,Z1112⟩,⟨Z2091,(R Z7429 u88 88),Z2091,Z2091⟩,(R Z2892 u88 88)⟩,⟨⟨Z329,(R Z4924 u90 90),Z329,Z329⟩,⟨Z1317,(R Z5857 u124 124),Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R Z7657 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3203⟩,⟨⟨(R u107 Z545 107),Z5040,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1605 96),(R Z6792 u64 64),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2551 113),Z3547⟩,⟨⟨(R Z933 u90 90),(R Z5253 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1924 109),(R Z6983 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2774,Z3863⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4734,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R Z5597 u90 90),Z1149,Z1149⟩,⟨Z2178,Z7465,Z2178,Z2178⟩,Z2971⟩,⟨⟨Z351,(R Z4961 u112 112),Z351,Z351⟩,⟨(R u92 Z1391 92),(R (R Z6054 u70 70) u88 88),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2332 45),(R Z7704 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5056,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6855 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2612 113),Z3639⟩,⟨⟨Z992,(R Z5293 u112 112),Z992,Z992⟩,⟨Z1983,(R (R Z7033 u64 64) u70 70),Z1983,Z1983⟩,Z2796,Z3886⟩⟩,⟨⟨⟨Z173,Z4769,Z173,Z173⟩,⟨Z1188,(R Z5682 u112 112),Z1188,Z1188⟩,⟨(R u107 Z2227 107),(R Z7538 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z372,(R Z4984 u90 90),Z372,Z372⟩,⟨(R u93 Z1504 93),(R Z6404 u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7795 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3357⟩,⟨⟨Z762,Z5210,Z762,Z762⟩,⟨Z1780,(R Z6933 u70 70),Z1780,Z1780⟩,Z2666,Z3722⟩,⟨⟨(R u92 Z1029 92),(R Z5322 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2032,(R Z7236 u88 88),Z2032,Z2032⟩,Z2833,Z4114⟩⟩,⟨⟨⟨Z218,Z4814,Z218,Z218⟩,⟨Z1220,(R Z5818 u112 112),Z1220,Z1220⟩,⟨(R u43 Z2247 43),Z7603,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u14 Z471 14),Z5022,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R Z6710 u64 64),(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u113 Z2515 113),Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5232 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R Z6960 u70 70),Z1875,Z1875⟩,(R u113 Z2718 113),Z3810⟩,⟨⟨Z1096,(R Z5398 u112 112),Z1096,Z1096⟩,⟨Z2060,(R Z7289 u64 64),Z2060,Z2060⟩,(R Z2861 u64 64),Z4240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23399 ok23399)
