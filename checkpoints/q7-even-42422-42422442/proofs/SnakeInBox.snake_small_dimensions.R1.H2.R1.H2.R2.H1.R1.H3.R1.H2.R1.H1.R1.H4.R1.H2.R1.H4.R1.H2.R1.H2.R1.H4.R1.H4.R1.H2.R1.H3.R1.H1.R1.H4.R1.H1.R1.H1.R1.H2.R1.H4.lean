import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 1008922873085821012) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 1044942876427747396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 34638441930803) (lf 7600977387255553949740) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 6051171642093026263048) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 8707800042780114944038) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12416458903) (lf 15033172035) (lf 12416458903) (lf 12416458903)) (node (lf 35738356244535) (lf 14228095060) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 738668406630367244) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 1153052359107919932) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 352291) (lf 123158389555296) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 1008908579434659898) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 7674584203072756809742) (lf 1990885) (lf 1990885)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12684992683) (lf 7379562412976084877352) (lf 12684992683) (lf 12684992683)) (node (lf 1062970472298815690) (lf 140752454746120) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846282987) (lf 7010510435711887654948) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080497671) (lf 3506559) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 7010501413119470108680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194321) (lf 1153025969620500522) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878685320413320) (lf 1080971125167358006) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575583) (lf 8855274924974350483510) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 765702099425329164) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 1153035866970128452) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026913085091496068) (lf 6862963501421172195358) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 7822347334334842257472) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 8560226076996030562318) (lf 7852597349) (lf 7852597349)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 1564815) (lf 1008898683830009896) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 1004417077119418404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 8560136017098110894116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 149538950184968) (lf 107212987924510) (lf 149538950184968) (lf 149538950184968)) (node (lf 34638710399027) (lf 109964048269376) (lf 34638710399027) (lf 34638710399027)) (node (lf 974919) (lf 1153014972222357512) (lf 974919) (lf 974919)) (node (lf 16846348531) (lf 8707709980683172020280) (lf 16846348531) (lf 16846348531))) (node (node (lf 14832378005) (lf 1080971125838446656) (lf 14832378005) (lf 14832378005)) (node (lf 175926223028284) (lf 1008906380142968886) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810645) (lf 936849882931986444) (lf 1810645) (lf 1810645)) (lf 115457101795695841518534718)) (node (node (lf 57727112241189) (lf 10604183582) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 1144019866925072448) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 846766900637040676) (lf 16443547813) (lf 16443547813)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 131954281644200) (lf 7600878308063751618604) (lf 131954281644200) (lf 131954281644200)) (node (lf 53331750395977) (lf 140753058463827) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 8781713118765142343716) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080563219) (lf 1144021519279570988) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029082) (lf 113263388508236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002143725928598) (lf 1153024867827154952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615636) (lf 1153025970828460092) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 9371810782835944980538) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 140751447654412) (lf 123709622460577) (lf 123709622460577)) (lf 141304291786976)) (node (node (lf 128105521160357) (lf 864777997927317534) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1098979474886524984) (lf 15503777959) (lf 15503777959)) (lf 3178813)))) (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 1144030862041382996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 1071971071261786192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407855638) (lf 9371864818334892130348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322191048) (lf 7010402333927667777544) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913489) (lf 8781695105466144456742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563942549) (lf 983075) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956087) (lf 15033401440) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 855761998686830604) (lf 614427) (lf 614427)) (node (lf 13872496542763149099064) (lf 1153029269497610302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400995) (lf 1144046259834699888) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1153012773601722382) (lf 1990887) (lf 1990887)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 864783495753891880) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 140752454795278) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 1153012775078117412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 13087522846) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 12214829110) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1153011673687425032) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177937) (lf 1153035865225297962) (lf 16175177937) (lf 16175177937))) (node (node (lf 3959676955) (lf 107214598504502) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866551) (lf 7822284278442500816950) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 1062939679260966924) (lf 2056347) (lf 2056347)) (node (lf 68727329366077) (lf 1153055658179723332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10847144904496058220550) (lf 8855211861385427648542) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 9371873836529263165504) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1153049057485979662) (lf 7315693605) (lf 7315693605)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 16040419471) (lf 105564659515436) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 140751649833016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 7674701308757696561188) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 918841537642201128) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 123158187999296) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777875) (lf 6936804508817045258248) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 7674728341350577111096) (lf 2007157) (lf 2007157))) (node (node (lf 120958896832666) (lf 1144019866924613667) (lf 120958896832666) (lf 120958896832666)) (node (lf 141300197744829) (lf 9372026953419035902006) (lf 141300197744829) (lf 141300197744829)) (node (lf 1040479) (lf 1062952873400696844) (lf 1040479) (lf 1040479)) (lf 141304358953199)) (node (node (lf 31338833158153) (lf 7084369466302363254814) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 927851482454802504) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 140748495519780) (lf 7449944167) (lf 7449944167)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 7379535393577343860780) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223437) (lf 140753326932063) (lf 6510223437) (lf 6510223437)) (node (lf 16175194347) (lf 1153014974235623462) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302679) (lf 13087752250) (lf 1302679) (lf 1302679)) (node (lf 1548349) (lf 13691191372) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 7674728314962298044424) (lf 8120901717) (lf 8120901717)) (node (lf 8121147507) (lf 1153029269363392572) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140077751713934) (lf 112163273244748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 7600977394952135344186) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 1071986461069115404) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1157564758318907584)) (node (node (lf 15637749897) (lf 900806794946347038) (lf 15637749897) (lf 15637749897)) (node (lf 99740291179273090748661770) (lf 8265096221399022469198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 1044938478381236284) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 11275305000) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 1144037459111116896) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1099005863165591656) (lf 7449976939) (lf 7449976939))) (node (node (lf 909820593553129611) (lf 3416479) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107957911) (lf 1080958476622889004) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 7674512142180183867400) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662138960) (lf 1153019372550635562) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416458889) (lf 1335420) (lf 12416458889) (lf 12416458889)) (node (lf 69823216705567) (lf 139654083887216) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 140747017928716) (lf 1810643) (lf 1810643)) (node (lf 8389615723) (lf 8707908142365311565886) (lf 8389615723) (lf 8389615723))) (node (node (lf 10773348923201055662114) (lf 139651063988348) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8412670172895966150788) (lf 900825486644019264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 7674674275065304383502) (lf 1925315) (lf 1925315)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 8265042157312772997160) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 122609506451536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 8707628904894762926116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892837519) (lf 864777994370547742) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023593) (lf 112162668904506) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002017000365523092) (lf 7010510420318724866056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952529) (lf 1153055656434892842) (lf 17248952529) (lf 17248952529))) (node (node (lf 1532059) (lf 954870335869190202) (lf 1532059) (lf 1532059)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 140748628738060) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 1153055658985029712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282290311) (lf 100066161770526) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 954868682440998976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 1153014973027663892) (lf 15906709733) (lf 15906709733)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 1581229) (lf 116559775957036) (lf 1581229) (lf 1581229)) (node (lf 62127843434573) (lf 140752455172156) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218401956012) (lf 8560226089090658467876) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1243039678052057092) (lf 107213659013160) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105016045559987) (lf 139650862661696) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777815) (lf 8560117987306438590472) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 8707908139066776682552) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 34636696870927) (lf 954873085252239432) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953559225) (lf 7379562422871689527354) (lf 12953559225) (lf 12953559225)) (node (lf 2089183) (lf 140750239547404) (lf 2089183) (lf 2089183)) (lf 9445881521099733975230)) (node (node (lf 11342766245) (lf 819742001921966110) (lf 11342766245) (lf 11342766245)) (node (lf 128107668971721) (lf 8855392028460266979400) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 936842191719497770) (lf 6912794663) (lf 6912794663)) (lf 3227955))) (node (node (node (lf 4899282953) (lf 3178869) (lf 4899282953) (lf 4899282953)) (node (lf 133602945163411) (lf 837764096744439852) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965257) (lf 738665108095467528) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 8560136018197622521894) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311917) (lf 123159127523406) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272277) (lf 8781587002582412951560) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 1153035866433257532) (lf 8523800631) (lf 8523800631))) (node (node (lf 12953329823) (lf 1008922877850550356) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128261) (lf 927843786141843514) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 140753863868428) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 10994736881380184383522) (lf 1008893186271871006) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15772278987) (lf 1008919574282502222) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 882809991307231294) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 7084387486198430908456) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629957) (lf 1004403881100640264) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 140753864228980) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 135802505322675) (lf 105565330604086) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 8781496949281563050026) (lf 16175194349) (lf 16175194349))) (node (node (lf 972865490509791368) (lf 900827140072210486) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691405471) (lf 7084387493895012302902) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827019) (lf 103364830920716) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 1153052359242137662) (lf 8523833403) (lf 8523833403))) (node (node (lf 95119098552453) (lf 8855193846986918133790) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 8855355995265201438784) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 1153024868229808142) (lf 1597603) (lf 1597603)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 1958059) (lf 8265069178910537269288) (lf 1958059) (lf 1958059)) (node (lf 114912858300559) (lf 134155385176180) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 7674674287159932289060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435940873) (lf 1008913529518686238) (lf 5435940873) (lf 5435940873)) (node (lf 12416639145) (lf 131953878499386) (lf 12416639145) (lf 12416639145)) (node (lf 729111) (lf 1153012773199069192) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 1153025970157371442) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 9371810785588751548574) (lf 8265069186607118663734) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305045) (lf 1062942977795899404) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 1153052362329145452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 112160789856286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485861384) (lf 9371954901322555981888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 8707908119275567382548) (lf 16443613413) (lf 16443613413)) (lf 3227943))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 1974465) (lf 11543740460) (lf 1974465) (lf 1974465)) (node (lf 5436465225) (lf 140751650029648) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 8707908128071660404772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220741) (lf 918841537910636588) (lf 1220741) (lf 1220741)) (node (lf 102816351084699) (lf 131954818023496) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 1153022668803866632) (lf 1826967) (lf 1826967)) (node (lf 13724936103172250566740) (lf 1153052358839484472) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10551960982613777367054) (lf 1080973874818842696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953526433) (lf 8265006138411358617658) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738600517712) (lf 1044949469739221004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358904033)) (node (node (lf 12416524453) (lf 7379562407478526738462) (lf 12416524453) (lf 12416524453)) (node (lf 8560226109437932765320) (lf 109959485259848) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 140749435043890) (lf 15638257831) (lf 15638257831)) (lf 3506487))) (node (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (node (lf 1089971177395601554) (lf 8855337969871575646252) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595533) (lf 855758700151930888) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 8560145025396877279270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805764245) (lf 13826023502) (lf 10805764245) (lf 10805764245)) (node (lf 12685107373) (lf 139651802185806) (lf 12685107373) (lf 12685107373)) (node (lf 1843417) (lf 8781695088973470040072) (lf 1843417) (lf 1843417)) (node (lf 17114783927) (lf 1153049060572987452) (lf 17114783927) (lf 17114783927))) (node (node (lf 15101075617) (lf 116561319788628) (lf 15101075617) (lf 15101075617)) (node (lf 117111747322053) (lf 954865383906115642) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 1062937482520002574) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 12550774955) (lf 94569274638376) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710789) (lf 113258020143182) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 1071961175657136190) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 12550758539) (lf 109962437656616) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 1080980467123880020) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461640) (lf 140750643003460) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 7822338316140471222316) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 6124958618387998687240) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 8781587019075087368230) (lf 1974385) (lf 1974385))) (node (node (lf 12416376969) (lf 15033983072) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244511) (lf 139652204838996) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 747675606019325964) (lf 680011) (lf 680011)) (node (lf 13872496543863466164280) (lf 1153055657642852412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 9371954898024021098554) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 8707601871202370748430) (lf 1876163) (lf 1876163)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 15906218155) (lf 7600923341861002149928) (lf 15906218155) (lf 15906218155)) (node (lf 1062970472097464516) (lf 17181597708) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 7674593222366639472676) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301854223) (lf 3539327) (lf 5301854223) (lf 5301854223)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 7674584199774221926408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 7674728333653995716650) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269787) (lf 100063611633699) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 9371783759039157452854) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 846766893925957644) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 8707908145663846449220) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026915284114751620) (lf 7379472335485979164702) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 8265069192104676802624) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 8707800029585975410702) (lf 7047258181) (lf 7047258181)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1958079) (lf 1144006672785571880) (lf 1958079) (lf 1958079)) (node (lf 8191291231262545068174) (lf 140752454975524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 8707709969688055742500) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 1144021518340046878) (lf 1204243) (lf 1204243)) (node (lf 34638710399019) (lf 112163071557696) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 6789203534629336137736) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 1153024871048380472) (lf 16577880243) (lf 16577880243))) (node (node (lf 103364831690900) (lf 105564055994432) (lf 103364831690900) (lf 103364831690900)) (node (lf 175926223028280) (lf 1008906380411404342) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810637) (lf 140749836845068) (lf 1810637) (lf 1810637)) (lf 141304358985975)) (node (node (lf 31338833174537) (lf 10604216350) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 1144019866925105216) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 855774099891798052) (lf 15369543845) (lf 15369543845)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 140753058463839) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 1153051257985663012) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080563207) (lf 12215148598) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150619963546) (lf 116561923440716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 7674728343549600366652) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191075032088930599054) (lf 1008918477656555596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 8265042167208377647162) (lf 581699) (lf 581699)) (node (lf 141302345441441) (lf 1062977062656868364) (lf 141302345441441) (lf 141302345441441)) (lf 141304291786944)) (node (node (lf 128104447385737) (lf 864777998195752990) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 1008918474770874444) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 140749837697080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244349)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 33538124898341) (lf 123156577386536) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 1080987063925211232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 1098992669026058320) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 927836089292013612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118984) (lf 7674485120582419595272) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 1153049059096592422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416360585) (lf 1335416) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 936826793187459084) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 8560226103384309628990) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 13087244408) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 7600959383852160712768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 7674611224670521081870) (lf 1892547) (lf 1892547)) (lf 3326221))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 15906218149) (lf 9371810772940340330536) (lf 15906218149) (lf 15906218149)) (node (lf 61028197556239) (lf 116010826072120) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 6936741473815424745508) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558569) (lf 139650191573046) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 6272640657369000624136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 9003056036550084984874) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302683) (lf 107214598537270) (lf 1302683) (lf 1302683)) (node (lf 12819325087) (lf 864791192066850870) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 1071946878649925644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329235005) (lf 1153049061915164752) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811120682653817520134) (lf 774706005379743774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1153051256509267982) (lf 7852564549) (lf 7852564549)) (lf 3195173))) (node (node (node (lf 882795696851320965) (lf 3178857) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16040583311) (lf 109962706092076) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 140752455139384) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 8560145024297365651492) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 131954281152576) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 7010591485112017682440) (lf 1827033) (lf 1827033)) (node (lf 68727597867123) (lf 8560226100085774745656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 120958896783508) (lf 1144021520621748288) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953575609) (lf 100063880609846) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 1071960072789655564) (lf 778271) (lf 778271)) (lf 141304358953151)) (node (node (lf 57728185999397) (lf 7379517371482252951582) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 927851482723237960) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 936839992696242214) (lf 7047274567) (lf 7047274567)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 7527109346167288709164) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7583965261) (lf 140753327874156) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 8560118003799113007142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237127) (lf 12886237248) (lf 1237127) (lf 1237127)) (node (lf 35738222026797) (lf 13691224140) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288969) (lf 1153029265873731592) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 8560226102284798001212) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319071) (lf 112163273277516) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 8265060181606887161914) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 1099008059235991564) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141303352131776)) (node (node (lf 8560118005452542083208) (lf 8265060166213724373022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893214411) (lf 954876378753957966) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 1062952876890751036) (lf 62129454227529) (lf 62129454227529)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 139649252048936) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510062301381) (lf 1144037459111149664) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 140753058922600) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489035) (lf 3441021) (lf 5167489035) (lf 5167489035)) (node (lf 135802102669491) (lf 9372026947921477763116) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 846764700003172360) (lf 696403) (lf 696403)) (node (lf 1657386792527921232) (lf 7674692304856976687146) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14563942537) (lf 1015875) (lf 14563942537) (lf 14563942537)) (node (lf 69823216672799) (lf 1015928) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 140747420631052) (lf 1810635) (lf 1810635)) (node (lf 8389615675) (lf 1153049060707205182) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274378863047984037892) (lf 92369580261406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 900825486912454720) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1153022669206519822) (lf 1925283) (lf 1925283)) (lf 3522833))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1400999) (lf 900812292772921384) (lf 1400999) (lf 1400999)) (node (lf 100949364644900102929432590) (lf 127557510103144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 8781415881189735350308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11511308769138242404392) (lf 113262180548666) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729171) (lf 7674593206973476683784) (lf 729171) (lf 729171)) (node (lf 9445818464107210014928) (lf 8707709977384637136946) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671579283) (lf 1008908582051905594) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 900819989085880374) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 846770192460890124) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 9003074085033454960744) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15503646887) (lf 102265185058846) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 9371900858127027437632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 8707709960891962720276) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 1974445) (lf 123156845821996) (lf 1974445) (lf 1974445)) (node (lf 5436465229) (lf 936853181668393022) (lf 5436465229) (lf 5436465229)) (node (lf 1067481769849749676) (lf 8707800041680603316260) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 151738241949700) (lf 1144021519011135528) (lf 151738241949700) (lf 151738241949700)) (node (lf 103916399648939) (lf 113263120072776) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728711) (lf 8707691939896383438856) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 9003056044246666379320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960965571011592206) (lf 1008916274136809507) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197728441) (lf 7527136375461634375738) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826975) (lf 936856480001851404) (lf 1826975) (lf 1826975)) (lf 9445881521099197104318)) (node (node (lf 12416524455) (lf 9371765731446508404766) (lf 12416524455) (lf 12416524455)) (node (lf 128107132035209) (lf 954873080219074632) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1062942981286101034) (lf 16040927463) (lf 16040927463)) (lf 3277107))) (node (node (node (lf 9740205152082650513412) (lf 3195253) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133603213598867) (lf 7527172396562072010796) (lf 133603213598867) (lf 133603213598867)) (node (lf 7584096337) (lf 747672307484426248) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 8707709970787567370278) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 13691543628) (lf 10671546503) (lf 10671546503)) (node (lf 1423172670715281452) (lf 131955220676686) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 9002947931467330224136) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 8707908141265799938108) (lf 17114783987) (lf 17114783987))) (node (node (lf 15100813471) (lf 1080980471888609364) (lf 15100813471) (lf 15100813471)) (node (lf 97926681079912863791333380) (lf 9371873833230728282170) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 855771899660582926) (lf 942181) (lf 942181)) (lf 3252619)) (node (node (lf 10994736873683535806474) (lf 1080950780041494558) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 1008919574550937678) (lf 13893197963) (lf 13893197963)) (node (lf 66527500509225) (lf 936853186835775550) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 7379535391378320605224) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 950373879711924232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 6272640672762163413028) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418983) (lf 109963377180726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 1153024870108856362) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878685320429716) (lf 954870335600754742) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 140200686117051) (lf 7527109351664846848054) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056415) (lf 114359947362316) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 1153055657777070142) (lf 17114816755) (lf 17114816755))) (node (node (lf 774711505958748292) (lf 756691606870229022) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503794375) (lf 918839885153534016) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 7674701296663068655630) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1564839) (lf 8265096200508301541416) (lf 1564839) (lf 1564839)) (node (lf 131405666967751) (lf 17181179987) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016382146554406048989228) (lf 8560118002699601379364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435924489) (lf 1080971123556745246) (lf 5435924489) (lf 5435924489)) (node (lf 12953526441) (lf 12483231802) (lf 12953526441) (lf 12953526441)) (node (lf 680007) (lf 6789167505832317108232) (lf 680007) (lf 680007)) (node (lf 16577896691) (lf 1153035865762168882) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627467) (lf 918841539252813888) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 927841586850152502) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1071950177184858124) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 1153055660864077932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 1080969472007602240) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 1153049057888632852) (lf 15906676933) (lf 15906676933)) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 16174653609) (lf 139649520484396) (lf 16174653609) (lf 16174653609)) (node (lf 62128917192783) (lf 140751447777360) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 8781695104366632828964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1745045) (lf 1080971124496269356) (lf 1745045) (lf 1745045)) (node (lf 138001260109995) (lf 13422755912) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 7674692286165279014920) (lf 2023623) (lf 2023623)) (node (lf 134706416615636) (lf 1153055657374416952) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 86441664369572064459407374) (lf 109964249989192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559289) (lf 8855301948771138011194) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457348696) (lf 1062963868517138444) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904001)) (node (node (lf 11342749833) (lf 7527136360068471586846) (lf 11342749833) (lf 11342749833)) (node (lf 8560262138234951729288) (lf 1144024264971616328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 936849888300892216) (lf 16577847527) (lf 16577847527)) (lf 3178809))) (node (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 1089973376418857106) (lf 900814491527741484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573321) (lf 936823494652559368) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 1153025969352065062) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659209) (lf 14228676692) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 123159530176596) (lf 12953559213) (lf 12953559213)) (node (lf 1777865) (lf 1153049057083326472) (lf 1777865) (lf 1777865)) (node (lf 16577781943) (lf 8781713131959281877052) (lf 16577781943) (lf 16577781943))) (node (node (lf 15101075617) (lf 1144030866671910996) (lf 15101075617) (lf 15101075617)) (node (lf 125907840344261) (lf 9371900854828492554298) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1098966279539032078) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 11611234443) (lf 7084324435803647606824) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1144027563506466894) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1098982773421408318) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 548869) (lf 548869)) (node (lf 15772115115) (lf 112161460944936) (lf 15772115115) (lf 15772115115)) (node (lf 59928551661581) (lf 9372026969911710318676) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461608) (lf 1044949473497514064) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930791) (lf 8265060173910305767468) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353741) (lf 6789041405042750504968) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 1153035864956862502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805747849) (lf 16107462768) (lf 10805747849) (lf 10805747849)) (node (lf 69823350956091) (lf 131956428636256) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 765690004797243404) (lf 679963) (lf 679963)) (node (lf 13872496543863466033208) (lf 7674728344649111994430) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351843) (lf 131954482544752) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9372026955618059157562) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1153011674090078222) (lf 1876131) (lf 1876131)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 8855301938875533361192) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815684) (lf 17181696012) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 878294296917508126) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1153029268155433002) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080595987) (lf 100066497855542) (lf 2080595987) (lf 2080595987)) (node (lf 12819325111) (lf 7527136373262611120182) (lf 12819325111) (lf 12819325111)) (node (lf 2056395) (lf 936838887815544844) (lf 2056395) (lf 2056395)) (node (lf 1144052310303654074) (lf 1153049061109858372) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10846928731713944436742) (lf 7527046288075924013086) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 8855365002464456196160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 8781587005880947834894) (lf 7047258149) (lf 7047258149)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 1958031) (lf 100067101294636) (lf 1958031) (lf 1958031)) (node (lf 8781650092566125297806) (lf 140751649685542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8781496945983028166692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 878301994170105896) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 113262583201856) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 7674647250169005228040) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 9002866893062316474424) (lf 16846315699) (lf 16846315699))) (node (node (lf 120957017735316) (lf 107215269593152) (lf 120957017735316) (lf 120957017735316)) (node (lf 175926223011896) (lf 9371954895824997842998) (lf 175926223011896) (lf 175926223011896)) (node (lf 794719) (lf 936852081955274764) (lf 794719) (lf 794719)) (lf 141304358985967)) (node (node (lf 57728185999399) (lf 139648580960286) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013061) (lf 7600977402648716738632) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 936838893184614436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 819749698503360556) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436448841) (lf 140753326932051) (lf 5436448841) (lf 5436448841)) (node (lf 13503584176538450182222) (lf 1153055656032239652) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3691241495) (lf 13087719478) (lf 3691241495) (lf 3691241495)) (node (lf 9224218816401005428890) (lf 123158993305676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288981) (lf 8560145008904202862600) (lf 6510288981) (lf 6510288981)) (node (lf 16443539668) (lf 8707746011679214305340) (lf 16443539668) (lf 16443539668))) (node (node (lf 8191210140627843104918) (lf 1008918479804039244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 8855337977568157040698) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1099005860212703244) (lf 141302345375905) (lf 141302345375905)) (lf 141304291655872)) (node (node (lf 12416524425) (lf 9371810767442782191646) (lf 12416524425) (lf 12416524425)) (node (lf 7181279307) (lf 1008918475039309900) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 855787294031331388) (lf 1908841) (lf 1908841)) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 131952670539816) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1080987064193646688) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992018976014504) (lf 140751448309840) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 105015777091763) (lf 8855392013067104190508) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 1152999579059339272) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488510992464) (lf 1153051258119880742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563844233) (lf 1597560) (lf 14563844233) (lf 14563844233)) (node (lf 34638576148511) (lf 16107110512) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 1062927584632881164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 8707800055974254477374) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 139651063988344) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 7822320312737077985344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1153014972625010702) (lf 1892515) (lf 1892515)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 15906349229) (lf 7527172394363048755240) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929465414) (lf 116011228725310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 7674611236765148987428) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113810124955783) (lf 878301993499017246) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023607) (lf 105565599039546) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 6789149491433807593480) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248952553) (lf 1153049059365027882) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269907) (lf 900827140340645946) (lf 1269907) (lf 1269907)) (node (lf 17114325179) (lf 864791192335286326) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 140748494503948) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 1153051260938453072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144912192639614982) (lf 774706005648179230) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 8855392024062220468288) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1153055654555844622) (lf 7852564517) (lf 7852564517)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 1071961176328683662) (lf 112161729380396) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523156041) (lf 1062965523153518652) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152620) (lf 7674728330355460833316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 1080971124227833896) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 12885884992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777863) (lf 7231952413996934955016) (lf 1777863) (lf 1777863)) (node (lf 66528306159701) (lf 9002947957855609290808) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 120958896832660) (lf 918844280247222307) (lf 120958896832660) (lf 120958896832660)) (node (lf 12953575585) (lf 1144014369366933558) (lf 12953575585) (lf 12953575585)) (node (lf 1843423) (lf 140750105313292) (lf 1843423) (lf 1843423)) (lf 141304358887615)) (node (node (lf 57727112224777) (lf 7822239229252087496734) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 9371873840927309676616) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 140748629737510) (lf 7047274535) (lf 7047274535)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 7600896322462261133356) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192777) (lf 140753864646772) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1153022670817132582) (lf 16175194343) (lf 16175194343))) (node (node (lf 1499287) (lf 13087801408) (lf 1499287) (lf 1499287)) (node (lf 68723839311931) (lf 139651667968076) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120967257) (lf 8560226073697495678984) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 8707800054874742849596) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953329823) (lf 1144026468625399884) (lf 12953329823) (lf 12953329823)) (node (lf 46734412161093) (lf 8265069188806141919290) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 140753326931980) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162371)) (node (node (lf 1400875) (lf 8265069173412979130398) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 954876379022393422) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 1071960076145508412) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 6863008542915004121128) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 131949717815408) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 1099008062188847212) (lf 7449960523) (lf 7449960523))) (node (node (lf 3020005381) (lf 3506557) (lf 3020005381) (lf 3020005381)) (node (lf 135802505339063) (lf 1144008871808794668) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 936836692550746120) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 8560136020396645777450) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14564139169) (lf 1597564) (lf 14564139169) (lf 14564139169)) (node (lf 106115691405495) (lf 17046683768) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 90170691190796) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 9003074061943710777406) (lf 8523833459) (lf 8523833459))) (node (node (lf 10773348921001831055364) (lf 7084306415907579953182) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 7822338327135587500096) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 7674692289463813898254) (lf 1990851) (lf 1990851)) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 1564843) (lf 9371846801737359360040) (lf 1564843) (lf 1564843)) (node (lf 100949364644899552838074382) (lf 134151156957267) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 1153014974101405732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739465) (lf 918841536971112478) (lf 1006739465) (lf 1006739465)) (node (lf 1405189058262908968) (lf 116560715481146) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 1153024870645727282) (lf 1990771) (lf 1990771))) (node (node (lf 10671579275) (lf 1080971125435793466) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 900819989354315830) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 936842186350477324) (lf 8389369941) (lf 8389369941)) (node (lf 14020088509751603462204) (lf 1153051262549065832) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15503515783) (lf 105563719991326) (lf 15503515783) (lf 15503515783)) (node (lf 99135754491495030974873608) (lf 1008911877701107776) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241477) (lf 1153024868632461332) (lf 15638241477) (lf 15638241477)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 1581225) (lf 131952938975276) (lf 1581225) (lf 1581225)) (node (lf 53331750412361) (lf 140752455188542) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994217999302828) (lf 8781587017975575740452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1220755) (lf 11544059948) (lf 1220755) (lf 1220755)) (node (lf 103916399583387) (lf 116561655005256) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023635) (lf 8781478916191355863048) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 1153049060304551992) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777399830) (lf 1008916274136809539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559201) (lf 7600923351756606799930) (lf 12953559201) (lf 12953559201)) (node (lf 1843297) (lf 1062957271447273484) (lf 1843297) (lf 1843297)) (lf 9445881518900173848766)) (node (node (lf 11342766217) (lf 7084387480700872769566) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769540) (lf 954873080487510088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 140748898172970) (lf 16577798375) (lf 16577798375)) (lf 3309875))) (node (node (node (lf 11342520455) (lf 3277173) (lf 11342520455) (lf 11342520455)) (node (lf 837769598262853778) (lf 7600959372857044434988) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 828737101985054728) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 1153024869840420902) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224791) (lf 13691805772) (lf 12282224791) (lf 12282224791)) (node (lf 1423205656064114732) (lf 13825409102) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1777877) (lf 1153035862943596552) (lf 1777877) (lf 1777877)) (node (lf 16577880247) (lf 8781695117560772362300) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581217) (lf 116559172272212) (lf 1581217) (lf 1581217)) (node (lf 97926681115941660810297348) (lf 8265096210403906191418) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 936836692953399310) (lf 876647) (lf 876647)) (lf 3260675)) (node (node (lf 90068884532266470469812234) (lf 86869741076510) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 9371954909019137376334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820872) (lf 1044939577892864062) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 8264979106917989695528) (lf 59927477723149) (lf 59927477723149)) (node (lf 990906280989769924) (lf 1004417075240370184) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726091) (lf 6789149506826970382372) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 6789140484234552836104) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 7674701312056231444522) (lf 16175194345) (lf 16175194345))) (node (node (lf 972878684649324680) (lf 1008913531129298998) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 7822257256844736544822) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 129753110380556) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 8560226106682844512324) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026915284316102818) (lf 94568603549726) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512007) (lf 918839885421969472) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 1153025967741452302) (lf 1876069) (lf 1876069)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 1368207) (lf 8855392010868080934952) (lf 1368207) (lf 1368207)) (node (lf 131405666967695) (lf 17181696160) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824868412175078228012) (lf 1153022670682914852) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 149538950201356) (lf 107212987891742) (lf 149538950201356) (lf 149538950201356)) (node (lf 105565532897448) (lf 12483264570) (lf 105565532897448) (lf 105565532897448)) (node (lf 679959) (lf 7674611221371986198536) (lf 679959) (lf 679959)) (node (lf 16846332147) (lf 8707908135768241799218) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805797013) (lf 954870336271843392) (lf 10805797013) (lf 10805797013)) (node (lf 35738356260921) (lf 927841587118587958) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843421) (lf 140748897206284) (lf 1843421) (lf 1843421)) (node (lf 14093884496544365527102) (lf 1153055660998295662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31338833174565) (lf 123155906297886) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 9372026958916594040896) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1153051256911921172) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 16174817453) (lf 6863008545114027376684) (lf 16174817453) (lf 16174817453)) (node (lf 6510223439) (lf 140752455336016) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574799) (lf 9003056033251550101540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408773) (lf 107213927415852) (lf 14295408773) (lf 14295408773)) (node (lf 7010609527555859234970) (lf 13422788680) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1630359) (lf 8560136001704948105224) (lf 1630359) (lf 1630359)) (node (lf 16443654372) (lf 7674701321951836094524) (lf 16443654372) (lf 16443654372))) (node (node (lf 88521357582479) (lf 109964250021960) (lf 88521357582479) (lf 88521357582479)) (node (lf 17248559265) (lf 864793391090106426) (lf 17248559265) (lf 17248559265)) (node (lf 1585320401457348688) (lf 1071971067906097164) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358772929)) (node (node (lf 15637749925) (lf 7822284265248361283614) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769480) (lf 8265069198701746569292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1044936279357980728) (lf 16040911047) (lf 16040911047)) (lf 3277113))) (node (node (node (lf 13490266249) (lf 3408249) (lf 13490266249) (lf 13490266249)) (node (lf 8929061901273685835922) (lf 900814491796176940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 1062924286097981448) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 1153029267886997542) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416376981) (lf 15033172003) (lf 12416376981) (lf 12416376981)) (node (lf 105565801365676) (lf 131955623329876) (lf 105565801365676) (lf 105565801365676)) (node (lf 761931) (lf 1153051256106614792) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 9003074060844199149628) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 8855446063959214129210) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 140748226936846) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 15772000427) (lf 100066832859176) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1144027563506499662) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 140750240350270) (lf 128108608430249) (lf 128108608430249)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 113260972589096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947140) (lf 116556555026516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 1062963872007028816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 8855355984270085161004) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353737) (lf 6936615357632695353352) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 8707908129171172032550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416458901) (lf 16107724912) (lf 12416458901) (lf 12416458901)) (node (lf 35738356211743) (lf 15033368672) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 846754799297871884) (lf 1007691) (lf 1007691)) (node (lf 13872496543862660726840) (lf 8707746012778725933118) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368227) (lf 131954482577520) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1144016568390189114) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 7674593210272011567118) (lf 1925351) (lf 1925351)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884139) (lf 864783495485456424) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 140751649488910) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 8781397866791225835556) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955787) (lf 10940039198) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 12214796342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 8781388844198808289288) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248952557) (lf 8560226092389193351210) (lf 17248952557) (lf 17248952557))) (node (node (lf 2080595979) (lf 100063611740214) (lf 2080595979) (lf 2080595979)) (node (lf 105015911309471) (lf 7600923349557583544374) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 1044925280483049484) (lf 1663131) (lf 1663131)) (node (lf 68727732084797) (lf 1153051260133146692) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10847144912192706764834) (lf 7600833264370896437278) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1646665) (lf 927847084408291392) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1153035863346249742) (lf 7315693637) (lf 7315693637)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 16040583339) (lf 102266124582956) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125265038) (lf 140752455024682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 1153024869706203172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 900827139132686376) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 116561118134336) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038938879508502) (lf 1153019370268934152) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 1153025970560024632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282853200020) (lf 107215269625920) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953575613) (lf 1080963974449463350) (lf 12953575613) (lf 12953575613)) (node (lf 778319) (lf 1044938474622779404) (lf 778319) (lf 778319)) (lf 141304358985919)) (node (node (lf 57727112241161) (lf 6863008537417445982238) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 8855355999663247949896) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1062939682751217700) (lf 1892455) (lf 1892455)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 7084387488397454164012) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62128917192781) (lf 140753327775852) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 8560054953404329705510) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237139) (lf 12483584058) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 131955086458956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 1153025967338799112) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 9002893916859104002108) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 1080976073842098252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 9371846811632964010042) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 140753058463756) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1157564758318907584)) (node (node (lf 15637881001) (lf 8855337962174994251806) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 9371954907919625748556) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 936852087324147772) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 11275272232) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 123153624793184) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 1062977066146562152) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 8855446056262632734764) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 6789068426640514777096) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1657386792662171728) (lf 8707664936990316838954) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14564139157) (lf 1015843) (lf 14564139157) (lf 14564139157)) (node (lf 69823216705591) (lf 16107143280) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 1071934784021839884) (lf 1827037) (lf 1827037)) (node (lf 8389615731) (lf 1153035866567475262) (lf 8389615731) (lf 8389615731))) (node (node (lf 10773096719422698307588) (lf 139648916504700) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670170696942895236) (lf 8855337980866691924032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1153019370671587342) (lf 1990891) (lf 1990891)) (lf 3440913))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 7822320299542938452008) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 116012436684880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 8560054952304818077732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 864777994168983582) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 109963645616186) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406036) (lf 6936723444023752441864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 1153051258388316202) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269899) (lf 918841538850160698) (lf 1269899) (lf 1269899)) (node (lf 140200551866527) (lf 9371810780636921724982) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 936839987327189004) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347516) (lf 1153052360450097232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282306727) (lf 9371720695450234617886) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874249) (lf 954868682172563520) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 936836693356052500) (lf 6778560549) (lf 6778560549)) (lf 3260709))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 1417385) (lf 113261241024556) (lf 1417385) (lf 1417385)) (node (lf 53331750412365) (lf 1062972120223285308) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1153029267752779812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 151734014066692) (lf 107213658980392) (lf 151734014066692) (lf 151734014066692)) (node (lf 94905178124558541550600218) (lf 12885917760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 7674674271766769500168) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 1153035866164822072) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 918844288233209928) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 1144014369366966326) (lf 17248559295) (lf 17248559295)) (node (lf 1827023) (lf 936853181466918924) (lf 1827023) (lf 1827023)) (lf 9445881521099734106334)) (node (node (lf 57728185999369) (lf 8855256897381701435422) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 846770199171924010) (lf 7449927719) (lf 7449927719)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 8855274919476792344620) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223433) (lf 140753864745076) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 7674692302657953431590) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 13423108168) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860077) (lf 116562057658446) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120901705) (lf 8707800026287440527368) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 8781587031169715273788) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813471) (lf 1008919577168183374) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 927843785873408058) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 140753461166092) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 10994520700901422022666) (lf 954849990743326750) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980235) (lf 8855446074954330406990) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 140750106132540) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 8264961092519480180776) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 1144046255204171888) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960491) (lf 140753327358060) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167489029) (lf 3359103) (lf 5167489029) (lf 5167489029)) (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 140748226887688) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 8707709972986590625834) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828750302433935496) (lf 17046986878) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575611) (lf 17046683772) (lf 12953575611) (lf 12953575611)) (node (lf 1810587) (lf 93469226123276) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 1153051259730493502) (lf 8523833451) (lf 8523833451))) (node (node (lf 10773348923200854310916) (lf 7379454321087469649950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 8707709957593427836942) (lf 1990819) (lf 1990819)) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 1400975) (lf 7600977385056530694184) (lf 1400975) (lf 1400975)) (node (lf 114912858300615) (lf 134154579869812) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630988) (lf 6936777502612443775012) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435940877) (lf 954870333990141982) (lf 5435940877) (lf 5435940877)) (node (lf 12953526455) (lf 123157785346106) (lf 12953526455) (lf 12953526455)) (node (lf 974937) (lf 8781397851398063046664) (lf 974937) (lf 974937)) (node (lf 7986913395) (lf 8707718984583891894322) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550660251) (lf 107214866939962) (lf 12550660251) (lf 12550660251)) (node (lf 17114325151) (lf 8265060179407863906358) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1044928579017981964) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 1153055660595642472) (lf 2089087) (lf 2089087))) (node (node (lf 127005875298439) (lf 109961766567966) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 1008911877969543232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1153025968144105492) (lf 15638241445) (lf 15638241445)) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 1974441) (lf 11543707692) (lf 1974441) (lf 1974441)) (node (lf 62127843434569) (lf 140751447679056) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 1153035864822644772) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 13087637548) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 123158724870216) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 9002839845076273135624) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 1153051259327840312) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559293) (lf 7822284280641524072506) (lf 17248559293) (lf 17248559293)) (node (lf 12986944728738600517712) (lf 140750642249740) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 15637749927) (lf 9371783745845017919518) (lf 15637749927) (lf 15637749927)) (node (lf 7969930299079227113608) (lf 1080973870054113352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 936846589766008882) (lf 15638257863) (lf 15638257863)) (lf 3359031))) (node (node (node (lf 13490004103) (lf 3309941) (lf 13490004103) (lf 13490004103)) (node (lf 1089973376620322978) (lf 7822320301741961707564) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573325) (lf 846751500762972168) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 7674701309857208188966) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159239) (lf 13825761358) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 13825441870) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 8707908112678497615880) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 9003056046445689634876) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843361) (lf 116561319755860) (lf 1843361) (lf 1843361)) (node (lf 97926681115943859833552900) (lf 8855392020763685584954) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1044923084010487822) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 10994736881380117200906) (lf 1144001175227432990) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 1062953976402378814) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 11611234469) (lf 9371783751342576058408) (lf 11611234469) (lf 11611234469)) (node (lf 1062963875027697860) (lf 140751649439752) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726059) (lf 6936723459416915230756) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080497675) (lf 3473791) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 6936714436824497684488) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 8707718980185845383210) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972878685320429704) (lf 1080963977066709046) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 140200686117047) (lf 8264979114614571089974) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 17181179916) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 8707800059272789360708) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412490009117514285188) (lf 6715389548831227346974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 9371864829330008408128) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 1153029266276384782) (lf 7315726437) (lf 7315726437)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1958055) (lf 954855488301465640) (lf 1958055) (lf 1958055)) (node (lf 131405532684431) (lf 950373881590972452) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 7674692301558441803812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 149538950201352) (lf 89620801880094) (lf 149538950201352) (lf 149538950201352)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 8560054936911655288840) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 7674692312553558081592) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684845205) (lf 1008913531800387648) (lf 12684845205) (lf 12684845205)) (node (lf 1441187619047702584) (lf 8265096208204882935862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 140749434142732) (lf 14832804045) (lf 14832804045)) (lf 14093884494345342271550)) (node (node (lf 22542605918217) (lf 131951999451166) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 105561438748736) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 765702107344224292) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 16174817449) (lf 7379517379178834346028) (lf 16174817449) (lf 16174817449)) (node (lf 7583965263) (lf 1062977069569114216) (lf 7583965263) (lf 7583965263)) (node (lf 110621361578709332567834702) (lf 1153049058962374692) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1237015) (lf 107213927448620) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 139651399532616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023575) (lf 8707709954294892953608) (lf 2023575) (lf 2023575)) (node (lf 16443654356) (lf 8707718990081450033212) (lf 16443654356) (lf 16443654356))) (node (node (lf 105014166282391) (lf 1144024267454660680) (lf 105014166282391) (lf 105014166282391)) (node (lf 9445602264933595545760) (lf 864793391358541882) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 1098992666072973324) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141303419248833)) (node (node (lf 101716168319113) (lf 8265006123018195828766) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 8855365009061525962828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1062950677867495480) (lf 16577781927) (lf 16577781927)) (lf 3359035))) (node (node (node (lf 900812293645844612) (lf 3424633) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 140746615259144) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 8560226090190170095654) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805764233) (lf 15033720928) (lf 10805764233) (lf 10805764233)) (node (lf 1564735) (lf 14228062292) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 1153055654153191432) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 1153051259596275772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 123158389522528) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1008908579166224442) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 6936714440123032567822) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 102815948431499) (lf 102265856147496) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 8855446078252865290324) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 936856485370658884) (lf 132506789388489) (lf 132506789388489)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p29429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33a420f8405149a08547e742d1801233cc2e08cb302fe3ed46488f9d1f5e333c0c285f719b60d1c0ce82fd0376077415f82d119da33142e680c5050609943e787710f6e069a2fbc5f7046a32f41088c7a8db31a9c67a45f7996600246798cf50b8205fc7ce81850d4e193430786190c3e33c465e85cf0482322c04381f30f861dc43db8f9703760672004ccb31f6a32447ce8faf199e1b247e48cc50bee09fc1428ce30ef2336c0048ced03ba3eac674849f15061a8c67a834f04c1188e7e5878480133e747e48cc504fe3ebc667828519c61de466d817f0b9a0714004872919de33d42de86a70c9a183c30f8cbd0482322c0438f970f6e1dc43e181f705de07ca004cf9d1f5e333c0e285cd0dfe16847da8c910c4617ec1d38fd30db221c43b787b500111de60c28f9880133e747d78ccf0dfe16847da8c91038a173431185fb074e3f4c36c88770ef21e6c0044fdb86ca01242e1838c80133e747d78fb5001232427ecc58f0c993f5e1a7874d0ed13f4e24e849f19d221ce1b280490b860e3a311cf9d1f5e333c37f85a11f6a32440c2884d0ee221cc36c849f19d201243114fcf846a32f2004cc7b0066333c0e285cd02fe033c00481a88bef32cc0bf8fb519223e747d78ccf1f9e06ec0ee8ced0b421bfc2e685f7093a127c67483650092170c1c783a70bf63f4442545f799663f3c0ee8ced0b9a3e747d78ccf0dfe16840dd86c91f6a324460d8fd319d20d9402485c31fae17dc2fd8683074e0e3c1c6853f095e13c467a8c9506ba1daa7ebc17f109621343b787710f6a1e5c0d580011fad3f4e7e781dd19da17347ce8faf199e1bfc2d081bb02fe3ed4648803b1fa61a0c2fb884b109a1dbc3b887b50f2e06ac7ebc00901a13f4e7da8c9100763f3c0ee8ced0b9a3e747d78ccf0dfe06ec0bf8fd106c216843fb884b10e20ddc2fb86d907ee3f627e7cfb519223e747d78ccf1f5633a41b085ab0076127c7e78ced0dfe17340e28fd30db23f5c3da876f0fee212c1bb85f707ee1a0c7ecc62f0ca233ba7ebcccf038a17347eac17f034d3f4e0e285cd02fe21c47e8c76f0f6a069a7e7cf9d1f9b06142db819c950731ec6748c1b19de107c202821d150615042584fcb91121f027e4c17f1f6a32447ce8faf199e031435c828304d21f343b787f710e23f247d58ce906c216ac01d849f0dae0dd437f83a719da33d4356860a9f933e747d78ccf050605fc35c8fb51922031413487cf0ee21edc0dd81dd19da17340d34fb59f3a06140228fb519de16f40d14fc78f6e222c3e74fb598f618ac0228f9d1f5e06140d185b70b861704674841f080a33cc6678ced0dfe2ba2212cce9080a293420fc4250a26107a7cec185045608a410f8cef19b631ec65e8fb51f3a33a42e1824f03413f167bb814a9f8718f47e0c09b10ae1e2641987889f7f13cc7dec541095d3eee0198365010a060416280c503ea1f043b787850f2a026c06883f7093a0e427dcc7871f6f21e43fd4f9d98f600dc1158cef080a169c1b0822919b6087c65e8fb5010a184c0c08209030a093c0d085810b8233cc394863d10a621543b787730f821fec0fa8377057e0b1424f8cc51f3a32427dac0850c2606041048185002600a4024804519d232441b085a7080a026c3c287870ede1dcc3e087fb03ea0ddc15f82c5093e33146798fb18d7e09ea7d7c1d9030a3eac6748faf033a210e0228c9118f600a40098361030a16042ce85b70b7a17046768cef19e6101424f83770fee1fec3b787730f6a210c3c38fb1197a3ece042821501353ec611c8237046633c46458cb30c221724029817f0af606b435c827f04f233127d7c1d91f5b06140cd4fab830a01242e1819e9f5321547d3c8790f593e962d48039032d3e8e35f82d304f53e861698cda9f3f1afc13d801303453e76063827a9f371dcc422857a9f330b4413a8277002616040d146558a7213c42b446518ca215fc32a4f978302014c0d44f9581462e9a7c9c78d1f2322643ce4f8f8a4e10727c6c6bf0dc13e2e0c5812d026209ea79ecf3d1e6d3e2602885cd03513cf679d86851e793e1e30181dd0b6208c24f9c12f13d3023c29549e78dd61c1c4ccc34310fe22043f645618a9a158c2b0874f0a4a11024cbc999132e27a42f789e6901321ac404499b936e27042f689be933327cc4cd85ed133127ce2f885f313e51836355860b8c1a15f43054f858a9a125427884e09f0704ac0b14f6b8a9e3daa7c0c3cb077a13827bfc7230e42166a1efc13302d204d401341ab8b9a06aa1ecc3df099a0f627bec365095216fc1c84f7b830a188e2e181a28c43188c310852a9ef313ec08e4f77825a04bc0134f7589f6047a7b9c8371ee3224440f4f6f912220da7b6c3e3081120661f9844883d706140c381ea8efb1df440c44bf898a12fc39d4f6b8732111a7b4c3990a9a11ec2214f678e3e1d4a7b2c54d090214ec2b34f6387d6106a7b0c71f0d8a09ea7afc54b02521c640ab82df8e761e9441f88a082431bec2cd41178242134408b42d585aa023410342dd85be14a416e413381de04cc0b44f5d8b66180a7adc13702c93d6626d84cf1eaf01f41ed4f55921a242c2cd4f5382d63d2a7a8c3071e913d3e34486871de53d362a284e50a5a156a7a5c12b02c93d2607281549e8f14bc23484089e8b01140d14f4383020b0c0f84f41818e09e279fc17d0325) (q (ReplayFast.packedGroup 6 0x33bc10c84a919e61ca452c501f8012328c0be80c304fe0b4c66d8cef04323fcc3d488890f820a3c659828d19c61ed48048cbd03f2034280ec575035901360048ca302fa011c013804d204206b42da85cd19d93fce0048ca31fe60b4c66d80091946086480bc5a920353fe61b0840506ed1e6e32a86de85a7034415f8ff905a632f43cd901718f509c62d98270a02f0024651803520391e6e06882739ffe31ea061c0d10012328c1398cef01860864107879a8187002465180c3204633cc2d680d1057e31ec01a9017203e336a80bc009194631ec01a827319de030c8118cf30b5a034415f817d0e52405a42ccfcb0f5109ce0688859026209ca7e8cf431fa207ba811c18b0d7e09e242cc0c30c73062c362827884e703440048ca31836307413983f71f6a33a463d85af007a18e47ff88588fff20cc3ff4fff8012328c10682170f3521660048ca302fa026c7ff87868c7302140418cbd046e322a139c0d1057e09cc104822d04460b8c65e8c7b2046002465180350f8a1f2c43c87e70f5a21647f58ced03ce336c061818b04f21afc31c8cf2a0533e7c3d450278f5222243e090238012328c0be82431fc207c27f5c0091fd6328a80dc17d032d405e0cb87ad10f21f8c17a42738186062c13c85810b1e1b6432740c381a2002465180c32022336c16990168187031c64880d104e6030c8118cef203633cc812c5b90db9406e0048ca3007205f42d6901aa047031c64880c30012328c0be8fa50f5e217c3cc8039019d407e1698cbd203b0024651817d032e1ea444487c103e207bc30b8fd1810e33c41228c8a8edf184c042876f0c8109c60f382708c130d6c67a42718dc2150427a86090959034680e828f196609fc809818b0012328c0be80d104f63ec467985ad04e23fcc0cb42718012328c0be87a911121ed480f85890b02079c30286ad19e9034680e828f19660a4c148827f20260024651817d0026009406180c704e2324401c902319e63f44370849d01a21e6442f87af1ff2065a7e8c009194605f42ce85b3032e33b43d485cd03823f42811c009194600e40be85ad032e1ea43d7888910be1ed43cc80d1093a127c67490210b6a407a810c009194605f460d8c1d071e3e0480fcced0b9a07040d3501da026062c0048ca302fa09dc13a86bf0186031c6798c910b5a00e480dc1970f5e406642f8799019d405e65e9015841a31ea809c2092022336c1a882fca0230024651900f842e31ea806c23719e2322c2e7900b80a606b2804c2c303e207bc2ba80070359401e2ea859aa00b021404d46398b1216043028009194616b4341869d0d4633c467787290c71400e1b0849f06e940063e28fff90f21eb40cb4ffd8f8a21e43d681909ff70c0c18089b09e87185c7a14ff98012328c2d68cf30d7e167436e4ff78012328c0be818f1feb00246518ff3806a31ea31cc6110c713fc63e087b503e207bc2ba800703511dce3f182f28c8302140048ca319c605f432081f303de184c1618cef045a336a320c7a90012328c01a8ce302fa306c60e87c50ee61f443208cb3032e063c2b9859d0b5216942d781bb037a33bc6768ce9199e1a8c116860b0c0a336c1de83cb0b1216342ea82c309c23fc4662828704cd3fc614880c904f1043e2da82bd05220a4c08786099f0213842eb86089fdb1a0c3024f7d89e61382320c7a90012328c01a8ce31fda33b47be864119893fbe34a86068c8317640c38009194605f40cb818f0b3a16a42d685af037633bc6798ce90d7e0d942cd86410c093df67f68ced0bb2061c3d48009194600d40be82cb032e063c2b9859d0b5216b42d781bb04ce09ac6778cf319d209fc06281b91922003c7be86470c093fb63d48009194600d47f5c17d0b4a065a7f4c06b03713f9e0238f7c827718643264139827604e40134fe5862e0b727f1c7c510ee3e5a7f0c61719e11db63b6800c9fbf187c3264fdd8b7a19327e9c17f050a069c0d285cf00a633c41248c8a9f9f21e442a4fc986c216ac24f83769e8b06147a24fb58832104429547cd91121f327d7c7d110f21f120d0c1850b6e06827d1c185034121d603384e087230d941c847fd8ffa217c43a4fa18b8206760c2819c8edf1dbc3e081f28ef71dec42c4f9f91121ed27cec1850092170c0d04f998ba61812541c3f7013521de3b987b8908715ec3bd8848887f0d9c033843f0bba0e923cdcfa119791dc630981f08c4b192c168c61b0c3a14aa0dbc59b004e06dc2cd80270df603dc152419b8f6e222c3e14009801207447ce8fab19d206140ce88430335068e1198cbc80133ed46488f9d1f5e333c0c28cb302fe002467985c105a2338c142879b19b606740d181bb03ba0044009804919da31ec2e68625034e1edc3b887c30f9e21c465e88771f46331243bc0c504c921c604281f70c1e185c3098cf119de1a64326462599d231ec15f8fb1198a0b2c65e82070c3e189412b8cef083e33c4202868515cd1e6e1688ce3001233cc2e08f9d030a1e6c15f82c11f3e33123cdcf9d19660b44671879b197a3ebc667833d050a002467985c102fe31ec11c823719e2322c2e78053035a1ed43b787e105e608746778cf50c3e1a9c326479b9f3a3ebc66782d119c60cf4659817f058631ec042821105e607bc2fbcfcb0fc10b460048cf305a217da3bcc185034517de67785c11f3a06140d1804918f6) (ReplayFast.packedGroup 6 0x43e0c88ce3009a33140048ca302fa183c2ba81d319660a1c0878cf1047209141328cbd191633bc1658053010e16e434c81ad0f6e222c3e181ef04e30824326410f809a33140c88ce30c1e185c3088cbd19de088c2dc8271057e0b0466d864d04b2043a138c009194605f40e98cb30aea0134662819119c60a1c30b8cbd046e322c02981ad0f6e222c3e7857904cd074e119823f1fc232f2002c19119c6013466280050b8e09c413f8287050232cc667823f03a633c42e48ced0b66181412c82bc84e3171c0c88ce3009a33140048ca302fa09c46788239047e091465e8cb319160b2c2e68053010e33b40fb85b30d3a1f1443c87b9034a06ec30242718aee0644671804d198a0024651817d0b9e32cc119823d197a322c165808703ee1f1443c81ab8fa2099a002c19119c601346628009194605f41388cef04ca33c400288490fce1efc3e581ab197a08dc1198c8b1966014c14381ac84cb0644671804d198a0024651817d047208fc1228cbd1966322c0d5828700a61f1443b81ac800b09c4677819119c6013466280091946001444587ab0f861f3c0d58cbd19ea099415f82c119b60d5c11082fc84cb00246518265043631ea132c04d198a0644671823319660a1c0048ca302fa09940018196835705f4165820f0ee1001667a87b70322338c0048ca3000a33b42d986ad0356333c068876f196506ae35685b303ce181401cc5890db9001642e827119de0024651817d183a1a14330873705ae336c0d58005007a00e42bd8ce919221ad42df84a90dc10b5e1ab876505ae16040bb879a85af1b940bb865484e33fd42dc827119da06ac66d822d0db21934139c58f0db909b60be819483570644671804d198a0024651817d04da082c65e82370466322c6598053050e07040d59029032909c67fa8009194609c466d900f04db013466280091946064467182c102fa065c3d488890f6a1f040f8826d197a32cc11b82872016322a138c6a30b723fd40c88ce3009a33140048ca302fa08b4326861f197a0b2c63d820d200221c20d1c1ad000e07da0c8c009194608d465e9015032221e43e28270832306440dd8009194605f43dc823b0482090c6598c8b19e206f402985cf199e06b41a5827f057906460d1827319b608d465e8009194605f40c882bf0482090c6458cf1010e185c2e78fe303ed09ce11a8cbd0012328c105827283230644139c235197a00243f28ca2832308241a382fc821f089c17e40d1850a173c087404d8012328c63d8035009a03440be8191057e0b5c7ff8cbd204e063a0c8c273032232f2139c23501a10646068804d1f6a336c8088009194608ec1208191196509c61218fe10012328c0be824104e10136068804d199e002465181bd034708ec65940d1834609cc068426d8466109465e40d193f60344136804d199e29244fc82b114ad03460d182bf0012328c0be81bb01a232f45338cb30c123fc2533c1bb01a232f40d182bf0012328c0be81d719da169411f8cf10c2e3ff40f841a3834627ee64a835d19e9068e7da8cdb202201346678ce3067a09b453382c3197a068c0dd80d19fee1ea444487b501a1068e0268ccf04da404419e8009194627ec53381bd0586068c6594fb584da190467a4c1b8d4616c43b7c5d903ae1812320c35705f9069e0be87db0fba222442f87b50f5e069c0d2856f00020652138c28d1915034602680d1199d09b61388209009a333c0048ca302fa19041368cbc8c8308240268ccf0012328c320876f196519060048ca319b608240be823d0476322c6718087058607bc3e088890c8231ea2b0c617051909c660d8cb304e232f411d8560983709c465e8209009a333c0048ca30edf06f43b787e584820646645805302fa1f940d4856f0aea064442c828c8fcb05f43da87b71112222c3d487c3032215c4146476f8012328c0de820902fa338c142856119b63fcc304c8890f523fda2b0c2090012328c0be822d19de1dbc63d42db80c6138216cc4cd099e1582169c85f0fc90a3604381f284e308240268ccf0012328c0be826d844633bc63d85a9006a065c3d488890f6a0342087c17d037a069a068c009194608cc11a8cb319c606f47e940c38a820522026c60905a6030c1478cb3051a338c068826f05260a4413f804d04e609b465e8009194605f408787a911121ed411c900c821f00246518c91007205f460d8c1d021d09b60048ca3192200e466d817d183630741058ff311121ea4087c1971fd616b4676827119e501361698cdb01860a3c659828d19c609fc0048ca302fa01340878209044632f463d8ff311121902087c04d05a6336c06880091946306c60e826d19d20b6465e820b183a306c06882d3009a09b467482d9197a030c1478cb3051a338c66d827f0012328c0be8ff311121ea47fa8feb19da079c08742d98b760b6416d861f1f6a194a136c2d319b6030c1478cb3051a338c13f8009194605f42d7803d04da32f41058fd10f5222247f9c7b50f8240227e8c0092036328a212c0091946082c0be8fd084db030c1478cb301a209fc1398009194600f42d7817d047208dc6788c8b0b9e014c0d687b511121ea40cb404d85a6336c061828f19660a3467180d104da0a4c148827f03160024651817d19de08647f987a911121ed43e0900918f632f480f842504fe0d9481082030099408666d80091946))) (q (q (ReplayFast.packedGroup 6 0x62c13c4275831609d213bc18b04ed3d060c58f4082c7154c0b141658aa605920b3c55302cd1d462a887508eab15443aa4fcf89ee3f3a81cc32720710c760b6831c9ecb13dc7b241338aa604ca837c0270fa6039c08c506d819a05120b4c55302d141ae1cd84e0a0d3119c3178f2ca0cf054c284842ea03b407438250658b1218122efc6f70bbd418e2a7839909c13f3e2a6853b090215a23fdcfcf0ff541863fa8894a0bf16dc30346558aa21c7c32a432f81d20cba2adc5450ab5417615786ed0e09416e29d847708350b5e16b83428f3b12e43ce50598fd20d02403c881100d225e383887b10f322642a488970e751f4643c87d0a0af12a438350558e32152418786f10e7532ce65984b9096e0b7a829c49b09c14146346842d209f18ac7e9504780e2411a826c4ed0e320c4465941918aa60cd40c844a38926128a825c071018140ae2a5902a8f3b152c1a187e90fda2264440879d10fe05542628706a0930ac41a15047a08a02fc40388810f1d40b6349887f1102219a3eac7d50eef003441987769e93152c1898f489fdf15448164cb7822e046407682bc994f0e647f7482589ba04623fac83f10491e4e3fa8792902733e465381c1196d07de44c881282e715340b981f68957125425541a3892a068a822c5f309de01c41ca8459076d410e3f9834490d321ac43450418fd20d0a447c47d1ed510962a58424853f0a7c447503f8f861faa81ec31105bf152416f503ba0421c12410c549104140e62a980f5026e05a20cac6f90aa2065281bc3eb0a55065619481950e3e1d5c81ac6710ed5403e2a285310e1a403a40fc535103d0a7e448887c853b0a7426f829e903f1c34375849309d21b4c40f5001a0021c0216fc2df02a940ce06d80ed09ea046a818c4930da61292817c2ed067d40b61948194a05705541a5c34b0685409e16b8340903f129440f8825112220fc43e889b112a1c0439c86850e59408e7bb8144a0433dc443e45c78a8a13b429885c69f7f12547df501f89260db425047d791321f5a7a5c53d0256154c07484f91e9615ac1a481488cef19dc80a501d93f621ea413c899104e131a80ac6f30dee166a402c307100a3f82648cc9106853ef624a8fbca027142c42448058f3a0bb440247f38fea1fca808c89f102f21ac40b500f8e76299c2ad4f5b8bda18bc779432f8aa60cbc7ad500d89de17b438348459efe211218ec12b0639155e275846d0aad402e24c852a908b0c9417082e304de2112804cf770291400626083b68633154c18c4cf189d611bc2ac431986323d6a41ec7e90fe2226441f879d107a33c40aa47a78fea1e9a7ffc62f1e753ff629e8fea8d6b226435a4425884a05527fbc891111e1cca7fac7e90fe2226441f879d107a0554280855a85af0b5c44b4ff38aa63fca7a9c55301d20cac7a94ff386563d6a7f8c55303ef0cac0fb4fef8cde1102662ccc50f39307638e871b0b351e963d28c1d068112be24a853f095d3fae24a84ae9fd3150c0a544ab86f212aa7f0c0e50f813f7e2d8864c9fa70f842114fd1892a12aa7e3c83f10793ed606382749edf174c2d88fee99e7195c3484cf18972156a677c6770cf6166a674c71305da1cc2659c5491965331644c88348d6b152435a431d8aa60c7407a81649967156c41a88990d6b1e7444b86b4994705dc29e8146992320f460ec83f0fe11b6636c881e94cf20d44fdc899112d21c62a486f106121cea424c5490de20c4c39d4845840a166a410c73b112e201644c87e9067d1f96185854b0a6209943cd888f096e224441b855a8fa7036406a80268f9f0e641ee47cd8aee1cc23e1c891111d1f062a58303025205523dcc3b9103e224440247b58aee3d323d6c88110411eae24984e5094a3dcc7a6479b8a921c34132873b0edf223c36cc89111351ad60aa84c50e75195619687508c1303a408d45df8ba61d3a2e3c7310ab615de7b7888e8adf20fc3d244a9907a20fc4424425867e0d2e3ce82d791321fa2133c0ed0df20a82132c70d0e6107de0748f5a83a7153432a4193807a064a0d5c4f30a8212b20d1c53f06f212b20cbc5e10bbe13820cac71f03231be43a8410f830e17847f4404d8f9a1ea2005c5b10c0900162d9860480070644671804d198a0024651817d000a33cc2d686b900160afc1658cbd046e08cc11c8c8b196633c402982870b9e06b43da87b71112222c3d487cf04d2000c0cb8195037a404c667400b809a33140028cf30d72002465185ad02fa043c65e81a3196608fc11e81d319e2322c04381f70f8a21e43d687d1108a09ac001800b032e15ec10785c919de306c67641a3821e32f40268cc5000a33cc35c800919460644671817d050e099c3e9885f0f761f1c0d58c8b048a33c430b85cf034506ae0438053203a07da087c04d198a001467986b90012328c0c88ce302fa08dc1198239191632cc678828700a6173c1338fc7035900160048ca3021e00142ce85a90b4a33bc67686a30356088c7ef41ab821e00140c88ce3009a33140048ca3197a0b2c1328c8b047a32cc16b82870f8a21e40d542d78322338c0268cc505960024651810f02fa40540f841ab8ae605f40d54265832209940048ca3021e00142d28ced0b5233bc04e8c1b0499099608780050ade0644671804d198a0024651817d047208fc1228cbd1966322c165828700a6021c0d6819b03ed) (ReplayFast.packedGroup 6 0x7ba8b6c47f0ad90b7e28084ff05bd45ae0fc82e2a2d3028c6cc42018402166a8b3c4e90da614d48615165954e1b4c55451638e620ba40a3516188e615728afc30701ca151419f515d80fa0ae40768f74a2b704c489041ab870203740d55141a2820f528accfcb03e5455e43c8834a2ab331489b51538da61c128a8c37b0c8a106a8a7c7c30f3d1b8e13786e2a29b1f0c39843e99f360fa28a5c5ab1ebd452605884489fbb187c7ee51479e9a45168098834a28711e4222514180860e4289fc3690a5544f63388754a27719c47b3513980e202fa89bc52d0ab144d63378440a26733147a6513189be05a2885d10b05e544be7a6912d861a04a441a8f9120ed3d2644e8f48a25704a41888719196544a63758704a24f0c8c3a8457b8af61ffc1b9512587d6448e1228440a2431c7c170511f8e1a1bac39687010d0a1ce288ec25513f1432e05190cb0861446e10282e2a233028c0a951178a8614aa526c62f149919e640087b28ceb19e433a859aa22b16ec1c64135826a029c0b14ff581ca3fd2889c88d0e5944460519092a21f1284810d0210e0143f6389850c876f20b440384c70e0e0edc06f82a921f9200e4018884a21b0dac21150d7a1ae054a885cf9b0fc544261f78422a20f1e9c44351059f8e156a881c6bd0db944064168704a1ff1c7c3ab50fd80de047a87dc399088143e603a80eb023112be29f84af095a1b241b58ca6a1ef141c20550f5905a201c65350b18c5e42c420350f3912a3f1c2ae50f1899e137c08c50ef89be046a876c527084143ae0518156a1d30e5444850e78a5a1394230836d2101421684284a4a1cb0e3c2dd8420815702940558026a11711e41f5908aa1c70e548554f6388f23d8a800c0710be64002870c26f0d8d437e26684dd023933ce04e8cf30891437633f8448a1b70fac22450d9902e20ea86bc4c3085d43562278890a1a70c340949076a1a303ac83750cf8cba433621984310986432e2848152a193136c22450c7866a05923dcc36d0a661ee425150c58146211a861d03b09491dde3bb85e70af54306830872ca17f3dc483684a2a17b19cc22050bb815a3e0a85cc53d0291426e23e909aa16f121c29e84f70ad142d609590b381ea0cc40b250b18a0e1cb2857c525084542b637c83350ead3fd60948ff4a157028c43050a9902e1e8a853c4c50e0942962838738a147142c39d50139f2227ec7a4d0131e91199e1f886670881428638686eb0e71423e1928f0e902b1e8440a886090930c4c8478848a13f1c6484ec6eb0e75426e1cc8442a1330db4843509787de107284ac6eb201d424e1ca842ea12316e432640f181ee03c2847c8a10ade0562846c8350ab5422e3398444a1131c3439650878a5a1b4c7a68f739ee61282842cf71106e156a841c407101e208a840c4a31ee220dc2ac507f885a1a343bec77d10d941f629e902281df03bc013507b8dd6419e386873aa0a318bc347504d8b7e0e32823d02109411b961f584408dbf1b942c086de9ff314f42b44ff58e320c3416f4fa58a1210ba7c4c5a51e7d3e1e29686d31ef715647b984a49ebf1ddc2bd4f4b8b6a0e320d7c1af0549329e653870099e301247bd4ca789820ec244ccf91106a09a2448c3e30859222e207852a911300fc02184ac910303dc43fc06109c103c607880268a8f151c828486b9f0e182a430c54720cd217e22c90468a8b15147fa483d8a8a20f21efc55307bd216e094904c8f5714b43d5485182ea3d2a423c3111ebd20fe23e8ca69067151467841938b5e064a146c17f051920c62d38ff88c8308b4320482f838e3e223b8c1810ee1157e0be8fa482af152c0ab41a582fe0692134c5450abd060e0c1826884d7060c13541a982fe06a20d6c17f035907ce0c081f283df06040f741f5830207d20f8c18103e10dce1b0837286eb0d841ba437786c20dda217c547085d129624984a48943124c250455d8a8a157239dc5490e75056e2a5815a82a7152c0a941598a96056239ec5490e791ce62a487388e8315243a044358a8e10d2219c547086510b62a3842c8863151c218418f82fa063a401c83f10051fe644587f88f2f222c3cb480f90d6203a3c8c86b0f21131e44084c6905b220443f480b9122202a406c8911019143644c850c8fbf22643ef47e78fce2182415c7e710a120063f388008f0320cc3c047dd90be1f723ccc85f0f311db6444876c9053222442d457b908e15ea286c82f0a19202e418850c898f20ac2634803905a131a3bac829098d0fa640583e8872f200c1cb400d8eea003283cc6eb207b1c64094903c8aaf15142ab507781ca05562a581548ab315142ac50758d7e03241488278895713cc29f84aaa0e704ac0b580e902c91cfe2a4873e9ea3152c7a845df8aa2177a7dac18b1f6906ae24a81aa9f9300ec7e44561830215827c1c5531f0541c62e08f8c9f63062c7d84f678aa23d9a40cc54f10313d860c58f6087130d941c4438f86ca0e3a363c4990d8d0b560c482d48197126c065419f830a067a0dcc187037115b62a6856c8ad715342b545698a9a15a22b3c54d0acd12c624a84b0895b125425643f586d20fd21c5c36507150e361b2838c8887153c22143a586ce0e92103c189040d11162a784448883153c22044478a9e111a224c54f08911d5e2a887568e9f15443a747538aa21d4a13dc18b04f509f60c5827c84f3)) (q (ReplayFast.packedGroup 6 0x33a483084a0a44f13342b451738a6645ca4e9c301060a274a7d4c21b1f51465629b9194a13313ac84c484981ca21223dcc4e70f71478630f9238a10f061c91349d5861227527bdc52d1ef50e5e272908686c70d8c1cb48718e1a21c234ac5d30d29431e02091e0a12f150c84b483f81ea431a0c9c551107d05f60be8192906300dc41845498a92207a840c4e50a5a42020b8c0e902e148c60bb9230a4cb1c64182909ca3fb0adc07691fca38f19748e3873ca4c71c341858cb2a4c31e940ab51b9888e11141d091b88633155c236883b10d21a4a0b8c17106313df624a8f7ca4bf3e442a587130f8204a425e850c8c1305ac304525d80c20efc1d2524d86ca16542c18541249939ae38c8e6aa4b70bb48ca52598a86052246fc8d911be25ac319898691f723ec36989148e6b14dc39a88db85d2050a46cc8d90c5e18d446d48d992ce18c446c4f558a863d52890c2f702620c6c89052578c06255c79952558a86108a929c62f0da63cea928c89b0f861cb2256c5410959416e1b2836920b514e627885391fa1389e3698f3699f30db431a8d54902733e440981c7039a389a927c3650b2a160c27a924d8dba3f42925c7250a55492627384ef12ed430636990c09eab0d941b484229d13160c2ca85910b163d5272dc1db033d33e667c8e89037e396a4abc95712f934e61b2836709f60f6a699cd391a65491e18892458e76490e2628154a483063469182191a513d5e27d836506ce18047ab523f8aa2125c1b3923d8df248f2875c31121d512b627a84aca47b03b42705155a2aa055291dc0f5054948e6111864ea46f193417786311d2d48d649d836d127925ee4b6896106da25ea860c53521821292828c46b20a11cbe39784ff0e6948ce318868ea46314f49034f8789da3e1a336ca6720a919a633686690b3520be0c5818905c905fe0bf882e809b0134135522f8a5e44aa623cc47041a309262ad0290349312e6258c54a45b1e043d8522b8aa2153435887669897312c19e8c50a453147428d916aa44f162c0da8026a43f487c4f24b1986222c62912c7c50b9e014c43b81aca447017c0dc51598c2607ca635c61722b11f1e308863a807f00fc03f42f398d63142169c7c705a60bca7fac6f11fe948668149218938f0c2c1848305138d28ae1888a2a93ab0c4c18789d4a443014490a521f861a2d827eac2851fa9487604381f2a437185c0f9521980a6485290bc30b143d48562e781a8a3f31a0c8fc52138c86166a908c0530b9a06a2907c55d04d213f425a842ea26f139489b520d835217e441587bea41700d40c7520990b207ca903c4f90ad548160178f3e9f5316a49018fa90c7546be2e485a5235e480e01a8f3ea40305d40a148998146117444c8156a3ff0e5422a842ea3fb13e40bd811aa3f702c481c51f98c32192a335c66b073e11028fbc53f07d611e43228385083547d60bb90b6a3e713ac22a8558a3e313ac13450f5896a130c2ac8cc502a9436627785ed21e939ae22d865d1cd61ce425b84c10ab243642164e6b913e228440b8fc7085a12d42ac4e2581b615040a24cb5808616d41e7838c895b036c2564ca5996a38ec71281c3194932d673581bd039232d2735ccd1037e39aa8f7c869107547b61d386029c6328342f68a029c5738ac71a8d3d042e3a6a715ce2b0422082c6964e2ba3ca391a69ccd391c7e08346a24d398422082c6924d339d2634d410b8e2c9a4734e47158d33041e348a715c2151c5534e66a48e43041a3a5a694cd290422085c7184d299a72082c69446958d2a002a4abc97f0bda255a8f5c01b003a4052750c2c51d413dee2728f7aa3d31e4c420515589ca45528f3caa713fa17bc55251e59a9a083474d4d179a2e082c68a4e2b843638aa8f1cabb061a270282bc4ed0bde415c2ad51e183b63eb20cec5bd0339477e29c84f10ad5460e0b69182a3bb13f42ac51db8a5e15628ecc52f08ce15628ebc9c10dda26c28eac5411fa1474e17f91d18cae3d9a8e7c46f04d10b7e07286ed09da0c4c16f9145a28a156a8e6c5310a5e2baa526d1cd0c6229328e6caeb239718cc52c51c98a824632281c7a3102e1e842a580a3072a131c281842ea38f141c21651c59f9e2a6a8e1c36b077147062a091baa37f1b742df84aca37b145428b82e2a37704c40a451b987e6009a0d1c4f3034505362a080dd029946de7bb80c2a36b40543aa41438286145c0a651b38e261cc233bc7510cee1d4a8d8c72d013243da13bc58104ed46be2fc91ad90561eca8d5c71922ad46a626884dd07b544ce8999076a34f169479f9029035146960098278a10b14b484246798cf20dca8d1c705053e1cd28d0c43d0919467e1f18430a33b07e416e519b8a4a1d4a077c0f301dd200e4018706a0771b4c81d5199962217b456f5197905a1c1a8cac62f0e261cca8c9c0b102cd46461b6903ba07612828c7c5290289463609882f7028d462e7d38786a31318d439951878da62bea8c0d18723022aaa8c3d187157e0c344e25187861e0c4c4d95181a3022a5a8c2c0450b821de28c1c12b0291460618889b0a2ff011c1c8517d89fe156a8bdc53309490f061e883c109c145e62eb85d509c1092e1258442a2ef14b4252424b849611028bac4750839455e8ab855898d731ac3948c6ea2e70db42514f078c6a0db4783501d8e1a407439d51718e0a12a42ac516f810e) (ReplayFast.packedGroup 6 0x16441b4924a9a7334e4804458d8b0a163430152fd8b06162c3014b1d96062bbc58e93129e47384424f8f22a5f72c0c58e931b15a941e683e893520f2262251ac1750a7a4c248fe80d901aa033415b8175206603b427c811f0a7a15a4918875f0eba152c1fb8a35069e09ec02f807f07a6094432892e18ede28cc52692faa5b31b4c5815289961e2bf4588853725b149d6097852301da4a2494988810fa528d627c923102ea47f406a80ed056e047c1a781d504f528ce5088a09103e284a517c5ed0bde28bc519881f14691dbe3b78b0ea04716142c6860484bb2c240ba90230dbe097495f44098a0e102212ec25d16110c6e2a581290e260fe212ed275204605d419d83f70dbe461c12e927d0ec218bc970813106361c7c1718e1525d7088c32852e18676097493e862f204649d457d8ab70e2622b406692009e2b0c3478a425da04649d43ad825d240203345858afb14a61c3498252d9a0f613a49705275a4ea408c36f8b0902ea4afe8c38e1884f70a9414e86f504f549d658490230dbe05d419d83f7230e49d493e930d25f949d617d82f725d5449e1a992bea0472c241fb902324ea12b427a92710b7e1b7488186bb224d49d60ba80db23924afc17d92d8a04705d406d84f5265206ac93a84ad09ea49c42df817501b6150492786dd0b2e408a994c0db095a05d482692bf00860d4c08b53278716011c0a148978dd61c641888896a64b15fc2c38604a64701147d153218c661a4a98fc3d30c154c76096827ca5cf0114973531b8bda3c4298cc0c704f54c5e881852aa62b1b0c37e5313814649da988c3c911120e32987c61f040d4c3617d8650a5cb4b9455b4b1d86220c4c58e530b8bde28ba5bbcb770b7614ac391864aa5ff1a0c97f4f4b878e3d2a984c2f723754c1e2749030980b04c438f82e296ef16ec30e864a952719fc87f4a8d8b0e192a3b7c53715261b4c5468b770ede301297ac7291e694b5626784d105412a4e29b854b25ea4c1c31a8a9314de04a496a5307a5ea22b46028b7706224942982c63511591af635e872484e715fc1395303814610ba980c58f20494bfe2f78e30a4a31c3492852fd8c5e385296ac31115264b5454652fb8bde383a490c6ed12414be61158650a5ef19fc24652f58e261c345c252f38df21d52889c7132182444a928d25120f54b0e35f92c2a5e316e42dd84b08b1f16042c7864aa5df0d5c1aa8e16a31f463c3ab50c18a964302976c4e909de2f3a975c75b25b14ba622791da9703434c5c052e78b7a1de2972c31116154b8e2e08fa2a5c31b6481852b98a823efc95c4f498b721b6a3d0c7a11e914b7e1d08448a5bb150429552db96c617cc50e52d98a6e2adc5858a530edf0c443b751bf8a8246fc7de52d78be614cc1b690468f2f02bc0134363892645ec2508827018a0dc402c85d1019e1e5c1b152d587f2226c83d52d38da62ad2968c09d24db11f493652cf8da62a82966c71325991dbe83d870d0ede4b3284fc311213d4b361779188a5971b4c8d850898da618d4844526f8c6a49ba93cc6350132102a5a4c47d24f124863758b48923f247c4908026a4fb2b2c93e8b0ea51f03547b0928ea59311a470552c78b7645fa95fc0db240149f658284ed24fa4afc44a8fc7258949f627685372402033406d927d258b11a48ed527d906e3dc48188afc87f31f0c7b8853709d21b4c25083f924f93dce230836d1ee61562961c5c10db94b062228449073212424f4c5510e3e27a417152bf85d20bdc17d8ab90a6e1c4c399863514a94af63698afca5770bbc76f43f987f21cb28d8c7c3101a14dc31a91b0a5733f6c25852b78d924ad627a9270a56714a40a552b181b641344448118a55f04c4956c2f90291275e36990fc93a70c1c1818b22938f271c4e989d6a55740fc39752a98a6e0bb492d92a7a07e0d023e7c4f708f61f3a4f3c30b10f212e44f3479d82520c0c3ce929ea54b0f8c0518153215210ba816d02d0e0d4a8e1769195207e0d12950c30b084a142c410529f82520c0c81550f789fe43da06bc0d701ba009a43cc6eb06160d0c81587e90a1621e216bc30505ae499294ec0bd0f1a4a6e7c889fb02ae142c84e5299865a1c7c75b52978dda1bac5975295959e1b4c5634eb782620be48b54e9f825e0522747ce8f1d3e3adc1628ede9d1f4a5474b82c11d1d4a5616582c31d654a4e1b3849709c14a46319868ea08f13a4823528f847e08ec3ab504d895a13d48269270a1a3134486840cb81ce032a877c4cf21dd4a36075806ca51716142c6917f2515463e28a918ea51718148d443f3825e0fcc04852898316061c1514825899a20924e9c30313a54a1e1968655206a43fa942c4fb0232046c03e82bca4ff49fc7be52839d523aec1628ef0a50313ec25680db0792046293fc4fb095a036c1df8118a4fb124c299880aa4f7467c3be86908e071c0c25b8708a4f319cc87d52778dd6197439f9011233d43f629984e90bda0db4823d0470e11430609490fc915b13a486041af86661be407682b9035d20660548818915722ac4568026917f22fc4608026a4eb03ac03b8118a4e7036c0a2527181b63ef2934c30505da49a2937c53709da156441b87358f861b4c7c380cd0e6949b63398f6aa4d71be43798278a4d31bac29986d30f35499e27b847b0ad148e63178635135140ee29b836d2075418629b86d306da)))) (q (q (q (ReplayFast.packedGroup 6 0x20b495587030bde033a204c45308d6033e338867f17dd003658587a1019e4bec887800d0d924ad4976840908ca28cc15686ff163e2cfc1b6884688132d8c7fa8b30801b443c37581b90f420bec06792fb07ee003440782a9055a208c58f80df2079003697688791fea00342048b3e90f34bb45b1840916e9211e3759265207a2274261928a9047036c995440988ca1bac299836d0942207441184091f2227ec94d8809016a1cec1d9850b09860552006d2ed0dd6254c5b18955179e4994423903d0a66226c050809f01c23dc4250917b06e20032407c1b90f420bec43c92fa8f432c2c97d910f26621e82204c81d104627ec40784090e751e868878131019e1e8480fc6c9256a41823d0d2fb06161bac88082e924a24bb4382887b10fa20b44fd8f710f421cec59f8b3109fe407a928c5412669443e97d80cf07ee28cc1588a0b221e4c24830510f8dd60fdc5058ad726122bec1b68533221e17b412b8b0494674bec0678ad7259a24045828257141524062f989e691fb4a7c262903e90f31bac43c84b9207d033e27d80cf0d9249c483040cf96164bec0678a3316122a8c29b92510e1a27a4317884915e24b4458240cf89f623f43649271019e2c2a47ecb0b25f64cb415880cf01b63de450540cfa5f62c2499b8afb11fa2404067532d96164bec185933915f6036c7bc933726594ce637584e9207d41ae37d906aa557028c1f192aaa66f13a425c8afb1616036c7bc8a0b056221e299ac0db02954cce07280a302b14cc61568aa2942f0ac41568a16a65f028c578532d9616282c375830b056240fa816c6ed0bde0abc816532b8a8213d4826888902394ca617c814aa387220c256880923854c6e3b2869f8d3e4c4e37c832921fd4c262a084f501b6413444492a0a60b17bc158879c994f13bc65352a181da0ae408e506195f61b4c5844ee786da3b9a823c53320c20db48238a40a2030c2c37592a1067e12e488087ec9ef303b403e82b91ef14bee0dc8ac8a31314dc1789188a5c314dc67450478be6411a966c5ed13cd4ace2f6879ca18b1bac862510f89d2443a408c46b0132204462f434b82520c0c1a58156a5570564854913a994f12844118f71101221f4653529d8bde1c0a8a0c6ed060e40fe4cc870493d3028c1f1830b2552227c45088170ade44ec26181588f2b0bb41818ce9207e0cfa313c71f13d20b8c31383f48edb3dfc29540cf8da614dc2a5830b0e1a4504954889b1ee20fe498384a1024a049c01d80cf080a0ff43ca929d01421db2954c30b20f54a2e40383b08977028c1f185370a9604a4181871302ae12ec3cf84bd10154a2618192a6a3cf0c0c954516d867a055a8a0c30b24a144ee229842ea22311941f19110a24f40ec36f8ecc85230a44270507f8eb241e6196913aa0df13c47fe503ba57a2c3a80cc2f10c6a3fde95583449f270d141788b169e474b6458b4f158c561cba766cde11d9a159476d4811817a1e4c4084ca38262328a788c0991ad93c1e3ac8fee9da71bac95047cf88f60e6427b91410f9d1a361f1868c9d7b1be419987569bbf1be4199913c9b731e4405f4d398eb244f262fc46b013218cc2054bd19f2602f25a8c24f14910b663ac866f08fe45b416c85668977152c1f180a308a64a940a984bb10161e7a4ebcb5716b6275c5a84b598e1a1c4c5b0400da0320032591c2ad22cd2c7637682ad0e092a362f7879c8eef0ab407284248bd317a43bb4a358a6e4b32519c30b060e2d1215dc303057528be28a92b292431b4c398491f8a6e0bc431a833f084a1fac2858ff6915b033498348978a4e052a40fc751206a1d5a346c68d20fe219c260919686a7205c41142fb85f62d641858b8285f70c0c1888bb885770c1c58f40398afa00e212ec5830b2a1b720dcc25d246205d429e81b906a646ec91881b9224e0aec1548a3502ea14f427c856908961d7c3ae854b151a033417d9267123e28cc58e85ef09d2225c3179167115a207c37687131645247e4908afd22ce2c3a17dc54b05f628bc48f84e9112e275c40f8ade951b48c40dc83532401225e58b88971579247e5818ad5156a13bc44b42fb92422b642778afd20762c3a0dcc1750a7a4c240dc42819da617cc5e841b9946a05d429e84f90ad248c43af875d0a9a0fdc12a8db9019a036c06c82811a7203ec03b83c307a60bec546891f04a2152c1fb8fad146629342f78ddf18be065c0dc42fb819a152c1fb82fb261a4b8269cc53d050236e406c80db04aa48c43af84f902ea0fdc08f928b01d60d5c69c8e0f1d3e41ba707c5830b16181269cc0eb01b234e248fce9f123d0a066dc80db146a3ed4066825524621d7c3ae817504a20a02546ca8d0292148c2704ddf9cb23b440de8e86951b163c37e876f8afa2a32140c60b0dbe152c1fb86510ede28bc1a78a4d1bbe4bec7888f331d7a0a048b2491f81b2036c06a80cd123e4a241898b109b73095451a81750a7a13e42b4844b2462046c08b80df01d6383c93383c907a601ec25692010ebe1d742a583f705f60d249868f070ede28cc52685ef1b713c1e36f83f71e0e293458e8f231bbe17bc8f386ff1e2a27fa783c90520f1383e90092310ebe095430583f7265213e40ba811b01d6045c3ae82fb06924c3403f80431e0e0fdc52692ff1c1d3c1e5878afd15722c4452a8ad906223c1a925c58b0b2a1bf494950098b2a) (ReplayFast.packedGroup 6 0x5dc076808f256221e406788810f422bf49518ab491030fdc00684f90a7a05dc2b4808f10f2122c0dc92310ec61be41948a92811f03b4067800d09f214f40bb856922ba4a04047887d85622822047c00d09f214f40bb856901da4a048ae926710f2033c04787a115de12ec55a47a1947e2de45468c02811f06e4006923110f21d8c37c84f90a7a05dc2b480ed25021b7c8ae9267019e112c2a683f7065243fc32b87a115de028c8cf81f710c6023c828903a811f1be461b808f09c11e8651f8bed0f42300a43cc00d09f214f40bb856908fe21f44408879055a2a7c4f48aa890f3220400684f90a7a05dc2b4847f090e033c1fb887901b64ac406f814305d23b4a440c87d001a48c427c853d02ee15a42438759019e0fdc58184ad209a036c93992b10086048c09880df0286045c4e982e90552109243ec00d246213e429e81770ad211fc2438759019e0fdc07692b1160621e657789e91601208e1898b18903b17bc51047b986da2b023bac36d06c5033e067800d246206e43b1800d069748c4145c4f90a7a05dc3588568819f12740dc80cf252a033c00692310eb214cc24984f90a7a05dc2b4844b03722b3c565862f0f5a0a2c5568ac12226499c1f18ac48517003427c853d02ee15a422581b924621d64067828b15961eb4567862f0a6613a4249854b069621f454c86ed01ca40b43808ac10eea28042f29267072601f41ed8ac506d60f8c84183628f5b14cc1b685ed194d0a2e067800d24621d6429984e9093a13e429e81770a9a06e407686f9252a0a2c154811b023e033493a84a50f5a224c5678acb0c5e1cbc346c2e902910d2e09884e91ee24b2c8bd8a49019a0be40a3428b837212740069231019e4a5436f86f901da1d6427484f90a7a05dc2b4844b0a9a0fdc61b8ecd09c20ae41c9808f05160d2c094831b10fa1c0c38284c5254a1a3487e85ef1442499c511468d944a2e9496b847b171d0d2e61b89d714322d6c1e085ef1c210a2e61b8bbb145243f42f78b9307823842067c00d019e0ac4156828b22ca003406782b105160ab49188759093a14f40bb83f70dbe2aa455291e70c5e2a5c70a8131255a1942145c2a9093a13e429e81770ad2112c2a680ed0236047c36f80cd00de0a2c36986ff14221ee48ae8adc85171be40768c3709c222041e181af007d033e14580cf06961b4c8b28abd0c4f039494f434b819e1b4c145800d24621d64299849d22ca40ec18380e5068640ac3f585092532203462f8a58819f0a2c29980cf06962a5c3ca8aa88697033c145800d24621d64299849d09f214f40bb8569089615340dc81310e3e1b7c7668c37057a14ac1f08627168e0d2c87e847b1669189e80c8621a53229121a5cb47167a028c408824f14c90a2e00692310eb2127429e817705161b4c81d8621157a4acc3ce834b15ba17bc051915d24ce281a310c00d24621d640dc8465835e102694c82608517127400692310dbe1be407687590a6613e429e81770ad2112c2a681b907ee3b3461b82b909c2023c145860d1c2210242f98e30881310243ca8adc8813286c2f78b6485170e4c29984e909f215a422592670786046406684a5218620742628f9103ee1f048558ab2811f30dc098871f065214ac21b862705f20982006d01f011e4bec00686ed055a0c1c0678ad709de1c1443d888715f63e443f99077067e048c1749250819f0c1c15686ed09d214cc8c8828a801b2a8c067800d10f24bea067c0cf01da023c00683f7081211940d78a3b0d1a208a232c0cf0812003404792fb09d206bc50e90471461102604792fb03760fd45b192db08ca13bc96b80710e12470c5ba40cf801a1be400681b9250d023e97d808f2662033a1b1c4e90a661282067d2fb011e033c5518b09100a2ada145c0e50dda152c27485330e0a21ec43e8f910fae3dc40ac828b0512028c1b140cfa03e033a15dc26322b5033e15d800d019e023c97d81b92532188407283070dda0cb438f8131068640ac3f487eb0fda140428587d70f8620b4144870304c617948ad82e705d20624102873113024a1c80a8a4118020dfc7ac42bb89d2023c97d91411545033e047800d25f6102415d83430fd23e4406786c9256a223c5ba90d3167d223e15d83430fd23e443698b811685033e15d83430fda20b43f48f9107ea033c3818b1f0bde03945be8159013a028c4478b6c8813407c97d808f09f600340dc832d253206ec55182bd060e1022310ca6320322d0a204c1bb019e3b1c76290ff0d76098426d86b10d5a1b7c36e837f07a9023e00692fb10f2407c006880f25f6023c1fac40909724a7a047d2fb0c42023c00686f909f648fc076855112662dd424a84ad1efa418c1bf839307362db460e80a308a60f8c217881b0fe60d0c17f83f50ead1a3615c8a0a8c434bec04784e9156e102618188fc87eb195c0678409060619c433f8b7d0f422db2047c00d0df203b427d855125f60fdc098871f065243fc43c868d092a12b42a080db1f7e418c295862106fe0fd404786dd0d7e0b9a43cc2b1101d211e1f18c5e8d1b003419486f921fe1a3442381af1475211e32b84090ce219fc5ff8be90f4317bc051927a819f0d0c3d087ed097212d4067468d801a0ca437c90ff09d21a34407c1af14151a3632b800d081219c494c867f160a294c57885ef0c661a323d0c343207e1fb426284c1019f)) (q (ReplayFast.packedGroup 6 0xba48e0805488c3033c29b8103011e13b42ad8837101a1c7c2a88055092a183423e84690262150429583e124f21882081c555011d033e02a833b011e1554276852f0ab620d47c884b3060e183483b82e90246030a02ac0cf00aa040c29b808f09da156c41a88411f2227ec3f992a9156a2c0c86986010f422a82081cb0100ab14cc27480cf011e156c41b810321320c6c02a8aae886f0bfc40f41038a6613a4047855b1072201c41a8f91019e2af43e090d309862aa4081805515b9040e274846121ce0db41d980cd076201bc2f9811705722842067c08f09da14bc2ad883513f6040c25180cf25520a7c55084371605128e5808103811e14bc276855b107220b441b8f710aaa1b7c19d84a30da64c1c84c81031c3203343b28b1d15364a1426f928689672aa42598765162e0c2c1928dfc8967155423e44a3811e14bc276855b10821fcc2aa83f700aa2b74873836d019a12cc554847d094512ce46d860c89470cec3b28b171c060c2c99382e9068111f619d81948787118c3d643638dd60c2c3868820853f0ab455040cf8a5e13b42ad883513f64aa436f833b0aaa033c0ca92d8820715543698e190ed64c6c25140cf8676155414f8e1880ab1b7c006852f09da156c41b87c3106a3e4419d8555019e01543b58e192076040c580925b1569040e3698abd0e8e1f048ae84c514220ac482b4055819e1b7c006852f09da156c41b87c3106a3e441e1805516022ad486992cf19d10156006852f09da156c41b8f7106760d8c3698397260e0c6c70c836b019a4a1423e86ab00aa46a4174810300fa18346f082b1142911f636992c886c7003429784ed0ab621043c988371ee2203441a8f910e8e0d8c2528e190d3e0334225847d0d4a12cc2028e148e8f2af486991648d3f4b2400643c3819e1b7c006852f09da156c42087f322ba0f0c43e8b01156a1806181902e878703b427d800d0a5e13b42ad88371ee20cec2aa86010da64c1c70c8c39186e03343b281190df213841e192c88c034574006852f035713b42ad88410fe62af450883032091033e36f800d0a5e13b42ad88410fe620d44fd833b0aaa0fdc067876b1c3240ec0d58601160218bc9548e1725b24a643284601a2ca0dc61568307068506ae8ae8fef06e221f43ce8a3f035630221b8c6d314222c5c15881ab8dd6415a067c2bf001a14bc276855b106a3e440d58515019e11f41b8869f0e8e0156006852f09da156c41c88371ee220d43eb8f9100aa03340a144b386764a1426e84fb096601f430083db06d63db457b44b386760af408b806f01810dc623e86df0a5e13b42ad88410fe620d44fd833b0aaa457498d8fef1c320dc4259879da5524b62259ca3f18120c2c82443718da64574225852f09da156c42087f3106a07dc5088af70562028c1a1919f0616195c75e8b16819f0afc36f800d09660dc4006852f09da156c41b8f71106a1f5c7c8883900aa033446d80ce8947155436983971c1638641fe87651c2a1be4194869721fd06ae09882bf001a14bc276855b107220dc7b888350fae3e44251847d03561a7c0a380cd00aa1d1e5508aef060e4cca34fc00d05d20be43068aa108962aa49378a448357128c098800d0a5e13b42ad883513f645740d580cd0e8e2c049548b030d3e3fba3a3c00d0a5e13b42ad88410fe620dc7b8930714220ac4346834489470afc006852f09da156c41c88371ee220d43eb8f9109661d1c066805506e32c0429784ed0ab620d44fd92a915422c0c1838469065a37ca02ac54b0926129498384a30d9a0d841b88aa9121e1bb4156830701ca3d4414484c702b20494093826b00aa1f523a3c4b302621b7c006814705d2183455080cf8c1a14bc276855b106e1f0c0678aa88c1b13b4156915e8967003419d855508d2383414fc1950ec906e63379312835704c40a240cf8da61cbc1cb83fd1c15003600684f9019e036c0bb83f7095a14f42b48ffd0b7e4c4408c80ed022e0aa4364836b011e112c91881b9035649cc0a1812302620ba414f8acb155a2b0486c8893232a2b3a14fc54b0eb211fc94b8acf0a6e2d64398888d112620b438284b309de14341f18b8a835713e406d817707ee12b429e85691ffa16fc9888365035613e40bb811901d61d1a067c08f019e06e4563428185da0a7c8ca408f819e003427c853d02ee15a41fb808f05020aa41568aa1095a036c3ce888e8503023c006853d09f205dc1fb82810c1a036c93992b10286048c09880df05d2109443cc303060e2a5a140c281001a13e429e81770c1a06ac25680db1ffa493c1bf90f90e8f1b742cb907c8c1b023c067860d15422c044028ab48c1b033c0dc800d246221e43b1808f15422c0421bc30701ca247c94c8a508503023c43c80cf001a13e429e81770ad248c40dc83f7057a10dc306888f05021d1c6ee42818dbe28f481d8280911f12b482680db0086045a21bc1b9011e0af400684f90a7a05dc2b48437095a036c3cec3c9022d10de0dc808f057a003491888790ec6033c27c853d02ee15a42259127141217bc204879d1569023e1fb800d0a7a13e40bb80ed011e4ac443c80cf246206e43b184370f4306bc43e47478bda4c2a21bc1b9001a48c443c87630df2023c07684f90a7a05dc2b4854d07ee122c3d082b91856046c08f84e101aa49d421b852b0e8e22067b082668f430fdc006853d09f2) (ReplayFast.packedGroup 6 0x9cc310837f07ce0bb438983f515464b3c2e343e7956e2ad454b84ed0da623f21bfc53f06fe0bb438983f507ce2a8a1bfcab7152e13b43eb860d106a0ba47c88f5102460522139c2bb04e61b7c1bf8303025218a436991870a6220f40d7887d0c010dfe13986df00360aec37c8ab7156a13b429887d70da620dc7b887c3094a03341bf84370c510dfe28a870b0a52458a139c4ab04e60c0c02a801b05760dfc19d83778df21cdc199881f0ce21c6c6fc8377256912ae139830305761982139c01b0576151c55b84ed0fae198441c880711ce23a402a837f0df21cdc19d8333103e19c4292871b1bf20ddc2558273155d198619d876b066637f22a3c01b05762adc27687d7107621a441c8807106a07dc47388e900aa0dfc37c833b05fe10dc38585250e361e842e386c909562abc2a3827384e62acc8fb84790cd63072139d04504e5151e47388e9156e14fc3b58ab90eaa17b423686570cfe33bc5598385072a151a1bfcae5156247340948303107a227430042bb8036015415d837f0c42198436f86dd0da64b3c55a829f10091b767e78e191bf630d43ac874d097a1b742a58ab9155e2acc54b85ed09de0e5437682ad01ca200a330cfcf03a6112c23b86610dbb04a417683f508ca2a7a330caaf156610ec54b462195622a741fac2ad10090dfe02a801b05760dfc1fa8fcf0a7619843698ad5240e1d6431083330cf706bc3058df48cc3015400d82bb06fe1b7c314c3331bf512f629d8477244e1b921facab115c614d4369889d0f290dfe95b91df0eb2015400d82bb06fe3f3c1fa4465814649821fac3331bf600e47ae8df50c422b640d792fe86ff2ac444e83f485770bfc181887915621be47e78d39155e2ae415d81d30dbe2ad423886d31c150aee23b8ab30146217c139c1af13fd006e02a837f00360aec39b833b065a4a1c6fe86f90de61d243b58df906ee37ec36992b520c24b3c14f84ed04e50dde34186df0dba12742ce8645070a17042d98df71be2370c6fa8611007a172433083770ff2217215dcae509da0cec19692870df22a7415682738c1a0a2417482ba803711947e782730da6006c1bf871f0aa241fc19684bd257a4b3c56a829f0dda266480644bd985a14ec36487d888cb09cc36986c900aa2b8c2789270874b11dc2b4427380360dfc83f832d1bf6097436f803904e6074c22583a51f9e11dc7ae8df508ca23bc56c84bd21fe37e480a86850b7237da232c5ed154a10ec57943a5865a0dfc1d2401b88ca0ca400d446586fe0ca46fd80390df243fc783867f08ca3f3c7ae8df5097a18862f685f3123d12f656980a3048a35ca232c32906fe37ec78383a580aa2b9c9808df7253229321bfc71f00aa0cec17f830706fe0e943648195153a4b3c47288e30a7e4a1c26786f30dee3f441c2867719de166c314876a874b0dfc183833b074a2a8c27685310fae4a1c41b88390dce3dc44168705055243bc21fc0cd260e036c55043a588fa0dfe183871f0aa2015423286c906fe2a74967853b12090dfe17f846500371c7c36486f921c243fc78386d30aa2015433d867f06fe3f3c38486210bda13e407681af247e182c61984e1074a10fc00d8d7719de12f40518aee920b12543ecc1d30a721034098852a8c431b2448389050c4240ea384c8ef11e22b54310ccef097b0e1429c437f8df243fc33f871f0d92438478386d311e623d45718cef03a614e41bf848a88cb0c1c17f80550fb213bc2328a9d0a7641fc55285ed0c420aa427c8569089611dc54f8395014612f432b90ff09be1b9c08f870100de36e44414621a0fe2a9429d8709110621a427c856908961a4c31886209267047c08d82a5036200fa48fc1af14191196783833b08c92276158889c8fb30c1c02a87d9238a2a723ecc0550fb20ac444e8fcf035e280a44ec1af14091f6617f8f070e3e1f647e78ad91d6e292c17886311fed1f6617f86f921fe3c1c38f805515ce19fc5708eb7149a194405182451af10a2637680e5051118a631f83ed040a18a2144c2890fb23f1c2b7889c91fb2c7443d88851f223f1c44ecf510a02156a410c5250a2a440c1c2882091270bf4443c647084120862dc841a8faf14c42ad47d589da45c23bec6711d791aae1ca80a3097b1a443be84328877028c27786ed060e0394281815887cb410c44341038972429a067c43b09c1023e33f8ebc80ab023c0678055157a2c5c18186eb0e3240f484e84b911423f1c08192c51611015604780cf00aa040c1db82ed0e260f9c00643b7956e2afc27686eb01bf0c2c807408f819e015424a854b011e2af4094830302062c24276852f0ab611a444c90f5106a20e457b8f910f82434c27a80df097a131455486f920c606bc56e8a110be60eda047c537011e13b42ad8835106e3e443ef87c307ca14dc081808f09da156c42087f3019e015435587a106860aa41569033152d1e86174833b05fe21e437c881f0a52030a355c0cf0a6e023c276855b10821fcc02a860d152e1aac34f833e8d57033c081808f0c1a2a5c37c8055086e1c2c1f3d2b70b8d0f96094830305da1c4c92f87c121a633a451a82cd059e0f941f380e10d96060c7d781f28d3f0aa48194461898a465a21bc33b086d033e067853700aa118404784ed0ab620d441b89fb101a1f0c954813108d2128c52d84b385f2030a251c635013243dc8c4446188c2))) (q (q (ReplayFast.packedGroup 6 0xab427680e5060e15141a1481f82624ca215dc7130a621f5c2bb8732853f23f40ba81a30aaa1dac53282bb053e207c7f4429f853e11cc55242bb89da0ba417c82bb08e609a442087f310f20d0247ec175034615543b58a65154a11cc14f88fd103f04c43a68aa8853f033406d81070dbe207c76d8f7b053d23f62aa876b0a8623f417e814a91fb13b4552847304d220ec43488410fe6150c0a582e906820bfc1858aa9148a2aac8e89232903f4b3c554462994423fa2250c52d094110fe1f5827308910aee590844d168d0a2638986310c51068e0ba84ed03462b3c131caa9055a0b7c183860d11fa0a243648263162e4ad415d41a3834612cc0d1843f0e9b113454b443f89da1f5c41b8f710a6210fc27687d7106a27ec0d192a915561c7c2a8813110821fcc0fb855502ea150c0a582e905f22914520834105520ac417f89fd103e133c26f84d509b60474295891f00fa0f8454f8a1d0e99068e27687d7106a3e440ba8a8d03461bb454c4a8d9532434c55641a389da1f5c41a81f71f2205d4341854307ee152c0988a6501ca0ea4563924f01b6068c4758ac10cd611bc8718ac494cb05d454c4a638aaa4a1a520c2f106891db61f591428cd712542a783eb08f219ac3b643a989da1f5c41c882d106e3dc441a86d3075128fe2a79036947b117405181f71f22142c28390d6875341741d4870094770fac5a44a33a0622c0a16dcf4d04d20b6c6044a318146433a514cb1705be2aa2512cef10e523cb2300c36b0c011e5e05487969447052c510c5430a4e108a50dc543019a4434840482789b601b22e5ca0714350ea629884ed092640c41cb88270076168c2e583a90bf20dcc3fc884c943b028c8ff4a1b88ba432a50ac0a3219917a632b929081c7131407180e10bd21c02506c0a315ed281e2618432940718c434949e98da61c024f3c3eb08ea43ea4ebc7a31f22205c41a91dd085d274e1f48ac08edb47dc3b6466788f20fac335854f0732199c4cc864506f63d8a4ccc59b1efe402a4aac0a31f2207dc0ac91d32195254e37c831f0ea90b6e2a1844b08ba11bc5fe8bdb07d60b6a48fc3eb08f244d2482c48307b9064e1f581929203150c25084a506d6033444bc897083923be6768e51037e39fa090c0ed09ea0e1427086f502410c662f68318913b408425241eb8b1a07aa44dc5bb0721223e93e8b98905f04c44174885841e373a06ecfad1f3a0374258487d907a0d0242fc46d04d12176076833890b70c0c90b4805872a47c441a81f721a91186230833e900744143f84461884a11843f647d9808a3eb23d2c0e5060e05623d0c18b030e0a9a3cac00d15c91d361568a9a8e93091475e47478616274a3a2c5ef13cd1c268f786908e0f3e443e046dd8316062416e46d5808a4b8a366c5bb0b723f42356c81b0f4e054a355c1cd1b911a7e2f685f3144919ee33d888485ab187c16a437fa0f61b641bf467b9f8e0fd2330c527029118a6177873285b70de420e406780ce0b6a310c6ad0ed51856274915287871b4c1e146018a6e42c22b9d0e50839151e5e88156897b14d43698ce8896713b43eb88410fe60dc2255c583004d11f637c8333103d113627687d710821fcc18182ed068110ee38f877c886f14c43188318885714ec242856884d709ac2b9901a87cf04a487543b785e20d021b1c09d02ad0ca62d7901a85b31e940aa41d385b219bc23f85130a2a110426d874e80ab1134874401b80360cec0e98b17061601543b28b091bfa0b7c5548329160214b442d832515790ca60e9801b162e015458482df15521a7c0e9801b162e015458482df155203b4185833b0eca37f461e8de305720a54508927f12022b7202ac05503a62bac00d833b0a760f9a0e9c01b0676074c95488a11f8e0ca43b283f506c61b7c95f4363a55222847e383f506c60aa4156903315450d8e95488a30fe60d8c30082e923820eda1fac4ed0fad0ca60e9801b00aa0cec27c83f50a760ca21fac4f92552226c7b883f505520ac41568a05153a4574076811b019a223c1bf8ae287eb4aa445187f311363dc41b1860105d22ac429e81310186051c57180cd06ff14d498341d380360cec0e9876507ea0dfc15482ad20662aaa1bfc01b0676074c3b283f5161613b43eb88410fe618047c98abf14b604c425941d380360154576833b1f9e074c56f86df25b20fd43b184851c1611641bf8af887eb1b7c96c8e1887d30de425643e789f20ca690383290ad10dfe33984bc83a7074c8ef8329890a1d8a139c4d30a55022629a8ce88037006c0448aa9055a0c1c1398b0909da183447e828904c60ca415dcb011e9a20d47c882bb0e8d0ca600d8089155209cc584837f0c190aee174832d22b509ce00d8089155201545758fcf0a762b7415d844b08ee10ec57b408980aa006c2a58273161211f455e812906060ca436f8b011e9a20d47c887c102ae13145848f4d107220b441b852d092613b437c890f12260cec19981af1bfa207c6fd8a110e161d1436686d50562202c6fc87070112185421585c907d10dfe174837781b6050a194c33b04e6006c02a8aeb08fa2af418183331bfa0ddc3b54273803609cc55e830300aa2bac7e78add0df20ccc69c8b0f0bda19ea139c01b00aa2bac7e78add0a761be41948f0721fe2c3c32b85ed04e60aee27c856884e7112c23b86ab15ed006e02a801b0576) (ReplayFast.packedGroup 6 0x150c324842108460dec24744378aaa1dac37c83330eaa195c7f78ab9157a291c3188ab908e61a3a1b1c1a30aaa05d40718363085303540838333110211f21b1c55502ea068c07186f90a864a1c23e8ddf0a4a1c6c1b188930d4a108c1b5829f156a0ece27a91be86c7155423e85291fd10a7e1cb8abc8243125c89f41038cde1db2071c10300d6068c276812101c60ecc41a8837107227ec7b8882d162e14c4226879d06c62e145bd88ad053d0d8e298854316062c441b1930723322b7c0668437103e296a1b1cb0316224c1c0aa80cd05b73de4509429f8a8613b42aa8531089a10a45bd84a106d6055416d83a7063218ac14f415585624a72071c54309da1bac185900f06c620d44fd929b213a499439f809d0e16195c071903b0cba2bdc2a783eb0892134c29581311579038e18584ed0dd6403c1b188351f2227ec84e850b02aa1c5c38a8839105a20dc7b8929b161e244c4878b01013e1eac250803b01c50d8e7a6826908e6300a090c55502ea1d94081806b03460484791836309da040c0d1806b0aaa05d43b28121076620e441688371ee220d436f8b1708de3cc423c81f71f2213b45818af90942028c51e8b1923fe171c284916c86c713b408181a300d615540ba876502420ecc7918362885311343698b7a87671f5c7a68c0886c7068c03581030aaa05d43b28121106e20e44168363162e113455f43638dbe3dc4076854309da04c456f84fb09063cc41d9853106c63de40668a32876726444c7845d0cce2ff21b1cf3118da13b41b186e720c6117457c43638e0a0ac450942db96ce3de450f412189da1bac185900f0242473c18586eb106a27ec94d873f013a195c3b68a0c824313b4375830b201e04842ad8f4d04d2140427f8bd508ba1cec5f688a107d60d8c84d4121861613b4375900f106a27ec94d909d24ca1cfc04e850b0cae1db4090848305b62bdc214908e85b7028c5b8412191322f2a081c1a300d60484256836b256a1b241f480db09ea13b416d83b302061f5c42f8c16820713d406d83e9256a1b24256836b05b616fc24a8543106a20e47c881f7020612bc60b8bf7089a153c1f58b8502624c5a257c46d21b10ece27a80db07d24ad436484ad06d62b7c16dc4ed0dd60c2c80782db04d211bc2398bd685b713b4375830b201e03b441a88391f2227ec4168807213a1c1428582a902aa0474261806f16422b72081c807105a13d407684ed08aa0e541d9806f023a0aa408190aa824301ac0d184ed153e04843eb82da824301ac06d83e9256a1b24256836503462a7c4af838709ea12542a18b31095e2cd42a783eb08f2108431f86bd0a5604bc09691bf0b2e009c1d08120895f20e440384ad06d64ad436480db09ea150c2768455072a286c25783b305d217cc037814b2542048c42d8898966b2dcc2268bfc966301ac06d83e9256a1b24256836503462a7c4af836b09ea150c098814b237e0ba42cb866b15f2286e41c8807106a13d42768455072a12bc1d985f300de4a845218a3d0b8d257e2a184ed17b6257c3eb844d106a2d9c098866b179a28f450d85c6953f12b41b592b50d92036c27a80ed09da0c2c54f91cf09da1bac41a88391f2227ec4168807213a1c1428582a902aa0474261806f164311bc1d94a9f89da1bac185900f07d22b721b1c56f06c5286e1748fe88927033440f42a79eee14aa035c17509da01ac3eb8ace854711cc5dd429f8846107c1f5848e80d70a7c41c882d106a07dc7c881a30a8605d454f806b155a2b3c2498ac680d71be42a880ed0a86125495a84f5095a036c9278385070e1b2401c91bf09c2440c2cb86bf1436048c7bb806b054e0a8a50dc3930df21544076852b01960f841f783eb004e286c92e806b0252437c153c2a705520bfc081815496331c0c76d83ad022233fa54fc175053e2a7a54bc5830b2a1b8214fc1a302ea15540ca8131053e20e441688370f863dc441a89fb02ea13b454b846f16324a5459080cd22ee2b2c5d88bb30a62447a58cc54309da4ad406d84af0d92052c2f682e9177609945de4a9782ea04c441b87c31ee220d42a18a97252a2c640ba929509da03348bb8ac6964304c42a18b1982960ba45688acf04cb14c41324a978262150c95a84f501b6493c36491bf0296165c174866b152e2b3a54fc83513f6274a511cbb3213e2d5a50dcb550146117421749d395a2427c556429f82ea2b3c0ba81a313a6150c2aa829f0ed6286c7f78ac709262ab250dc175106e1f0c4e992950a623dc42a18a1b16b21cb42e3862b05d22b1c9838397019a0dac5114a1b82ea20d441b87c313a61b7c94a8555053e1dac6368c6f0a623dc42a18131153e0fac295870b0e5a171c31582e90842052c225847514352a7e6b8853103ee3e440ba84ed152e0ba40a580cd020a40c467f8bb3175a2e8405d8a309437286c5c6429f82ea20dc4e9829e952f14c413285c7147a2ea214fcac1053e2b1a50ec175159d12be403882d09ea12ba480c6c90da64ad45ab44938e2614c441b87c3106a124c369839721821cb41b5904e853f120c14f48fd87d6111214fc52d0f863dc427686d3072e24041b582e91e2a107a0d1c29f11fa287427681a3152711cc13441a382ea287414f81a3106a3e44869883b10d20b7c2aa8ad1155a1c7c2399299065a29243b58acf14cb1d4c32b9232943b068c0ba8aca91fb)) (q (ReplayFast.packedGroup 6 0x19f605c8cf28cdf13bc800466b84223eea32ac53124c5140e22c8502829b05348db46458a6e496a31fc06b1575180686487548b9704a44fd8f910e32491a259c06b01be2aea257c3e917911136051845d096609a428084fd096a055c8549302854312e4150443f975e0fa45c844298a021572150c0a30d5a10c2139c67f0849037e06f806b02ea09cc150438581461174259855d05fe20d43ab8f9103ee195c2e542a18e3e154409885430aaa1dac7f782a1182a2efc5a58473070a039418388351f22179c0ac8bf9013a19fc21f42a18aaa1dac38f81310a860a8457a8a3f09aa1952150c5310aaa1dac38f80a308ba12cc2ae82ff106a1d4c0fb89550cae281a139c0df02ea01ac139854302621c7c2ff8bf9177e117415083070efa2d2a139c5310852037c38f817500d61df4298854302621c7c2ff844d095e2cec139830710821fcc1db9299151517fe33781a2895f1c7c0988543092a28fc57a444d8a8604c42a8871f0242155425980a308ba0c1c2ae8925106a210494381f70f26133c26a84db0a5602fc1f083ed00de47fc80a8b330bfe2412214c0df0e3e05d403584290efa2caa214c06b02ea250c2a1813101be154438f81210aaa0394943844d09aa1bcc37b8ba70a5610a41f68b910b36120c322837b083d037e0358175162a037c58943859e9a47c460383e917b1037e3008acd070a2bd4185870d15fe13947a683a901be20d4486890b076e13147c889fb14ae056439e84a103f2027432b83f305461f4a1c2d2b501b60e1436484a1095e1f921c2c1310a86125495a84ad147e0e14881436fa0260dba300c6010c7d199e32384228c7f2efc22e830b054312cc2f382a1106a0fa48f88bd88c0314c4566830b096509ce7a687d712ee25d45f584eb04e517a618586b48bcf117413144bf82ae056428584be8a8b11bc8f844b388ba15741318834895f0bc452744a182620be47f4444d8ce6068a21bc67d089110a622e80a309d620cc1ca883513ae07dc4304425865a43fa1fcc425067e142c8a687ea87673e444fd873d0e7e142c92143a986161fa43f8854513f63f1c8be84be86df20d42ae43638e1a1cca18dc49b093209e216dc73f0982471a169cfc70fad0a8e1f592de854314c42968c06853f01ac56642738cce19ac5e9426383ee3e44051815902ae130c7d241a38a9e0fac23c82730dc9040e2968ae280d701ac0ba85550206068c14f82a104c610a48e68abd22562c5a150c1a314390a7e0d1810300d605d42aa8acf020a098c21485550eca0c9427691cd211a2c5c185929b1aa206ae05a8ce68347040c0d184b30a6213b406687d7106e3dc4818883513f605d42aa80db154210a49548b02834705d4081853109da03343eb88371ee240c406d8ac682a31b2495a9294820715540ba806b0206068c0a88263035e1be494391cd0355098e276826282a3068c08184ed0aaa152c29887d7089a20dc42087c30fe61e4c15081af0df211f4943870b0e360ecc4ff8ab1156a0ac4234829f0da60fe41a1872d02a2101405e42a189da1f5c41b87c3101a12cc54e874d08d24a642518a448347040c2aa8765034628a42768aeb239a2c5c2ad86eb061644ac23488371072455c55e880d105a141c385832505423adc6db86df1602296478d8099093e3d1a0d1c4ed0fae20d44fd92a903460a8c27687d7107621a457685311622119c31783190d262b7c2f782da854713b43eb883513f64aa441b87c3101a2bb412984af14b5068e27687d7106a27ec95484b31555040e0d18acf09da040c41a89fb106e0a8c15f8f910aaa2a3423e8ac30e360c6c1d98ac685470afc4e941a389da040c41d88690aaa0ea43b5888f03460a8c1b1836f1559068e56785550752223c3b584ed020620e441688370f8620d44fd853103462b0c23382d316c2240488f43a9959e10dc34183a90efa1c7c55643a989da040c41b88351f221554546928725321b9c3798a4907660ea494a8469236110de21b8ace854303b495a83b30d921bd413782a10e0910de2768103106e2b0c2aa8765086e2a64250852f08d20b4a250c0ed09da040c41c882d106e1f0c41a89fb16c2128448086eb201e4ad41d9870505fe1bd435f82a185520a82169c7c3064a179c36f92952362292417c81f91d6e3c0c758870b0e5a0b4c3b845e7a56a0ecc364872123623adc524443785be2b421cbc6d302a90a8e5ce82a316be1c7c94c832d149217a43a9436f8aaa1c7c94c832d0ca21d4c97b906886c72d4c239871f25320cb45328a48834713b40818839105a20dc3e1880d106a27ec94b81a306c6119c1b78437256a12b4364860086df18bc233852f09da0e5c369836106de1cb4380911f0e5e141c388870f0bce252493c910a895f11a425143a98a962c945ca80e5075112865af8a2316c22d4c298908904a6292221bcb2905be2eca1b1cbc305be2cb20d1cb9f05be2c92081c7d70ab614bc5ce40e387de0242035c06b06c611341818129034615540ba80e30df213b4199847d0e3610a4081876b0eaa19fc21b4103889a040c7a683b31601040e2268303025213b441a8f9102ae0274081843791322bda1b1c55502ea038c0d184ed06c61f5c7a6826908961be4943847d16f2208495a43638346038c0ba855506c61dac7f7883b10d203b437c833308fa1d543d085250e3619fc4748cef086e) (ReplayFast.packedGroup 6 0xa060bb801b0d3d029e918875d014e05dc06d84f907ee12b429e885f256a16fc9888cb7028a1c0c0a140a7a4621554006869f02ee217c3ae87590a7a0a0423d80a70dbe1c043058913141a265c708470187ee112c489824f035e1eb491c82ad0e0220760668a328e03093c328867f1226045c38081e521e2207441284490a4a149c3ab8147065a0bf240ec67f04822992380c99b1da1029e0bb82812462155400684f90a7a244405389c2850305dc918885f0eb21d7434f8555001a1c0414083f7091609fc94280cd122628ca140c913050248c43ac8555001a26fa140c555001a0a0448989ba901304ac41f42818aaa0034140891313850a0648986d302ee48c43ac875d0d3e0fdc42f848b0aaa00344d8915d0812264c4d9828102a91c062aa800d01d203b44d880e90aaa00344df80e902ee155400689bb0dda0ab4074800d138614cc27487008f5b27344e589d1139e1b4c3d647018c5e1b4c8b391a3019a236a1d8c4070d0a0ec234fc55502ee48c43ae8a9f09f205dc918875d0e02217c22587590a7a155434f848b11d6029c5668acb103a202406d887a901305dc918875d10be112c5668555103a1c04404887b951a1eb456141178c16079c0f48116903b2e2400689d8901313e40bb853d24621d744449273028632dc381c131049e0bf234fd2310eba1a7c566438782ee13e41c347018d924ad450f469f89f205dc91887590eba217c23b88eb0a7a286c565844b0e0206bc34f870315891a7e34f881c8e071be40d7833310f60aa4489815108961c0c44188690d22195c75e8521143a0e4c4048ac090f703b4499403f80be00fa404c87b110607dc4048869208a0ec4349899506d618ac7e993028e0305445678a990dda2b0456285ed0e02220c4048869208a1a4c500863116a1286e0bb84f909d213bc49c8b8d070f12b406d8889070e286c08c4a9f9f9e244c3a5cacd158602b600689b4814f1544095907301d2058c053874b015a4a4c3e98144953b03640a14a8d972a00344ee4a67941a270a532d0f1231d28f647d890c946726c48eb89c313822c8c4dd4a298a6e49e2513d2351271288e7dc809a943b154491e48898a7a05dc42f84f901b64ad48df8889209a00e435d84771439287e94a8acc943705dc50d4a1d8a7a05dc27c84ad249a46fc444925d0b2e3e1450dc0eb20f9285658982ed1575283636989ba940f40ec58649ff8baa3e0430549e793ce3d3c77586851dd9279e7778ef50d163bea4ebcec31c8e06f473a49d3a5ea3cda4e3cf030dfe3be24c7c1dd1f99045608a810109c125d611490c692bf16a410d920292ab255472985a71c9925562d785a91e3d130632e845f0e1a414443181f713f622442608738874b14ec1d242d385a622524a4c57723b5250e27690949007200c1a0492582ee006a3a2c2b10e8915ae29e816f0ad5244e19b907290bf13e47fc450b8a1620d241ec06b00350ea63f483a9107a27ec25b90a2864f0c9c839482186622082236c4eb08da1a4c4368fc710bd243e1909072920b03ac03b8f74920344c43ab48ada54e19122bdc3610af515e67f1828c809b15c42bc804d20351ff6309921c8fa30f1c1c446e18c1616cc83a86bf0c0a45e427986e08daf127c80187fd0dad0f0635783c10c1509ae3e28fa70fa209aa44cc61303e9224e351800a84db4864136488f9a4634a410e82131a41221e34387c68d73016c83980b283071ae40c148818f7e1f2c003c1a9000e07ca43ec4f70acd218619091928d7b1af41a9842e904303d405887e5825605a20bdc17b240d1ede06d817523910fc61f8844888a3114493b47a1880a3ea23cec76f00151db67ce8fa30b6e0f6a05ec43523d202f23a6c4e909da2bea255c18509563e8a3a3d06d0d79056e09480e5061a056a3a0c54307d611e444344d98b4605fc1b987f90f6d0a9e08b811f01b2135c26c80eb054d1cfe2a9812b02411cee3998a6724c91cce27682688a1707dc4fd8428898b05d415b90328987187c30d82e2896701040d041678256059a21ac52f08d21572218c2f7029110a6219843109824292150c45d096620d421482a082b305640ab84c3098a1424285843520221d02390c02b0b3e101438bc3ad06e51c56180902e8bd3434c66283f489fb04a41818156897f0c2c25f443f80d613f40ba85451e9a10fa27ec17510821e4c41a8f91089a037c035855516ba434c59584fd0df219fc0d7833313ce1d545138b9108de1dac3b6809d227113f606f806b16ba172c5e042638606098a25fc9fb1f2212fa259c1f71f222852150c55d04d213f415044af8a621572226c06b089a117457a444d896604a40ba806b089a2e9c5fc830308fb14c4176887c889b098c259844d02ea01ac2aa854306062efc298847d226e20cc21f447d86060c34595847d0a4a14840d78a270df203b44a1894505fe028c2a8883510823e440fb87930e2a130c21986570eaa1dac89c8b9109f641ac2419151183911360ba80df00d61ccc257845d089912be035817501be1ccc38b8129174e2fec38c8cb30bd214b441a8beb0a8a12ba226c06b02ea1c5c390844c8e672e1c5ae8b6f06161cbe22e826384c6113641a844c8e2f0c4438b47219f220f9c131871786062f0238ac12902a61f047ca42898a620a22388c747138d1c2e27692ec8d7b139c8b946b58a6642fa356c45f0d21))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd268398349230510c68fa8a55026214f426084311491130641f852b0a7a499c7e7844b149e3fc442889ad09822692428c30b02b120fe0538fcf0aaa2a247f889af1023003454a47f58aaa47d45488a87001a21444d44549814e155454a8851001a26ba23bc5551516214400689a6885705cc4ce425d81d2097209fca7b0aaa48c4053853d0a5629fc225842b149221443af8a7d134629e40068a7308ee04fc53a8a770852028c2a480cd23fa463452f815b14d110ae53d80a714fe14f427c85550fea29e42158a7314fa00344d180e925623fcc53b926914d11fd63fa817313451fd6295844b014e29fc53d8555001a0c2c539847714ea056632e842901460562282d0292409140e28184c70a0a44620bdc53b02f5129629a84a4851b00c414644a589ce129206ecfa101b9193e30c86990c9d00b601680728c0317242fc860110951fbe104898e8fd720a433147a38d621daa381c5cd075a00c42d387028f3700ec8014783841233c23bfc20900823eb23a3c209218d1ae612086b88e2f07042e6805324191c5642d89928e070144039877f0f061fe441583730c6617e2380cdbf1b8e084c6e046bd8d7a114c2348af08d7b2b9422e8ae08d6b1ad410c88848d6b374c1058dea8d3f010472d468d80864452304c6091b7e085c6e74609842208346e046019f3e05fa2e2ce130dfe378a1d9c30b076514ce826838a8a5705dc42f44298f4e228c3d1881701461974214450b856e1be415240fd861603f2243c3e324f111462859136885f1e4c3f98343017e0aa40378f7486ff14b42988b0086a70ab438a4173814e05cc58b816b09f20d4c215852a86a70dfc1a981730a7a13e4074816b25622c021bfc35306fe05ac42f853d01d23e0c04e907305fe42dc7e7926725022bf4571845115dd0d4e0b58353216e14aa1a9c57502e605ac27c80e91f0602742958add15ee10ac1ca835315d50dfe589817382d6217c225853d246213e40748f83013a41cc17f852b085611fc243875f256205cc21785c505521824066837f0a662ba2217c16b10be112c29e852b09f210ac23f848724621d7c07492b102e6029c7c1809d15f22bb456f839506a70f8c2178353227505ce5638aff02e62b8a2e2c16b10be14ac243907305fe180456d84e90b89180627c80e90a7a05ac295842b10be121c958847f08963e0c04e907305fe04ac27385c515d241b429945c58da61bac80e457582d603a40588f828a5721441c3442f82d614f4095874682e710bc29b8aef15aa0e54277852b16061c3437585750f36455c176800d15f62ad40b989ba8aeb0bfc1859073137514ae1fb80a715f6476c41a8837107207dc3e1882d112214ac58e8657156a4c4c550442f8a6e1b4c5778ad507c610bc0b581eb137510be1ca801b141a41cc0748f8305fe027421781f7102e20d444f91f320f6461c05392d88a672bfc57a8adb072a0f8c35e452ba5c20224571442d8da64212207c1370a5510368cd8600881314ec23b841c872703a412e824120e50e1e91880a70ec504fe09f92b4865f150c95742e78a86198421142a7a37a46ea14ec18b030e0a72146c5a30e2d001e2e78617000d0a067cf8fcb1f2e15d4146418d831a388c0e388ee831b06340e688ee84bb05ac7c142219d460eb465e41eb80d600320a2c5b10c95047e19b80b10eae1494294844909ba05a207ec70d05e2409c84e40fb81d642ea053c0a70d3e48c43ae875902ee14f442f80fb161a24344858b13023e120423b813f070e2b6c57f84e7028a04c420492af14ae06bc3188e15081e03f20a2cb130a6a2aec08b8ce9044222544e087f5025641b4252411f814e2c4c07d869f15d2244c4e0811f1576045c94492e0823f029c48989c124621d64586869f02ee217c0988e25028903ee053869f02ee217c91887590d924ad450380fb023e0cbc4e08145826214f457f8ae9162614cc0f58af508f62b6c273836d0d6a1fac43290510cae4c4c5538307076e05120f5c3e3014620440a2d29914ad047e053811f1226270208fc69f014e1b2495a8abb022e03ec9188759140e0c0c1a087eb0f862ba43228b1281f713e40bb80a70d3e48c43ae87590a7a217c24084771226270407d8131142a088208bc2ed162503ee0a2868d01f503f62a8871f03d614aa07dc0d90d924ad44868a0708961544110871f255e102408b832d035e03f40f5852b07c20fb4206840f07de1f4c07d8075023e0aa40ec83450b8a1fa43f7901503ee21a487f84e10cae0e4c216868f17f218c4545422195ea2aec05183030252498208bc2a70c15029e1408701014e04ac09f92b514ce045a09fc17710be120427c86df04ba036c1c38597237d045e27c81770d3e0a04918885f0a7a1d643ae870109020b9c053812b0b1a14a4110813f05fa045c708824f132d08860a180d90442182c97e82a68b1b270c17689b28443266c77b40a782ee48c442f853d0eb21d7438081450d3e0a0424082e7014e0882153c58d03ce07a408f82a707de4342320d18b0135088606d86df12261c0c130860b132e08240a482290c8208845338d651cba3ccc7558825806a2076309808501361eb631181f28e07244c06d80cd035e28ca173c131065e10240d78e25103a05120f5c32d0e3e135418d90ff04720b9a07ec18b03120b9a07dc0d901fa03ec0f590d08e030a0405389131371) (ReplayFast.packedGroup 6 0x1dc238cc6172442066c0f9470b8dea401a36bc6d30ee91ab635091a087530c2c1d444d98062136224bc03d092d0d4e29b83528a1703b428546798a5e2142112c2251fb903ee0b580fa898316ac3cd42d580821302113c22705a90a7682d801c836f0a740db465d89d222722f3c46b264115be1858822817b11a405e447d825211f2152c1b3054913c62a185410721138e0428a22892f16bc33c817c890f38ec0e38e1c88cb16ac36b442f99b206fc71e440d8b5248121a9c453090d058e2c09064823f19fc08f4121866e19fc058840d023e1d0c480408986a62602010cf2b1e5a1a14797401d82421654744858301121edc36d8175085e053c47c8021003a02cc47d816282430224217814f1d1223e42ca80210b0600742328497128e24fc09084f10e3e1b6c49e86d3001a02cc49d80a31b5a1d8c25dc4850a55125e2328903085e2494744446589763a242178465092e1554044814f11f2008400e89470a6201ac05983f50146117441b8d7d101a1d942438371127512ee217883d1d11125e41e8a4888cb3a242aa8089085e053c47c8021003a01ac05980a31afa4a643b2426384c625420acc45f02b1115604c8d5a885f22a47a9808887ab197437887388113022447443718e3e15441b484970262445a1a9c6d312e10b6e16d85ed0be6233216dc9590bde231a16bc9730da6261a131c6d312b9058e0518d7a811300740b1814f004202cc04488f9014605d41b284ad152e28f46bd41639152243c044ce89011223b447c826302c6028c27e87a711464994094830308ca0bb4217416384c6058c85a88a882c702240b184f705ae3a241b2836702de0b6c2b283d507ae07a470742db9eca22d445d85910b2a160c27888c10db6192c92988b682c7058c48142639d1223b447c8263014613f47c887e902520c0c23282ed06e224aa131c1630112005c0128021003a098c45584551239098e16b890711da0224744816306020ab437688f905b60d0c3f6882d04c611544c083530c2a138c926897088ab13dc25d42639172029c46141639d12022447688f9002e0094010801d09da058c22e84fb097609a441a88410fe6115413188ab055a0d0a22ac3030bcd098e00b80250042007417f830120e622aa0b1ce89011223b447c84fb247e13b422e82690e7621040b1826311850b5e744808911da23e424b836708aa0b5c27d8a1d1eae13b422e82690e76210446987f32092058c18188c285af1154744808911da125c1b384fb23ea3d5c50e88cb13060ac416b44559d120224476845509f647d47ab891d142e12ec31388b88977154c0749073066e492a1a9c6ed06ca0d4c3f6882d163a185436484bb12e1115674488ed11f2115447244bb89e6475222ac4550fe23f1c22e873288ab0ab41808342885f125c1b3899109f628720b1c12b01d241cc0b5816305fe027421743e7860220421d8c8b9001a25921a0c45b226e20e44038837101a14b4275839507c60db41d88804811324342ca858307ce0d043b584330db64bf404489571302389c4b840898b2a160c1f388f911da0d043b5843301121b6c97e845512ba17b451e8f3688ab23e4476834107ce10cc044845b0e1614c42ac88370f8628f4674408992b226144be898712e6115489b86d3011220da219c541249d0f9e2a682bf092e14f405383e7025640221f3c0a7068223b447c8433117626144c49265114215bc1f34433814e23b447c84bb12b6263445e839508ae1c6432e889f102e028c21944bb814e23b447c84bb1166230c932865d113e21a435644bb91da0d0405392fd11f212ec47c8021003a02cc2f68177014635da25dc96124ca227c45088170ade14ac2258a30868323b41a080a70a7a23e415f85910b2a13c4392873f10be21944b4898b097622f2432c53d0b2a0afc2c887250e7e155400b802500420074432896b001a22fa432c53d0b2a0afc2c887250e7e249445a88c324d222da42fc53d06ca0da4242841c868323c4481834111f213ac974883503ee20e440389fb07c60fdc22a88ed002e0074244825700fe217c93283952606411446989131149217e46780710005199e07a87e4868323d447c88ed12061154275866710be09a41a0883911ba201c822825713f10d0617588f908aa13ac13488391082201c3f9825710ca0d046ef83011252411446248658d621a9c3fa485f857e199c3b2885f05d60bf42a18365092e314477890090d52288242fc8dd0e76238242dc6d3127913c6278924c8d5b17b435646678a860d941b4866690a313947b9483f806e452a39ed241111d188e31191588e330c1438c865d0e79204609491328feb0d941b4854308351c0638f81218a9a14f4098812081131f0c044442d89da10b2259c1e309651ad635a87008a37148428d84e08eb336446c081c91915152629d85668a0b0b447ef44e7843e1a7a260c1df25c511de27385ed13d111463eb84b720cd10c622d865d08a10b6e18482db2081074e3ac81d28857172c82c442988be21421a4c50524410b6e4fd81f70cba117c16d413f827e3f3c2aa80a706922a24408842a869304fc1a48a490a7a499c8fa8fcf085614ac2258429150e214454044298a56112c2aa800d152221445454349886214ac225853d24ce48c47e785550fea0d244ce84c108ee10a41f38a6b001a29c223bc4771501130605385491511)) (q (ReplayFast.packedGroup 6 0x82410a8e9b046639d44c78ef9038e173405a85f91b321a141248f008d430dac4c783d88d3302d404d8d99010a234a299cce11a9a01841d38e470a663bfc05d8ef106621a361068e9b0beb08dc2bdc0b51b310cc6456818f0aaa0cc477c88910f523f2c05a8d990d5a08dc780921b1d350cc6354818f0aaa16c48f08e9b016a12346cc843d066114ce7238ce1080a086c24b81bf1cea122605a840d847a36620f1c5d303c6417a030c40d09121a34774840d1a9a15ec24486a91de2230c3518ef9115a1a640c780370756168c05b845d06e636645e28801046e01843c58e9b1c8e083404d44898af61a0c2068d4d031e155477f85f51de21abc35084891df23c0430880611c8e1acc77480430a6501860ed804100fe018402d84490a26149c0a4810502951ace6a687a10396197e76186378222042c0a145f5889617d435980b7048a36622fac18f03d2230c05b846f1b3237bc516805b047a044403f804113ad15ee2068d4d031e15542488ef111861cca206cd4d11ba103477f8ce10d522332206c68319c2063c2aa80bb1de21abc3508f01081a109c244440d8c223be42e48ce1031e15ec7748fdb1c8e230410d840d0fd61ea22bdc6110b92167c0158405075a1c844a687f70ffe15ec4148857109e197c31b85f90bea1bac29881cf0d961f52328c2090ca122b60428083115923d605d8ce091bb33846a6818f0aaa1244466c0bb1de1230e20083ff1dfe1a3477448ad91a636622e8c401080a3bc4215c3c91dd10cce11e8e74866308f4780888f1ce90c9e0e08ef8861309246cc418fa462063a182ce4705f7086c6a6418f831e0bec1938305031e0bec12c8ac906563b8483c8aa306122c2a182c18f05f60c148fd842a860b0bec0c7891d085604c419580b103f204cc31c40598ba201640d442fb85f6233417d88c311ba22b41988ee104b20ccc5858305156d0cce1298332915b237417d88c304b2094c12e82411dc222b4199cb970666292246ec91305f50986104826091870bec46188cd82de37ba45ec1fb1179230e215857505f522b646e8b8306022d12090c12b024110ae2468ef108562f842298bee88571234778846b12050bee17d88c3246222b44de8907120210ac5f3800d182122b64de89070252377c4808303115a1ddc58348ad966e00345a042d982520b62199c0991a990bee46182fb246226f217dc2fb24620ccc0068c0b176a303c5bf830311590cce5cb8b6b11f604a477088cd06650bee91882fb1dc2247410488f4923b19444778efe921f2f940068c0e920f2dac0068b7e920712345ee845f1de10cce1998b3692032e5c0068bb491f70bfc181830716364bcc33f824522d22da21b1c53706c523e674d82151a9923d619c82350486090411d827f1d363c046cc8e75244a1582477c8ef181a472c5f2418f9bde063c57248ef91de2a3c3178a8491e316047ec48db9bd6236c6e048ef8c6218d45f042d18d9a0b42152c6fb05491ee63dc8ac28e0b39146a5820d1d3108067bf820086b70d6c1ac8dee896712cc67045cba5a62af223ec2ad0b9501ce028807287cb1bb415683e50e09080610082e288cb0c0c23e403b80761192476ca6713811f1e45c91b88cd3167c3e3462186b6188218fc3670cd1099e18f8266912300bc448489d880a2272300c1c70c011c5e2d2871691d313bc38248e5855a26c20c6c18d0005047e37c811e918b090484546698b061654334471b86ce0da446246778e3619da16cc30305b123861838b4e85a30b44326442b861610aa155c2ab154523761848305163d19a633483692292007246dc21b1a3104de09b832b22d5234e11b8e9a8cdb19b47a648cf8c92484a3ebc6f9066a48ea3aac76b0ea91f363e687d68e0f19fc00e8cee85570aac50544b989721c1a466c30701ca0b62465cfc70869099e15b82668d8b4b0424645cb89da1b1225bc5cb106a2a4c25c84b72079231e28a8525083912a62548b1c918b112400e48c382ea37ba362cc911525154e2a986c51c82087469346c58432086c6a345539ac6396410b8ef2881f0704656431b8312062c7f242798aa609e413a831b0d8a103a460cce11c8e073477c48bf899a133c2f148bd8a26145c04848b986ce0da4220801c8cd319cc00e8668916713b42ac48aba3c62a9a454c13105c5142e18f850a914b11cc349463985ba18e4171456d8a7a15b2451c7630ad91916298864508ce43ca08cc0e902d60462228c9fb1f8e1142450d02720f51fee2d3889d0ff618f244fc76b1ecd1f1e34287c6913b169c01b8372912316940e68f3e911f02140df820d0e311c762db81dd0c0d116e22d8e0c845f16f41178f448e371c6c38e8cef236922267708eb505963a6a442c46712924652428c851195d21ee18f887b12a5220e2bb872c90f708fc285487989da139460348659ff621e44d9485190a239c242fc045034121460e68e1e8fa316d43e847bb85661f743dd426b8b5a406a026c04d04d607d2411ca231f91205e0828148902307840d048058086226a3dbc5a5038217342fc479b837e09b226cc3ad09b11dd6291851102951d0e52b86d314a11cfe2a184208e73341405c8d348e6711bc2398bc68e4b125496e45718ae2355c79084011e4d15c62b88f2d07fe35b22b8c3fd080a35820c7c9bd03d62c1a039c02f031e48b403941a58ae207d20cdc1a50336) (ReplayFast.packedGroup 6 0xe4c4da469d80362c3225cc4b911191a6e0fd83f2857303b415c811a8517029c1454697932a28ac50c456f8ade487c597428b85160d5c3b142d1892a0b422b7c56f0d2d193e3e1864e8d2f27544e4468d860e1dda334c6d315c50d8e317836285fb082417e445588d618cc22a46638d2e22e232fc30b1141193e29a89208c7718ec6d280bb1a1d18ee05c80b51ab909d639c80b50176362a064c0c904e9188e2a188968c0339046a3820d1d2917d63048d1889bf137c4134491874e124202ec05d10fd17466498d190176379a2cfc515215d145e28b90ec8af7231437284db227914ce24782a309210d361a686b489cf1f641ac8142896712cc42844d99b2e341c10d8d7e896712cc0e081c7193d12ce7208cdd037e39c2245ceed1c7e086c6a241698d821bf2077c0ef02d112267db84c0871b02cc1c6887488571354290874e871b018c05940079f96001a199c3a7091509262e485cf1ce102060888dea80c30e9c1c6402b805609242e88ce100c23534300806107ee0204015824904561744670898f1df208fc1998e74849302040158e47049206ec11f8e7503821a5477c440d841a12ca124ce470056020403083f7049233842998e9b1a9a00d410684b30f0e3e9c79f817d0b4a3ba477c81e9079e3dba124c2491de202ec6a642499c8e00ac03083f7082a3ba46a685af0a663a6c10684b323164812015c06107ee3bfc0158ef90b3e35342fa84d90376122467082491de2107c34585c31f56139c9918209081a3a6a124c081091233842fa804109b206ec0308eff00563be46a683f7048a08e46cc8e9b010608548ac87c90f123ecc01b842b049113660408eff00563be46a6823f1cea173411f8e75048a366411c8e9b0c2608542bc44899a9a12242bd417f90ee05fa244c24501010cce26c8ee880573bfc04080610d3a174c6a685f50e3a122404082391d360854042806107ee00ac19945f580c2353477f83f71c8e086c29988251d3514ce11c8080891333840f183cf083d0c2601e8532810301841fb80810612174467085f51df2122473a8d4d09b23ba4300c4151199122604083090ba233842448d4c8beb0204184822b131d0c2672383090bea366411b91e48beb391c2fa8ef90c0239d40e085a51e02353401a826c8c03391c184823323c917d61848e4723ca020411b8d991a9a1a8c05a80b719c23bc40f4931e8abf12cc8c592028613391c780806107ee0c240408e4700c20fdc11b8d991a9a22b401a809b0f0e14cc7748415016e3bc2299cfa706510c266a68e9b115a0c1630b87ad0965020604083090412431c1828efe869300f4136430981023bfc47c8ce10bea3532040cf011dfe184403083f706123be42e486850cd2214c42a8fcb10523edc1a4853319c2157c74d85612436198c6cc8081084e1ae22afc1db09ce087c2e085c31e063ba47e487d91b6914ce780806107ee19a442b878910a63e7c299817f1ce914ce03083f704663a6c6a680850056026a1a4cf0100c20fdc33488531f963e7c72383491d3615846cc823d1cea070400344b3806a40121a4c06107ee19a442a8fa71c8e08cc73a81c112be3532184ceff061212cc6a6806107ee00ac1a481dd043e3f32184ceff00c20fdc7238d4d006a0c241a4c81d1d350cce311809a8613391c0308eff061233846a6803507ee08cc11b8d990106026c3c38fa712be275c085855f1b690cc60f486af263d0c2672385a91e020cc474d8309005e16a411e86b2866316a411983099cea06fc1a441a9800206a20f1c3d303c5092603f805f1cea071432f41e38d36078a0c7c6af07a61242030c2491dd20c242dd83310a6609247748331196a3be403083c91de20c242dd83a71a9a391c0c78209041a193c74d8f01046e1a246cc82330e2e39d20c7c2491dd20cc465a8ef900c20f247788309100a15040218365031e16946a68035115a0ccc3c38fa71e7e072c0e08ec31cea061c02f8f7702220522199c46901350cc61248ee906620c241158cf086630c247238d4d19c20ccc05d83311de10cce723868d19c10c261248ee900c20e9c18483c9196a0ccc0ed8f9c881b02143098db50c7600cc7e043339df23bfc778868b1a9a391c1998e75016e1032199c1c10f6e46b44af43099dfe09247748d4d00c20c2467083a7031e15541998ef1078e3be42cf869f1b321ab478086850c0239d40e88f9c8d3f02d46a6433391ea3532184ce47043633841d3818f0aaa23d477883c71df2230405a8d990d5a3c0434291ae84930ccc12483091dfe17462de853384561a7a184c333049201841d38d4d0ba20c2477883d31df21d1c44e87ff10ae169c0c785550bf219a40418f010d5a3662184c309042a3a6c11b80b71b310c2644e87ff10ae169c2fc8887010a020c78083091d350cce6a68061049214cc77f8e470666083474d82371b3202dc77886a925d50cce6a68061049214cc77f88ad1c8e16bc1d3818f0aaa17e41ff8ef10d520f4c77c92eb1d361a8478087210e66070419947338c2e48240be47219e0216bc6a680370d6736642b087c51f4e406a350c6ad047e366473a81c10d330a043d4817c8bf300dc51183728a67391c01b83a70ba2227410d88010f1622b404d424980c214cc12485f90d524be22fcc22b0d4109262998ce11a9a00dc03083a71dfe169c202889d0ffe2004427878b0d32))) (q (q (ReplayFast.packedGroup 6 0xae44c3887923b220e4416898b11a228f40aa42b9840625ac4bc8089003a0da45a4895d147a19e2144c089045a13b445c844b0ab220e441688370f864b8458e82890cf224c4989891a851324b498989188407080c2c885831eaa19341fb801706d2150c15c8573089628f448685950b061b6c2c5860304be1dac79b8d71011208b427682db0ab206ec41b8f710f860a244a0898712e6256425e84a5092624d2144c3651e52168c10485ed0bf2125c0428e65043e3ac2116c52d0a6225e2044c2891eaa097c18a897f011216542c186db0ed60a242c8858b0c9a088c11682b910d6255c79b431584060a2618a831f12ca25fc044898104be16542c186db0b2225f4325876b1ffd097e12f828912fe022412885950b061b6c00e85910b160c64101864d0fea11d492b431984be0a244bf808904a2006c2ca85830db616444b28653013235aa144c98104a2006c318863512fa080c4b2425f84a216442c1825f0c9a245414487610632236413243198b22160c3268f5485af0b5c4c2428984a216442c1825f0c9a245400d801d074a1fd41b8844b08ea0a24318898512e624d489b871305de193c41b42898a620a244c28973126a0b5c89b871311050a2614489770dfa24da144c53109da156441b87c305120c6449643a584be09442c885830c9a005c48a88d904ca0d5c15042658b2a160c36d8a3d1e75097e48a8251003616542c186db003a005c2c8836704ca247c3ad865304be067c51e87cc84cb00741b48b4904060e94128801b0b22160c329826506430d944bb832112d10996924853108de156441b87c307522b8c4b686d31f0e099406682e924010ea6128801b147a46c21d2c251003616542c186db0b22256c13182030ca6253c04c86b28643026467c431d9c02159479242af803a059e23f816685430abc1504315876225fa15cc01d06ca0da42a19174855f09540cf42a7851642e2152d29900350a863ea813e84cf00741b28369081108c619c87670ade37f2055c1770749009600b80250b3202ac12e410382061572101c01d08f2059e33988b8827f08c439e801b94ae006c0b38a4507262674174813f0c1a292417b8a590bd2291a0b3ca5900360e4c174813f02ce295c52484ed05ee1314523874305a505e618383f882cf04fc4ce883d14ad030e27684a907e9006e1c980c30406006c52c8179027d006e0b3801b01861be4531813e8407059c00d80c32626195c37c813f13560a841398a8a8187295c4ce8167026204fc0358203149229641fa8839105a291406186ed14a2095415789f8840720f409f4167933a04fc0b38a4714b2295c1fa912d1489059e0b38a4682f3480426280cd085a29420b3ca59027e006c37c846514924804133928f0a15046e09880df24b1006e52d81790236006c528813f14ae0b7c522816714920ea4185904913f213d406d82b882cf04fc0bc8a5705be291400d84c514a1046e08d816682f3267408dc12b003629440b58e2480370e4c4ce811b149205e400d8a5682f305ac0b34171864a0a944224167827e26740358a56823705d40bc8a4b02ce0adc27d80ed023624140b8813f0a5a235446b87d32256291c17b831504060a9a187c4e50a5a1e820b8c167063a26720b3ca45027e13942969145133a05c40b3830f04b229ba187ca450cda04fa0b3c13f061e297425b899f02560c840b3430f94b21c34187813f09ca14b423991470ab2268441a812b13f621841ea8a6c861f1bc409f84e50a5a0c3c23991aa82cf059c430809d086229820bcca57027e14b40bc8557107220b4375847714b105e612c8a54827f294c52c8855149205e409f8a57109e1b4c29a8829019a214c375865d0be64472414ca5310aa29240bc882890ab215452b485390a6296a42aca5302ee006c1c9899c90a7029c52948519b5a1ca46d5484f94a20a2c0bb837690530a2c0a147f18fd21fc40fb8fc7241d0a5614a829305b9209e67d81bf1d15209634486871cb23a1c0df8cf6902b2c541d489c09003276c0358b9a8ff7311c62147eb8fd6340410e8d828fd7086410b8d0c8c13182410c82171a39182668a821d1b8d0fb61f684208beb182468b85f48fab08e411b871a8437372470b821b1a3d1f367328f3b043635c23dbc70d0aed1146298870d08a21cb2330c5130cc11ed645e8e9e839339b465c81c91c511eb672b8ecf037a3a123d0c62f110647623cac1bd19511e2e6c98d89037a3612081c52f02051dde4de8795160d1ce693e8ae68e673a8475c439581460e52391c90f13e11c266b687291ae119ee33d91288c2b1c242ad42af855e1852368cf0f05863aa21adc35106b50a0e6f18dd905063732365cc7f1a86073c6b3465ba142447c32d86590da21b2c7cd47219ace350c37f8d708e3b271c761431f8b320c7a271c21509c51c5e20287fa815702c400e80aa8e231c8c88d43a986160ea227fc9e500d62f02228c88d08a222521d4c7e907523e444fd850109fe491237ec7b5051115de29887cc85a714c416991b288c30ac42f98460894710d42bb843508d220dc40684a28ccf0fd441c882d085a185406682a921dd0cd619a86668af719c423c857a8d830d5c6ea46b586aa0d5c70c46b38c6a35aa357cae30da62ba2350cceb18fe101467e4503838232e2145c28b24610e561ca84ef0a9603943768503102915be388856e8d3f) (ReplayFast.packedGroup 6 0x6a18ecb1d220e1e9218dc0d71f790b6617582d886330e1c3b54315802a0aba189c7d902850bee5058a0f00d6264a17ccec10dfe3bca003cf9f000d05c658583131545005e00b817085b7005c3cb40ef802e03ba100c01704010b5e00b88ce85a3005c33b42cb802e1c2a15cc0171331035e00b80d681e3005c0784139802e04e20a6c01702990ade00b8674855f005c3e942a7802e4052150c01718390a7600b8fc48513005c7bb4283802e3dfa139c01707bd099e00b859a804f005c013426598e206f4639420f8916083c10c821d1a4907e60fc801a84c708e409f422f874e181a113cd711aae127c68941659d6236c424f8ea4815709440558255033902ae05581d304a223c47a4835706aa006c14582650c3e3f7c35a85c515fe2c1c58986fd05ee2aea055c25111e202ac29f816525e2098c3268cf10c3e09920b2c0ab0a7e12541a3835706aa0944478801b045e089c13384cb09a2129c282816505ee4c6496a834706ae0d546fe86b50b8a22aa133c6cd05a2193430f87fa844f08bc113826586ae0d54128801b1a3e372410686c084c714fc81284b08393072421781c30f29097e71982171a7508b61168e471a5a0874731422d845a0bec77f422d843208b2127cdc904163752046c08d24b108b610b8d6c841f394c10b8d5a8407182446d41b79bce087468d40aba61a09440e98a4d25dd007e011801f08a611745f0402388be11ac2398bdc803f2fbc2348bde802b0054475801f0726229c41e890a803f23fc053801511d623fc48b8393114e242c00688f309f214ac055848511ee10a40e9401584060d5c00b85930046080c1a88015003e16142cb8347036e238c1aa818703160a0a101c20304b2094400d8593031206142c2864d0699080e18d88e704b2094400d8593031206142c2818b040608b416182cb1c6e083c3268e8e845b0c6c473825903a6094400d85930b0a244432686312575080e18d88e704b2074c48882510036164c0c48585246d074e0e98393137d074e0e98b05246205dc0e98b050a7a0a2c587820323762ae2101c1d3160a0a2c11682031596094400d875d05de2c441888de4845b1a741a78aca84071a740e98177160907c675b801a83a7074c565839303e226fa0e9c25100360e4c4df81d31572080c55284c515fa281c58784e50049080e1c989bf03a62ae4094830d21a644cc7c88afd106a10d42a2820283a7074c588822d161e0bdc2aa8b0d0ec201ac16f8943154a0bfc15b835e83a72c3c298822d0676155438f9121161a01ac39c8543231a031c93581d2845b07c4565420395b20fa457341f1907a2c320e9c38504e62bca0bfc2171c5d059e00b828b054e050c06c8f7682ab0be400d41038726270c1458b090206131495a84f5095a036c55485bf162646fc88182df0d762c5c19183570ea1040e58982f7157a0a2c584837f0726270c3a6912b0ab62c5c41a8f9121a62aa41ab887a81134ad41f486c911d22b5a00bc433002d009617782d2802f009400b9230803b093c00d4017804a007400b808908fe198a044c0170b061644081864a802f022400b815525f9005e00b833b01121d8c012829d051616542c186db003a1f3c0b3817f12b2256c4ae862f04c61c0477e82ed125905fe012829d0112005c19d876302ce0d94380817f131625e44c385ed06da118c18e8f1c82ff005c012828b06ca05fc17681d30c5e3d6c772836d12ed074e012828b0b2a160c36d836512e60b5c773417f926a24dc1e1893082cf160c012801d0f9e005c14585950db625ac0f8896912ce253c2f68ef705da1c044974017804a00741b285910b06005c4a3897904a2006c0bf865312d6059c3af898711be026422a8d5508f60db44ae417f804a16442c1829d055e19320b3c025003a0da41b3816708fe42f20b3c017128e094401285910b06193414e88df04c9005e00b81670112009412885910b06193414e81f105ae006c00e817f0642115423d895a82ff00942aa86d3001a05cc45b4167802e216c4a24089855e009200bc025003a059c04480250516160c00b8591020624ec325817e8207099c012408987ee00941458583002e1644044864b02aa040c0bfc25105410556012801d06d211ec7b482451171040e4a2893d12720f0c4a04089804a00740e9847f1172195c04481030ebe251449e894b1272428436c86d68207022400e802508fe0fdc2ca85830db60d942c88f291e620ff479d865304a2289a044d1f5004b00741b4825f0112080c0128947128a24f449d86d30cf224e45a4825f004a251c4a2893d0da6080c49d85950b061b6c2c8864b0ed63ffc4a04025947a02241018155004a0c7c15c801d0ce622e42258103106e1f0c4068369169208b40bf872d0a0e1c34203828912f50ae64b4883d116905fe012808904be00743398369169205542ca85830db605fc3b28289851225dc33c895a82ff0d9479484051ae10096044817f130a20f401288ba83e319a44b4417f8faa097c3b58583040616443258155011208b42ca86db08e6458441c8841107620b43f9879310d20ae4104824f05b618bc8288645114a3abc32b86170e3607c411e809d0f8a3a340bf80be85b725a4571839711910ae6239801b11b2128c5018a411e761bfc4b441558406097c2c1859112d60ae4325876b02aa093c00d88df1e210556044820312d6)) (q (ReplayFast.packedGroup 6 0x30c07e9231159103f60618393136a03f456890791bbe2ab454c90d3061a3e443978835158a10d42bd8ac281fb030c5678531072626d4012912b155a04c407e8ac508ba12bc41b880d04a60d4c561843f24b103f606180fd08de11a45608a3b158503f60618393136a2b3c298870d053e44ac5568131095e20dc40682d9158603f45a483e10a4a28a40f842d9887e11e470640fd8186009407e9251004a2b1c99387b91c0503f606180fc853f030c8958aad05fe0c943978a99158a0dbc4248673089611bc04e8f6b158103c60789053004d03f614f89b481870e4c07e80c305b2270458a881516260c2c1db825285b30b6407e80c3072620f44e289c3085e250c19e843085b30e4c07e80c305b213b441e89c5138610bc33d42d993822c5440a830b0685064e57b82ed1565046e1c989c281fb030c1a58b0b16122c1c1c989bd01fa094a081c0250295030e05380c3072626f458387771612046c56b83e903262bec830874d15e2028c18e8aa3020612f48a784fc8237029c06183930eee2c2458389bd09de046c55b82ed02520c0c3468aa308c2203a08dc0c3014e150c4de8b0702621c7c2ff8af105ee10ec55140c38726030a070c2f105d62af2061c55506b6030c41e83950236038441e8abb154e2bd40728fe105b23e441b88835086a2ba2070c33b15ea4a1c15284db123e038208dc83d004a0f5408d83e5004a2ba483c82a5065a18d422782f11dbe1a9476e43e5860e2a9a1eac8650e5d0e5637c833b250e0d6c061883d08ca2aea061c9c106b60e540128671065a10ec212915b1362133c3798f41018646fc506439586b60fd441b87c30a6226cc2178ce886b7270c41e8b12841b08342af42f788b20e520bbc1d905ed059e0bb8166865300f4194401b8152006a137c3250dba0a0c170871104de099a19fc28902910bf60c586bf04cd0bde1ea825084031b7410042e9838232c2169c6a7027d0b3e1788acc859b01b401342bb99c233fc3948cfc83bf077c3bf42b19bce346c10b8dc485430a843ab428b875a0eac66741958bae0b5a0c1c6c3263105e624e8f4882ab00dc41140cf8a9e033a055c4171115022e23581d281130a9c2124025804a0a2c583808b15920e4c4de82e91612022455180ab0cbe2c2a055c08b0516009458380ab0ed60e4c4de8ac903a63fbc55b9305101d040e21d8ab6815702ac3f489fb1f220094145808915460e4c0818777087600941458393137a022c5648ab703064cbc27e4103804a0a2c5838393137a022c5648b0b25522c22055c02505162c24012828b01122a8c583808b159202ac1588103072626f43bb83b702aa0dc44078ab715e243145854103804a0a2c1c989bd01162b24185880f161502ae012828b01162b241748344811300941458b07072626f40458ac905d20c1c156833f004a0a2c58386ed01162b241568393137a039417487e90fda3e444168f510a022c240bc87770112461a045c28b004a09640558b08804b06540458acd032a022c56782e9004a2b4438681510b8d0096012808b032a2b34081819501160a2c5679287026201ac37386671c4a2b1a0cac2f7020706540818abd04b202ae12882e90155040e0ca825105d2040c58982590157074c318835b01564bba081c2bb0206065215dc19509da10241284025872600920cac08b155a2b34276808b05d22b3c0a882d283070bf41b8408b872600941f2833b0516022c0c1830706162a9c0ca8b1483070f94589853105d2060c57f84e51005060e1f28b13011605541748531100613ac56d83e901c3128c574408b87ca2c4c2988393004a0cec17482fd15761c4c0458aff256a1b242bb84b90e61022e3898129060614c42728f4d07ce0aec16988351f221f7c92f87c1059a0b3c04580e103063ebc8ac442d847a1f5a1f2c393107a0096012828b07ca10b417e82e9137a270c4e0842f086206544e2443189da1eda204c2e9057618c412c81d287cb26c414589bd05d200944da840908624ad41f486c9136e13ac1f289c0886300944da842d051626f44dd8f4d10821fcc4e18a4111ca2702012c42d13860a2c4de84311376139417b89b311da0092218c43105ee26ca218c9c3051626f41748713256a270436485c6885b0a2c4de82e902aa270c4d98531085a26e4218828b137a10cc4dd83e90a8a26da219c28b1e9a26f2216c3f708130a2c4de89b90a5e0ba42048155138626cc2168431906e1f0c8d9842f8d924ad4476442d851610d44de4409885a0bdc204442d936a26e414589bd0946270a204c9b3051626f44dc852f138627042768a35112a3f1c234855884d31a4c8f7826887fb07ec048431382564962104c209062504ee104813a80371a6c00d40dd841203721fcc7b500350f7e8ce801a84a3094400d43d58412139a1e1c20911dd0806100801a85af0b5c00d4137826e006a1d8c2091fbd0ea6104930e874b0824282439784121f621c2c2091f990dfe1048fa0865f0cbc00d43718e82006a1b4c20921210d9e250801a86cb207c00d435584124b9a1a8d22900350d3e1048a4c833b08240ce434d841246121a3c643003508ae115801a8333066400d432384121de2114c2290035087e10f801a8447088c00d41fd83fa006a0fdc1fb0035067e104819e84b7096c00d425384a6006a190c6470035081e1048206863f192400d41ff83fe) (ReplayFast.packedGroup 6 0x337c0008eed01763522016c02d00660cc2016c02500023bb404083311a9200b405d8cdf1bd6087c26b811104823a5c7608edf0c2e02140f9823d0f8a39cc43b8fd4805b00946a480011dda02dc6cb4001804a0cc4000821f005a337c019c1db05a900b601280011a9208dc0b34001804a02041988e97000207640ed81dd03a2337c7798e73049201440a592210f7a1efc3c0882b00663b942d183ad0bf600b417c8db3069a3bf2019c7830661000601284d10c2e09846a4808503e61f143e488770f120a1c66f80011506009425e84d107aa0a1c66f861704c2352404281f30f961f9c2b286b1031e123477984270b92199439b8768800300940408001006600dc90a8db31dca39cc1e4803e850f00941308d49029639cc11e8167816a365a0a5c02501021c640428d48810300946f580250102365c6a480b71dda02b414384d101020cc402081850cae052c1c380770a65052e012828902ce041423f814a850f00940408d9719be02d46a44081804a0cc40408cdf03760dcc11e8e7303863b0414385b707ff02b43024287804a0cc41ff826119be08f4739805109ae35242c4823704823a5c76f8617010a07cc3e28877035a09fc1438eb3234a20421ffc02502ed0dce012808119be3bcc0e384d285ab13441304081847a00946a4833105aa06ec2688261043e3a5c0428eed0082016c03f84fb074e3134627921b0f8a3edc04082571de60f3c772803707fe0dcc2d58deb1dfa03fc8bc847685ab00946a4802503760cc42688261043e3a5c042823d004a0cc40dd84d104c2087c74b805b008201fc1e48ee507a63bcc1d3825724360b5408587c51dfa12246d944d7804a173c2694081804a0202269c23d1ce5132e344846486630cc4264c237027f009409f44c5857e3ec2198c0251b2e35242648331016a337a198c331004a04fc7218ef30996070426244cb804a04fc11980251c863bcc2d28d49006a132a268c025099f067c77f44cb84da39ca264c0251b2e352405b8eec898b08cc73942fd8b660bf225ec0251bd512e60128e571de2082c75444b18c621192257c0251bd1121e3458464845b0094116440f9d5e087469e417f842205fa1b8c371194a121c2078c9c890f0734243435f99a633342028c74851b33f47938f351ada3a341af828c8953073c79a44a7808a2042107c025041d06be01281ae894b00942a944a389260e1a250c5b90565125e47089f68927067c918448b955a0bbc56741499f160522229c453176d0a362d1828c86e332940e58370890b356c6ac86851ab911fe28985430d8911e623c868b0d12398223cce530d0a395223bc01d015a0012237c2a70ead0a5e074885c81930a5c0644469806e169c2028fc288cb02b40e94461804a35321eac0251dfd0e16056876a83c307841c2428d875a173414685fa84c302b41304387815a0e1a174c2e907a9116616d92df004d068e54e81a288a701ac4f1444f865a301221fcd7d016e347a21dc801172d10ce05c80b718fa086463844319ace34b40e08d30884b395c10b8d60881300bc3cd40898312081404443f5838e386a1f4c187210e0ae21f3cc75042232ea1f2ced7043a350a1f0c3e11cce06fc65f43e1839a070465542e985d239e40df8ce485d3073417443d59c9638840e38ca0876f1d9411643af865646f2060c46901821e4441d8434872b397c71481c7195103762a080dc86e307140e78c9886df13fc5dc428d909a1fe404c828c86bf3cec37f8f3486bb00946f7435b833e0d7a1abc52300ba0a221a9c5f705e90d0e0128774833b0674115422984521e0c1a1434b833e1e8a1a1c229067f00747ce433b8122009a18ec025029108a6291851104520c744ba8816863b08a402284d309920f6c0ee876c8453148c269851109920c741ed87ef0452052a18ec5230a2225d40a542f7833e00aa175c71d0e42085c170ce3d1cca1bfc72f425f8e0a097c108820b1a550b7e12882d9815a1942166c1b50bc506be3458689035d0a2e1d7828b1d9109662398b0884070e840578442833f09541ae835704a2080c0cf820304b20d741ab82510bea19442a19259237604bc1d442b38c3e09c214fc1bd04d908266e88de704163712101c2090405095e76081c51ce5082612a835d06ae08241284253808a050a101c35d06ae080c12841b989ae134c24d82cc834f0a140d382b2833f067c0a141a38a860cfa0cfc5bd008a067a0b9c60102e608440d141af9ad23bec10b8e608347082c693417f842635b20b9c17f1a6d056e01285f482a71fac26c414786aa050a056c259015903f64c983111425030e505899313fa284c16f8a0e815b030c01280fd015a2b0c25d8ac90a86054c09887650ce210ec212871f065a1bcc0d182e11e82051c226869e82a7030c34f80c3155a02b456184bb15922b3c298802522562b4456683f500d620d47c890d315321df4294925882a300948dd40ad8186054456680ad018605cc564415181861a7c061829f02a202749368ac1086a21043c9846904a6095c04c904b1401054614f84351072201c41688351f2214bc23480c302a62ab4895815b15a22a643be81af0a4a2b345008b4902a219bc560415381862b3c16c80c3053e03f421a88351f221554284815301ca2a640dc876485b310d441b880d08d228a4129429f886a20dc40680c3158a2b3c1a9825281fb)))) (q (q (q (ReplayFast.packedGroup 6 0x105444d422187b2088405341a79a82353c6928d2f1abe1bfc19e81a6884b109412c46079e560eb479046039e6a17fe67e83ad1e4d08862f786030bfe084411046038c060dfa300c60106fd180e6ac82111d4d180672882171ab117fe6a98c7b1ab2169e1ec85a688f711ec05344fb89f6029a229c4530a6117de09882830e4a1b8a2fac5d70ba6111a198c13105c90be61768a108057058c22d932500550a3617c8331016e0a3217cc0b901760be22f9c3130be611da0adc56502b517ce05c80b506b517be056831903510f6e1ed80a68bd318cc23245d18aca0e12241c483014d1736352845a8b8f47ac22e45c580a216f62e681c1234d122e235845f146d0386070848a8b5702b415945a7875a029a2cdc22b083d0c3e38786cf061d0e661cc80a6859b02b416645998bde11922cbc45b035113de27b80a68b2b21f4053428b85163b2a0bbcecb037a39fa015c02b02ed0e16015838488a700ac229429780560a5a245c02b09150ede01583b68b2700ac3a5443b805610ea1b7c02b06dd0b3e01582ce863300ac18c45918056227a118c02b0461082601582088b1700ac45145898056287a2c1c02b252915ee015922a857b00ac15e4577805622c22b9c02b115d098601582608adf00ac561455f80562e5a2aec02b1741156e0158ac48ab300ac5d4455780562c9a2a9c02b174514fe0158baa8a6b00ac3b5453380562eda298c02b177d14560158a0089af00ac567449380562b1a23ec02b15991176015876288b700ac3b4442d80562f0a1d1c02b13c10e1e01589de86b300ac4ee434f805627921a2c02b13690ce60158338866b00ac568431780562ed2175c4d71e6108a624a822910e50b7e1a7846485530f64053407d80fa029a0c8c3eb023f43ec053c465072626dc0c880a705d6047c183847d15b5047e54d811f03230b7c56f411f85d62b6c08f883d014f029c56b411f832226dc0b7811e832320244db411f866a0274175835915ae047c56987f105520c5c0c842a9868a0aa4216436985da06a21accad708ba2084569431785d60bb456e42df95b600ac175838705bd0bae0158ac085bf2b5c16f8465005605ac12e87370d061da4058868315ae2b4c247845a85bf20f44db42cd80561dac0d4419183221c7c55741918056064481a90ac850304c498e425387460b320d0c2530341094609580ee843700ac564419f86162c2c185883d162905ee293810282db1454294831c81bf036406a801b05b64b7c157402b833e00aa01fc0ad0ec100ae06f8359007e094410d8493005604c427782de81bf14c406f817b05bd037e01580df062e0a0206fc03f00560b7c0b682510346187c05683b106d20bac58380df138114c6128803f045906760ce800084ab303c06f89f4833b095c342840e82ff35b46d580b519f900fe01f8255033900fe0cf82510e8e06a43f7878302fe00fa012c0250c450526012814884bf009412f44b3804a12ca1d7c025075d0bae01282ea876f00941db4377804a0dda296c0251945113e012844e82e700940b942b1804a0ac2295c0250c6d0aee01282ba82a700940a9426f804a09ba129c02504a50b4e01282d2826f009409b43f9804a0fe2285c0251d3d098e0128262836f00940db4017804a005a283c0250cc10a5601282948a0b009460243df804a0f7a280c0250ba10806012820089ff009431c44f9804a2222277c02524b10b9e01282e689d700944f344c3804a130a273c025105d13960128a2e89b300947f444d7804a2892269c0250db91346012928285e700941794351804a0d42267c025189512f60128d32895300948de414d804a053214ec025053912260128ee888ff00947714477804a3652213c0251ddd103e0128f0087cb00946f643d5804a391a1d4c0251db9050e012814285c70094171437f804a3baa1b9c0251cdd0d6e0128d448663009463b4327804a38fa189c02519b50c360128ebe85f3009468342e5804a0b9216ec02505b90bde0128e9285ab009474d428d804a321a143c02519910a06012835a84b300947784257804a3be2127c0251ce909260128d9882eb0094770402b804a00ac12882f7028f2adc08dc2ef161100ae0cf8025023609440a382ef0055051e0a383931365051e08d863f004a094423286311c2e37bc16f8147011a093a08dcabd023600940948175033e119412c84b7162e21ec554830d01ca45541bb8b00811b009404683a8843b009445441778e0e05da104c7150d2d078e0128de6838f009410441a9804a00aa0d1c0251c55038e09780e2833700940d1418f902620940c640698746138403485e282ef0a9c3aa4167804a0c4a0a5c0250c51032e1618285033502062e68fa710ee06a47c4403f84aa094401f8233081d00fe0128177007d010667e8f35038e3a3201fc25107ca00fc365821d095233f201fc251007e08741bf828c807f355c6b68d6718fe1c0c6984033804a0c9c723402d855e032a000c025099e00940008efb0066009401f8d49005a39cc0008efb016e02d47768deb19be020410f81db03c63bcc12180410222095a020c0251dbe000477d81e31de63a5c02082810fb64b8c77e814b02223b020a5c2850dfe0ad2040c0250002098c77d403f804a000477d8261007e337c0ed8262807f00946a480011df602d4019c2451b2d00b60128001047e3bea000c025005a) (ReplayFast.packedGroup 6 0x32141218ccb058645bc3e28fa704d600d463a449b99760a1c66182c500f2090c16e4457858a330a219cc851976158466a41a1843a0682167c2cf03510e6e0e284f8859f06ac1608d8f1a7e02d466341c5838a143a138c5bb04e1098e00185f3049608a616182748423117c2398b38841b007c246800283a334b465480bb1cad071e10682a8838b071439941af83160624269807909f206bc0e2c2c305823a420d7c18b0312134c03c873309f1022e0e9808b08e6258a0ccced71daa1a1476c40ef859e01e2034c039083e066407785d30bae1b9403485fd015a074c00e85ef038e115c107419981de077403440ef81de1e0c0348199045215f42a1851708420c7426c8519035e176c2ee843301f213820d7c0ef00d21e0c0cc857d03a2076c45f8211256a0e3a077c069003a02b40e9820f094a098c0d74069815a098420f8f9d027e145c00a873f09de136428f851907de011c11a8237047208cc0fc80ef073622fc03486fb0dee0af48c0845d1d8e3c4c73d8549038a030a1cdc3dd079603e48bc4069808e15f42f180690736035c1c744698be211c4795443f9b4a36843428da2886713ec27a838e8787042408282af09be096a1cac10904b60aba1c4c32d00f10d76152807885e3156482a8556859f0cac1ef42b183f201e214fc49b0a3e148c1fe802684b703ac31a424b8c461832108c39b014d0836238839483c70b3c58941c795ee0bc42ad41b7857e18ca0a4c1d30116051e2398ae48217174c11740d388ca0014238846b08e615b422f80d317ba0e642839123087d034e069835d000a0cbc2a181671a3e141c21f80790a16107405d8237192e375402d83bf058602cc1258dfc81a715b41ae8005015a074c2398147026213bc32883c31c2d032e1cc9124800b383400280cb1bb6042c0a140cb81a61ea47e581e3036e032c0e38dc51ba206f46e5823f1c1208f42b08d7481a7032c6e280d31bfe06dc0e38328800b078c0dd80ad019637140698dff007a06dc0e38c95053e06fc6e585d9112600147038e0b029209aa0f1c0ad036e37440f1820d05fe0b0c0e780790952162c22d420d9be608341218e08841b032c6e280d31bfe06dc0e3817d0f523744003823b1b95073e17f82c30a0a01e2069c1cf0f921e2406983f7019637140db8dd1081a346a0e7c1b70196071c6e881e31a3602140f981ef0c2e0b0c2d38e0882931ea47e581b70196071c6e881e322b21dc404382c31aea09046f940d381a632d464a81b7019637146e88d1b016a35d411e8dcb111e091470440d38196371470285a5036e071c6e881e3015a04fc68d85bb010a00d4069901b0f523f2c0e782c31be605244028c95016a09046ba4149836e078c6e880cb038e04fc68d80851b8a38142d2803520361ea47e581cf0b96163c2a08148839f07d4307864a81a7032c0db813f1c0a02b40e980d3083210cc29a8e0c83430b0c03c40d3819637142d285f1036e032c0e38dc51ba204fc68d85bb24061ebc3cc80d307ee0832069c0cb1b8a00d40308389008e12740698dae819706dc6e881e30196084468d40cb8196076c0db8dd10456381c3098d1b010a078c0a186d51c161ca42348f9d1bfd032e1158e07036e37440f18c950562376c0d08e05053e073c7ce825b03a2074c6e5868500a2382406585a7848637ca0d0c1dd03410ac6158829f094e050a158c1d91f390a7e7028c950b4e37fa0dbc29f036e119214fcd1b03c63714158803503f201e411b8223003a08e411980ad046a35d47038e091b96074c6f980b50b52184434282c1192a38146eb8639053e376a31ccc2f03c630c437083dd1c160f3c39487171bfd06de341821f036e089470346378d0a1192318c0ad044915a629e84f70ad1172e6e882c51bad165617680788a1f0b7403c44798a1e11e20bdc51302f515ae2408594886713dc240856881e31be42a880f0819b0fac2194079819a128c55b407580f201d42a185038a06066a03fc0db0ad5017602e84e100fe0efa066c0cd0b960ddc55a40cd819a050c2e5c16b0c61033624e80cd0f56172c55d4635873a1382319c0e10bdd18be31784648c632aec03589b28c1705ac0b3456b8a82040a24bc399088d0c56297884681f703ec18a444389ee15aa219c39908850a2e14582a88197084c065442d886617ba1abc51d06ad00b6096802c87cf125c2164215842a20721d3c3e70bdd064e0c9855a83831c24230408183820202114c511045101fe1d3807e891f0e9c2474389874e0e221c7c3a7071d0e2e1d3838a87bb0e9c30540a787ba029a1ebc3d7014d0e061c080a688eb11d405343c7878e029a1e4c3c9014d0de61bc80a686fb0df405343cb8796029a1dfc3bf014d0ef61de80a687770eec05345fd8bfa029a1bdc37b014d0e0e1c180a687a30f4405343cf879e029a1e9c3d3014d0f161e280a6879b0f34053407780ee029a03dc07b014d13ce27980a6873b0e74053439b8736029a303c2a5086f0bc42f7439f873e10da184c3090f89140e082829c85cb07e417243958c0e33d20e6c395104e073428146298d0614d2240c481014d06ae6a881ab1b39188e3118c79016e3222311c0b901763422306cd9b1a9e02d467146099fce040a23cc51d0205106e23c81c11d021a14741429185260a420bbc1771ca108a628f822908350eb61d583ad00050c961928f4087b3)) (q (ReplayFast.packedGroup 6 0x45e4220801f041a03d40fc864b027d03d60bd844108f2050c1a180f501660bec08a8759016a34bc69281bd1a8103d603c814302ba03d40af853504fa0b3a0e8c4a3005e010c05681d303a20df4238828100050746251802f015a074c021826708e2000c1c281d084cf007419f802f015a074c133804304f20e64245820d050314d40e8c043005200bc19f81d084f3011c00e833f005e02b40e9826702f6010c01484410916083429a81d183a23a142e28f2a84cf011c021818d08e20df4129839902f61102129c47308be11ac2518bdc849b0e441c784bb0a7611742b54219854e178c0d2420b89e20a720fac0ad0b1d07ce17f8209039f0a0c0f841a5854e0a820c5c235027d03de2dd820a81e712bc0c58000805f128c01740c99b0a32a405a8d2c81870aec0e080b510a1013e30c83f0805f030c01781a5077602b411b823901920e0c1be804f058903260178239046e08cc05681fb031206941dd83c90372032424680d7251a0a2206bc4ef09b203e403682ae8193153c22481f50a26141c1e18102818700bc0fd8189034a0e041bc8239015a1234057c1f500fd00be19f8279015e00bc0568243091a19fc19f82790d5a06941e4845b035502be19f827f015e0cfc05680c305a6090413c848d0a9e073c00e802f034a0eec1e2917f07220d0c272801303e2090411e80ad01921d24076827b08b60a440e28174819301e44fe8993141244bc50540af867e09e4056848d018602bc21c81a50702150400a828903e5030e00a81a507760cfc13c80ad091a112429385250a260fc440c81cf003a0f1c1e483c504320934140804f0c123fac06b806d09be094c07980f704ce1b1c064832d01850a0619f827f8b7604fa10cc1a5015a074c01783c7047608642dd85351e263c643428f16843306941dd833f04f202b424684490a4e01fc027c5270a2645fc081402f859a09fc10c833f04f206941e383c9015a091411f848d0cfe116c71a8cc11d5a3634734802f009e16f213fc015067e09e409f827f01b64b1a13fc5bb015a123400e82ff039e06941dd833f09ca07c432585bb015a0bfc1f8853505a60b441044219858601e417f821d0a4204c42548351067e09e40568b77027d073e0d283c707920cfc14381cd0d62073c11c8279091a19fc22d41cf834a0f2414383c7067e0734358821904820ba4259823704fe073c22d427f87c2326c1fa8e2e843306941e383c9067e0a1c0e686b104320eec9468281091a0df413f84d903120a22169c237016209e424642c588921232143c1a5077608cc11f823d015a086413f848d050305ec224427f867e09e620a813e843302b410c81a5078e0f2419f85351c261aac64b4219834a0f1c1e4833f0432041c1b84219867e011c119813f01b60f62109c2f90a29082e24a917f068504ce099827883eb149c0968458834b02b4251833f091e12441f58415082604fc0c4801d03f208cc11a823704720a8c86d81f30a520a2402184db0eae13743f28535034907ce06f810283db308c60f80b5184d06b66b38da9016a33ea0d2c3dd03560734104418b8d0a0f920a3c46b028d0586144833a818b0584839409b875e01e2029c3b5096a0ee2026c2a708b9012605682870092335c64e85ad009a074c0298cd30e52026c66a86110d0a1a1c6688ccf18ea00d480d87b30ef618f41fb835f0fa23d2c1e3804720de124204dc4d300a6334c0248cd7050e1ca40268239048a32ec64282c306a61ff2029c2870092335c64e85ad009a088c65d8c75006a406c3d48fcb00a63214219824322de0b0c6654053809a088c65d8c9d0092335c2d68c75006a406c3d48fcb010a013412281f30c2e3352026c287009a327410b8c74809b0e9c13081dd19a218c4669823901350126143804d19a6012465d805304c2086464e81dd0472334404dc63719a9014e062804d19a631d402981430802333c2e88cd880a7012465d821f193a014c3d8878918ea00d404d40c5809232ec63a821f193a00d402987b10f1203147f383f70135031602987b10f12012465d821f193a31d401a804d06be026e04d8083046e3212029c0491976087c64e8c75006a013480b8cd2809301340f6813f009a0124666835f00a50126062804d19a60a1c63a85c10c2601247f38c8f0cd64b0c66140c5809a334c143821307ee014c6668049003a4b8a029c04d19a60a1c1098c75010a00dc2718fb310621e1424e8fcb20e2115c44c404d809a08ac31883a6809b16e40268cbb0b56088a026cc9d0b720a1c1058c75006a02140298cc3058a01340628c8f0316068420683f70c963f9c3078ccd061207d20d0c7870f0a3e9c7e581a52035062e35186a906423f9c1d54053850e32741058c75010a16e41698cd10d460bf42c383470c32186c30e8cd5031608ec656921b10b2014a0c5c1ed050e0684665405383a61afc0428287041630642e7921b0f8a1f2443b8789081a11ac667805305021c943e8849a80a7062c60c828704fe17dc0d6807900a60b0c2528c8485fb1a8c1438c9d041631d404281ed0b720bf43258cd507ee0c12169cc9d050e082c63a80350b72169480d8287193a082c63a808503da1ea43d88fcb0f1210341fb8cd905a6192c30781f289a7090c66544a58482332a1d5cccf19a233341d582a889370ca466642fd850e327465d820b0ba6126c17e8cd7048a) (ReplayFast.packedGroup 6 0xc94198406780ce01a41a581a2811711740d1406980ce068c0ad80678116019c034857b046a08e405680910a6a150c0e984810aca05b43ab84d50dee27cc103857f23da0384079409180d20236056845c811701a411a8239015a11742a185910aca0542033c069015a105c11a823900ce1744046406782a2019c2b2859081030afc0704069846608e411b80ad010208b4159859d01c209840dd8068810308b41028233047208dc13081bb015a1054159859d01020254045840f04920f54136824e81170ec42508261042e03240f282e103c502060dd8d6f1a6234446ab83491a5901a6230840f04920f54127809504d9019e2b285cc80c72c2458984d70e762c5a019c033049d017e20f819507ad017619f859a8093144428f841c80871754302402b857e16341a2401f8a860d1c1f640138946004605681d3008611c4008837b028d0046056804300320044009801f01160e4405480ae802700ac01780ad03a6010c238845f08e6006411b82410026007419f813f068e064451c896f0092086422d8069039a27b405286b880930cfc1df8535039900ae056802f005614d4069402b8092006412081f1008608dc0098011015a0074015875300f20e6c0d781d308e20f2c1e7805d0512148c28e813d00c6019c4ff811d05264c5202ec4f100ba03e4081402b815a0064120801d0055017603c839b00a613640a44053820e035413d8fb4809302b40e9804308e20ef41e7847308be004c00e802f067e14942948441003e28e427784d90a6a041c0e4402ba04600aa021c385005b006411b8241002602b400e802f067e316462e8e5704b23a147978f0f038a3aa47a187c51f4e21dc04080d11e563b3c3708f3104d600d46b04019802602b4017833f09460064048802d0086014c088804880a700bc0024043805e024400c8011000a041402181f900be16ec2788364808700641c984a3012200bc00e8005020a044c07f802d002202b403c8209008608d419c834308f2116c02e829909a1010e251802d012202b4017845b1e1d00b601784a30726024400e802d05f60012016c02f012200640378013015a074c00e833f06d600b42f88053100e219c349862b0a56010c0bb402d80320f341df8077016e00541fc82a5002205340cd802701e20e4413b802c816f006403b83cf005e02440098011015a074c19f8105022200540bb841b0b76082a048c393094602b40e9801d005e11c422f8473092e154c4f68a3900d20a9403c930517e101a605681d308e6117c2a98bf50e8a2fc202fc33f027d012622d87ac80330cfc00c813f005e0124001805f0b6a128c0098011015a007419f818903fa07ec0fc82350372092c023825100d202442a881a508de27fc07c84e4812308240df845b1cad01a60b68e0d08de116a024c01900be16d42518013002202b40e9802f08e211ac22f8473092e0ef44b78bdd09e2108428b83ef01ad006602f84a3002602b40e9801d005e0cfc00c847108be11cc24b8a39009201a405d8d01037e340a034cc8d1902320c31081bd1909012605b80b904ca01243108c7e8033004c111805f015a0074017833f000618ec13a8047010e06fc620801880bf128c00980ad003a00bc19f805f044601a4001818d0c7609d402380878e32021c0428d0a80d3074c238845f08e6125c51c8553096607345f9845b0c0e165202fc4a3002602b40e9801d005e0cfc0c7805f00d2117c2398a3880d300bc05681d30006018621f80b50909017e008802f088e125c47e801b099a0e841c580610b0a16fc18d40479b0e02d469740438b6a0f3c65a8069045d006661f85b50c0a0f744ff83cf0006070c00281011c71004e05681d3003a00bc11e823b002611c424b801900f2010c02f92230946011a02fc23d005e02b40e9801308e2125c1198187002206c402f84a3003e038c157820a80bf08f401780ad03a6004c238849708be11ac1bd8ae0808f074c239845f0aa60844180824a8087006403c823d005e02b40e9801308e2125c11d8187002200740da81b3008603a4139404383a611cc22f84a30aa627b410882ab0c4d006611e802f015a074c0098471046608ec0c38011095200642be85870bb217840da804702720f3417185250121006611d8233005e02b40e9801308e2061c008801d0032010c02385b5039d011e27d80a6808711c40c3833f073a043c09c827f04dd006616e818700be0f341df9223027203b414d851b05c5004e19f8233027e16ec11d823d030e0044056802f00860064009804700f2039c1314013846608ec11e818700be06d41258013039e01e200cc33f027e16ec0c3802f083210441a380e70496004c03c835105ba031c0af801902620fa20afc1390675039e08280048123061c14f835102720ae404883e901ce065a07ac36700f1010e11e802f046608ec07a8042822b01e427281f081eb004419f8233027e16ec0c3805f0415011e2dd8391092a0d44254813916ed010e125801300f212a41b24011815a074c0178043008e004411e823b0466092c07a8115002605762968078822b11c41be849704a503d6021802f002208f411d824b0466011c05681d309ca05ec0f8844500f2004c238837d003d004e00182290be50046023847902f60d0c25181d10b6a010c0098011001e02b400e802f067e4c941ee81630c0a0f2c1de837d0baa))) (q (q (ReplayFast.packedGroup 6 0x3c72682171aa5002e01980490016003c025813f0286107a005c4650172002c019800f003e16c40f3804d0026174c03d810b011501362a18033001e107401281070a0d012e019800f067e129c012404983ce0982005c465021e119401980490ba6079c0054049885611942a88543001e0124292852901a2004c20e40498b62119401985df03ce3fb2019c4650066009c0f48130806702e40268465001e00cc280809100920a342f94049801e007c033805d0a86091406284c9002616c484b80490166231c51f804a806702e4232804d019200cc007862901c602b427b805f0b6a03c2019c4650192022400784710066000a064c0b9003903160628166817306dc044404d88ca0224251804d08e602e408d81a88173017405c846509460134239845f08e208f401381c9003a003c0658a3881731194026847108be11cc2518089001e03342a9836917e5013602e8089001e09647678e570172369c064804d037a3a14119823b0da1032602e800f0849013600783f71ac200d4026920a8173003c02e8e5707ee08f474281bd0172358490587b10f12103411b8ea8817308dc25c40678a9a154403340918ac618a2044c08908c9017600781dd04c20172044c0b9012211c400780890117091406640898112022c05c81170ba6003c00f807a8173022c044809108e2032407a806d001e150c0099097118e012420e80b900ea1464120823b078502ce0078f8e81170ac4044c0910116039c238800f083e16d41bc837d04c208e404481dd049a0eda045c26103ba045c0454091812202ca073c5b1023902460a5800f04c2077404880e7041d052e13081dd0293003c25e4145801e0fdc6b08e571d5210340428035034102ce0648543016601b40a2800f0292107402488c7212e146405c8223183601d4120801d02620f0a0a4c1450b620074078c0f100250516007841f067e0ac409f41438472004a025c6830095022e341808a82171a0c085413b8d06124209cc683066504de341848c80f30b9403c41318d060f72097c68304e1048e34184a0823b1a0c1594089811201e208bc44f00f1044e15f8182821f1a0c18c410d826e01e2084c21d00f1040e341813a82030a5403c40ff87be01e207cc20100f103ce341858a81e31a0c7cc40eb8d063f5a073c6830761038e341816281c31a0c31240d18d060e92067c6830289032619780788177130c03c40b989ce01e205bc6830f3902ce1b28078815f1a0c3b740ad8d06408a055c68325f102a63419300814b07c403c400b8d06002a04fd03900f102567f780788123081403c40838e3e01e203dc6830d0101d6171807880db04c403c40698d061172033c68308b50196195807880b7274c12b400f8946003a029c3ef025e0ff2026c0830c81012e05985c70719010e08b847c806701c410940179e1212241618ea4801f0054007802700ce182c27d84830a8600bc019801709de0b9c0cd81510a46147418f8347073a096c1ed82cb23d608c2019c00f004e019c01780d9009608ac0a54017801e009c27d8067005e120c00b839d01d60f6c01992550a3e1464270804d0086019c00e404d873a009c2db813f046e08cc9464033802e003c24184fb004e03ac033802f073a0f6c01981a90c1612b40e984750dbe013409e810700b6014c6128c2118de02d42c48c290482133a02dc49903da307c62482d700ca17f462281c305f5014e0338347063e13840559179059647ac0b4404d868e0c7c1b3834308f201e4270802b03260b2c8f5844d02e205645854033801e120c29a4017801e120c18c8067005e150c14e82af22120c7c1f780f901aa041c144803303fe057c00b824109fd00ce033802f0a860a74157910907de03e406a807904460584120823d00a60e6a013c54300ee01ec00a8502801f150c033802f015a123c1f58423063e0d1c00a802709de066c0a88143001e01e4019805b021a0a8c1ab8223009a060c121839a806702b42478015004e066c00784ef025a0b6c01940278a86019c01780ad091e0fac2118015068e0c7c01382a700d2042407c80150a9e01b41d084e109320adc06f406d802a006c1574069815a123c00a80270cfe019c2a1802f07d6108c18f8015068e0a9c27283190e9d009e0568067091e009c21e8597013a0fac06f860b09b20d9c0918079005601a41818311066901a603c81571f2220d42a28b0905da086a013c0270a86019c01780ad091e0fac21185cd03a606bc019810506ce01e403a860b063e18ac1cf822f05f617c412b8f1308da4b9401540338a86019c01783eb084608ac11183f300660abc025829c80670e8407582a3047e01b2013c54300ce00bc056848f07d6108c2e68347063e153c01983670262088c084810501b2035407c83f3002a07b401382b90742065c03640338a86019c01780ad091e0fac21185cd0c160ce414b839f002a0b5c24c86f500d2019c26c812d002a02b4247801b07d6150c0178423073e090c22c80790c1612b418f81d307ee08ac00e823b009608bc08886df05f617c4019878b08623c9479b8dbb0056027c0aa406981be04240674067894602b40338069044a08d411c82370e8e18cc2a185ef04c207740ec81d3026205442c8810308b60d348398f3d035a066406186ff04a901a6319854300ce04c4081804506aa0c8c2a18131020616042e1859f043a) (ReplayFast.packedGroup 6 0x1bbc35b808b080e20fc20540298026001c1c28095033e10d441d8869106e203441a89fb00ce14dc317805f0092172458a8655097e419c04584510a12049c09280a10d6e1684203840b06c200dc4848f5e802720f4003c3930a6e019c01488b3106e1f0c003802b0165001e29b8067005222cc41d8869107220b441b87c3106a27ec2768007070a00d401d842f01222c74009403b8a6e15cc2bb835d069e03c407d8772806b18bc08b80cd23621bfc76b4029938211f4072802580ca41ca010c0430165004e4e280951361001e0878021004a02a40038117045a07643c1811703be180c793843700fa016c79d84a30a2a0e5c06e821b0b3236f4249812f0075001e0128007005e00a403d40078042004c798800704b100a6251813b0262044406940078042009405480070186088c02085a1002600d471a8d2d1cae021401780291c9e007403d805300ba0db4504407b8a56128c27d8149026d00d601080250152001c06182230082168400980351ac2347c0178d57007a0ca43d887ff00f60dd40838226806b008400380250152030c1118013006a09ac3d887ff01923aa403d8021004a02a400380c30446004c754802f1d4a375402085a106ea041c0b240c9806a09ac3d48fcb0042009405480070186088c020808503de00741098599008501060098f3704ae397c6308c631ace3ab402080490e4e1cac01a8085005e218c1358f250f521ec47e58789081a0fec28682c703dd030e02d8f3b1cc6385c00982eb005e00a479383290f621ffc06181071b79030e793849f098201742ff81e5141101060098f2a800f02a40128021067e08ac10f805b1e4e070475780c30a56021401b8c6918ca05fc11e824500823a340038f38818714ac2ff40538bf2017402940a9804a008431584b10c5e016c24382eb005e02a410f81c1018600dc10a82d50e523ac2061cf290e521222054c021004a18ac09f84c9047214ac061812280f7128c09d4029a3aa14e409d84f2804b009431784b10c5600840f380a90b6e129c7ce8fa3043e032401481c100f608540b240a9804a18ac31784b1027e1324158823504ba01f401382ed060605d2012c0210152000401280db099214ac06140db83c2087a012c4a303ce02a40108f3b18ce000417982bd256a03b42c4802505da0bac08083c08153079c05b4039827a05040704021804216cc0f3803907fd008625180db002613940bd8479070a02a436f872500da04b426284ad059a06dc19f802f02a204fc123802081b7036c36f41519e1e0b0475d405986ee1b7a02bc23304760712003c6170302168c1b085c90996001c90d857911021c643fb884b0f8a210c05f83750bf621dc3c784e90dd2016490a8057098d0536090803e8297195c02f414987320f6a0a3c4a3009903de09b8004804300842324009801203da09dc0090276119209cc465001204e209bc465001204da0a2c31508c904d600486bc8263071c232412f861e1192091c19d08c9047e00482de823b00242c9411b84d21192087c10f08c9045e00482d882170024391410380121dda07ec61508c903ee32d846481eb002435740f388aa1192078c36308c903ae25b846481d303cc23240e781d61192072c64508c9038e442846481c3119400480e081af10a423240d186821192067c009019e119205bc465001202da066c5e708c902be2328009015d02ae23280090155032e00481f48153119400480a88193002495c40c59cd6119205cc465001247e2059d19508c902b68b084648123447c232408f8cfa1192045c65908c90226316846480fb00242b7407b80122b8a034c46308c9019e233846480c311ac232405f8d1e119202ec5f108c9014e0048a04809b0024572404b8d221192024c69308c900ce0048ae8804f00244dc402380122baa009c465001211ac0098023086e2baa011c00908ca11ac2b7401388ca0024009847308d6009c011816b094627ac2af8b3701ca2f8c156929f06b9008e2518027001211942258471004619fc0478525023d009e2328009028e1194238844b0a7a13dc0348566804b1194004814680271194004844b08e611c4235856915c9003e0b580e9026a03ea006c3870012157c006831680170e8c18b8009029e10ec917836e8013128c0048025002608e41c28025006606bc004860b00260cfc1228053001604fc18f801d047e0b4400781ab039a07cc07e85dd00da035a007c385004a00cc0d78009067e04fc18f82d1003a182c232800b001e009c2388469028a03f478740338012090c0094025870a150c232800b001e071c012841d020a141a00fc24500250026004826100fa1194004800f00160aa41bd8033023a08dc00f820f085a054a019c01f0012003c00582a906f611940a4813f020605cc344825e803f003c004800b0f060aa2004c46504c2002c0078471003e076c0048033046e08e4318806080671194130801f03b611c4005800f0f06088200fc46508e2002c007860108ca11c400784bd04c2003c00f83ad03aa11942f58471037608dc11c8033064e0dcc23b8349084d00ce130800f003e0eb40ea81e506d611942f68471046a08dc23282610376003c20f8123034e085c6c08e391c4639249088285067a1eea00fc46508e2052400f823908ca002c007847f006613aa00fc46508e20524007801f041e00ce30f812e803f)) (q (ReplayFast.packedGroup 6 0xcfc01c400180120004005c1170015000608b811f00020204036853d063a045c0128565001d002e09b80248013000c004847b001605340074013828a004a01cc5710025001e06b8006806f0344009403589fa001a019c055002500c68888012805f024c009402b87f6004a014c3e30025009e2018012804714bc009402180660bd200fc069002500760198bf2803700cc609401780662bda00ac03313dd003601989f0801700cc00480210242000c23d844b00c50026019800308f6003401f800f003600241cc844b09f6009c00a806f00ee0abc0bd84e50016112412180630149002e00380130066027412080bf014a1e343c88f91107613f4005400f8026045c2f48f10801b004c001847b001a004c0198003073211ec004800f002e00bc2258385021610d4420883b0f2621a405f809d003a13ec013810502f6437200ec0130006112c2838e03089210140a5400f80120e64007801780de13ec013400f802600cc001847b0182042a004c00307a60f44004800f02310026001847b070a0022005c43513e10026019801300060f1c2568015089611ec1e9801d0012002c2f2810b016e21e429786a101fa046c05a8657080a367c21c82370482037c00b8114801700cc00985e503760e14085852f015a20ec43480490c56101435081d703ba39f40398e4e8013002c001847b07a600742f2801f0352347c63f8c2300360054011817b001208dc1208d3d05863542004c0330026000c23d83991a221124047800910da232c4f840238352153c06a80d9072a0abc16d811300ae137a00fc00308f60e12005c00308f60074036800b0006112c23d83d3078e01b403f801f003a0e6463f8d570062008c6b680cb015e033c2d880f90482013a011c013056234f46ab806d0c5602243b8813f0f8a16dc7db837510be13941138f8d00f1007e01980130bca0e14085887918fe14bc05e80fd0236075c0ee80891a621024696401d8026003608b85e901320e146b640098026001c019800308f6112c32b804b10c621b41d98fc7086a19fc609400380260184001800902d60012005c00d007d002601989c28007004c00380030012018400580f3067e011410f8023003e0c0c08480ff0036007429280c7040612aa011c241008a061412180d50f8d002e00980070012000c030802b067e087c0bd800b0606007c12082430889007e00980351e09002e009817b09ca057408482410ae2039c22240098156000e0098061000a153c001800b001216ec01c8003001616ec0bd801f0172111200fc02b003e000a005c13f0056050c001c0130046018401580290016088c00e8037000609d401d82430476125c31d804700e2021a01dc013000e00cc0308003029e098c125806d06ba143c185833d0176033c1f38a4305160a3c0c640378026001c0308005005600740058223006e090c11f803b0606042408284e48077004c0308d9b1c923c1473b80a1007a16f434a8f0a806f1114082817a8047004c0038061005600a4005822308fe0c9c23b82f7007a02840118303075208ec1b986990b7a06ec1bf85f51125008e009806105ee11fc015830922dd002e00980610046002c0004023800e004c03089550046393401b830303163c1201bc0330026018401582f50fc63e9c80d80971aa5008e015803700660bd43f187e11f4e3f2c1948022806f001c181818b0026018401acf0d080a353a015c117004900a6003801300c2090404e854b00520c0c09484fd1e0a314c1d485470f3e100c1fd840510163c3416482231d3900a6009800700c20904014847f064e0ea4183802b062608f41b981bf00a231540be402b800e004c030800504820ea4183832708fe02740378111017e0c343c9886f03d600ac1bf81cb06521ebc3ee82b48057004c03085e500160122014c0330026001c030800504820bd43f187e11f4e3f2c01183291e0a0c2c0f5802a8047004c0308e4d1a4a004c0308093080a07bc72982231c59008608680b10a4a027c158806501de026c099400b80260d6c202847e800f004c00385550045001e003814f0239001e1a280070242002a003c0070aaa04740039073066e05bc29e80e9011a04e422140078026001c2998013026e0184002816b005200840094029805211f2005c00b0669003604182b1071201d2005c035094605ac0068737001500d61bb80370946086c0098061001a03ac01a9137106a27ec1a28737001a04ac12e90b301620bc201bc4a3001a14fc075803506b215d42ae4035802614bc1f180c4801b128c036800d1c4a1cdc019803f00b214c42c18e188067004c2518006801b128c0b58013000e114a005c00b001a00a60358344804f029c01783da804b03cc0094023800e135a010c06101ed004e01180130042009401340138946004c026806b00650086251807d05da0b32009c1470aaa0e1403e843701a600bc256805901ea3862003c0070726040a003c013000e10d441b87c30041001e009800700ce0e1429b88b309da20d407182ef03d614dc0698c3b005e430470183fb1a3d004e0038013005201b40f580351c4a124a01ac53700ce22cc41b862f0e6900a623e8013886e10d441a89fb002600a4438802b86ba2c52014c0290026001c21a8837101a20d44fd843700ce14dc3178923124e0d740cf8b4d0caa12fc83383b308a2142409381250142) (ReplayFast.packedGroup 3 0x128c00080050726003409d80030016007401880070146206c00d87a7006a0d72002c0010276000c00b8001003e04ec0028023106620dc406883503ee00a40188037212600cc009809d0cae05ac00a8019095900062518385004a00840008009026e003c09f8239002100960108009026a00042dd80b9005900860048137026a00040078e5704b2316c62b8f21004a18ac1118d611d5200bc013802b00761f8c01c8020807700940658009026e04d4000800f1cae3c8401e85af1f4e3edc135837502f23cc201cc2c9058e143419488630f5231ac02f4025801204dc01c400f8156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29429 : (runProg 6 (evenMask 217) (s29429,get4 s29429 0) p29429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6699 := (m.poolC false [53, 63] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R (R Z5342 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1959,(R Z5855 u126 126),Z1959,Z1959⟩,⟨Z2673,(R Z7378 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1361,Z5481,Z1361,Z1361⟩,⟨Z2086,Z6733,Z2086,Z2086⟩,⟨Z2834,Z7553,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4451 u26 26) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1573,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1573,Z1573⟩,⟨(R u45 Z2301 45),(R Z6886 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R Z7795 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4704 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z5745 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z7076,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1123 88),Z5373,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R Z1993 u70 70),(R Z6028 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2718 113),Z7403,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3885,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1409,(R (R Z5592 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2176,Z6785,Z2176,Z2176⟩,⟨(R u88 Z2876 88),(R Z7611 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z617 76),Z4500,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u87 Z1606 87),Z5659,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2323 109),(R Z6933 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),(R Z7822 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z933 u90 90),Z5211,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1828 107),Z5768,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z7158,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5410 u126 126),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2043,Z6328,Z2043,Z2043⟩,⟨Z2764,Z7456,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4248 u126 126),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1467,(R (R Z5608 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u43 Z2222 43),(R Z6817 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2930 113),Z7737,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z710 78),Z4576,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5699 u124 124),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6995 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3237⟩,⟨⟨Z993,(R (R (R Z5244 u26 26) u90 90) u124 124),Z993,Z993⟩,⟨Z1869,(R Z5787 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z7298 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5447,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2060,(R Z6685 u64 64),Z2060,Z2060⟩,⟨(R Z2809 u23 23),Z7483,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),Z4368,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1515,(R (R Z5625 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u107 Z2241 107),(R Z6855 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7775 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5716,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,(R (R Z7026 u64 64) u70 70),Z2479,Z2479⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1030,(R Z5274 u124 124),Z1030,Z1030⟩,⟨Z1890,Z5828,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z7360 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R (R Z5346 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1965,(R Z5862 u126 126),Z1965,Z1965⟩,⟨(R Z2678 u124 124),(R Z7385 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1383,Z5487,Z1383,Z1383⟩,⟨(R Z2097 u72 72),Z6740,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2846,Z7558,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z604 76),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1579,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2310 45),(R Z6893 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3078 u64 64),(R Z7802 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4720,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z5753,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7094 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u88 Z1132 88),(R Z5380 u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2006,(R Z6168 u64 64),Z2006,Z2006⟩,⟨Z2731,(R Z7410 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4204 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1413,Z1413⟩,⟨Z2201,(R Z6792 u64 64),Z2201,Z2201⟩,⟨(R u88 Z2882 88),(R Z7622 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4504 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1611,Z5666,Z1611,Z1611⟩,⟨(R u109 Z2327 109),(R Z6942 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3176,(R Z7832 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z959 u23 23),Z5218,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,Z5773,Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z7166 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1190 87),(R (R Z5433 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R Z6566 u64 64),Z2048,Z2048⟩,⟨Z2779,Z7462,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4284,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1475,(R (R Z5612 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u107 Z2226 107),Z6839,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,Z7748,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4585,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1655,Z5704,Z1655,Z1655⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7005 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3242⟩,⟨⟨Z1003,Z5248,Z1003,Z1003⟩,⟨Z1876,(R Z5799 u124 124),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),Z5455,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2064 8),(R Z6699 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2817 87),(R Z7500 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4428 u26 26) u90 90),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1519,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1519,Z1519⟩,⟨(R u43 Z2245 43),Z6863,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3002 43),(R Z7781 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z776,(R Z4640 u124 124),Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5725,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R Z7031 u70 70),Z2483,Z2483⟩,(R Z3315 u124 124)⟩,⟨⟨(R u88 Z1034 88),(R Z5282 u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1913,Z5838,Z1913,Z1913⟩,⟨Z2639,(R Z7365 u16 16),Z2639,Z2639⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1103,Z1103⟩,⟨Z1975,(R Z5867 u124 124),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z7390 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3875,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1389,(R Z5503 u124 124),Z1389,Z1389⟩,⟨(R Z2101 u72 72),Z6758,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7587 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1588,(R (R Z5649 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2314 109),(R (R Z6900 u64 64) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3113 45),Z7808,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4732 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1782,(R Z5758 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1146 u70 70),Z5385,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2020,(R Z6272 u16 16),Z2020,Z2020⟩,⟨Z2749,Z7419,Z2749,Z2749⟩⟩,⟨⟨(R u87 Z346 87),Z4215,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1431,(R (R Z5600 u26 26) u90 90),Z1431,Z1431⟩,⟨Z2206,Z6798,Z2206,Z2206⟩,⟨(R u88 Z2886 88),(R Z7632 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4532,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1615 87),Z5675,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2332 45),(R (R Z6958 u64 64) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),(R Z7842 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5235 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,(R Z5777 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z7226 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5437 u26 26) u90 90),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2052,(R Z6600 u64 64),Z2052,Z2052⟩,⟨(R Z2784 u126 126),Z7474,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4308 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1493,(R (R Z5616 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u107 Z2230 107),Z6843,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,Z7759,Z2957,Z2957⟩⟩,⟨⟨Z738,Z4600,Z738,Z738⟩,⟨(R u88 Z1662 88),Z5708,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7015 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3260⟩,⟨⟨(R u88 Z1016 88),(R Z5256 u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1880,Z5803,Z1880,Z1880⟩,⟨(R u49 Z2591 49),(R Z7326 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3842,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1296,(R Z5461 u124 124),Z1296,Z1296⟩,⟨(R u8 Z2068 8),(R Z6716 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2822 87),Z7534,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4436 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1534,(R (R Z5633 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u107 Z2269 107),Z6871,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),(R Z7786 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 Z809 76),Z4676,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1749,(R Z5736 u126 126),Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3320⟩,⟨⟨(R Z1064 u23 23),(R Z5305 u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1930 109),(R Z5844 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R Z7370 u16 16),Z2647,Z2647⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,Z5363,Z1113,Z1113⟩,⟨Z1986,Z5992,Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3881,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1399,(R (R Z5588 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2870 88),Z7602,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u76 Z613 76),Z4480,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1601,Z5653,Z1601,Z1601⟩,⟨(R u109 Z2319 109),(R (R Z6923 u16 16) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R Z7816 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z921,Z5204,Z921,Z921⟩,⟨(R u107 Z1815 107),Z5764,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z7144 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5398,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2026,(R Z6288 u16 16),Z2026,Z2026⟩,⟨Z2756,Z7447,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z360 8),Z4236,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1447 76),(R (R Z5604 u26 26) u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u43 Z2214 43),(R Z6805 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R Z7711 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1621,Z5688,Z1621,Z1621⟩,⟨(R u109 Z2356 109),(R Z6967 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3232 u64 64),(R Z7850 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,(R (R Z5239 u26 26) u90 90),Z986,Z986⟩,⟨Z1863,Z5782,Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z7283,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u8 Z2056 8),(R Z6670 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2789,Z7479,Z2789,Z2789⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4340,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1509,(R (R Z5621 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u107 Z2237 107),(R Z6847 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2972 u26 26),(R Z7767 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),Z4608,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1668 88),Z5712,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R Z2457 u16 16),(R Z7022 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3298⟩,⟨⟨(R u88 Z1026 88),Z5268,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1886,(R (R Z5814 u124 124) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3854,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1304 u90 90),Z5477,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2078,(R Z6723 u70 70),Z2078,Z2078⟩,⟨Z2830,Z7541,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4444 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u78 Z1553 78),(R (R Z5637 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6875,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u107 Z3044 107),(R Z7790 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4688 u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1768,(R Z5741 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R Z7064 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3326⟩,⟨⟨(R u87 Z1070 87),(R (R Z5314 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1949,(R (R Z5850 u124 124) u126 126),Z1949,Z1949⟩,⟨Z2651,(R Z7374 u16 16),Z2651,Z2651⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1082 87),(R (R Z5343 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1961,(R Z5858 u126 126),Z1961,Z1961⟩,⟨(R Z2675 u124 124),(R (R Z7382 u16 16) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3862,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z5482,Z1362,Z1362⟩,⟨Z2087,Z6734,Z2087,Z2087⟩,⟨Z2840,Z7554,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4452 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1575,(R (R Z5642 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u45 Z2306 45),(R Z6887 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3074 u64 64),(R Z7796 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,Z5746,Z1773,Z1773⟩,⟨(R u113 Z2509 113),Z7078,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1125 88),Z5375,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1994 u70 70),(R (R Z6098 u64 64) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2719 113),Z7405,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3886,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1410,(R (R Z5593 u26 26) u90 90),Z1410,Z1410⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,⟨(R u88 Z2879 88),Z7612,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z618,(R Z4501 u124 124),Z618,Z618⟩,⟨(R u87 Z1607 87),Z5662,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),(R Z6937 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),Z7823,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z934 u90 90),Z5213,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1830 107),Z5769,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),Z7159,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5417 u126 126),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2044,(R Z6348 u64 64),Z2044,Z2044⟩,⟨Z2770,Z7457,Z2770,Z2770⟩⟩,⟨⟨Z406,Z4252,Z406,Z406⟩,⟨Z1468,(R (R Z5609 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u43 Z2223 43),Z6829,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R Z7740 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4578 u124 124),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5700 u126 126),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7000 u64 64) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3238⟩,⟨⟨Z997,(R (R (R Z5245 u26 26) u90 90) u126 126),Z997,Z997⟩,⟨Z1870,(R Z5788 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R Z7299 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5449,Z1254,Z1254⟩,⟨Z2061,(R Z6687 u64 64),Z2061,Z2061⟩,⟨(R Z2810 u23 23),(R Z7485 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4422 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1516,(R (R Z5626 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2242,Z6857,Z2242,Z2242⟩,⟨(R (R Z2997 u90 90) u126 126),Z7776,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z772,Z4630,Z772,Z772⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5720,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2480,(R Z7027 u70 70),Z2480,Z2480⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z1031,(R Z5275 u126 126),Z1031,Z1031⟩,⟨(R u45 Z1892 45),(R Z5829 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R (R Z7361 u16 16) u64 64),Z2626,Z2626⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,(R (R Z5347 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1967,(R Z5863 u124 124),Z1967,Z1967⟩,⟨(R Z2679 u124 124),(R Z7386 u16 16),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1385,(R Z5491 u124 124),Z1385,Z1385⟩,⟨(R Z2098 u72 72),Z6742,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,(R Z7560 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1582,(R (R Z5646 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z6895 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,Z7803,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4724 u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z5754,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z7101,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1134 88),Z5381,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2012,(R Z6254 u16 16),Z2012,Z2012⟩,⟨Z2734,Z7414,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z343 87),Z4206,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1418,(R (R Z5597 u26 26) u90 90),Z1418,Z1418⟩,⟨Z2202,Z6793,Z2202,Z2202⟩,⟨Z2883,Z7625,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4508 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1612 87),(R Z5669 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R Z6943 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3177,(R Z7836 u64 64),Z3177,Z3177⟩⟩,⟨⟨Z960,(R Z5219 u124 124),Z960,Z960⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3793,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1194 87),(R (R Z5434 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,(R Z6568 u64 64),Z2049,Z2049⟩,⟨(R Z2781 u126 126),Z7463,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z455,Z4296,Z455,Z455⟩,⟨Z1477,(R (R Z5613 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z6840,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2947,Z7754,Z2947,Z2947⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4588,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u88 Z1656 88),(R (R Z5705 u124 124) u126 126),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7006 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3244⟩,⟨⟨Z1004,Z5249,Z1004,Z1004⟩,⟨Z1877,(R Z5800 u126 126),Z1877,Z1877⟩,⟨(R u49 Z2578 49),(R Z7314 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),Z5456,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2065 8),(R Z6700 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,Z7526,Z2819,Z2819⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4430 u26 26) u90 90),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1521,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1521,Z1521⟩,⟨(R u43 Z2247 43),(R Z6868 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),Z7782,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R Z4644 u126 126),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1731,Z5727,Z1731,Z1731⟩,⟨Z2484,(R Z7032 u70 70),Z2484,Z2484⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z1039,Z5287,Z1039,Z1039⟩,⟨(R u109 Z1918 109),(R Z5840 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2640,(R Z7366 u16 16),Z2640,Z2640⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R (R Z5351 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1980,(R Z5868 u126 126),Z1980,Z1980⟩,⟨(R u49 Z2688 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3876,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1390,Z5505,Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6770 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7599,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z609 76),(R (R (R Z4463 u26 26) u90 90) u126 126),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1591,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1591,Z1591⟩,⟨(R u109 Z2315 109),(R (R Z6916 u64 64) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3115 45),(R Z7811 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z906,(R (R Z5195 u26 26) u90 90),Z906,Z906⟩,⟨Z1784,(R Z5759 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z7136 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5388 u126 126),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2021,(R Z6274 u16 16),Z2021,Z2021⟩,⟨Z2750,Z7420,Z2750,Z2750⟩⟩,⟨⟨(R Z348 u72 72),Z4220,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1435 u26 26),(R (R Z5601 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2210 43),Z6800,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2887,Z7701,Z2887,Z2887⟩⟩,⟨⟨(R u109 Z657 109),Z4534,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1616 87),(R Z5677 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),(R Z6962 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),Z7844,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z5236 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,Z5778,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z7261,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5438 u26 26) u90 90),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u8 Z2053 8),Z6605,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2785 u126 126),Z7475,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4312,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1497,(R (R Z5618 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u107 Z2232 107),Z6844,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,Z7761,Z2958,Z2958⟩⟩,⟨⟨(R Z746 u16 16),Z4601,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1664,Z5709,Z1664,Z1664⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7016 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3261⟩,⟨⟨(R u88 Z1020 88),Z5257,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1882,(R Z5804 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R Z7328 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3559⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3843,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1299,Z5473,Z1299,Z1299⟩,⟨(R u8 Z2069 8),(R Z6717 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2823 87),Z7535,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4438 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5634 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2270 107),Z6872,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),Z7787,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z810 76),Z4680,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1754,Z5737,Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R Z7060 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3322⟩,⟨⟨(R Z1065 u23 23),(R Z5307 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),(R Z5845 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2648,(R Z7371 u16 16),Z2648,Z2648⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5364,Z1114,Z1114⟩,⟨Z1990,Z6006,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z7398,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3882,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1401,(R (R Z5589 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z7604 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z614 76),Z4492,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1602,Z5655,Z1602,Z1602⟩,⟨(R u109 Z2320 109),(R (R Z6926 u16 16) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R Z7817 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5205 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1818 107),(R Z5765 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z7146,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5403,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2028,(R (R Z6289 u16 16) u64 64),Z2028,Z2028⟩,⟨Z2757,Z7448,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z366 8),Z4240,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u76 Z1456 76),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2216 43),Z6808,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2921 113),(R Z7722 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4560,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1625,(R Z5690 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z6968 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),(R Z7851 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z989,(R (R Z5241 u26 26) u90 90),Z989,Z989⟩,⟨Z1864,(R Z5784 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R Z7286 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1240 88),(R (R Z5442 u26 26) u90 90),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2057,(R Z6671 u64 64),Z2057,Z2057⟩,⟨Z2792,Z7480,Z2792,Z2792⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4356,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1510,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2238 107),Z6850,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7768 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z750,(R Z4612 u124 124),Z750,Z750⟩,⟨(R u88 Z1669 88),Z5713,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7023 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3299⟩,⟨⟨(R u88 Z1027 88),Z5269,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1887,(R Z5816 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R Z7356 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3858,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1305 u90 90),(R Z5478 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,(R Z6725 u70 70),Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R Z7545 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4448 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u78 Z1559 78),(R (R Z5638 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6877 u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3045 107),Z7791,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z822 76),Z4692,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1769,Z5742,Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z7066 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R u87 Z1071 87),Z5317,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,(R Z5851 u124 124),Z1950,Z1950⟩,⟨Z2652,(R Z7375 u16 16),Z2652,Z2652⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z1083 87),(R (R Z5344 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1962,Z5859,Z1962,Z1962⟩,⟨(R Z2676 u124 124),(R Z7383 u16 16),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1365,Z5483,Z1365,Z1365⟩,⟨Z2089,Z6738,Z2089,Z2089⟩,⟨Z2841,(R Z7556 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4454 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1576,(R (R Z5643 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u45 Z2308 45),(R Z6888 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3075 u64 64),Z7797,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4712 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z5749,Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z7081 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5378,Z1128,Z1128⟩,⟨(R Z1995 u70 70),(R (R Z6100 u64 64) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2720 113),Z7406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4192,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,(R (R Z5594 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2178,Z6788,Z2178,Z2178⟩,⟨Z2880,(R Z7617 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u45 Z631 45),(R Z4502 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1609 87),Z5664,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2325 109),(R Z6940 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3153 u126 126),(R Z7826 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z957 u23 23),Z5214,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1833,Z5770,Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z7160,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5431 u26 26) u90 90),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2046,(R Z6398 u64 64),Z2046,Z2046⟩,⟨Z2772,Z7458,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),Z4268,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R (R Z5610 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u43 Z2224 43),Z6833,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),Z7746,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4580 u124 124),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5701,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7003 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3239⟩,⟨⟨Z998,(R (R Z5246 u26 26) u90 90),Z998,Z998⟩,⟨Z1874,Z5789,Z1874,Z1874⟩,⟨Z2574,(R Z7301 u16 16),Z2574,Z2574⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),(R Z5452 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2062 8),(R Z6697 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2813 u23 23),(R Z7488 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4424 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1517,(R (R Z5627 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u43 Z2243 43),Z6858,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7778,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5721,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,(R Z7029 u70 70),Z2481,Z2481⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u88 Z1032 88),Z5276,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u45 Z1898 45),(R Z5830 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z7362 u16 16),Z2628,Z2628⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z5348 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1970,(R Z5864 u126 126),Z1970,Z1970⟩,⟨(R Z2680 u124 124),(R (R Z7387 u16 16) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,Z5495,Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R Z6747 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2861 u64 64),(R Z7563 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z606 76),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1584,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R Z6897 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z7804,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z883,(R Z4728 u124 124),Z883,Z883⟩,⟨Z1780,Z5755,Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R Z7106 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1136 88),Z5382,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2017,(R Z6262 u16 16),Z2017,Z2017⟩,⟨Z2746,Z7417,Z2746,Z2746⟩⟩,⟨⟨Z344,Z4208,Z344,Z344⟩,⟨Z1420,(R (R Z5598 u26 26) u90 90),Z1420,Z1420⟩,⟨Z2203,Z6796,Z2203,Z2203⟩,⟨(R u88 Z2884 88),(R Z7626 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4520,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1613 87),(R Z5670 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2330 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),(R Z7839 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),(R Z5220 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1853,Z5775,Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z7172 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u87 Z1200 87),(R (R Z5435 u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2050,Z6586,Z2050,Z2050⟩,⟨(R Z2782 u126 126),Z7468,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,Z4300,Z459,Z459⟩,⟨Z1489,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2228 107),Z6841,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2949,Z7757,Z2949,Z2949⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4589,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u88 Z1659 88),(R Z5706 u124 124),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7008 u64 64) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3246⟩,⟨⟨Z1005,Z5252,Z1005,Z1005⟩,⟨Z1878,Z5801,Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨Z1292,Z5457,Z1292,Z1292⟩,⟨Z2066,(R Z6710 u64 64),Z2066,Z2066⟩,⟨(R u87 Z2820 87),(R Z7530 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4432 u26 26) u90 90),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1523,(R (R Z5631 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u43 Z2248 43),Z6869,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),Z7783,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z806 78),Z4648,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1742,Z5733,Z1742,Z1742⟩,⟨Z2485,(R (R Z7033 u64 64) u70 70),Z2485,Z2485⟩,Z3317⟩,⟨⟨Z1042,Z5293,Z1042,Z1042⟩,⟨(R u109 Z1924 109),(R Z5841 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2645,(R Z7367 u16 16),Z2645,Z2645⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5352,Z1105,Z1105⟩,⟨Z1981,(R (R Z5869 u124 124) u126 126),Z1981,Z1981⟩,⟨(R u49 Z2693 49),(R Z7393 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3878,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1393,(R Z5507 u124 124),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7600,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z610 76),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1599,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1599,Z1599⟩,⟨(R u109 Z2316 109),(R (R Z6917 u16 16) u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),Z7813,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z907 u26 26),Z5198,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1789 43),Z5762,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z7139,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5389,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2022,(R Z6285 u16 16),Z2022,Z2022⟩,⟨Z2754,(R Z7422 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),Z4224,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1437 u12 12) u26 26),(R (R Z5602 u26 26) u90 90),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,(R Z7704 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z659 109),Z4540,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,(R Z5678 u126 126),Z1617,Z1617⟩,⟨(R u45 Z2335 45),(R Z6965 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3184 u64 64),(R Z7845 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z5237 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1860,(R Z5780 u124 124),Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z7264 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z5439 u26 26) u90 90),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2054,(R Z6628 u64 64),Z2054,Z2054⟩,⟨(R Z2786 u126 126),Z7476,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z4318 u26 26) u90 90),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1500,(R (R Z5619 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u107 Z2233 107),Z6845,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R Z7762 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R Z747 u16 16),Z4603,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 Z1665 88),Z5710,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨Z2435,(R Z7018 u70 70),Z2435,Z2435⟩,Z3262⟩,⟨⟨(R u88 Z1021 88),Z5258,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1884,(R Z5805 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3847,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1301 u90 90),Z5474,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,(R Z6721 u70 70),Z2076,Z2076⟩,⟨Z2827,(R Z7538 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4440 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6873 u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3041 107),Z7788,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R Z4682 u124 124),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1755,Z5738,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z7062 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3323⟩,⟨⟨Z1067,(R (R Z5310 u124 124) u126 126),Z1067,Z1067⟩,⟨Z1939,Z5846,Z1939,Z1939⟩,⟨Z2649,(R Z7372 u16 16),Z2649,Z2649⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5368,Z1115,Z1115⟩,⟨(R Z1991 u70 70),Z6008,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2713 113),Z7401,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1407,(R (R Z5590 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2155,Z6783,Z2155,Z2155⟩,⟨(R u88 Z2873 88),Z7606,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z615 76),Z4496,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1604,Z5657,Z1604,Z1604⟩,⟨(R u109 Z2321 109),(R (R Z6928 u16 16) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7818,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5209 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1819 107),(R Z5766 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z7151 u64 64),Z2522,Z2522⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5404,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2032,(R (R Z6292 u16 16) u64 64),Z2032,Z2032⟩,⟨Z2759,(R Z7452 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4244 u124 124),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z5606 u26 26) u90 90) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2218 43),Z6812,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2924 113),Z7723,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z698 78),Z4568,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1626,(R Z5691 u126 126),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6970 u64 64) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3235 u64 64),(R Z7852 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z991,(R (R Z5242 u26 26) u90 90),Z991,Z991⟩,⟨Z1866,Z5785,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z7289 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1242 88),Z5443,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u8 Z2058 8),(R Z6672 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2795,Z7481,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z503 78),(R Z4360 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1513,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2239 107),Z6851,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7770,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z755,(R Z4616 u126 126),Z755,Z755⟩,⟨(R u88 Z1671 88),(R Z5714 u124 124),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7024 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3300⟩,⟨⟨(R u88 Z1028 88),Z5271,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1888,Z5818,Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z7357 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3859,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1306,(R Z5479 u126 126),Z1306,Z1306⟩,⟨Z2081,(R Z6727 u70 70),Z2081,Z2081⟩,⟨(R u87 Z2832 87),(R Z7551 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4449 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5639 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2299 45),(R Z6880 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z7792,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R u87 Z1072 87),(R (R Z5340 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,(R Z5852 u126 126),Z1955,Z1955⟩,⟨Z2664,(R (R Z7376 u16 16) u64 64),Z2664,Z2664⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R (R Z5345 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1964,(R (R Z5860 u124 124) u126 126),Z1964,Z1964⟩,⟨Z2677,(R Z7384 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,Z5484,Z1371,Z1371⟩,⟨Z2092,Z6739,Z2092,Z2092⟩,⟨Z2843,Z7557,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4456 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1578,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z6892 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3077 u64 64),Z7799,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4716 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z5751 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2511 113),Z7089,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1130,(R Z5379 u124 124),Z1130,Z1130⟩,⟨Z1996,(R Z6166 u64 64),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7408,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z341,(R (R Z4202 u26 26) u90 90),Z341,Z341⟩,⟨Z1412,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1412,Z1412⟩,⟨Z2197,Z6790,Z2197,Z2197⟩,⟨(R u88 Z2881 88),Z7618,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4503 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1610,Z5665,Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R Z6941 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3165,(R Z7829 u64 64),Z3165,Z3165⟩⟩,⟨⟨(R Z958 u23 23),Z5215,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1837,(R Z5771 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z7162 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1189 87),(R (R Z5432 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2047,(R Z6448 u64 64),Z2047,Z2047⟩,⟨Z2776,(R Z7460 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),Z4280,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1474,(R (R Z5611 u26 26) u90 90),Z1474,Z1474⟩,⟨(R u43 Z2225 43),(R Z6838 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,(R Z7747 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z720 78),(R Z4584 u126 126),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u88 Z1653 88),(R Z5703 u126 126),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7004 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3241⟩,⟨⟨Z999,Z5247,Z999,Z999⟩,⟨Z1875,Z5792,Z1875,Z1875⟩,⟨Z2575,(R Z7303 u16 16),Z2575,Z2575⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1276 u26 26),Z5454,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2063,(R Z6698 u64 64),Z2063,Z2063⟩,⟨Z2816,Z7496,Z2816,Z2816⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4426 u26 26) u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1518,(R (R Z5628 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R Z6862 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,Z7780,Z2999,Z2999⟩⟩,⟨⟨Z774,Z4636,Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5724,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,(R (R Z7030 u64 64) u70 70),Z2482,Z2482⟩,(R Z3314 u126 126)⟩,⟨⟨(R u88 Z1033 88),Z5281,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u45 Z1899 45),Z5831,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2633,(R Z7364 u16 16),Z2633,Z2633⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1102,Z1102⟩,⟨Z1972,(R (R Z5866 u124 124) u126 126),Z1972,Z1972⟩,⟨Z2681,(R Z7388 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,Z5499,Z1388,Z1388⟩,⟨(R Z2100 u72 72),Z6754,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7584,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4461 u26 26) u90 90) u126 126),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1585,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2313 109),(R Z6898 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3111 45),(R Z7807 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4730 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1781,Z5757,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z7127 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z5384,Z1139,Z1139⟩,⟨Z2018,(R Z6270 u16 16),Z2018,Z2018⟩,⟨Z2748,Z7418,Z2748,Z2748⟩⟩,⟨⟨(R u87 Z345 87),Z4213,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1422,(R (R Z5599 u26 26) u90 90),Z1422,Z1422⟩,⟨Z2204,Z6797,Z2204,Z2204⟩,⟨(R u88 Z2885 88),(R Z7629 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4524,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1614,Z5671,Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R Z6953 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3180 u64 64),(R Z7841 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z5221,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1856,(R Z5776 u124 124),Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R Z7182 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5436 u26 26) u90 90),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2051,Z6588,Z2051,Z2051⟩,⟨Z2783,(R Z7473 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z4304 u124 124),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1490,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2229 107),Z6842,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,(R Z7758 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨(R u88 Z1660 88),(R Z5707 u126 126),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7010 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3258⟩,⟨⟨Z1009,Z5254,Z1009,Z1009⟩,⟨Z1879,Z5802,Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z7323 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨Z1293,Z5460,Z1293,Z1293⟩,⟨(R u8 Z2067 8),(R Z6712 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,Z7533,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4434 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1528,(R (R Z5632 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u43 Z2250 43),Z6870,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),Z7784,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z807 78),Z4654,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1748,(R Z5735 u124 124),Z1748,Z1748⟩,⟨(R u49 Z2490 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨(R Z1063 u23 23),(R Z5301 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1925 109),Z5843,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2646,(R (R Z7369 u16 16) u64 64),Z2646,Z2646⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,Z5358,Z1112,Z1112⟩,⟨Z1983,(R Z5871 u126 126),Z1983,Z1983⟩,⟨(R u49 Z2694 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3880,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1398,(R (R Z5587 u26 26) u90 90),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6778 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,Z7601,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4466 u26 26) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u87 Z1600 87),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2317 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),(R Z7814 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z908 u26 26),Z5199,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1807,Z5763,Z1807,Z1807⟩,⟨(R u113 Z2519 113),Z7141,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5390,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2023,(R Z6286 u16 16),Z2023,Z2023⟩,⟨Z2755,Z7435,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z357 8),Z4232,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u76 Z1445 76),(R (R Z5603 u26 26) u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2213 43),Z6803,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2895 49),Z7708,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4544 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1618 87),Z5682,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),(R Z6966 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z7848 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z982,(R (R Z5238 u26 26) u90 90),Z982,Z982⟩,⟨Z1862,(R Z5781 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z7271 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2055,(R Z6669 u64 64),Z2055,Z2055⟩,⟨Z2787,(R Z7478 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4320 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1503,(R (R Z5620 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z6846,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),(R Z7765 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1666 88),Z5711,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R Z2456 u64 64),(R (R Z7021 u64 64) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3263⟩,⟨⟨(R u88 Z1022 88),Z5267,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1885,(R Z5812 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z7347 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3848,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1302 u90 90),Z5475,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2077,(R Z6722 u70 70),Z2077,Z2077⟩,⟨(R u87 Z2828 87),Z7540,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4442 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1548 78),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2273 107),Z6874,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),Z7789,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R Z4684 u124 124),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1756,Z5739,Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z7063 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3325⟩,⟨⟨(R Z1068 u23 23),(R Z5312 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1943,Z5849,Z1943,Z1943⟩,⟨Z2650,(R Z7373 u16 16),Z2650,Z2650⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1122 88),Z5372,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1992 u70 70),(R Z6026 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2714 113),Z7402,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3884,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1408,(R (R Z5591 u26 26) u90 90),Z1408,Z1408⟩,⟨Z2175,Z6784,Z2175,Z2175⟩,⟨Z2874,Z7608,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z616 76),Z4498,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1605,Z5658,Z1605,Z1605⟩,⟨(R u109 Z2322 109),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),Z7819,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z932,Z5210,Z932,Z932⟩,⟨(R u107 Z1827 107),Z5767,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z7157 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5406 u126 126),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2041,Z6326,Z2041,Z2041⟩,⟨Z2763,Z7455,Z2763,Z2763⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4246 u126 126),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1466,(R (R Z5607 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u43 Z2221 43),Z6813,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),Z7735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z703 78),Z4572,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5693,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z992,(R (R Z5243 u26 26) u90 90),Z992,Z992⟩,⟨Z1867,(R (R Z5786 u124 124) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z7294 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1245 88),Z5445,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u8 Z2059 8),Z6674,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2808,(R Z7482 u64 64),Z2808,Z2808⟩⟩,⟨⟨Z512,(R Z4364 u126 126),Z512,Z512⟩,⟨Z1514,(R (R Z5624 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2240 107),Z6852,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7772,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z756,Z4618,Z756,Z756⟩,⟨Z1674,(R Z5715 u126 126),Z1674,Z1674⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7025 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3310⟩,⟨⟨Z1029,Z5272,Z1029,Z1029⟩,⟨Z1889,Z5819,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z7358 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3860,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨Z2083,(R (R Z6730 u64 64) u70 70),Z2083,Z2083⟩,⟨(R u87 Z2833 87),Z7552,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4450 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1572,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z6883 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,(R Z7793 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5744 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z7073,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩,⟨⟨Z1076,(R (R Z5341 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1956,Z5853,Z1956,Z1956⟩,⟨Z2666,(R Z7377 u16 16),Z2666,Z2666⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29429 ok29429)
