import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33152 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391773) (lf 7674647256766074994708) (lf 155653)) (node (lf 86441664369572064459407374) (lf 927843788759089210) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638441930803) (lf 15033958428) (lf 34638441930803) (lf 34638441930803)) (node (lf 104576584825608356753915930) (lf 1008919578711539770) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325703) (lf 3375437) (lf 747687701855387684) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 810727101253779472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 1144024267118673950) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1044957718224109576) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 105564056190992) (lf 801734196321468458) (lf 96217938911371)) (node (lf 59926403915789) (lf 1144030863249014800) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1008905284120641580) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 747672308692598792) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 927848736225869854) (lf 8781713156148537688168) (lf 99516071190661)) (node (lf 3288719377) (lf 139650862874648) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610181) (lf 1144030865262280750) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027413064843444) (lf 8707628891700623392780) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 1597587) (lf 3211559) (lf 747687708834709540) (lf 1597587)) (node (lf 123708011454609) (lf 15033958563) (lf 123708011454609) (lf 123708011454609)) (node (lf 1107986125593821334) (lf 16644833308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 123158994092108) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399556) (lf 3539285) (lf 7674638258362913259556) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 6420241635954756255760) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 7822194198753371848744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 129757338665068) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 878296495538143256) (lf 8707664940288851722288) (lf 44531361898505)) (node (lf 11611185293) (lf 6715326495137909162008) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 1144016571476688940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 1062924286098341896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893319) (lf 918841537910636588) (lf 10268893319) (lf 10268893319)) (node (lf 797232803100295312) (lf 774706000279355420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 729171) (lf 123158188687412) (lf 729171) (lf 729171)) (node (lf 1121531563521933528) (lf 1098955282677432332) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 93469226237994) (lf 10000375941)) (node (lf 55528894308389) (lf 954875284275494988) (lf 55528894308389) (lf 55528894308389)) (node (lf 16845856947) (lf 1116987276191432734) (lf 16845856947) (lf 16845856947)) (node (lf 123709890896033) (lf 1144026468960534600) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 1098968476816965668) (lf 7453250302387237781643)) (node (lf 792726454291169416) (lf 1116991673298485264) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595131529) (lf 1116992774420742184) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1004399485335765034) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114909770817679) (lf 139651064201240) (lf 9002947953457562779696) (lf 114909770817679)) (node (lf 34637770743847) (lf 864785696656031768) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092016033906830) (lf 1008922876306948140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449747505) (lf 6493920523659648335884) (lf 7449747505) (lf 7449747505))) (node (node (lf 10330573028832560971784) (lf 918841538044854318) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 133602945179827) (lf 837764092583575580) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023635) (lf 139653010587700) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 78069486780430) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208351879) (lf 3162431) (lf 134151156957240) (lf 11208351879)) (node (lf 1368103) (lf 16644833347) (lf 1368103) (lf 1368103)) (node (lf 1432179320012849198) (lf 1116992773749653534) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1990885) (lf 136354475901004) (lf 1990885) (lf 1990885))) (node (node (lf 918828891447050372) (lf 3416479) (lf 936839987327336486) (lf 918828891447050372)) (node (lf 129205167055019) (lf 136352327925776) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893197963) (lf 136354475606056) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 6051162634893771505672) (lf 7449960491) (lf 7449960491))) (node (node (lf 82814444134824463330082835) (lf 116561319460892) (lf 9003083062545895768114) (lf 82814444134824463330082835)) (node (lf 131403519221927) (lf 7527091320773662916632) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573265) (lf 1116994973846683694) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 6125057699778824273932) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 136351522775092) (lf 10671579275) (lf 10671579275)) (node (lf 64325255864357) (lf 136351521865756) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368537) (lf 1008922876978036790) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 9002749779680795328532) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 936830091722686484) (lf 1138821)) (node (lf 999887088878043278) (lf 123157785894970) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 34638307680295) (lf 123158724673564) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056413) (lf 1117009268303364154) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325701) (lf 3490125) (lf 8781397866791225835556) (lf 92919001325701)) (node (lf 31338833174565) (lf 123154966216720) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 7822347315643144585246) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 1004396184787566604) (lf 7315693605) (lf 7315693605))) (node (node (lf 113811198828687) (lf 954852740864573456) (lf 1062942977796014122) (lf 113811198828687)) (node (lf 97318390292621) (lf 711652306021744664) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 864791195556429868) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233580) (lf 765686707202113544) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 810731505810817156) (lf 123158389833758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3288670225) (lf 1144024266716020760) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 7527091336166825705524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 792710503989641228) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 3375401) (lf 90170691354660) (lf 2483101701)) (node (lf 1008911880453079184) (lf 16644571203) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 31339772813337) (lf 6715371534432717832222) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241755165) (lf 123159128309838) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885804043) (lf 3473751) (lf 801730897383931940) (lf 2885804043)) (node (lf 57727649128457) (lf 7379472327789397770256) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 6641611585233067819048) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1004399484933111844) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389073414974177288) (lf 837759151089598488) (lf 882802288551723056) (lf 10035389073414974177288)) (node (lf 8707655931444491223180) (lf 1008893188150378520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 1008916279237083180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1076488969238724782) (lf 8781532959386884407304) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 10671546503) (lf 10671546503)) (node (lf 32439284441139) (lf 123155905757212) (lf 32439284441139) (lf 32439284441139)) (node (lf 680007) (lf 1144024268595068980) (lf 680007) (lf 680007)) (node (lf 1007675) (lf 8707908114877520871436) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 96767761170480) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 954876381639639118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953542837) (lf 7822203200455068467230) (lf 12953542837) (lf 12953542837)) (node (lf 1013431976714764448) (lf 1008922878185996360) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 24740957921293) (lf 3375473) (lf 9002947946860493013028) (lf 24740957921293)) (node (lf 1044931881915941000) (lf 1116992772810129424) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7969930299079227113608) (lf 1144016571208253480) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 122607358115888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114908697043081) (lf 107213926793244) (lf 8781713125362212110384) (lf 114908697043081)) (node (lf 61027123585067) (lf 1116987275788779544) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523155985) (lf 139653010522156) (lf 44535523155985) (lf 44535523155985)) (node (lf 893009) (lf 8707529812508821061644) (lf 893009) (lf 893009))) (node (node (lf 88520954912905) (lf 123158389964846) (lf 88520954912905) (lf 88520954912905)) (node (lf 8929061901273753084066) (lf 954857684640038940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1826967) (lf 918839889314283574) (lf 1826967) (lf 1826967)) (node (lf 1148555360443678942) (lf 87970862792724) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1122313) (lf 3178821) (lf 134151156957246) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 17047486659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 1008908581716049950) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1117009269645541454) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3539325) (lf 1044926379994890278) (lf 43432789811215)) (node (lf 8633913990596238000266) (lf 1008916277358034960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551710789) (lf 6862972516317008347180) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 8707493781512778776584) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 17047248924) (lf 1062957271447273528) (lf 12013756563)) (node (lf 131403384971407) (lf 1144014371111223320) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085524113) (lf 136352328171566) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852564533) (lf 738667308461096972) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402512576650) (lf 878304194132918326) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11363716797751741530132) (lf 123157516566556) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711885001) (lf 139653010604086) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 765693304271880212) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1062930883168157716) (lf 1138823)) (node (lf 106113677910169) (lf 109964049014856) (lf 106113677910169) (lf 106113677910169)) (node (lf 93696104730989123407855638) (lf 136353132675100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 139654621249594) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3440975) (lf 765702100767555620) (lf 110511187435657)) (node (lf 26940786663433) (lf 6715326490739862650896) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 1117009266424315934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 122605076463630) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600842271574581174410) (lf 136350381768720) (lf 8707908131370195288106) (lf 7600842271574581174410)) (node (lf 130303739125925) (lf 837753097467166744) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1116992774689177644) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 7674638242969750470664) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954862087049461892) (lf 837761900606865448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97318524526737) (lf 1117005967486730264) (lf 97318524526737) (lf 97318524526737)) (node (lf 134705007206597) (lf 864793395116589108) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 8707655913298387664908) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 1062939682751217700) (lf 4630618117)) (node (lf 352291) (lf 17047249088) (lf 352291) (lf 352291)) (node (lf 1405154423445192728) (lf 1144006674932367390) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832804045) (lf 136353670496340) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403029131) (lf 3473755) (lf 8560090981101837107236) (lf 10403029131)) (node (lf 128104447402149) (lf 1116987275251908624) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 7822203205952626606120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 122606552858660) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 918823944382414872) (lf 1071953475719856176) (lf 79724190736521)) (node (lf 26941189349391) (lf 6420223625954293252120) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 7822338316140471222316) (lf 131405666967695) (lf 131405666967695)) (node (lf 909421) (lf 9002947931467330224136) (lf 909421) (lf 909421))) (node (node (lf 1253401) (lf 810743601377476654) (lf 1253401) (lf 1253401)) (node (lf 32439284424723) (lf 783718697226534940) (lf 32439284424723) (lf 32439284424723)) (node (lf 974871) (lf 1144026467618357300) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 6125057700878335901710) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 97867272798258) (lf 2617319431)) (node (lf 125906229469349) (lf 136353267867726) (lf 125906229469349) (lf 125906229469349)) (node (lf 12886425780) (lf 6862999530218191224862) (lf 12886425780) (lf 12886425780)) (node (lf 876645) (lf 139653010751560) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 792724797640802342) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 7527109330774125920272) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560262142083443753096) (lf 123158188589096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129425608) (lf 116010422566962) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97317584773257) (lf 100066497314844) (lf 1098976173398360114) (lf 97317584773257)) (node (lf 61026049777679) (lf 1008901984243531800) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 1008905284254859310) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 765699906978791436) (lf 7047094321) (lf 7047094321))) (node (node (lf 972865490711134356) (lf 837768497676632116) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1482805) (lf 105564793585692) (lf 1482805) (lf 1482805)) (node (lf 9076798002143725928598) (lf 139650863120438) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227907) (lf 6272631656766815633428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 1062963872007028816) (lf 22541666230281)) (node (lf 127005338443943) (lf 864774701002719248) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 918839887703670814) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 139654621413454) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 878288798419763216) (lf 8781695105466144456742) (lf 96216999387275)) (node (lf 26941055131661) (lf 1008918476381323280) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 7600842279266732589100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8707529810309797806088) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 810737553727979550) (lf 1099008059235991608) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 1116994972370288664) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229187940496) (lf 1144024268192415790) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641320629) (lf 8781388846397831544844) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279072873654468620) (lf 927848737836482614) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 134702322573477) (lf 918836583665713180) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 123158188736570) (lf 1007709) (lf 1007709)) (node (lf 3358995) (lf 792714902036152340) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 8781695095570539806740) (lf 1204363)) (node (lf 123708011454623) (lf 113262583898190) (lf 123708011454623) (lf 123708011454623)) (node (lf 135801968418983) (lf 139651801792540) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 136352865189960) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 6567833613938326896676) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 1144001176434622480) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 139654621020190) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 122606553661476) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 734173610880778264) (lf 801737494453698608) (lf 9346855575561)) (node (lf 11879686309) (lf 136349642620952) (lf 11879686309) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 7600896322462261133356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485263) (lf 7674647250169005228040) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 123158389915688) (lf 3691192343) (lf 3691192343)) (node (lf 106114751766697) (lf 1144030863785885720) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117540287063797563540) (lf 7822257255745224917044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641238745) (lf 8707664920497642422284) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 91270203031590) (lf 9463472261)) (node (lf 1400995) (lf 136352865214536) (lf 1400995) (lf 1400995)) (node (lf 11585104751532957843482) (lf 7379472335485979164702) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 17047683264) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3514795) (lf 90164114685988) (lf 11476787339)) (node (lf 97318121808009) (lf 1116988374763552784) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 1116991674909098024) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1098994318561935396) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417992841) (lf 954870333587488792) (lf 8707746005082144538672) (lf 88520417992841)) (node (lf 61026184060967) (lf 6420241640352802766872) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297862) (lf 7822347323339725979692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944145) (lf 720657313635139596) (lf 7449944145) (lf 7449944145))) (node (node (lf 10330573011789929414664) (lf 878304193596047406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92487031301390908245950482) (lf 123156576927772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777863) (lf 1008922876843819060) (lf 1777863) (lf 1777863)) (node (lf 1007725) (lf 8781388847497343172622) (lf 1007725) (lf 1007725)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10737926200) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 136353670520916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638576148527) (lf 1144013272002232350) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 1144027568740614220) (lf 942183) (lf 942183))) (node (node (lf 112711552868493) (lf 3187075) (lf 801731996895559718) (lf 112711552868493)) (node (lf 90068884532266470469812234) (lf 900825488254631952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 7822338313941447966760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020815994978472) (lf 14965784632) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 6493974569610265067656) (lf 13087801372) (lf 8781695112063214223410) (lf 6493974569610265067656)) (node (lf 97318524510375) (lf 864790094702608408) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085573325) (lf 1008906383766503470) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577896691) (lf 936836692819181580) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612379) (lf 927848737702264884) (lf 2080612379) (lf 2080612379)) (node (lf 29140480991253) (lf 136351119163420) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 1144026467752575030) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 738671706910261268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 1099008062188847212) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 1116976280135467024) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 136352328040478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 17047683296) (lf 1597603) (lf 1597603))) (node (node (lf 113809185431687) (lf 810737552788455440) (lf 7231916403891613597738) (lf 113809185431687)) (node (lf 59926403964941) (lf 1117005966949859344) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 864790096044785708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 6567779555349635563528) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 105564056305694) (lf 8781713136357328388164) (lf 46732801187861)) (node (lf 1450033) (lf 927847086555775000) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1117005968963125294) (lf 1728707) (lf 1728707)) (node (lf 134705544077493) (lf 6567806579146423091212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960965571011592206) (lf 136352529563702) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16443154581) (lf 139650459451420) (lf 16443154581) (lf 16443154581)) (node (lf 679963) (lf 1117002671233499194) (lf 679963) (lf 679963)) (node (lf 3473689) (lf 8781442893991406600212) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 8707664924895688933396) (lf 90119)) (node (lf 88521357582479) (lf 927848738104918074) (lf 88521357582479) (lf 88521357582479)) (node (lf 31339772796967) (lf 16644571164) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 1117005969768431674) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370119) (lf 3391821) (lf 7674593222366639472676) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 837748699420655632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 7822338308443889827870) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1004384090159480844) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 107215269789712) (lf 8707664936990316838954) (lf 113810124955787)) (node (lf 11068532859376786292748) (lf 136354475409424) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 1116991675177533484) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 7674593206973476683784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 954852741804097566) (lf 9003074085033454960744) (lf 117108257235077)) (node (lf 26941055115281) (lf 7600959361861928157208) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995510293) (lf 136354475655214) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 8781415867995595816972) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 765702107344224292) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 15033983168) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 135252212498582) (lf 17047486492) (lf 135252212498582) (lf 135252212498582)) (node (lf 761941) (lf 136353133625420) (lf 761941) (lf 761941))) (node (node (lf 1138699) (lf 3359063) (lf 8560081973902582349860) (lf 1138699)) (node (lf 57727112224777) (lf 6641602564839673528336) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1008900885805629480) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 134151156957279) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398543) (lf 878297595049787416) (lf 8781451916583824146480) (lf 44533509398543)) (node (lf 15906218149) (lf 864778000074522648) (lf 15906218149) (lf 15906218149)) (node (lf 61028197556295) (lf 136352328155180) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 936823494652968968) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282175639) (lf 927836092177694764) (lf 12282175639) (lf 12282175639)) (node (lf 864788446912544912) (lf 819741997224149020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 778329) (lf 136352328220724) (lf 778329) (lf 778329)) (node (lf 136905708339416) (lf 1062926485121646604) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 93469226287146) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 123158994116684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12550758555) (lf 1144008873955655710) (lf 12550758555) (lf 12550758555)) (node (lf 123709622460577) (lf 1008919579651063880) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 3260777) (lf 1062939679261179940) (lf 1155085)) (node (lf 1044931881915957412) (lf 1144013271062708240) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668971721) (lf 1144014372184965160) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 122606955511850) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559503) (lf 89620801110044) (lf 8707908134668730171440) (lf 114910844559503)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 1117009267363840044) (lf 1712209) (lf 1712209)) (node (lf 893033) (lf 6567707499954620760076) (lf 893033) (lf 893033))) (node (node (lf 88520954929301) (lf 927848737299611694) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816619585683) (lf 900814488306286620) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728663) (lf 139654621200436) (lf 1728663) (lf 1728663)) (node (lf 140204511772894) (lf 1062927584633225230) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 13355835527) (lf 3211583) (lf 114359947362366) (lf 13355835527)) (node (lf 30239724216359) (lf 16644833475) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953460897) (lf 1144014371513876510) (lf 12953460897) (lf 12953460897)) (node (lf 1876163) (lf 139653010784332) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401540) (lf 3441021) (lf 1044926379994841126) (lf 918828891648401540)) (node (lf 6862972516324592599178) (lf 139650862809104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 139653010489384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255266859) (lf 6493884492663606050824) (lf 8255266859) (lf 8255266859))) (node (node (lf 10134659219) (lf 15033720860) (lf 129749620342840) (lf 10134659219)) (node (lf 131403519221903) (lf 7822239225953552613400) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 927847088032170030) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 6272631652368769122316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550660251) (lf 136352529547316) (lf 12550660251) (lf 12550660251)) (node (lf 64325255864341) (lf 139650056749084) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 1117009268034928694) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 6494001592850987663380) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1062930883168108564) (lf 1204357)) (node (lf 999887088878010510) (lf 123158390063162) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 65424633258023) (lf 136352864206876) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 1144030866067587130) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3539277) (lf 6494019616045590200356) (lf 110511187370117)) (node (lf 22542605918217) (lf 136349105750032) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 1117005967889383454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 1004392886386851854) (lf 7852564549) (lf 7852564549))) (node (node (lf 6420178585566483398790) (lf 954870333050617872) (lf 1098971775351849002) (lf 6420178585566483398790)) (node (lf 130304007577771) (lf 774702701744455704) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 7379517379178834346028) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 7231889363602151653384) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954846693886673028) (lf 136352529367070) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11215841098488869093392) (lf 7822338305145354944536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 1008906384169156660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 792710504392294412) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 3506473) (lf 90170691403812) (lf 4630585349)) (node (lf 1008911880453030032) (lf 16644595904) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 31339772715033) (lf 864783498035396638) (lf 31339772715033) (lf 31339772715033)) (node (lf 761885) (lf 136353267843150) (lf 761885) (lf 761885))) (node (node (lf 5033287691) (lf 3359067) (lf 801730897786585124) (lf 5033287691)) (node (lf 57728185999369) (lf 7527046280379342618640) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 6715398561528040243240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 950357388916310052) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750796) (lf 878304192119652376) (lf 936845484885475376) (lf 10035389090457605750796)) (node (lf 1433647) (lf 1116979579207270424) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 1117002670293975084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696787118) (lf 8560226073697495678984) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12282224791) (lf 123156846370860) (lf 12282224791) (lf 12282224791)) (node (lf 30240126951443) (lf 136350045290524) (lf 30240126951443) (lf 30240126951443)) (node (lf 778311) (lf 7822338320538517733428) (lf 778311) (lf 778311)) (node (lf 17114816755) (lf 8781713105571002810380) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 1044931881311469616) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 954876383787122766) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953542829) (lf 1008901984646184990) (lf 12953542829) (lf 12953542829)) (node (lf 1013431976714698912) (lf 1117009269242888264) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42333143965709) (lf 3441009) (lf 8781695104366632828964) (lf 42333143965709)) (node (lf 1400875) (lf 1144014370574352400) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 918839888374759464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 1062946276331118640) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97317584773261) (lf 107214061027356) (lf 9003074054247129382960) (lf 97317584773261)) (node (lf 61026049810447) (lf 1144008873553002520) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465225) (lf 139654621134892) (lf 5436465225) (lf 5436465225)) (node (lf 892977) (lf 8781316788803793485836) (lf 892977) (lf 892977))) (node (node (lf 119307817394325) (lf 136352529498158) (lf 119307817394325) (lf 119307817394325)) (node (lf 8929043885775664726162) (lf 123156845395996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023623) (lf 954868686333313078) (lf 2023623) (lf 2023623)) (node (lf 3187075) (lf 87970862841876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 936856485370658884) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 17047683267) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 1116994972772941854) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1144030867409764430) (lf 1892547) (lf 1892547))) (node (node (lf 43433863553039) (lf 3383707) (lf 1062940778772807718) (lf 43433863553039)) (node (lf 8633913991695749628042) (lf 1117002668414926864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 864786797509853228) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 8781280757807751200776) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 1062977062656868408) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 864793393237540888) (lf 131403384938639) (lf 131403384938639)) (node (lf 941365585509941392) (lf 139650863054894) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 738667308863750156) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279038238836817932) (lf 105565331415094) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12148170917) (lf 136351656099868) (lf 12148170917) (lf 12148170917)) (node (lf 14564270233) (lf 900825491073204282) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 8707628896098669903892) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1098959680723992596) (lf 1204359)) (node (lf 123705863954585) (lf 109964250579016) (lf 123705863954585) (lf 123705863954585)) (node (lf 93696104703966975552176150) (lf 139651667558428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 918844288031883336) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3457359) (lf 8707628904894762926116) (lf 110512261177481)) (node (lf 57727649128487) (lf 864777999537651728) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 1144030864188538910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1071979316391034894) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600842271574581174406) (lf 136352529252368) (lf 9003056036550084984874) (lf 7600842271574581174406)) (node (lf 11611234445) (lf 105563317043224) (lf 11611234445) (lf 11611234445)) (node (lf 130305886822541) (lf 1144014372453400620) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8560081958509419560968) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 107215269986344) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106114751783081) (lf 1144027565250953240) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 7379535397975390371892) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783927) (lf 9002803818478277361676) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 1098968479770247204) (lf 2483200005)) (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 6420241643651337650206) (lf 1531963) (lf 1531963)) (node (lf 123160135106764) (lf 139652205379668) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 11476770955) (lf 3490139) (lf 8707664933691781955620) (lf 11476770955)) (node (lf 97318121824393) (lf 1144008873016131600) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 1008901985317273640) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1004417077119418404) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417992845) (lf 918841536568459288) (lf 1098975073886732336) (lf 88520417992845)) (node (lf 61026184060971) (lf 864783497632743448) (lf 61026184060971) (lf 61026184060971)) (node (lf 113813078204559) (lf 1008918478260371500) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976913) (lf 8781695088973470040072) (lf 7449976913) (lf 7449976913))) (node (node (lf 31337759285257) (lf 878300895061114926) (lf 31337759285257) (lf 31337759285257)) (node (lf 63225878470707) (lf 810740295393411100) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038938879508502) (lf 1008919578308886580) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 6272631653468280750094) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 936846589766008882) (lf 2617368583)) (node (lf 125905692565637) (lf 139651802751054) (lf 125905692565637) (lf 125905692565637)) (node (lf 12886425772) (lf 7527082316872943042590) (lf 12886425772) (lf 12886425772)) (node (lf 942181) (lf 139654621364296) (lf 942181) (lf 942181))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 7674638259462424887334) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 1008908580776525840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 136352328122408) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 1062972119552196658) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114909770817673) (lf 102265520603164) (lf 1062947375842574386) (lf 114909770817673)) (node (lf 61027123585039) (lf 1116988375300423704) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388905489) (lf 1116991675311751214) (lf 44535388905489) (lf 44535388905489)) (node (lf 663601) (lf 792721504743063564) (lf 663601) (lf 663601))) (node (node (lf 972861642219094152) (lf 878304193998700596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638579237) (lf 927837185984806940) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 1117002670965063734) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 6493992585651732906004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 1071971071261786192) (lf 40133852274697)) (node (lf 100616656707719) (lf 7379382255796850196496) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 927847086958428190) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 136354475966548) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 774708755769425936) (lf 6567833617236861780010) (lf 113809185431691)) (node (lf 59926672416811) (lf 1117004867438215184) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 1008901985585709100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 792721504474628104) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 819744752982736926) (lf 1071986461069115454) (lf 46731190542357)) (node (lf 1071953480082866318) (lf 1144016570134511640) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 696403) (lf 7822338317239982850094) (lf 696403) (lf 696403)) (node (lf 136905641205973) (lf 9002749775282748817420) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164980977407000588) (lf 954863187500105782) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134702322573461) (lf 954865381221548060) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 136352328269882) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 792714902438805524) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 9003056024455457079316) (lf 1335435)) (node (lf 106113677861009) (lf 113262785462350) (lf 106113677861009) (lf 106113677861009)) (node (lf 100617260679318) (lf 123159530078236) (lf 100617260679318) (lf 100617260679318)) (node (lf 2056347) (lf 139651400073288) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 3424597) (lf 792723698129174564) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 864783497095872528) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 6420241649148895789096) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 122607493185586) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854093) (lf 878288798956634136) (lf 801737494856351792) (lf 26939175854093)) (node (lf 97318390243469) (lf 139648177504280) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 7822257251347178405932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 9002812823478508863496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 900814494413422636) (lf 3691241495) (lf 3691241495)) (node (lf 97318390276241) (lf 136354475474968) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002018649834406036) (lf 1008908583192444980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 9002812825677532119052) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 1044926383753330726) (lf 10000343173)) (node (lf 1466531) (lf 139651400097864) (lf 1466531) (lf 1466531)) (node (lf 11585104749883086422042) (lf 7527046288075924013086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827023) (lf 7600977402648716738632) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3162467) (lf 936838887815708708) (lf 13624270987)) (node (lf 128104984289445) (lf 1144009972527775760) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 1144013272673321000) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1099000915631702052) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015049) (lf 123156242300952) (lf 8560226095687728234544) (lf 97316511015049)) (node (lf 34637904994319) (lf 6641602569237720039448) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 1008919577772015660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944113) (lf 6051198665889813790732) (lf 7449944113) (lf 7449944113))) (node (node (lf 10330573028832560988180) (lf 105564794544174) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 92487031319405306755432466) (lf 139649251344412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023641) (lf 1117009267900710964) (lf 2023641) (lf 2023641)) (node (lf 958573) (lf 6494001589552452780046) (lf 958573) (lf 958573)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 114359947362360) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 139652205404244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 7527091324072197799966) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 1008922878454431820) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774698310208405636) (lf 3219847) (lf 801731997298212902) (lf 774698310208405636)) (node (lf 90068884532267569981440010) (lf 918839886764146704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893214411) (lf 1117004869048827944) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 129757338239032) (lf 1925227) (lf 1925227))) (node (node (lf 7674566190327676371080) (lf 112161125400604) (lf 9003056040948131495986) (lf 7674566190327676371080)) (node (lf 97318524510351) (lf 1008905282778464280) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 1116992774823395374) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846332147) (lf 1062937482385784844) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 954862087988478004) (lf 3959660571) (lf 3959660571)) (node (lf 64324987412517) (lf 139649654046748) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272277) (lf 7822347328837284118582) (lf 15101272277) (lf 15101272277)) (node (lf 3424519) (lf 7674584206371291693076) (lf 3424519) (lf 3424519)))) (node (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 6272640672762163413028) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 1143997877899690000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 139650862923806) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 74772361183240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 819744752043212816) (lf 8707655929791062081578) (lf 96217938927759)) (node (lf 26941055082509) (lf 1144027564714082320) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 7379508371979579588652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893005) (lf 7674584199774221926408) (lf 893005) (lf 893005))) (node (node (lf 99516071190675) (lf 107215269904414) (lf 8707908152260916215888) (lf 99516071190675)) (node (lf 3288719405) (lf 954868684320047128) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 1144027566727348270) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498612) (lf 765688906225369100) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10551960982613777399830) (lf 139651064447030) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 134702322458773) (lf 109964048269340) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 1144024268997722170) (lf 1007691) (lf 1007691)) (node (lf 3490073) (lf 9002803822876323872788) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 9002812830075578630164) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 954865386523361338) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638441930791) (lf 17047224348) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810643) (lf 1144027567532654650) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111943) (lf 3440973) (lf 8560036937906308562980) (lf 110512261111943)) (node (lf 1384489) (lf 105562780172304) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 1117004868377739294) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 950349690724188172) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911367) (lf 918841536031588368) (lf 9002812842170206535722) (lf 96217938911367)) (node (lf 11068532859376786243596) (lf 139653010292752) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871693) (lf 1144013272941756460) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 954870333990141982) (lf 9003083092232709718120) (lf 117110136316053)) (node (lf 3288703017) (lf 1008916277894905880) (lf 3288703017) (lf 3288703017)) (node (lf 64327135043605) (lf 139653010538542) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 9002776796880513089548) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1089541) (lf 3260711) (lf 792723705108496420) (lf 1089541)) (node (lf 1008894837821472912) (lf 16644571171) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1107986125593821334) (lf 17047683100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 139651668508748) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3408215) (lf 8707655926492527198244) (lf 1006739467)) (node (lf 31339370061833) (lf 6715389541134645952528) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 1116987276862521384) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1004396186398179364) (lf 1892455) (lf 1892455))) (node (node (lf 26939175837705) (lf 810737553325326360) (lf 9002812845468741419056) (lf 26939175837705)) (node (lf 130303739076749) (lf 7526983234382605828120) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 139650863038508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 7674728314962298044424) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546515) (lf 927848737165393964) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912512144) (lf 105563719712796) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 974937) (lf 139650863104052) (lf 974937) (lf 974937)) (node (lf 136905574121688) (lf 8707745985290935238668) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 1062942981286101034) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 136353133649996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16845856939) (lf 6641611579735509680158) (lf 16845856939) (lf 16845856939)) (node (lf 1013431976714764496) (lf 1117005970707955784) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 15944059559947) (lf 3309929) (lf 8707745998485074772004) (lf 15944059559947)) (node (lf 1044928033423917192) (lf 864791193677381648) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 1008908582387138600) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 1071979318270083114) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520417976457) (lf 107212987154460) (lf 8781695110963702595632) (lf 88520417976457)) (node (lf 61026049810471) (lf 7822194189957278826520) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 1144030865128063020) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726417) (lf 666609714423037964) (lf 7315726417) (lf 7315726417))) (node (node (lf 84122774184073) (lf 954870335063883822) (lf 84122774184073) (lf 84122774184073)) (node (lf 133603213631667) (lf 918828887084204060) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827015) (lf 7822257256844736544822) (lf 1827015) (lf 1827015)) (node (lf 140204511707358) (lf 738678309751390228) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 129753110380606) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 17047486499) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953452704) (lf 7527109338470707314718) (lf 12953452704) (lf 12953452704)) (node (lf 1876131) (lf 139654621397068) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3473789) (lf 1062940778772758566) (lf 1171471)) (node (lf 8633913991695816810658) (lf 7527172381168909221904) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1679437) (lf 139654621102120) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 630578718380752904) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 15033983004) (lf 130849266188344) (lf 10403094675)) (node (lf 96218744414351) (lf 1008906382290108440) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724066449) (lf 954868685796442158) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 6493992581253686394892) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 139651064430644) (lf 12550627475) (lf 12550627475)) (node (lf 64324987297813) (lf 105565330522140) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950553) (lf 1144030865799151670) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 6494019607249497178132) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1071938082557067284) (lf 1335429)) (node (lf 999886538786652302) (lf 136352529596474) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 93694038668630720082395158) (lf 139651399090204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 136354475753530) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111941) (lf 3359055) (lf 6567806592340562624548) (lf 110512261111941)) (node (lf 57727112241189) (lf 139647640633360) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 1144027565653606430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1004396184921784334) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600770206283894702214) (lf 123156242235408) (lf 1062942977796063274) (lf 7600770206283894702214)) (node (lf 11611234469) (lf 810731499300290584) (lf 11611234469) (lf 11611234469)) (node (lf 130306155323533) (lf 7822239236948668891180) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833036972) (lf 7674611221371986198536) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 954862087250813074) (lf 139651064250398) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318524526761) (lf 1117004867975086104) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771141) (lf 1116992775226048564) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783987) (lf 7231916387398939181068) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 936838893184614436) (lf 1409392645)) (node (lf 303139) (lf 17047224355) (lf 303139) (lf 303139)) (node (lf 31339638497305) (lf 1008898686111252510) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 139651802726478) (lf 15101305045) (lf 15101305045))) (node (node (lf 5033517067) (lf 3391835) (lf 7231925407792333471780) (lf 5033517067)) (node (lf 89464347826477860678582280) (lf 7822194185559232315408) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135164195684672269221896) (lf 6862972514117985091624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1004400584444756004) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750792) (lf 105564056256536) (lf 1044931877552980016) (lf 10035389090457605750792)) (node (lf 26941189349415) (lf 1144001176971493400) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967755) (lf 1144024268058198060) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712428351662) (lf 8707800026287440527368) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282159239) (lf 123158389948460) (lf 12282159239) (lf 12282159239)) (node (lf 63225610018867) (lf 139648580173852) (lf 63225610018867) (lf 63225610018867)) (node (lf 974919) (lf 1008918478797242420) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 9003074034455920082956) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 1062946279820984368) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 123159128334414) (lf 125905692598437) (lf 125905692598437)) (node (lf 12550840493) (lf 1116988375703076894) (lf 12550840493) (lf 12550840493)) (node (lf 1013431976446263456) (lf 1144030867007111240) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 42334217707533) (lf 3457393) (lf 8781713118765142343716) (lf 42334217707533)) (node (lf 32438747504683) (lf 864793392700669968) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 927847087629516840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 1062972119417978928) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114909770817677) (lf 98966985670684) (lf 936846584397103154) (lf 114909770817677)) (node (lf 34637770711055) (lf 6715398552731947221016) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523123217) (lf 6715425586424339398702) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315529777) (lf 9002677717688710758412) (lf 7315529777) (lf 7315529777))) (node (node (lf 119307817394313) (lf 139651064381486) (lf 119307817394313) (lf 119307817394313)) (node (lf 8929061900174174208146) (lf 136350984929308) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1630359) (lf 123158188703798) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 1062937482922655764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133315338247) (lf 3260741) (lf 1062957274937262148) (lf 40133315338247)) (node (lf 88859811120685952352403462) (lf 5829855753602429288464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 1144016570537164830) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 136354475917390) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 878285499884830736) (lf 8560226090190170095654) (lf 43433863667727)) (node (lf 1417261) (lf 1144024266179149840) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7379481350381815316524) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 7674485120582419595272) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 878296495940796446) (lf 1071984262045827128) (lf 1220629)) (node (lf 792729753094504590) (lf 7527109335172172431384) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1008921229322190992) (lf 7527172397661583638574) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724904574675183108148) (lf 7674584201973245181964) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164980977407000588) (lf 107215270101046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12148170901) (lf 139650190983196) (lf 12148170901) (lf 12148170901)) (node (lf 16711884953) (lf 918839889582719034) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 9002776801278559600660) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8707800032884510294036) (lf 1335431)) (node (lf 106113677910161) (lf 112163072270412) (lf 106113677910161) (lf 106113677910161)) (node (lf 93696104730989123407757334) (lf 954876376337989660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 954873085050912840) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3539279) (lf 8781415881189735350308) (lf 110512261243017)) (node (lf 31338833174537) (lf 7526983229984559317008) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 136354475524126) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 122606285127700) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842271574514024582) (lf 139651064135696) (lf 8781713122063677227050) (lf 7600842271574514024582)) (node (lf 15906218155) (lf 954846689523630104) (lf 15906218155) (lf 15906218155)) (node (lf 130306960629901) (lf 7379535393577343860780) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960527) (lf 8707655911099364409352) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 927848736896958504) (lf 1237015) (lf 1237015)) (node (lf 97318524493969) (lf 1008922874964770840) (lf 97318524493969) (lf 97318524493969)) (node (lf 134704470204565) (lf 7527109350565335220276) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 801717703244398604) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 801732003874881574) (lf 4630683653)) (node (lf 1351843) (lf 954873083104755784) (lf 1351843) (lf 1351843)) (node (lf 34638576115755) (lf 6641602572536254922782) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 16644833472) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3539291) (lf 8781451909986754379812) (lf 13624254603)) (node (lf 128104984289447) (lf 864786795630805008) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 1144009974138388520) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1062965521542905892) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 927848735823216664) (lf 936845484885524528) (lf 97316511015053)) (node (lf 34637904994343) (lf 1008898685708599320) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532717199) (lf 1117004869317263404) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976881) (lf 720654015100207116) (lf 7449976881) (lf 7449976881))) (node (node (lf 48932092846101) (lf 819750800632234030) (lf 48932092846101) (lf 48932092846101)) (node (lf 92484965266054652776169490) (lf 819747494782369820) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777875) (lf 1117005969365778484) (lf 1777875) (lf 1777875)) (node (lf 1144052310303654074) (lf 6493992582353198022670) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 79187223900077411688054791) (lf 3211577) (lf 1062947379332612146) (lf 79187223900077411688054791)) (node (lf 125906229436549) (lf 123159530725460) (lf 125906229436549) (lf 125906229436549)) (node (lf 12483723436) (lf 1008905283181117470) (lf 12483723436) (lf 12483723436)) (node (lf 827459) (lf 1008919579919499340) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 3252619) (lf 8560081975002093977638) (lf 112709673787531)) (node (lf 90068884532267570048622626) (lf 1116994971833417744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302231115) (lf 139650863005736) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1098994319501459506) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559497) (lf 107214866432028) (lf 9002947954557074407474) (lf 114910844559497)) (node (lf 91277957943850287122169894) (lf 1144009973064646680) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448785) (lf 6863008546213539004462) (lf 5436448785) (lf 5436448785)) (node (lf 13577299093589848621104) (lf 87970325970956) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 972865490711134344) (lf 900818892459933748) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339638579221) (lf 954858784151683100) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 1144024268729286710) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 6567779561946705330196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 1062977066146562152) (lf 40134926016521)) (node (lf 100617059360903) (lf 7600743184681767469072) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 954868684722700318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 139653010849876) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 878296495001272336) (lf 792726996664057898) (lf 87420906365063)) (node (lf 24741897609229) (lf 1144026465202438160) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 1116988376642601004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 936836692550746120) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801155093) (lf 837759151492251678) (lf 1099008059235991614) (lf 46732801155093)) (node (lf 1071953480082833550) (lf 900825488791502872) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 679955) (lf 1117004869451481134) (lf 679955) (lf 679955)) (node (lf 136905641205941) (lf 6567788564747913576460) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1279072873654419468) (lf 123157517459510) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12148056213) (lf 123157785034780) (lf 12148056213) (lf 12148056213)) (node (lf 778315) (lf 139650863153210) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 8560081965106489327636) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 8781713109969049321492) (lf 1597579)) (node (lf 123705863905425) (lf 116561118781524) (lf 123705863905425) (lf 123705863905425)) (node (lf 135252212596902) (lf 136353669611548) (lf 135252212596902) (lf 135252212596902)) (node (lf 9224371956932425629850) (lf 927853686309896268) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793297612932) (lf 3473749) (lf 792723698531827748) (lf 7379454317793297612932)) (node (lf 57727649128485) (lf 1116985076228620304) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 6862963506918730334248) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 14966587448) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 756694357796782104) (lf 7674647272159237783600) (lf 44531361898509)) (node (lf 11879686285) (lf 6346391613663047041048) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132620) (lf 1008908582655574060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411798191) (lf 936823494652919816) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10268893331) (lf 900827139401121836) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766673) (lf 139653010358296) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1116994974249336884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437736) (lf 1044912086343680012) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 1062940782262845478) (lf 11074084997)) (node (lf 1351717) (lf 927853686511222860) (lf 1351717) (lf 1351717)) (node (lf 12550824107) (lf 7822194193255813709854) (lf 12550824107) (lf 12550824107)) (node (lf 2089183) (lf 1008918480139419720) (lf 2089183) (lf 2089183))) (node (node (lf 11476885643) (lf 3228003) (lf 1044925280483213348) (lf 11476885643)) (node (lf 128104447385737) (lf 6862999522521609830416) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 7527091329569755938856) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1004396186532397094) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 123158389784600) (lf 8707800048277673082928) (lf 114908697059465)) (node (lf 61027123601455) (lf 6715389545532692463640) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297806) (lf 1117005968828907564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909393) (lf 6124985642184786214924) (lf 909393) (lf 909393))) (node (node (lf 84628054252196339615170568) (lf 107215270035502) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816619602099) (lf 783720896249823260) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777815) (lf 1144030865664933940) (lf 1777815) (lf 1777815)) (node (lf 1711434936395595868) (lf 8707655914397899292686) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 127554087092280) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 16644833315) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576082975) (lf 7822239229252087496734) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 1117009269511323724) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3375485) (lf 9002812839971183280166) (lf 918813498284261508)) (node (lf 96218878664843) (lf 927847086018904080) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772262603) (lf 1144026466813050920) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 134154579509304) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638247921714299016) (lf 112163272884252) (lf 8781713126461723738162) (lf 7674638247921714299016)) (node (lf 131403519221931) (lf 1116991673835356184) (lf 131403519221931) (lf 131403519221931)) (node (lf 123709085573321) (lf 7822257252446690033710) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 1071944681640542220) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 123157383241780) (lf 3959676955) (lf 3959676955)) (node (lf 64324987412501) (lf 900818886352863260) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 1117005969499996214) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432583) (lf 3539273) (lf 6494001601647080685604) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 774698303697944592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 7822320294045380313118) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 950373879711924232) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 837759150552727568) (lf 9002803834970951778346) (lf 113810124972175)) (node (lf 59926672416805) (lf 1008922874427899920) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 7527082324569524437036) (lf 130306155323595) (lf 130306155323595)) (node (lf 892973) (lf 8781388844198808289288) (lf 892973) (lf 892973))) (node (node (lf 117108257235091) (lf 900827138461597726) (lf 8781695128555888640080) (lf 117108257235091)) (node (lf 26941189333009) (lf 123158188458008) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728659) (lf 1008922876441165870) (lf 1728659) (lf 1728659)) (node (lf 1117027414004367540) (lf 765688906628022284) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10551960982613777399822) (lf 105565599850554) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1098977826827436180) (lf 113262583201820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 614427) (lf 1117004870256787514) (lf 614427) (lf 614427)) (node (lf 3522841) (lf 801722101290909716) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 81368021663764) (lf 1106053)) (node (lf 999887088878043286) (lf 954870335869190202) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 65425170178103) (lf 954873077803057180) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810635) (lf 1008922877246472250) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3457357) (lf 8707610890496253411364) (lf 84122371432581)) (node (lf 26940786663461) (lf 927820693310242832) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 1144026466141962270) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1004392886252634124) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955783) (lf 927848735286345744) (lf 93462649569322) (lf 113810124955783)) (node (lf 11879686315) (lf 139654620905488) (lf 11879686315) (lf 11879686315)) (node (lf 114912724033677) (lf 6863008545114027376684) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233612) (lf 8781397851398063046664) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117110136283269) (lf 123156242350110) (lf 9003083094431732973676) (lf 117110136283269)) (node (lf 3288702993) (lf 1117002668951797784) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 6863008549512073887796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 6567833600744187363340) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 872488965) (lf 3309863) (lf 801730904363253796) (lf 872488965)) (node (lf 1008911880453079192) (lf 16644571299) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 31339772813353) (lf 6420223629252828135454) (lf 31339772813353) (lf 31339772813353)) (node (lf 761933) (lf 954876383585796174) (lf 761933) (lf 761933))) (node (node (lf 2885787659) (lf 3424599) (lf 9002803831672416895012) (lf 2885787659)) (node (lf 57728186064937) (lf 6862963493724590800912) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 1144008874626744360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 950356289404665892) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 96761184452656) (lf 44531361882121)) (node (lf 15906218125) (lf 7822131139562495524888) (lf 15906218125) (lf 15906218125)) (node (lf 100948774286038799349235726) (lf 7822320301741961707564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983726) (lf 8707745983091911983112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282159251) (lf 954857689941966892) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 954849988058529820) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 1117002670830846004) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 8707800028486463782924) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 96767761121328) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 139651668533324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126002723126591642) (lf 864786796570329118) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8302034753247350751392) (lf 1144027568472178760) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42332338626571) (lf 3285391) (lf 8560226089090658467876) (lf 42332338626571)) (node (lf 1044931881915957384) (lf 7379517363785671557136) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262142083443769540) (lf 1116994973444030504) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 1004400585250062384) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316510998665) (lf 94568939094044) (lf 9003056039848619868208) (lf 97316510998665)) (node (lf 34637770743823) (lf 1008900884731887640) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465229) (lf 136354475638828) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 7674512144379207122956) (lf 7315726385) (lf 7315726385))) (node (node (lf 88520954929289) (lf 123156980588590) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 927836086473162780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023647) (lf 1008908583326662710) (lf 2023647) (lf 2023647)) (node (lf 140204243271902) (lf 801728704534691860) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 130852622024766) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 17047486627) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 7822257243650597011486) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1008922878588649550) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3506557) (lf 1071947978161717286) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 7600959357463881646096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 6641611587432091074604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 7674476113383164837896) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 16644595740) (lf 134148203724856) (lf 12013707411)) (node (lf 131403384971431) (lf 1116992773347000344) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556881) (lf 123158188638254) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564565) (lf 6567779557548658819084) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 11363446580124630417428) (lf 954863182198259740) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101272217) (lf 136354475720758) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 6567806583544469602324) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1098959680723943444) (lf 1597573)) (node (lf 88521357598865) (lf 139651064479802) (lf 88521357598865) (lf 88521357598865)) (node (lf 93696104730989123407855654) (lf 954875276826345500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 139653010636858) (lf 2056415) (lf 2056415))) (node (node (lf 92919001391241) (lf 3408207) (lf 765702100364902436) (lf 92919001391241)) (node (lf 31339370061863) (lf 6346391609265000529936) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 1008922875367424030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1004399483456716814) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842263877932630150) (lf 123158389719056) (lf 8707746001783609655338) (lf 7600842263877932630150)) (node (lf 95119232770189) (lf 819738698689249304) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 1008906383632285740) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 792708304966385672) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230218758660702340) (lf 783718705078321192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 1144026465739309080) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771093) (lf 1144014372990271540) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 8560081960708442816524) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 1044925284241702948) (lf 2483134469)) (node (lf 319523) (lf 17047224483) (lf 319523) (lf 319523)) (node (lf 1405154423445291048) (lf 1116985077168144414) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305037) (lf 123159530963028) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 3440987) (lf 7674647265562168016932) (lf 9597722763)) (node (lf 97318121824421) (lf 1008900884195016720) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527523827993837576) (lf 864786797241417768) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 116009483042852) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605734408) (lf 107215269855256) (lf 1062946276330897456) (lf 10035389090457605734408)) (node (lf 34637904994347) (lf 6346436649659320827928) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967751) (lf 7600977387255553949740) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976937) (lf 8781587002582412951560) (lf 7449976937) (lf 7449976937))) (node (node (lf 6715326495144419672198) (lf 139651064365100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439150206995) (lf 774711497837576220) (lf 32439150206995) (lf 32439150206995)) (node (lf 581655) (lf 1117004869854134324) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 87970460188686) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 97867272749106) (lf 1006706695)) (node (lf 99517145063557) (lf 136353267605582) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953493677) (lf 6715425577628246376478) (lf 12953493677) (lf 12953493677)) (node (lf 843877) (lf 136354475868232) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3482023) (lf 9003074047650059616292) (lf 42334217805837)) (node (lf 58827026571307) (lf 7379535378184181071888) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560262142083443769480) (lf 954868685393788968) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 1071979318672736304) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559501) (lf 107214463729692) (lf 1062947375842525234) (lf 114910844559501)) (node (lf 61027123585063) (lf 864786796167675928) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436465169) (lf 6862999539014284247086) (lf 5436465169) (lf 5436465169)) (node (lf 860209) (lf 738678309214519308) (lf 860209) (lf 860209))) (node (node (lf 720660063086346376) (lf 819754099167117364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8929061901273685835922) (lf 139649519812636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 136352328237110) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 1098966279941685268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3293509) (lf 1098986071956291652) (lf 13745036271621)) (node (lf 100617059377319) (lf 6715299469142098378768) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 900825489194156062) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 139653010800718) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 107212047613968) (lf 8707800042780114944038) (lf 87420906365067)) (node (lf 26941055131685) (lf 7600977371862391160848) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 7674512142180183867400) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801122323) (lf 783715955963707422) (lf 1071986461069115448) (lf 46732801122323)) (node (lf 1071953480082866342) (lf 1008908581313396760) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1008921229322158224) (lf 1117002670428192814) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641320661) (lf 8707601870102859120652) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279072873654468628) (lf 918841538581725238) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16443154611) (lf 105565598990364) (lf 16443154611) (lf 16443154611)) (node (lf 761931) (lf 954868686601748538) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 6567833605142233874452) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 8707908119275567382548) (lf 1597575)) (node (lf 123705863954577) (lf 112163273834572) (lf 123705863954577) (lf 123705863954577)) (node (lf 100617327796375) (lf 136353266909212) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056395) (lf 123158725656648) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3375445) (lf 9002776810074652622884) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 1116979578670399504) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912811079) (lf 139653010407454) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 1062972117538930708) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 107212584484888) (lf 9003074050948594499626) (lf 1187857)) (node (lf 130303739125901) (lf 123155503087640) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 7527109346167288709164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 8781442887394336833544) (lf 7449731119) (lf 7449731119))) (node (node (lf 2080579607) (lf 123156577935400) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783057) (lf 1117009266021662744) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002018649834406084) (lf 7600896326860307644468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554793) (lf 8560090967907697573900) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 91270202982438) (lf 4630814725)) (node (lf 1368227) (lf 123158725681224) (lf 1368227) (lf 1368227)) (node (lf 11585104751532957909018) (lf 6862963501421172195358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 17047486656) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3318163) (lf 9002812838871671652388) (lf 10403045515)) (node (lf 128104447402121) (lf 7379481334988652527632) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1008905283852206120) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1062972118612672548) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 954852741401444376) (lf 1062946276330946608) (lf 114908697059469)) (node (lf 26941189316623) (lf 1116985076765491224) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 1144026467081486380) (lf 131405532684431) (lf 131405532684431)) (node (lf 909417) (lf 8707502790911056789516) (lf 909417) (lf 909417))) (node (node (lf 10330428896601853558792) (lf 837765199141748782) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 92487031319406406334308386) (lf 105564390883356) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1827033) (lf 1144027567130001460) (lf 1827033) (lf 1827033)) (node (lf 1007733) (lf 6567779558648170446862) (lf 1007733) (lf 1007733)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 1098976176351641650) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 123159530987604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12886376620) (lf 1116991674238009374) (lf 12886376620) (lf 12886376620)) (node (lf 876647) (lf 1117005970976391244) (lf 876647) (lf 876647))) (node (node (lf 112709673787525) (lf 3449251) (lf 8707655927592038826022) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 1144016569597640720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214667) (lf 1117002670025539624) (lf 5302214667) (lf 5302214667)) (node (lf 1117020816129196200) (lf 1099000916571226162) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114910844690577) (lf 12886237212) (lf 8707908135768241799218) (lf 114910844690577)) (node (lf 91277957943850287122169870) (lf 6862999526919656341528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 7822239238048180518958) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 882793497290637324) (lf 7852679219) (lf 7852679219))) (node (node (lf 972865490711117960) (lf 918841538447507508) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 64325255864371) (lf 123156979630108) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 1117004869988352054) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 738671706507608084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 1071986464424575084) (lf 40134926082057)) (node (lf 127005875364007) (lf 1008889889078575120) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 123158188507166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 139654621462612) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 878297594512916496) (lf 792726997066711082) (lf 96216999387271)) (node (lf 59926403964965) (lf 1008919575892967440) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 1144009974406823980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 1062937482117349384) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190509573) (lf 878304192522305566) (lf 8707800059272789360708) (lf 46731190509573)) (node (lf 1071952929991475342) (lf 918839887301017624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1745107) (lf 1144026467215704110) (lf 1745107) (lf 1745107)) (node (lf 136905641074869) (lf 6494019602851450667020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 123158390030390) (lf 1302559) (lf 1302559)) (node (lf 16443154597) (lf 136351924568092) (lf 16443154597) (lf 16443154597)) (node (lf 680011) (lf 1008916280176607290) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 8707655917696434176020) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 9003074038853966594068) (lf 1335443)) (node (lf 123708011454617) (lf 116561320345684) (lf 123708011454617) (lf 123708011454617)) (node (lf 135252212596886) (lf 139652204494876) (lf 135252212596886) (lf 135252212596886)) (node (lf 1810525) (lf 954875284074168396) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399558) (lf 3490133) (lf 7231916400593078714404) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 1144006673992843280) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 864785697729773608) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 10738098238) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 774708756306296856) (lf 8560090987698906873904) (lf 26939175854089)) (node (lf 15906250925) (lf 6420178589958019465240) (lf 15906250925) (lf 15906250925)) (node (lf 8707854107422429315212) (lf 1116994973712465964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452495) (lf 1044909887320424456) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671562903) (lf 918828892922937388) (lf 10671562903) (lf 10671562903)) (node (lf 106114751733905) (lf 139654620971032) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002017000365523092) (lf 900825490670551092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437720) (lf 1062926485121597452) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 792727003643379754) (lf 13221568645)) (node (lf 29140078370853) (lf 954875282128011340) (lf 29140078370853) (lf 29140078370853)) (node (lf 12550824091) (lf 1008900885134540830) (lf 12550824091) (lf 12550824091)) (node (lf 1826975) (lf 1117004871196311624) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3309923) (lf 1062939679261130788) (lf 13624500363)) (node (lf 128104984289417) (lf 1008905282241593360) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906181) (lf 1008906383363850280) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 122606687076390) (lf 7047028777) (lf 7047028777))) (node (node (lf 97317584773263) (lf 136352529317912) (lf 8781587024572645507120) (lf 97317584773263)) (node (lf 61026184060943) (lf 6862963498122637312024) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125265038) (lf 1144027566593130540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909361) (lf 6272559594774731063308) (lf 909361) (lf 909361))) (node (node (lf 10330573028832560988168) (lf 900827139535339566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100617462112403) (lf 819749693805658140) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728711) (lf 136354475704372) (lf 1728711) (lf 1728711)) (node (lf 140204578889967) (lf 9002812826777043746830) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 129753110380600) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 16644833443) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638307647519) (lf 1008906382692761630) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 1144030867275546700) (lf 1925349) (lf 1925349))) (node (node (lf 918828891648401546) (lf 3391869) (lf 91263626313766) (lf 918828891648401546)) (node (lf 129205167038635) (lf 123158188392464) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980235) (lf 1008922876038512680) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 130856849883198) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 113262784528412) (lf 9003074055346641010738) (lf 3422724115)) (node (lf 97318524477583) (lf 1144013271599579160) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858284177) (lf 1008908582789791790) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 1098966279404814348) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 123158390014004) (lf 10671579283) (lf 10671579283)) (node (lf 31339638464533) (lf 123157382332444) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885013) (lf 1144027567264219190) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 8781388850795878055956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3244363) (lf 6567788577942053109796) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 783705503086903312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 1117002669354450974) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1004417075240370184) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198713999) (lf 878304191582781456) (lf 801734195918815274) (lf 113811198713999)) (node (lf 59926672416781) (lf 1117009265484791824) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 7822230229749414133804) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 6494001586253917896712) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 918841536971112478) (lf 8781713142954398154832) (lf 117110136283283)) (node (lf 3288719401) (lf 136352327991320) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 1117009267498057774) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 7231889365801174908940) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777367054) (lf 107215270133818) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1499191) (lf 116561118134300) (lf 1499191) (lf 1499191)) (node (lf 1007643) (lf 1144026468021010490) (lf 1007643) (lf 1007643)) (node (lf 3375389) (lf 801722101693562900) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c416882f0f961f3c41082551e060ac4795868101a61d1c27284d084ab119c133864f0d4a1aac069867b1e5e13bc3738f2c827f08d418c8f1d06123bbc09f83d107aa47941f182551e323c347988285055e0aec3ae82310d423c0c795825f0d52002c02186a707963b9c21983ff1e460d3413392011042236c417413f9e4604fc90482af04aa482c9025209855e095418c8235046208cc7868f1906b2483412d865d0cbe09f41de9208a41b001c004827f0cce0b9a905c2af04aa0c6411a8433240e3c341ac920905c6197c004825aa40f10d4903520986b20b9212ac31923e63c9411a825904aa095a902cf1d240a1004903c3eb1e3148161848319027e0abc8f98f25240a0fac7778f310b0a1a2c78c8757076a210c468c7cb11a21db2902c13f055e480e18c91ed846a1a841a7c3f704b104fe1848eef06323c7411a8f03045e04fc79886a11e4610141fb825904be0a1415d80090016010c7958ee70d520d3c1a6826710421f3c417884524023c341da91ed1e310ed60af83b4a403029c16d86db0dbe1c24796434d86820d34786434f88661a9c78c84351e1a0ba437686f31e5a1cbc797434d86560d3c1a691dca3ff10bc42188d910a547f678691f98dda1c2209fcf031e3a04fc8f1c4051e45340e8fb87e299ff11ac02586a3091d230e39b8f2e90af19bc38444a58dda0ba209fcf0306123bbc78e813f050a0aec795867f0d5212942bf85851e4a11ac02586a30922128c36088c30faa215c21744a59e060c648f18f19046a1294792804b0d460fac12f44a586123bbc01a847108ce04fc15d8f2b0d520c6433f8285045e47e43e5881f04ce33fc42a87cf10d6129423b4cff885e3c72252c31923c63c643b283091cfa129479686fd07d6340c67f91fb8bbe1672252c69d0e121b9c37684a4a3f3119c33f91fa827f0c24777831923e63c94233868b006a16148fc8f2b027e207c3e591fb90d211e427286fb09a31c34796413f9e3a0a5c354822f04ce134419580531dda04fc1d051f98632478c78c82350d2e0fac12c51f791b220b28fac6ed0e15478e11783091dde0c6478e815f0eae100c1dc88430f9623448f191f31e4a1a2c2c2876ca3c73c74201822f0eae0c24777815f0772210c3e58853050a10ba184c319046a011c1848f2d0d3a36261fa825e99fb208446d884486130fd4184452188023c8a184c5211dce011c18c8f1d046a097c12b86610d461a841578f311e060c247868cfd07ae3c640b3918b032206240d185e103aa118c22b4cfd99fa362406d814b82963bd26c4c0af1dda0d0c37e8ce699fb1be41ca80db01c6006405a81910c62145a184c319046a011c8c682570a423b9c05982e7072a0c22290c6f9008e0c6411a80c30a423c341fa825f04ae479433086970d461a841578f250a3613bc8f18f1d1b5e3c0c78c84031b121e2c21085bd0f4122ee00882e68a430be41fa80c30df2011c18c8f1d046a097c12b86610d2e1a8c35082af1e4a3cc4277851b19fa34d41eb8f1923161e2c3d085bd0845146e29086070a351a9e3ae83cc84ab011c77780431dce0094005800908ce08d432f86610cfa1a5c34e86a104aa3cac7968f3109de161423c88690f96207c41688bb0d4e3c3411886df014e0be416c843308a91a9e173832b06ba0d6c1ac8f2f1dda3c0c36e86a700a608bc32d826d0eae0ffc1e58f18a3e708d402586a304b547c646a881a827f04fc77a51ef8dee02fc17451ed8eba47ae21e83cca3cb479477791e99e3a0f541f18f191e6210f48f3c6a10eba0f34005825ea3cb011c12f86610d423c7479883d71e32478e21e81670799267e4cf825f0d3a47863a38f2c81a71f8c43480d302f211e245ec7d3117a196a8efc337067247767768f2f0172476e37982e6a3b30f1c1e4800b0cc2097a386c70d0cbe1c428c3c31f0e1138ee3f38ae791d6202a089c6950da10446088801102252b9657385570aa22b92573ce3b15ca151c5734e3b8aaa153c71d5185a30e46128ebcac10ed62bfa8c3d1870e62460a8c2d18723092bbe5608b5d00e6369a572caef0a962b928eac0510d5209a28e9cca50d7e34aa8c3c7430e6e461a8e8c2c705821a5c3684f2981721bb41754879919e21e2785cf031e220cb478646d98c72178c2b48646894b1b641a28f2f094a3ca236ccf0d094a3c2a36bc6d90cba1b5a8e7c6390aee176c2e851cd8c72179432444bf8c72156426d853a861302cc18480da896f12fc25b85d0a3971bcc39451c98f661ec433d51c7a33208348e2c1e100451346354826a899713442dc84caa38711ac2ca869f0925470637886ef0c3946fe2f581d2a37b17ac0ea51bb91c222628dcc1e1018146de312858903da46d644d91b391ae200a279c4d509e546c610f8ba4a35f178c31c855d235a181c32251ad893218e42ae853aa3571ebc3e251a98c72158c3178644a34f1ebc3b083cc9dff3bfc78782971e25469637982ea8e5b19a433787610e521f22395c72d0cce1caa8d1c80b11d61fca8d0c5ed03a9467e0ed8436a33b1bdc30e41d7a3360ba4222861c839f075c2de81cea337110c05e82e8a33306940ef820ca32f0dac14151958d261b424f1c1e3040d27864f189e10cf5464e5bf8dcf0852368a8c8c19b03f5463e7978f2d0e6a3c42058c0b1016a18728c6c6730cbe011c12f518b82ce0f2a8c4c22d048d) (ReplayFast.packedGroup 6 0xa8478e430980ce0a02119c75d231504fe3ce85bb0f49034e069813f1e221c4418441d783ce079401140d386120a1478e8f031e461014069813f04663c341188f0b03ae099c342881e89a3000c16b41d79e3a3c0c8f184d1027e08cc7868f1103ae029c77383252415075e119813f1e163c341188309050a075c32b82d7105a1f2c4298f1d01a610ba268cf030cae0c2409f8f1d04663c2c786823103ae0a1406984d100863b9c05382d71e4620b4202868489a308d4184813f058e1a5c12f865704663c2c786823103ae134490382d489a33c742688309050a034c41686858f96214c21744d19e3a478c78143358dc23cba119c2331e45093e376918e8467134478e8309050a04fc788823504661f2c40f824f1e0608bc19a84050a1e099c13286ab00a64772127c685016602e4127468586120ac479584d1027e3c4411a87470e763cb479786ed06ce0b9a127cee706120ac479584d103ae04fc7888eed02ba0cec08d8685154108ce41f823303ae0c24142813f1e2202cc05c8ee71dda0cec08d838a846704fc3b691f3107e0c24119824f09a2075c142813f1e2208d4173832b0716463c08b836901b63bb408d8ee68edb0c24119825109a247e2119c4d1027e08d4119876d0d2e097c021899f06d247e48c7499f9dce075c069813f1e223bb40ae811b15451db61198309027e3c4479582c70d0b0d9c39d8f2e84671344184813f046a08cc78182b11e561a1417386ed23e51a1626881d70d091c46158874f1e55134609f84d08d0b0024059899e8a431f34002423383ae034c09f8f11046a477c67341d79e3a04fc78881d70d3a3cb41798f0d0cbe0bb411a82ff1dce02cc1748f23242a3c6421986a11e620c2414280d3046610048ff450f865608bc202826704ca1aac0298f2f06d23bb2119c2330eae14841db41d785da04fc7888d891dde143c012802d006a3b9c79286851e5a0bcc0eb8f0c8d0b144c38841d7827e08d473e8e7f0166038428981d68a1f0bb46c48eef027e3c4411a850f1e5a0bfc1798ee71e1a010c059825f01c20fac78c83f71e6202cc09f82351cfa39fc342858523e91a162728f2d0d0a02cc069813f046a39f473f876d23c247d679281d78a22140c0eb91f38de6463a287c2ed1b123bbc06982350a1e3b9c021825f07ee0fac7988f1923e61c4427285131e4a1a2c3b691e0a3e715fc2c28f2508d6124e2898492a3c3119c345858508f1362611a80471b11143e176813f1e220bc48fe45018a1e140430e430981a604fc788823506120bb48f98f2508ce47d412d8259004a010c0238ee71dde0bc417f8f0d1e5a481437683f71e323cc4387868b0b0a47828fac30905da47cc792846701a604fc788867d0d3a1a847968f3105fe0bcc7738f0d0086488c05983f507d63bbc78c80e10b0a00d48f0c4e50eda11e23fec1bf0fb31f643fe48d38c2e1472468c0630ba121b623584928fab019c2e8434f8d5a1b52184c34f1e6204fc78882351cfa47841fa8eef1e3a0c24021832104b647cc34b8f251e5616141538ca123f63292184d1e107d63c641fa8eef069e3cc40698ee7005a48848f98f2508ce1a2c2c2876d08f2139418484ef1e5a1a748fa43099dce48848f98f25069e3cc434591e107ea3bbc2c280d307d63c643ab8f0d061223448f083eb1e3208cc09f8f11105a481c12a476d8eae21b43ea88d30ed948868f083f51dde0fac78c815f069e3cc43ab823301a60c341918f0d06123cb436f80a705ae20c43e988470776481e9038f22a3c304fc78891e12441488e11a80430642095a910c34f1e62486c792868b08ce08d412c825d061a0c841918025008e3c341848ee71e5a3bbc11880a70dbe13bc2c282d708f220b446c886889a30c44268521f80c209fa90ec8db1081483e7978eed017246928f5c27b04fa004433382ea8d4b1acc795434f8d4208d4352834e86133c3409f8f111e160cc418480611dd90c26786813f1e2208d41958f0b066609fc35b8f2e81a70c24069843307a208d43528f1d241e3c648f38f3107c647aa8f3c23523cd47ae777804702ce097c33083cca3b308d48ec51e991b2207a184c2311e1a0c341198f1904623c341e8823523d23bbc023816704be19848f540d387a2034c11a83090d3a0c8c12c521b846a012c351825ca4331a14233803109de1dac23c40d381a63c6478e86a5241d485e3e98822933f08d412f86a31e4a1a74796813f1e223b9c28d84ef133d483e1e8823507aa0f5c7778f31008e1a8412f458f8b1e16542e884cb0a6f11b403185370d6a1282069c3d1027e3c4411a80d31dde011c907825f23c31a5c34e91e11e5548561799213887a3c32908c6df05a9483e78e830d1e1a0bb40698eef02ce011c14283d1027e3c4419083231dce3cb47918189014e0cbc0d882d3105a1f2c42987471e560ac478184050861483637486eb0c39482e3a58f2c86133cb409f830884f319ec01182790cf6008c3ca9209835a108a069c0d31e1a0c348f4c23507a247a2902c0431dce002409f8f11046a0bfc79684a5887a1292069c3d101a60ffc35291e51e620f8c78e51e5846a1a843ae825f00160f2a069c0d30d4b04fc19184d19e5a0c263a58f1081a73c741f180d31e61095605382f105a5034e14283d1027e3c4411a86a10eba097c00780250086012c7738f25014e0bc42338f23065e)) (q (ReplayFast.packedGroup 6 0x21041c588531e1a1d84776836b085d1d8608b8255244a08cc40e88b710de205c46c882d01c63c443e7823b01a63bec1168e7d1cfe02a416b86df1e5a0c9c06f84e50a2a144c7928b4101b600640588761079d2d060698efb006e095411d800b00820f1c77783ef23c23cc2429c25501c608ec1b3899e8ebf038c12a823b10a60cac3af8f0d06ca0d9c776868f1dce267e42a918e8d1f09549128f1d01a63bec0718f1105361a3a42ac6ed01660c5c174475f9e3a038c3af8f1090a7038c788824f1e1a3c743afc0d31df60bbc14d8255244a489c119433b993632a42278cae849f3c740718f1104aa48940698efb05360cec3968eed049e02cc773868f85f6046c119868f0715093e12a80e30476469412782ea8e5b0954071823b01723ca48d2918e8d1f487440c433b84aa038c788823b067a0cec907425584aa484a218c6b3245d095679180e31e220cbc0698efb05de3c74219829b045a39f473f8441087e10c411988171032236446d882d10820954908838b1dce3cb408b8505064e037a218c0e31e22034c77d82ef1e3a0a6c1168e7d1cfe0f441ef83e11dde3cc44cf8431048e205c46c882d04aa484416a8ee71e5a1b6c28283270a031a64387443181a63bec73e8e7f0a0110be788873f1e5d08ce78e80d31df6038c788829b246210c20a5c23b23b9038e9168233240e3b9c21780d31df639f473f843d088210fc78682f71e5a14140a580df81be002407142339dea08ca2c7c23b0cd21d7c396828309b60184033853a869b199c38442339e4610bc78e823b01a63bec73e8e7f04660d346848c9f085610141508b411e06348c79585ed0d660a0403380650ba21e1c69244198bda074a1a6d22d046610bc78e80d31df639fc2208c9f05123c0c20c87c31a4908ce91684331e4610bc78e823b01a63bec1168e7d1cfe0a149198f0d04663c0c202834d10a6236440b8d09077a10c41ef83e11dde3cc44cf8441087e091c280c68f0d123c9479680490a02470a218c0d31df608b412282430d1a267c7984233850a48cc786922d08663c7411d80d31df608b415a8f2b0d0610c4195826f06c23cbc37082d51062235440d824507a20f7c1f08eef04663cc2218c0d31df63cac34192331e1a48b4791842f1e3a08b473e8e7f246a0ffc1e183bd082e106467c8ceb07be0f841a383491dde3cc47768f2f133e163c123881911b6215421881b1031948d6791823b246a0a0c35b8f2f069233aa91acf2300c23bb41a38ceaa46710f491648bb8d6e1bcc45d82829deb118c77a522d885e48b477a523181a63bec11683ef07da3cc4777868d00660922917c061050548b6231845290af198442b522b8d221acc15a86d2a44b3c740698efb07be0f847778f310d4b08ec91546858d3e1dea328c6e1069602a416b442f8d0a1944781922500c20d7c352842ea4530d7c35982b5243d1a9678e823b01a63bec14282a10d4a09fa217c3071e1a0c7477380a701a63bec017831f1e5a1b7c34486511e0648941af82ed1e3a08ec1168247102e206446c88db105a215416c84331e4611641a48f2f0d6e487c15a8f2b245248b43538f3107c210ba916cf1d07a210ba914cf1d01a63bec0b38eef07be48a2912c3071e1a3bb434283471e451a1618386851e191946183922d1e190d0e0298343045a1944134864f0cae091490592248ca308b440f882111b2236c40b882f048a1944912522d9e460d04342c2ed01a63bec116831f063a3cb43428ee6a457059c1f986a6a45308b43418245244f10bc40c88db10a94896054834305ad488e316859aa443034c77d83591e063c8c144850ea433195c13652158092064223cc46709de11e2281c61d0162140c070520ba3ee205a903c0d31df60bd490945058a0a145430e46858dbe029c34291f705ad48160b391ff808206228fec49d004547d6233858508ed47ce11d86670cde0a0c00983ce8f9f08ec19587cf23bb004400c82830cd20f3a3e7c32b04764774141801300c20f3c776866f06621f3a8eec32b0cce1adc1758f2f06663c32252c23b01a63bec17682fb05de0bf47738f0d1e5a02cc252499f81a63bec012803700663c94777859502ce0642249c69901a63bec0128037006600bc7928eef1dce11ac2ca849290a720b440f82d505a6195c00182688fa7034c77d82ed05de0ba478647cf85d63c32342c0a701a63bec017822d102e1a1416b86510dbe4624796831f23f91a1641887d3108e1a14781882f0f9e208440b80d31df600bc79180d31df608b442991890c9e099c2028f1c90a7034c77d883f85123c723e5c5dd0ba11a16434881701a63bec0178f230d0a3cac35987cb1e3220fc1e888532312267c79291f31e5a477479282850eba47d28fecf1123f70a6c78e51f58d22119c36a84a308ee15fc3bf51f388ce034c77d8817005e4624142886909de486423a8f310946478e34986d4933f0f440698efb133e3cc478e83df1dde059c8efc0490b2a06424cfc0d3133e3bea8eecf31133f0f8478e485387a2034c77d867d0d1a1a3c7988f250eba1dfc2ca8f1d07be3bba41fc6b3046e034c77d822d1cfa39fc12582430cfa1a3434782851e623c9436986d50f2e12dc20b806505011f2e40b80d31df600bc11684350eda092c32987a5876e1e762008f1c8edb034c77d871187a63c72342c81701a63bec01786832312) (ReplayFast.packedGroup 6 0x22e440942d391c22002136c1a304d31e4c20f426783de099640588eb0ffd09560cf89e2849f1e1c124c777048f177c3cf4245892a12b2121c1e1040d0906318847b0b3108b6059836723b5038e35d86b90ba1034e379872681471ebc019c7930f85009611b86bb0611000e337867302d20f32000c0e31e32034c77d822d1cfa39fc0008f110006009417682ef05fa0bec7868f2d1dce08e437688550166466c222850502963bbc01983d902be028c1208249102e236442183bb0eae140479842419cfe39f40008f1101a63bec01282fd1e5a0bbc78682ed04721bb48cd82fb1dce215422285050cfa1c3a051c0011e22034c77d802505fa3cb414e8f2b05da39fc73e82ef1e1a08e4376919b05f63b9c42a84450a0a028a0a5c04101c1014e45c87fa804b014c00180011e223c8c19580e31e32034c77d8f1d08020a6c012881702372364430846080a7038c3b68f18806f1a7c2ca87808007000478880d31df647ec0008f1101c63c640298ee701a63bec17d803700023c4479180e31e3210d4786800306ca3bb40298ee7023602940698efb005e0bec1b38f2f103623543f280d1231e1cec27286ed062a3cac051c6910e15014e79180e31e3210d4786800306ce08e42198001133d000e79180e31e3210d4786823908660004788832b01a63bec1168f0308120a1c0018eed06d23cbc3558267103e236440b80531dce2154796868905fa052a029c0d31df60bec1348f1c8007000478880d31df63c0c14380e31e323c8c20484351e1a10cc195822d01ca014c1ba82650de6207c41088d911b6205c3e68003004a0ebc0518ee7005e029412386550009028e11c80b306260ba2001c23901a63bec17d87d301663b9a000cf230656038c78c80d31df608b40518f3107b61a343ab8003086a3c341ad835906ba3bb47818f2f00a61024355826d103e208446c88db102e21141dc8001107e0922001c0e31e32028c798875701a63bec1ed8f23065608b41208f0d00063c0c1af82451dda02a416d883111aa211c3d2400384823c340718f1901463cc43ab80d31df60f6c791832b045a10241db8849118e209441982431dda0d8c79786e10d56000a121c0a900a6486416d424181c63c640518f310eae034c77d83db1e460cac116835b06b20d747768f031e5e102402986ab076e33f413640a381a63bec12a80a30cfa1a247968241061647e2120c25501463c8c19580e31e32034c77d8f0d086a093c776835f1e06090c204883111aa0902121cf2301c63c6421a80d31df6095405186831e561a24796864f065608b416a82f504863b9a120c6530c9e08b4411884704ce09041db424f9e46038c78c8f0d086a034c77d8255065608b405482db106220bc46a88db1e3a208c431824e84ab3c8c19580e31e32034c77d822d0db6195c1228f0308120d0c797835d06c609547868eed1e5a10d402980a90d3209b441088db105e0b4c176870886871b6c37086dd1e1a3cb418583358d321c22122c35906c20cd478640a39e46038c78c80a30f3a3c8c19580e31e32034c77d822d048a3cbc1ae836106c63c347818eed086a014c05482db10622354411883f04c9091632c8f230656038c78c80d31df608b43558f0306b20d7c7868eed086a02a416d883111aa211c38883b68147028c7968255048a3cba12acf230656038c78c80d31df608b41ae836106c63c347818eed04aa10240298831242e09b2134c0e31e32034c77d83d30512009212ac22d086a0bdc908424f9e460cac0718f1908024884786843508c1091605187311e59028e1228f2b01463c0c1b088c281473c8c0718f190d3209147958493063e47e478684350656034c77d822d08120a34133881f1042236446d8817105e092490082db07b23b9c05180a91dde3bb4020824b826a036a122c69909263c8c19580e31e32034c77d822d063e1c243768f0d086a090c77382f5240220c446a881b0e22092a121c31f0d321c2437386e90dda19cc333870d01c639f473f85130a2a02c41218f0324560ad43cb87990daa13242e68067083e0a02121cf2301c63c6478684350656034c77d822d04c210241bb813501b6010477783d9076a212446388251066000e136800305b508ce19384568297038c78c80d31df600941ed8f31045a091c249918e806f1c44012c0d31df608b41218245004a00dc019802f0d121a347928eef1dce3cb479885132385038e791824f0656052c7818255244a1294119881711b220b440f8f1d01a63bec0718f11053608b4202850f04ce0994786865709a1093e06980e302960b0412a9225094a3c7477d8f110536093c785833a849f093c3968eec849f052c7818255244a1294119881711b2207c78e80d31df6038c788829b047608b419b834300a63c3413486ab1e5e4694059868f1dcd052e7918255244a1294119881911b6210440b88d9105a3c740698efb01c63c4414d823b045a1d7c1ff87cf0716052c773811b1dda093c1b583651e5e3c3437080a705ad093e0308431059209ea0a5cf1d01a63bec0718f11053609543af83ff0f9e129491282331032236c420838b022e205c46c882d047608b473f842f049e47cc0a58f0d06760b24359843105063bb400380130ca20f3c79787270b1e0372252c0e3094a3c42217c0e31e2209543af83ff0f9e3c7491280d31df60a6c119881911b6))) (q (q (ReplayFast.packedGroup 6 0x7e631b81f883ff18dc0ff452b8c6a14aa292c6350a4914a631a8528910f22e445248079172201a43dc8b910f5001646a80048fbb23543ee452191b61482435c8db10d5220e46788869073233c41c47ed919e1fb23edc8d70fb5015646b80549097235c42547f191c21fc243fc8e1110521c6475887e82c323ac0b0485991d62162432c86510e11f7e45b87de8cb722fc32d4601916a1802454c8b10c01229e4578600914b22cc300487f915618023f8c8ad0c0116ce45485b28fb7229c2d947d1914a16ca26cc87f09b105863f8816080ab1f6c02a40058fa20012135c22f04d548760cd81fb8c6e07ea90cc0190799165e2ee86310b2d485e0cf8206871718f41c5483f8c7220fa797c5ed1e5d090e31f8242a42708dc90f422d847208b2353c23b0d4d479e1f891e6a3cb0fc48f251ab8c7a46aa8d3c23b234d469611c91a484bf08d412f425d846a0972245c46b0915124623584908ec715ec3b1519b8472466a0b5c57d02d5096611a825884b708d412d4257846a095a140c23705010a0e11b828285c708e4171464b8c72192a324c6390c91191e31c86468c8b18e4322427f846e09fa13ec23704f909ee11b827a8b3f15dc2cf45998aee16622cec5770b39138e23784e2891b11ac246448f88d6123a29dc63b0a75193631c864c894311b425042eb84720baa172c23905c90ba611c82e885cf08e4173453d8c7614f229cc63b0a7114fe31d853e8a8318ec2a047c18c7a1f023e2c63d0f890f3611d83cc879f08ec1e743cb84760f2a1e3c23b078d0f2611d83c8a31708ec8c5521183464682105c63f0415081631f8204840f18fc10342098c7e08223e3c63d0f8d215611c8854a41f08dc91451ef847247ba8d4c5e32351466631f9198841b18fc10652078df6417a792c6fb1e4948060fc85fd0a4d47ee37d84d509e147e626d851ca3e7054c04f438b8f220e2a8f0c63b093217428eec85b1019476e0e881d502fa2cba36ec63f0db912ee25d85d0a38706ac20f51b38bae07641dcc1730c560ee28d1c7870f45464631581db03dd3c0e3b58f02911322e444444d189a2220a8c7c1a303a503d628084aa81df03bc07a80229e0718ac78141b78fea06da12ac63904260952798c637032e07ea423c235108d21de2ad851690cf235c43b480990ce2022797c78b0f45206e31f84990abe206a019c63f00653cb606b80228b1315cc2c44f29819607c2792c4d509ed3c8e69e855d1a553c7643b88d70fd53c6624a84b09e1b22343f34c9f8c52327a785c5ed0f3d3c1e3d186b10ba13c0e0bc83b89dff1e1c3cf4efd82f207ba3ebc005116e1f5a77dc19703753bd655980cb1a6d028e31e80a29ddb02440e74ee78c6e117c8c84e7f85a61fa23fcc8790ff133f63148cfc913f22e444f47ef90ce1fba73ecf331dfa0a34783488d91d6223236dc03901b5070611c86da836f07042d381b6933f18e4109899e8b2f15dc2cb4d098196152409542418aee0902466c8cf119933f606581f499f316f42e7879e99d703ec115489b8bae226a654c19f0c7e083c10281d503a203bc6544cafa1aa0aac77f4ca982f62cba41ec8cf1079329e0b981ee8b3715dc2cd4ca58c5605c442987d303751fde0dc862901961fdc8d981ec82ff061c0bf8022994718fc0d581e3041932860ed8852993f032c0f64c9d89b6187220ec6390145106e20d85cf08391a3631f868c993718e44cf4baf8a6204425a0c09123792cbe043807d004510462088851886e214442dc8e110b5278e2b984730b0d213e475884e933f179c32448df8e36231a46cc495114723ac45185b2918f1e343c8867a9127233c44948c380e606fa44dc17303750ebe1d78ca49133032c7ad47c38c7e1ebc42187c290df0ea48cf459b830a166a431c3e3037121863c5879e90a705c40f7484980e606e2423c69704b1211631f89e2875f0ebc65348438b8e173c4f148418aee488a40ac867102920fe31785670c8d20ce46b87f6905f1e243c2867a875f0ebc3c3879f0bca328a416c63d040e186c3e148258f5a1eac33d48238082062440fc01901c11f2631e87af0f91206e07e853a903315dc318859a902715dc2cd459788f6165a405c6910e11200606181f08ff715dc2cb47f583de1f4e16987f48f9f07640cb826703f51f368d181ba814306a424e85d0813f027c00380a08f4b1a4436a479d86c2108a3b6c71b0e4219ea3b0c7710eea19ea1dcc57307711d7e3d186930efd1d5e37d87bc8e5b17b40e847118c7e06ac103470b8f061e8a1bbc5ed06ed1a0e31c86828dbb078407782048927175c2b984928db71bb417346bb823207b2355c78b03561a3e1de841e8d1b06ac4f143af875e32843bb84550862329a341c5df0c5a192233ec1dd0f5218dc0cd83a908b610dc42d88e1101a07ea32cc499099d195e47088de8cab0e5c232465387520fa21d7c3af194d1946386864f8196163e37d8f5a8a1f12cc280c89909a3238443a43b58bda0ed2252c8d71135124e2c581bb08c3226447087f4875f0ebc218c7af085f1e1c1ddc63d0f850ebe5d78c9d03b618942b9876508a611541fc8775075e2cbc2eb81730773162c1dbc89b11ae200c0f743af8f0e17b43d183af19450ed6108819f03a10ebe31e821f0c9a19240e784c50c121b541c5c6ad0f810dde0d181d0868703a409643098aee1dcc8e0867a85ab) (ReplayFast.packedGroup 6 0x2ac40cb81d90c4a1c3406f8d350196155437d92791a4a3c8c7d34d0782e618942f28d071dea175c0b9862508621e1c674cce9252e1e7a77ac19703b2175c0b9862526461c3477a80df1a6e34942aa86fb24f234fc7d3855d1a59341e5528ab308624c5c5534ce9912e22845738809232230dc6838aa703b2065c0fc80e919d14c8e31791a90c8a34b42a1855900e634fc990c49525254c6e98887fea5ef0e4c97b53198086036a45ec0b90045136645e84d8a5db4bb46a35301870204b2976cd41168e4c64976894926361e2c4d689ab187e06ac2118d4908621f1c0198d1d0d6e186c41281db041a0ee41b592130eca4c0298fc5310add4c6e98c92ed1292348c61f8d0f042a2abc98f931b1a394c7e0cc81730c4a076c8c883b910061d9441984a5113606e42c4842b00d201cc23883af238e34a298cd3191a8d4c76379836705cd4c666a0894925da2d1c69193191a924c743c5819702e607641dd87c70f5626b44d58d1d0ebe46442de85e90772200c2118d290eca20cc35b813f03724bbc3658077075d4c760ec8f0308923402690d1911a414c6698c931b8862352298ccd0f02e6189468e931788b61f3a98ad2710a552f2621484929787181c32241bb885206ea5dfc46f0c392c2e07681f894fb11c428c49499a462f2c5858bc904322e841108a7d262a2efc5e686231292251c2f2878b0f3e1e8c3b286930d7a4c5c5e186c325de2f3a98bc5d7032e155c039925d08e62f1431786450ab24a345e35315979a188c58585d70ae62e8431b8a7d0bca2f3c3c3843117821ea40ee92a3101a46ec3f88eff0f461d942c393171786155c0399314a62f46a4367870d178a037c1d786fb09d610ac7cf53158bca1e1c2188eff0f462f043b286bd25464974407847310ce2f14258862f092a19142ac8bc6a6031b2c09f475f8f264c3c3af8efe9a330e04073812c99d34c049518ce91a324c4e39187c6a6232b9c951530f8f164c3677f87a307761f1c3ba930b8d5a2092984c5cf04194c1e490891f260b1e1c981c3bb0f8e3bfc3d187ad0f561ab4349867aa603117c07381fea5ff20943e052fd83ba4bee22e81fca5f3010c12f46cd872609bc16146c78d8e1b3433d52f784de0b1a97ac36b0e514a8607492a10a514bce36787a2a5e303a40fc52ef904a0eea976cd410bae2d1a975c71f0e3219ea692c55509aa03a40fc880d102221fc44984f70e6214a2691cd231a4a1e1c1dd87af08a54ba601181e102060812973c1d903f54b9625085d0a5c7161c92284faa5c311cc7ab52df8f5221c296ec7ff15ce2234953d2a703f14b6e684873509ed4b66349919525af19a43bd52d58d3e122a969c4df0a3d4b4605780daa59f068c0ea52cd893214e2965c5fb09ed472e1b491caa593135443852c7808a1232962c5cf03a14b0e30c851ca5831a7c24848019002147a95fc495244903e607c8022a57b124434d851ca577083495cc101020a008a452c061114922e624a88b8a56f023c0e752b58f0e1f02959c08f03a94ac62dc85cd03a54abe365867aa55b02548df52ab8b9e0752954c19f03a94a9e2d78526a54b11c48e352a388b6077490e52a18bfa07e294fc4990ad923ae2ed88eaa53b016c161529b8c5e473294cc5cb0a81194606f86508a1f11cc310850f0b114a5e3b2858aa52b01142475293832e03a40dc92919066496a947c5cf040d4a3624a80e9251a496a918d2310b154a3643384b0a51705d49189286a513178c32452878c4605d43b5858a84d306ac13452858c2e147a941c03f01314a063c987c0a4ff13dc93ec883100949ee02b8098917303a445c52798bb211cc0b992470bfa22ca93bc09924eb004c0c452738f5e0eea938c893102149be0728128a4db145c0228490a4d7010406d526989ba19ea1e0c78f07821d8a933c5b310f212c2932c5fd09f1498e0f1820ca4c300ec04c525f8032062292ec4b30a0314042c3525b901e224445c4535a38214d4271525989be146292bc4950a4d495601f848ca4a71a643d0525189ba1872927c0af01c1233e0d688cea49b1794322524b832e07640fc524984ca07e2923c4730b1213c4922c883113903d6310847301ea1622268c4ab09a213c2921c1a500454906239906ca47f1a7c247523d89b614e23c0c7170a551df63c086610ef948ee2f2864ca47317f4293465b8fae196a91bc793077548d62f18644a4671a5424745258e5e1492918c461037148be1378374a41309bc211427384e64822916c0b301c148ae31685db0c8948a637982e8a44f012c351825ea44b13542925223877a106a910c88d0a49487e2ef813f0ff6204c36591daa4031fec4098187091d47ae2e587a2a3b7012424751d584de106a8e3c5e90d9e13342e587a089fb13f430e51b78c5e19128d8c6cf0995465e34a848aa30f1e2c3d048eb8c5a1922470c03b007e166246dc05d0ba1235e24287fa91ab011c2ce48cf834e008a45fc5470df622ee2788525111a2202184c76f061122e631a9200916f17848ed47cf8c6e1f3a45ac63f238d22ce2b991b690a718ac42940a18c7e0282343c23923d511e63438478916308e445d48af8dd2461a456c29923a922ae10991b083fb18dc0fe48a5846e465a16bc23105ad0b6611882d885b708c416d447588ce11d223bc46708ed149e31a85268b1715cc2c545878ae6161a100c6370401)) (q (ReplayFast.packedGroup 6 0xa1476c8eb105120a8414f8e80a64b1adc13e4ebf80c209ea6b1cd6301d22ad2740ce811d7d3b1601d809a9d7b016c13f4e8184fa09ec359805b1d010ce619c8ebc9d27016c746c6b304fd1b963728e8d06a63b12372c349068e3a4a371c6e30dca4c943de53bb88b637d2993c6b704fd3af676283311d250ce631d863f06560ccc19c833f1d7a3a3403080af02291c0e381867aa34b02e48d251898d6e484a2d8c5ed0f45103e0bc9326881b103c2d8840c86cb02e41b282e6805300a48c452f58dce1adc29892f4a77300bc8c453b786d20b9a90ec7a908b618ac0ec921d101a0b4c42d865703e210e417c87bca76b179c10e883e947f290451f8022a767179c10f81d0a677085499d514d8eba0f2a804cfdb201242ec1ec914ca6df080c2324131807204c49b7500187be0f5484c4fdb9fb640041ef90ae9fb70f4c1ea8fdaa7634ec41ef83d521654ec685f83d9229d4ebe2a3854b1c7907163738706813b01640e2809ca75b121428b53ab89821a5401f8490a5c7175497153a98d22494a05bc165016e008a247c03f0d2a13042474b37a752109c2148b36a7532d742158cb8a74f0d74173510193ee282c88089c8a74b003400d80daa1d3116413190e8813b00ec04e4135826a053c29d4d17803a003c0704bc1954e2f040658d16a747072404b53a18422081a9cfc0cb025d2fc62ac864495a31a8412c4a839506033c0648ad095072a0c0668bf0a73b010c12b539b9b3a116c62b5399836604ba9cbc45b08b231129cac36727154e4e058926aa7234464893843521e9433e84b90cf05e6429a9c7cf73219e0bfc853538d86ba4e2a8f7d1ef0de6466c30e538b8de60b929c4c0890102008a9c3c45904c640e29c2d05907a640aa15cc2b904ad4d0e62b934318c14e0e6df8e0d0752379a9c0d38127060bdc17a8f98a70742cc17c8f66a703440c84683011ef14df69be938122420bbc859538185e60bdc84c537f803206429bed10321e60bf4846537b81624d5406d5379847e454621390a89fab45449bc90b707c63f529bcc3e107be40128a8d1511ffa0f948545377a6ee3d9c1778f86a6ef0bd41789098a6eb3de487982fb2119229602081908be718a406781f283eb1adc45241eb83d617cc0fa53738312008c2358598a6e301149b7c0af01b9012e023804b0b314db633586710e514dae332800d0cee06243bd8812a6d30a0c3c886b70f814d9e38991aa8bef2044449880f0c6e17da259c7f9096517de07484950fb617dc29353658e4646aa9aec5db0c5a4d743ae918b26bd4d8e34c877aa6b71fec9ad8812a6c31f4c8c8535f8ef61a7c2cc535d90261fec0b3935b809206229acc0cb0aa604a29abc56f0ada09062ee8240a6ab0104022859881df4d1407745b3912616ca077c0ef238b4d1410582090352471207bc8c70f8d03c607880f700450c960218324a6a702bc0875351904a237e1dd88df0f894d3e30b8516a69b078c104534b8b7a1734266534985fa42429a3d1dd086d4d160ef81a5040d4d0e1d48c6aa6830694422533f85f60c047fb533d89aa14a2249c1750925491e30b87c4955b066455652438352490a292c55109aa1494923533b81f60822995c62f26554ce60658f38a66f1dac6c653358ac2192a5d1c199032e2e8a999ce6b0e2e3602998c0fb04154a3e9478649265f16ec2de882ca51f182c304928f0775236631a88d8a65b178c2b4864ca4cf18d424a9266a657159c325494982ea2522994c0ed262b4c5410053278ed6404a971c62108e64b8a992c88711cd124e311849289871254261532385c60ba41b487ad0f8147c67c982f521f91f968f887e4a62f1bec6eb53078c120eea426c84d0ca5440622c82cd22014bb62de8648a5270bbc17d8f849deb058c0d74d39808e349e350825e8f9b065c3e68f309a4b188426a80f50e86491a261c073252512e626184b90ba11ac635886af0ba1346e2a8850e9a1b39cc5c2c5d70baa2e12674c62109ee49142c543258d3a0c9412f4c3d81fa08125e4c4730b112d1647187bc955b065c63049498c462522426c89f109926a60ed862b03e1269e2148ca4837705c40dd496d9066226a0c9c80710bd06360c9800b031920763eb881d231125260cc876b17911d7e359828283db252469192ed03da1d7c6a243c5878a0ef43bf475f968a086461e8221155a350c31581d9134e26a42f284310ebe1e1c68d8d0d0f524a8c406881105a6195c3f681f1019634c43cf862f23521d943228d270f7a150c2ac80730e960d0c69c41ed9a4625249768ce903da2d2c490891f16921d7e3c983bb0f5617943af41ed9a4625249768ce9043208840f6496b8bca218235dc19703b2175c0b986252462162c44b88a115ce202435d81f883db175c0f6896b12da310c20e8c3703b63c0c61a8c410bca4c3a0f6d30703da10746a585e51de907b698381970bae05cc0f68d1f1a4a46448d488031a5620cc424530795622acc21881ec9a4321c43ff41ed832e07642eb81730c4a17943c5879f0f461d9434992310b16225c4508ae7101207e469081ed02320eec3e388f311ea4c2a924c5d5248d341e074924899d333a45a48b4b0bca4c1a674c2190442175c0b986251a0e310c62084310f0e179467452978eca3bfa683c5d702e618940ec81971a0e2ac469291a91a5601cc93cc7f503713c8e16981ee9a4b) (q (ReplayFast.packedGroup 6 0x108c20d878f0799512e023825ca893197c33087b4a88f059c1e6544599fe4f6aa21c27b04fa0194071523f8bb6210491f93c8a88309fc032841ea87f1bfca1ec387019a3e42363c6ed05d113ee16486c7232913d627a85ef09f550ee707845b1bd1465616482c10d664652a1cd4090c9148ce25e9232884b09d4212543781ce0e0409554358b7612762de841e810b127404284cca867197c337877a8a4f03a4293541da83a4d8aa18c057012d50be5cc8473171150b682f8fcd03663bda0d3c41b0846069c1e6516ba25e45ac39d916ea857065c9785429a762402c7ee942787a6400a53bca7707022d42a12c7930f8d508e2db861ca8431d74a03541f8d321a6c2cf541d8cc219bc38353ef8c6e4fbaa0dc6ed05c903e634e825e81e703cc07c54198d420972a0bce0f08ba36123e5c63b09321f2aa0ac661079d4a7694e82c8a82711749e2500f8efa403a94ed29d01315046034926ea81f03f4104529f899a4a7c265540d83f2502e0728540a81316ec93944e189321382a03c6a10ef5501629e8541093215c2a01c277104950061668438a67b1c5c99e53ff800e002408546598bc6157432c53fd89aa03a40fc92710a4d4b2e2f892caa7f70ba432f825ea7f311b42bc85d0a28f0d843e050cfa19e451c17e82ef222d451e8a582f721f9444e8a3918305e6444a9fbcf930b0a3d0287cd0f905fe0bc488750f9a2720be487c53f5833a05aa962c5bb25894fce7a48f3b05fa3d029f8c23b046e1082436c4cf09921a544364af78aaa151c57b45018ae618843f844ab8a0212aa9f7c1dd25bd4fb60d192b2a5db0824105860b25d94e8e3c9878d07952f260d5820a8a7f03fc391853e8c8f158432385b90b7a14ec30c8204978318845e44a8395062f02249c76b09253ca63148f28a64702e4991528b8bae4a2a0ddc1990375346e2ea8d1a8a1f1754287457580764e8a0b0c57502c14f7e31e93dea60b1a7c9824bf18c5e2fc29d0c19f27414e9e37993a6857300f415c5331842a4cc29f5c5e51dfd4a1e2eb928688f300c423c48b186ce22c29f1c19f27c54f262ed93c8a7d308649474d3987f634e29f3c1a327654f9610f88eaa7c7084442247cb8aee1f2a29ac61d017614d2347c7930d1d22ee26a88ba917f135431388bea60301cc98053e1841e067c0ea86dd165d4f7e2bc846d0bda1e1c2e853dd8df61bf44d053db8bb618b43fd53d388de19c4236866b0ac24f4c29d508988d611bc31785670a2d3cce235846d0cd6198c2f18569098e132404986d29cfb3ccc73e8299054642229ecc62f0c914f5e3c385b0a7ab11ac33a86630bc216643fd81850ef545f63da861ca2f745ec89d873522f94f4e07f87270a7143c67ea900f07a63f82874c6bf21d1432e3938540939b1c5c4e64f339e6643c414590caa7a34f1c88482fd21e94f1e17782f7225d4de631e857908da27263c989c8a6e73e247cf82f31ef54c7e0ed83b8a2a3177c2cc51018bda15e4236878b1393068c2e8490f8bbe11ac9838598915f067c396418f8cf6288c33d88af121e277c5318021139224f48808a0b079a45444fb83a90852063c0078021003a005c2ef8a690f0e0eec3049372831f24f44ef800f0042295c0c781751ff9454633d88af121e008488083cd14c62724007801d002e1e2c53483bb083e18242de879f26e61dfa880c67b27a6298a777c1ab084527264e48a37a7a6282a4e4c2111312277c0108433079a19f4534826d13ed243e531857908da288c534863d0f0e10c4505890f0bda08444b28eff0ba226243b281a313ee487422789ac921f288c2188a0b0f0e003c0108017127a27244c482150776259448787c70c36076c88091511dfe16f42ef85e9041a295c0c58a37013205cc2ab931f1ddd272649e843114161e1c0ee89650c56454477f813f0b7a177c2f48a570daa05cc3e7845d08b6272490489f6a2a31d943bb83b914ad44060398071146e266479bc5e925e522be33d88af1445290e2f68efe915f19ec53193d30cf6298c45789df08ca282c0078021003a005c2278709278e26b437e8a690f0e0eec3e3861b1486272416693d92219290e4d68965001e00741cb83630e46243c06d8209149a03244c480e91e6d22be232867b14c6003c010801d002e0f449e893d314160f3445793d713ee0ea49ea93c7135a44041c99379133122be00783d127a245444e487270f0e0eec304861b115e4f64521915322c60f4c8614a4388d611bc37d86fd148626b418e851ea7b3117422c89890e2227da8a8c38f07260d844d68999083608fc4fb83a922a14f5e534878b0f8d4f561ff801707320e3c4cc82811392109c13190d8a7a710c453453d184be0e6412e53cf86f643ea9e6ca47147611cc52d44e181e6138429d53cb838a1c1c37487c081eb125431485d908e605cc2c480f5112e223429253c98c5a16629dbc0c9019630ea982c59509213bd677a8163000e0622957c6c5255d0ee62eb83b88ddf1ab4377867a9d9f17949824e8f81721bcc9db433986723b04767834b1d1d3b7e56b845b15953b361a58ede858b0a0c16248ad9d523b3417b8ec0845f08bc45653c784720ba433880228fbb3b2417f8eda80f3013c03c87dd10614f160ee8f30a7871a5c15e803d04b54f0635b8280a77f1acc14053bd98ea11cc63753bba77631ea76cc05b05013ac636f82d69d03) (ReplayFast.packedGroup 6 0xadc36a483595fe242c4848835160154f63e38eff07761e8c390869310491e3e3bf875d0f1d54ee91b860924b150060ed9400aa731ea4a00519f8f52467aa9bd2510cf554d61fa832880cf019c13f51a38c56328257ec5e5234520d67678afc8107068404191bc8faf1f5c41a55338c5a238491f55318eea41de348813e99d7081c675820ca0e71e1c3e346df897a122a16cc5e70c990a0636f82d880cb1acc012c025050201942e8473da0e61cf43a49076a0e741cc3989070aa5f186c106552d842e4cb291ac569246952b610e8c9a9187176446152a7832607ca762c0571d89496610f8c9aa3fb223457381d9254d191e2b086468bd702442f5863108f609042b294ad099205f48fe80d524b10fce1f9918aaa571a4c3cb877aaa53004c00c810eaa4f0dac0fa86b702224db439587290066197c412552582ca07a2a91c21b2a430e74232551f846a08dc160551d8cd6198c0c7551b89ee49f40f955199bba380c33e8db4aa2f02e41754eed84363bb2a8ac2c90586016c141551383c649cc8d585cf1d1e0832820d059208210d4827482d8422067c3c3882c816f20b42dd80b6a92b17b405bc1d503a2015c01d80b684bb08d4a4a825caa2300f434b825caa1f0844232550d81720b8aa85d2b7011e362416055098afa15dc0c85387a70e32e2a83c75d0791512e0ee819b08b608021fdc3fb28955416340822f08ea21ac41053098012043a29ac5352611540e2d385af0961166e2f0859a809b177402646f58dea0ba29afc78b241120662f0863126be2062a80c7930bbe4c0aa7fc77f22a21deaa7ed09b217a0a4c84054fb9fae0f7486054f981c64b92a7bc6f505c953d60b887cea1db223457390ec9a1313542a480eb0a523c34684542fa85e2e3a980c16503114b6e2bb857b0efd21fe2ab93008cb31b3c04a86588a4716a429187f08c8f03f432382170c0e182c29d85cd0409209e26a854901d218a406581d903f22054406881110fe1fb496d4521833e084c10540c788ce2084413886b0a421f7c23a80c700f553ce0058009087a0c34174866f079953c6254847486230c4407c4e938bda068c90883770f163cbc43086a5057e3a4c2104ca99952077c9f046f78dee0b9aa77d1a7077553b62f286490c1210baa20c0df11311e3e20d86690f1e5102a75c1ad083d53a60b987cea81b06542e6940ca9cf068c3c593f0a9cb1e4c98954e38d921b0c41254b5911a2b9ca5a52a181d22b9c44687c70e264a82a70c0150036042a46bc7730bbe235a323c2170c8d4fd60f293f4978317545e04525892a1492371c6df0dc54dee2bb937aa6d7007c9b54d258a9634922fbc54d0bed269e0cc89a69173153445c525d8baa4972a6fc79325dd48c62eb923081eb151c07a5299a5321f1aa6ec7130ea9536e13781a6a9b31ea43de54d787e253563ae877ea3d716e48f554d38ed63822a68c0e901ce35e240ac0e9102a14a224dc6c30936131aa67c6b70e515336350877ea9971e243d154c9a55e0b22a63c697298b011c12f54c384e20b1aa48c6c30f45335e34c877e90c7349ca48825e837f218c0df4a9d953a01cc66b54b78e4652daa5fc071297d53062ef8818a97f10ac0df54bd802e0074236810b0a7548e64468ae701d2157e0ff81fd0b5e48e21aac71306a913862af84e0977f15e45df54bb83920b1aa5cc51f0a36136c2b753f587864fd28dfc083237d52de07f855b193b136c29e45998c763272243c4870b3152d607492a1a54216bc29552fb81ce4c02863c1dd218d4a9e26a90ed81d24a9a863c0e725f53cae79590c7051643b2955c5bb255552ce0b9858aa96337bc22d8dca99ff003400f81888b3f204c2cf85dd19fd0d5e41e8356a60b012498254af808e095aa56c5eb03060132212c1ad084952ae5f18175183d51e626a9478a9531a6c34c87faa94f06f43fc8f18902b225440a81f8a94b152c24a80ed2949466e376919aa94b117438b9314a9471be49b982f905fe43d23c0c4950f0152862b2847b0a31527e386905ea93b477421c42db86960b6a95ed2bd0a31526e2f781f0a93302240c081cea92f18a406781f0a8cb51940fe54958cc6008aa49c779292312142cf4887910e217aa47c4db0ab61472a46c0cf1eb5522e06481f0a9134d5406e404d890623849aa804b0099521e1738446a57f151495f548584de520e3c9842280ff11ec2ee91fd00fe13225c1c48527b510963c9842494e729cc2a78557170529ce539854b14e914be29785d08d0b16643428812a903233447252dd81d2135496e81f0a8ff032c93f8f28a8172b9c0cd81dd08b64fbc10084d3281551f63c987c8a8e31a6c24552ad83464ab2a34c555019a51c4a34547b8dfe3d6aa30c5e328c151e624a84d0a8ef17043e048418bb62102a3ac5e30932157426451fd88da47f2a39c553025d51c609587ef111551be3f3812ca8db176c9aa923ea5231254948546b84de0b02a34c555019a519e37f84f6a8cb38ec09553fd8c6e1354074854927fa07e42d494638fe22032a30c55d0c89517e238876527b55176137839506d94cf62a380ed2679516e2a380ed040249c499e5459912622a2a2bc4d5111a21c42d49224a5af197496b54558cc619d43bd54538506127c35b8540a8a3038c140517d8cea19c4237917c8da31ac436850cb8cd611b4338846f2195513e02b810aa89b))))) (q (q (q (ReplayFast.packedGroup 6 0x42ea841d0d321420a3c84150d385120a6c869479d8f3a35223e9c7d303711e56334879529e30f3420f54e9842a119293bc03b24ed519671d887ea5674cbc98150e9805653c269dc21b256534a61c080cb28c93476893832d21bd1e763ce8d46955f1ddc0c449ab802e00840d793f8909b1dac0ba9287085221323cec9ab1dfe1e1c1238d410c4657045a3879d0fee07b4218932f1a3a30fc22e94e8935b1b2c98549ab935a26ac3c38aaf1a52340697783ba955f1e743fb95c1168e43a45579073086234744d689ab0f0e18f41dd86090c361eb43d595c31a761c7c975876106121a4c6808d4103da1e8c943932f112e30fc57390c6ab87155c3fb8713092a03ac29588950fde21faac2c5df0f453c36039849501d615340968f0d0a554bbe3c385e929c61e8a874c9ad13561e1c3ce92ef0cba19a4874877f0bbe1e8c36286ad0f925404ac250e99a461ddc977865d0f3a1fdc4d689ab0f0e570421881ed20e6119498586b7073e0fbc3d1841b075e17a487454e9a9d22f2a977c9ad13561e1cae1877525dd570e2188454853b438c14e90d0ab83351c3c385b1135626b47858693261556161d78d0f1a3a1fdc680950721b30ffc13184270752561486c55bf8aca1472985c78720e64c2c1dd479d8f3a26b44d58d472acf1e1cab3479dab7e1e4ca12955f1a4626b46a395012a7a07b42de879d08c956fe4d589ad1a1e2d1c0cc8d231a8e10c43c38d1d20e654f498987130bd2177c69d8d2903da4cbc2328c3f072e077422d954d155d56f622e88508a6f14dc10655858c7a4c94ac29442a1b7098c86d50e99a1e34748748d28ab77012424655b9833252fa428c62b29e91036428840cab6f09f499286b90f8d56d616a92a2ab67082c10485cf0c360eea86dc45921b52efe00e802103d22efaad8c1d91e0556be03b81730a1d56b636b91d320e94976310925cab5701c40db533584424cd2ad4c0e9296a51ba230c4610379569e10a8710ab4b1894a7455a38c524b72ad0cbf11a7d567e0ec819719491f360ec87cc88231694208559d8dce0cd2acdc50724655666a12879306c2069a281c0450a054c9e1b09326ab2f17843fd5595a58a16c28fac783114500d601a91f484d70144354829904d5564e00880da849702bc1254003887e000aac8c66f0efd563ea19870ea937526c06480cd1821526e57980cf1515408e8118f5105de3d3a811c2fb05e2408aa4cc2ed0e1916366c483f7259a1dfca7f858d00954ba617680dea59b0fdc69350ed8fce1fa487682d3293505ee0cf9499237a07540e8856b010205ec9744bc38bc615745e192cc8abf223c406855ea5e717a43c592f2a41f1194907813eab1b1c4430d8032979303ec5e447eb833e498a0ffc5571a32039c3f387eb15ce219ca8181feab171e2c2f68f2f23c61e7aac4c0cd0e0213d20acc39f011e0562ac3c4950a9a14aaac2c613256916260b98588ab07177c77f558184424732abfc62529654a663919247a48e4a62026c187009955f63bb94c0899f1b3c267557b8bca0864326417f82fe204a654c5ed195155e610e82d8aaef073c9629575898a16c2a69c13f1e161af4a6955738112074a2cdc7770b3555c60b68c9eaadf1a4c35886d4aadb01a420c52dd83b2032c2a492dcaad71c8c3e25569a18e09944d455678bda54f2ab2c76f0ee61db2378c08f03a5138e37884e2aac703ec9a651dda3ba54e2ab0c6950f3517ae0668f5a81af0674396407f81ae18643058565048252842f581652602035403f817e88ff172c26440d78c32182c2b2847f01ae1462267c5e9099d30c6664845d18610fee35083faaabf08ec11b841aa9e31a04a784f2b8df61d52151c2a321060a6479542a3847a0a8c795555d8c6211ec28b555b82121f0430b861b0a82173410655598f1617b4797879f0d2653528dec0952379555e0ce817b0e5955569ef8a30a9a74b14955816d00d2143a81fc56d0b2e15ba812c3d322bd3d4ea698d9c8af715ec1e64d55857e073a67bcae1070235a267ac38915b533ce3b58e5c99e333bc62b40bb8176043a677c76b1921272631e89c891b7068446d4ce799ce4092676c2f921150d3632e834c99cf40fc17a8f52986738c43b58da2967310d41a084091aa91fde67987f7167233dc10f8d228fef1fdc6794bbd8df63ef23fbc7f71a452a863c582488fef06c467b8221043207b45508c33177a48ac0cb8ced19ea339c0d88cf703da48ac2a18bbd043230cc0ec819704422a842f285d900e633c42ac87f719dd339e5de81b119ee07b40b6817110821ddc6734cf1954201cc2ec819719e24bc494685f70e171af43854ced99da15742b18cf1104e33ba67bccf529da33da9f6c5e7043a4fb2357c0a329ee4e2c3e044b78d5e1ac425b84910bbe1b5a953c0c9254d554e15d8846aaa317a436a54ef8f2653bc136554f8c260eea92ec55308e64972aa6c4950a9a03a498a554b8b621a4c5214efd8c4a3bf2aa4c54f2969551e10982d8aa8b17b497942b986320ae29dcc68906024ee2aa1c219041155063c5841eaa7f0ddc908803b03210f163c581a3083e17b44308f2f0d260f12a4ac65d0d661dfc3d053298eca1ef2580c49526512bfe22e941323ba500205bc211033e4e8405b820a9217525410549098bda068c3c5863912d6087c9f3925905b216c490886a50c0a12e434986b10842) (ReplayFast.packedGroup 6 0x98c8755321842a19ac00b878b03562f242118465073e09fa984c43114a54a36235928d0eee4f6c52652918f1648fa946d23324ab11ac007802127924f940c4523f8c7e06ac9fc52338cea19e433186710cd6063a914c5d51e05487e309860f0ba1481e90382fb05ea43da903cf8b05de3df21b2c6ed06c93dee7b48f7b05ee3e7a8e9c44f0369468e180909a954b065c552519d88961c327abc0cf01922bd279ac14d01bd3bd61af92129a874834405467f808e0fd412b40358cfe12a401a4d3f917e2fec69f8b74917f125423988be9a7f15cc31384d50c6a05cc07a8c6f1bd6076469091909a3b1a84a6b44d9861a0fac21e93fa868334741a0832f21a1125e24a849709b134f631a84d510e22cf2695c76529a511862ea8461178134a60c880072611347e7c48f6905de3dea459c0cf019a29fa30ac1db0bb211cc065817311650dd69d8900a83c3085431f80fb2ac64cec998839706ea18540f085bd0b9e009433386b705d20dca1bac21501f6558c99d839706da0dd40f092288ebf0b043af82c89a370a248964d158012097a689c7931a0134460c2859c9a1701249194d05830a55f267dc777108130e60728ca2986f0d8c1d14ba1a70a414259ec88109ed207e020881f03152a9e1b184649347065c413484981be3d5a287c1ab26bd06d628781b48fef01cc074928d24b61af43d187830bee1f6c2fc92f08f3b176442441b59a96348c0da850f0f3a1fdc558822126561c349038d348fef143c3ce93e9188206d43fb862f24b22a9c5a485591a7a230c8d48d2a918703a40cb85572522230a3fbc1170a1e06d43868d350df62f3406f80cb1f3d0916add9255039d06d63ce8245043e07b49158543036a08841bc93e90a1e31045e68ab116922cf43fb8393075e10ac0388d110f265094989871313452cf60cb81d90f3a039c0fc88110fda21fca1b8d2b019646a469a4245836a1e749f4850f11d6350c62082450b76178c2f392731a562d2468f81dd167a4c4c3fb845d04022ac4995839f1a6a2f341d791d30aa256ba100c19701ce51941004b3d8a1e1e7412285e71692178c69593e9188206d41bc8d3d0a962cf4688842b075e0e7c1c98ab10fee01cc38b95a8967b16f42dd9237284a108c3d68361299d0916287879d036a19243178bcd0e1a34d437d8a8f15624cb41cf95ac836b11942878b3d284a34443ce93e9188246ac68f845b03ba088410f81ed25462f345588b492456176c406880f0c56150c16988670f9e3ca40b681b5036634d49e491a917e211c469582451a792cf659e87130f3a4fa42878c41186e1fdc39184651a7a088410f8bcd15622d240ec862b0a9e5524ad487ff174130de287879d27d2310459e8713186e34f42328221043e2f345588b491a12153c69a95a9235201cc6954c37967a1194287879d27d23104110821f03da2ac491580e70ab214c43868bbd1a692f1e3179258974306cc0f74b3d8e26143c59e8ba10e462f1c3fb4c3581963cd25e3c38115612e86287874f0f3a4fa45588c411a7a1d4c232821f296a2f345a488730ffe07643158f2903de34d40da81b323523c646954b3f8a9a4a3259ec79d167708842324b1d8ac255e2025c04b1a4d2a9e3ce922b03da192a552c5d9154701cc94649a3ab5234f23eac625194d14963ea94f8895717542398545092a12aa287cd230f3a143c292821f24b24f9431789a31a8a34dc5e7879d0df61c345478ab3265a34b496a9240951f045ca2049a38f3a267610f94ec91e707640738d288a4b1e7447994ed0a4923d637d94d88a4b1e742f288f30c9218bc30f88eb0a1e1d945e78b4b1a6e35142eb81732966225c450888d1012149467e8ab28a4b1e744758d4502e6175c2f286490c5e34dc30f923b265a15846968d3f0a4a346a479c50f0eca1e74110821903da48ac3bb854311e623d45e78b4b1566310c6828d3703b218ac065885313372014404888311d21bec48fd2cb0f7923d60f687770ede1dcc3ce922b0c5a15dc10c85e50c721e1c3d188f5123e24860068cff247d247e3ce81ed0eee18e410c85770c5a48ac3b9876f0bca1e1c3d188f51d9e00840078189247d23d63c384b9097a1b0ca7f8cff1dea058ca6f800f031123ce3ce81ed2456150c2878777043208842f291a917e2344c218891f11e623d44ce899b187233ec68a95010cfa342a47ac79d0bca1e1c3d186bd0bb201cc4d18ba1178e065c94648f3886223d44798aa3151e2a9ca80867d1549247e2188921123e2c7459d8b3f2a0219f459e49a38f3a17943c387a30d7a30d44d189a51d9d30d62ec8f1910e621d495082d3186a468c61b4d13979e2d2c5598c431a0a34b469f85d900e605c4990450f8f3a17949f5896b027e2f3c68986bd0a1e1b3c696919d169606642ec8d1b044208640f68ab3188618b490f855700e64a34ad04d1b8f3a179491d88eb0c92351431781731a6e346c07a80731a7e1584559519d8f3a4fac09f850f0d9e34b410f925927ca48ec3178d450a86534c69b450f8f3a4fac2f2879f0f1204fc35e896b1a2633e41d7919d1a8a527c10f9259276648ec0ea862f02da150c03484c51a6e143c696549f8f3a17945a5842b03da19243178d370df6527a8ced22b27b61a5425e86d4a1c3467422350d38d4a10823ebc7d705ad0fce3ae83f2a07740ec1509020a107420c89590e1050e)) (q (ReplayFast.packedGroup 6 0x16a410e8f331472291423586710cc624d438386fb24822962489c19703b22c2a477c1fb0b5248cc4b3893f148a28ac7998a3901ea15e452c45a99456298c00b801d0b5204349f48a6a8b5307ec2808a0d1226298c47785a9127e259c33c898b032e07640fc88111126209c5358a45235246ac51c87132b0d23be07280e9131619e60f195428b5348cc0fd88ef1316005c00e810d12fe16a44b38913001e007433c8a4492ff087c51548ef8a02283412a8a628cf303744774579844223aa280c50112ce18ac0ed87a912fe07ec31a86710cea15e433c846d0cd6198c0c78a6b27d2262c5018a590ae6284c49f92590bce18bc4e48a4513f21354a3192a2942715cc31581db0f5218d40b991910ffe2b9c438893909aa244c52282212655280e23588eb126a4f24110893f02da244c8c887ff15ce24e24f7c0d90e1127b610d846493b3083c0cf8b4093af085c99588eb27992686314947e932713542a28629292e033c93f498583ba52924bfc501145525f601981ab2a5d25064469586821f0dac087493983ba50aa48dc00f0042243c1278188922f10a41d48ffc921f1e1c487470f8e1e3f541eb83db29f524163b5870e91e308545e448eda40e427484882f11ed522a62e3879e914f0f7c8274527811e024436a4501a46607ec31a88a70a02149c48193b5043a285c26a85470df625643d481db115223ac50f48a98c4e15cc454888309e211cc9968a128a4f149c4bd819f2aa9149e31c910113da03a4a258811112620340ee87a911da285c26a85490c4e149a476c7a90c7244044f680e92896203432b845b03360774aaa85cf1e1625648d487650c56284c3de87312a991406453850124b218bc4ce8a468a03229c92c860b274218e488081fb0c6a1354476899d0f5225a40ed8501101a263495189fa91df03a461a48eda7ca267452d48a783f623b44778995114e26149f48a5a914f07ec47688ef120a245c26a84e5001e2654010818b0c7210cc31a801d0ae6188445382190442251406e88f103b605cc2a480cb193e3d1c3ff864110e21e9c5df48a7920a18842b981fb11da23bc48b84d50c6a48ec48d894503b605cc3d48601114e20242528f29178223c42b4897c923707ec47688ef120a245c9f4896927d21ea4310857309aa18d40ed8601114e2024252817303b64a1c2f981b5089e279248bc91b27d22502482c1fb11da23bc4ca8939120a24cc48b891a92732614520891784324a6a482c1fb11da23bc4ca8917001e00840c58433003a005c482862f239a08640868a1a920b175c2f2800f003a25fc4ae890501ba086494881db02e63ce44f789a70192275c22789a0922f1794110883f12fe4fa452348ef8bca25ec4979291132a25644f68a1f11de285c48b8903042e20fa48bc5d7033205cc0ed846b23220ee4401876510661e740dc94bf142601a48e3899291df265450f8573125e25640b9862503b60084007818b0c6a13544778903193e4b7c3ff48ef89ca05cc33886630e0e151c37d80f5202a15a450948ed83f627645018995146623bc49c88ed122e188c96e48ef9466135431c88ef1479161e2a2858691df065c4ca81dd03ee179431c8787147626ac304896b284a19143b287130a86205441a83b911dd28f600e802103ee10cc0f481dd0af21ea48be861f13e22452519c99503ee0884ac0932d0c1228ec51989409477179431c8787246e26aa519c96914b603d451d4a0383ba24bc3d4862713e2240c0fb843314621e1c1dd87c70c121c4c4ca92351a7e287a4f8c19727f927660ee81f7086607ec00e801713b2045c074810d1406286c49781970a9e4bc440888930fda46a44f84a1b8c5e179431c86710cea15e4010801d0cd6198c8d481e9132a45f43c389ab12d650943d1877f26da1b541c9844f04de0ba41b64a0393b207740078021003a005c499819725e226544ae880d147e18ac0b98f2293b3003c3388021003a198c00b89d91266280c475818b12ba1c1c51f817323661eec7e649d98bca18bc50d89d91205286e31781f70bca18e42198579004200748e6822103d2265447788ed106a45f494b91b29407285c110890493e3284c24a80730a561cfc09647d780da1f5a4ecc5670c89161e313857308e617549f78881112e13c43dd85868b5318bc64d45278c6a1fc42d4852693870ee44d2c76527d52656235800f00424f2455793da93031e2c15e495f8bbe1ddc2ce41fb83f6286a483c777120d24d631693d483f707ec52849078bc23442387cfd521e20f541ec90c0857b18e42f293f884b70af4a8841fb84b627c40fd86630cea4a343bf896b1499096e0fd928d001e19d40108663149a064412d893527661dfc67c425ba51a292c0fd894913b107ee9468a4b12be096c4c081fb149a18e44b591010eca46cc49a41fb84b626049848a0313e2116c4af928d149619c433195a5126a17b40fd89070436113c4d28a4d107e28f49ee8d170e1e52320fdc25b13024c2450189f108b6257c0cd81db03f6203416989a90192113c4d2425b92be4c2450181db251a292c00786750042198c4ca8907138627c41e78a53126a062c0b98199077246443b28803027e0ff4419844f04b61e743678a3294a720b452949c38f1648fc2f28a4c932b4c24501844f264227c44d282150ce219ac331801708ca0e5c1cf870913860a0c4ca86fd08b2) (ReplayFast.packedGroup 6 0x9b423281671fab121c0e74f6f8bb6185c30986092352147c9aa81890026058c97245ef832e076ca5a88150ffe17bc65046b58cba184c304935b0ff6004c0b1848125c916a6304936b0b521efc3d5877b104a4d6c35a8163243d24862ae92eb0ab224827b1c6950a2d3d1e232839d08a93d0e005809a9e670e3c2324f2388ba080278fc45d0c753c4e10d81a316813c3e2ee868483ff01d40ff4f05a5de15ba780c7870bca4fac75ac6930f453ac665f83a9198938f661081711735064e8c88193233d34fe2ed86849a4b1dcc4204d1f8bc21a1268dc76b1bc5345e010800f08d606248a84d11833e084c1034d03a46a088a673d21b0d4253fa657d5b510bd327e3d587ad0c2618f40d185ed1e5e4bbc95786b12b1515ee2be857a986b156426d926d23f12f262f68860978b14942114bbf843a4ada59cc6fb1789221e3d481db110e10e236fc6950dbd2c2e18681b4875f0b0c14383ae955f11346914aa3a4163ac2535c61328ed290668180d094370fd40c849e382aa052419449cb895229aa027c04f023e01ea4e2c329036918460209508891b18442bb8605257a12324e0c5b5284526fe17682f31b123cfa4ded4a326e60bc488449b9a94644ba4a5c94b05f60bfc17890929297248c7b782ef1f01248e17982fd1ec523de17d82ff1d6923ce1f09024907f1a6496d47278cba197c39347078eba108200bc017003a042a37bc5d513c519c60b68bc08cc738f42aa8ae88c77155447945338c7616fc299861c8c9f02e408545ab8ed6307214ecbe1053a36bc6a98ac111e6315a29cc0130032042a243c2b3090d122e9fb8f8c88df347c237909b05e2423a237c2fb05ea43d2236d02319cd0af615e91450e86452215ec7310e6e450a09cc48b25aa5582087c1fb246604e44e085590c5e192c0fd9233027227042ac846b08de18bc28c846d097e043c0998a1b27d226f209cc9cb0a72043c9198787057a04e44df85ab138a14044de413983f611ac237801d235a51d41018139289d16ae08792330df6198c33884e50e0e14e40fd846b0aa211cc8bb856111ee26f4218821f1372252c30a89228a73272c37d86630ce21394383923303f611ac007801d11d648ec4e285610aba252c06e88f7137e032c2398fa4821f48cc0fd800f08de19c4236801d0cd6198c00b872714821bdc29c810b11ee15644e089bd04321c1c087894a88ef0e1c41f410f81ba193a057c4a908ed018605781370a62018408745238b56148a077c21501dd29ae015950494b708dca934a39892a28e2255c6210955130e2ec84c294b3068ca414159843605622c4c5d70b11294e2ed95328d5f1e4c3574a518f0e552a153c2f3054d136652384d8949b1b9c4054a4b8bae55fa523c3eb29e529163ac952a943711bc50d4a41a19607ea37bd3d303f50c5618a919a817f02fc37b48d78c62235a27dd4c909f509e6aaf8278947f1764a534a3d870e51a251dc63528ad28e62ea8d2490c718c44314a378c4e519a519c6212491286ea5e81fa942718c4a504a0f8c5a51b2506c3f5008e06224d9c7872a964f5c2f683bb20e6182492c89b30e4607ec4ee953c936726cc4d8930a94071e2435985b093f7197433487890d8a56143bf49f983ba431c22e91dc93df065c55149e583b2522a4ebcb5f02e62f8a3f2cfe505ea3d02243c05b264d0aa61b59188854f0cc40548eb0805f00bc3f293b8805f00bc276811d01a105a61f7843f02d21a9a001c00323810a866ce8d53270e363214ecdaf0aaa2b0214dc631090d0a662b593d90add0a4e85f82ff1ed10a468a7840922c50a3e1478291195e0a9c1528f0485230a3c78090d10552438a147c28f05320a441498f1e85330a3c787829922590a3e1478297052a3c4a143c29b050e53f4147829721450a6e4eb829d05360a8486a49d7a10241f41539084850f0a1c1468d1a939b102485449c98cbe56424d7cfd31e763f7417f81b4932b41c4277906a8d133d147a683d71e8500a63448028914f0f64453436986d246924c6c1ab28992606810903507a640da4bfd06520aa411459c903c92d303f49a6493f8e46556a48ac7230212491a3e6c5ed04224aa22f8c1910046068445b44118752116c0ee819b085253d43e685f1082123fe195827d21b5130e2a684c2907f03240954675a742182c92c45a988d6003c010818928aa1672280d3e5132907ee0fd883f0b5214044bb8431131907ee47f81fb127e28c20fdc8ff0b5210c4919898112d207ec33886750cc625fc2258449239a56044d7870924aa27943bf8463122a1bf41c38a5b0ed6452a4c0c195033626044fd497f88d619c4331862d0c5e291c38386fb104e2454110932d279a41b2495c221265923fe2808a0f246616a428089ff107e267435dc787057a25540108017035e24ac51d899512d6182450387652b021aec47f49678bae189440691bb134a52ca41fc83f0b5248cc4bf93e9122a25fc3318671043247343178707001e007406e93e912ce193c4b4497f8a02272241fc5a90a0228dc28085e5042e20fc4b3897f139328c421889fe92ff085c33186710bca20fc383850103f611ac33593e9141e1c9499689d72ac6273437d917892cf291c9f48a16927f10c42d4452b825a1cec29549358d7e3c62477c63122a116a647785a9246611ac23786710cc6159c844862f13de1462477d23311de))) (q (q (ReplayFast.packedGroup 6 0x259e6578b6292cb116c22e8d4c92ab473462a495388b656922fbc5f725e125460ed81710822378c68d83b8929f2d9c5cb83a902f21dac80249298efa33bc595817126864012490c00724e9246e0b8842d2b55103622c8263081923f60ed8267218d11ae24981ff086e11ac47e891b0bda24843d787ab079224a42f693d70c12496430d93a10f561eb44c48c5f130e4abcab38c2d21b2312a494c60924b219f44fa89f72049246e0ff8437092623f4235860924b2186c9d0891b124223fa48dc60924b2186c9d0862b0f5e174c2f0894d1ce61dac0bc858b112e4e0c6f38c9510b2116c8cf48fd8926182492c89dd13be40946df446b8c12496430d93a10f56246c5218a510efe11ac81294e711fa277248dc21b0c12496430d93a103b61eac3098dbf192a2c0c48d867d1a3e379c73987930346509478192291dfa1c4c2e98e4f0ffe55248f08e6c92371eac3d7944704da23fe64a867d1bcd23f64c3867d13e921e61fd8ce6904f076c0b8842910a6200c42593eb0eca194a40ac17902e22dea35dc00924bd19aea0394448b5f3ff4839452b8bbe2052291c76b236510de2d787af1b2210dc62893e91b3510de21b87af0b5e36443c381ff0c5618240ec86bb24b21794ac0850116ae2af46c381970a46117c3358d4f1b324c4c4b392f11b2d148e3d7860924b22d5c0cb864503b21e9c2918d95104e18ec6cb93131a9d148e79888110fda224c40681970a86158c5f88d931b2e1764039954d01d2148c29589ee8d771ebc2d78d9a8cd71ebc4e989d12a02361c30487870bbe20543d5845f20e61db46a745af89261ebc0ff84370f0e16bc304866b24b2560428085e50c8a150c43c81f70d763b3a43cc1d9125223f44f3885110a6117c3ff89b725424c4c500466b8f5e28243d587ad2a3a10dc81281ff086e16bc0ec87af16de214c3ff880320e62b9c25292871c0e560ca8095651b8e3b9c6af45af8f5e19ac43c85af14124fa44ba487994164fa44bb45af886e19ac3c387af0c3618f447f8c69105a41cc5b785af0e22371c4a48ffd1c0d16be3d78437105a2dbc83981ff0c56085456987870f5e1e9c31e92ef1ffa37dc70385d90aae01cc3b592872516227425285af10f2238c25887430f7923fe76784368cd71ebc3358df0902b408c3b9879a8cd71ebc21b89ff0b5727f476744378f5e37cc3d78d9d03fe1ebc304843724b2383221bc7af0c2e2dc4706817127d231ac0ec819710a61ffc4018ae7106612940fc928701ca38242bc8ad501d21e7470191ad1bf107fe3d785ab17ea16ac0ff9073184107fe2d58c21092623fc3d787ab086e246c0ff85ab27ae1ab445a846508aa0e3c40a4437886e19ac24981ff129b2964a1249218f561ebc0d1826d288e074248dc5ab17bd07fe24987ab0f5a23fc10d891b124225344a78a8112a24f5c4d994e30d7a4abc22e8bdd03fe2eca4a8cbe1124323fc48d867d124216ac61049218f56182452193d70d261dfc235902529ce254248dc61b092623fc9d085ab175123fe21b866b962e16ae24984370f5e18249f4925916122c345888b190a0219f45874437886e124e3d78450886f16ac839843711fe246c3c3863d092619ac3368ecf12a5124e2d5849320e5205640a8bd6892710dc2d588ff0926246c3c381b10f561eb4304863d12a64fa42f293eb1e0219144d5877f12421ca24a9c96512c62fa47fe884d183510de24985ab0a0210dc5eb48b588ca0e6422a44378b561e1caaf94250f561ebc0d386b70a02259441290552a82469c005801311fe540460d9287113a1fb46898c091236186c21b8ba92b4e22d45ec8a888a03557c3d5896b1d9e3c04280877e92371ebc5fa895312aa3b3a21bc1dd2abe1e1c0d887a708ba504c406885b237610dc94383a71236550482a882492c341cc3c390349237246c4b049058852194a249c49327d216ac3c3931303f641cc47f81b10f561e9c4b1876d0612063460d86230ed605d494384a511c61ef437e87430e962f2c1c78ffb0d263fd2249c5ab0f0e4c4c0fd907311fe06c43d590a3092624143b6830918362e9c2f28eb517cd24162d587872626428c47f87ab0f5e08dc4a1867d034e2542249c8ff03621eac2bf818d092608ec33282350efe2412249c5ab0f0e4c4c0fd84931d9e2ea2249c7ab0b561e1c98981fb20e61db447f81970f0e124c4a4842d1d9e41545dc948517d1428e0fd85ab0f5e2fd44a98ece8613177c39081fb0f0e1eac30d86090c7a1db418486b510252f9e33e8be6a127036428f4bd981ca21fa47fcbdf0b56253c4a68ece8b5716ac5f0481597722fd41e48be9075223fa2d5cc030b564fa461045ab98421ebc5fb88150efa06c40c68c030f5e1e9c60e85ab1756188c0ba9287112e2284252845515ce1f6447187bd17b22a2c1ce874b1ff52f660cb893928261e7460b8bd9181642263918bc2902b300c3d587af0c1215e469f922b02da150c5fb8bab151619f40ee8beb0f2650943898815182e15749898c0b1e462f6240ac197102a130c26a8c0b23523042842c17517fd41f63c9861b2b4e06ac8e1820d2a52469a835c61b0c12081c9a285bd26b53ad675a8860a0ab16f475a8cf8a06b18f47fe50258f5641cc9eb8a510ddd408e34a86930ff532be22d8caf10dd3ff630d86090bbe091c3d186ad061111ae23593df0386454252cca5929de) (ReplayFast.packedGroup 6 0x11ac67f80212abe043c11d86090f0e177c8a893130f46080448b89f48403007c33680150c26182431e93e90c8a06bc25e92e4821f08d4332823b0f560a72010c0212abe11ac0108cff092607fc21b81db021e26c44e7845913ba249400f80150f56184c304863d27d225c40d795a513b615e42ed922b1a7e4f2447c87870402174425a89d4821f11ac0108cff046a199411d849303fe10dc3d5810f0afe0a763bf870e821f18ac0878269924e24ec9f4867d1231043e11d8171021e245c4f989f527d215e44b988fd11f5043e0b889b5138e10449f4896e804311ac010818d053a2964249843703fe043c134897505d619f45b142eb8c5618240bc82eb11fa19f45b28a6f2b022d9a175c67d169909a6315826910a211746508803094a4a1c6be85011afd09a613485010efa2e5c207845d16a509a63d58b51172a11740bc840f1fe61dfc34c874b2021043e2358021031a0a7452c849303fe10dc0ed861b021e09a41758b29127a2e54ad3876b02f229dc7fd89d11a261df2175d3e90a022caa134c493021e11ac010818d053a29640ff87ab02e209a49f48501284a33bc3be8ffb04e71d2c3a7898b203e406c34886ee84d307fc14e8493021e008421b81db0c56186c4bb8d7d191e295cad381ab106a083465080e5100a1fb443f8e731a263922087c46b0042063414e8a59092607fc21b810f04d21ebc3d583c908d6063424981ff086e076c9f48929104e2622134c1710f5e1eac1e481db0f4e09a41d489771bc109a67ff8fef04d237846ac9287065e225c42c843a84d311644268d7c821f1ebc3d583c9021e2d445b28b95075211640bc8ffe821f1ebc3d583c927d2279c4944021853a29642358493086e1eac3d78021021e09a458f8b290af229b41c0827307922c841d48459223509ce235860904e62caa134c10f08d618241348273173611ac24981ff086e1eac3d686090af2176c69f94250b5219743948bf1171a2d4c78f8a7884d3043c010829d08d6124c0ff84370cfa18ac3d58609169a2d942bc8a6f11fa05b44f38d3e821f11ac3048269021e09ce68b9500821f185c0ff843709260a74134810f0f26008452c846b03b618ac3d587ad0c1232542bc85db245634fca128a97175e16a448d865d204630bc3948bf1235a09cc33592610591043e0b881db0c5621440cb845d1942043c3ff88032a022b9c4198d8303f215e40728ab90f3a53448d68d6e84d3008414e843703fe18ac3d3826919421ffc42c82eb02e21044437845918990bae63095bd1ab509a63d787ab079207fc14e802114b211ac24984370f5a1e9c30487871a2e560c29587650cf6279c0ed8269075210a433e832d18961b1420642699ab256f462f4021853a11ac24981ff086e1ebc304863d27d20bac010890f04d10cb60b8862b075210a41f4884b11c61ef43a58743223d09a60b889d280434fa4315861b0f2609a4ad381ab234e083483e8021194203943e59501100a1fb45818e4f10fe360a175c49327d211ac5cd93e9127a258214ec46b09260a749f482eb14b207fc21b81db157e2d6c6a88dbf13be0e04196818d1b720ee40b987650f763fdc09f869126150cb66df90730f0e277c81a42eb89260a743d782151e8d0a7630481ff092611ac14e833714b210dc0ed87ad0f5e1e9c175833f08ba504cad2880d10b610e41a0833320921d4c3a5832d0662418c832903925ea3eba1a0c4930c7a08846df89df1b721e1c2d7433f92aa088462a433388ba41241999066866f2d74ac08b5a85d7354cac08d50853b29641758341066e11ac0ff843703b60a742358337044a412419f8d52866f11ac19b849286830bac52c846b09260cdc175843714b227bc235849318ae0cde280822508c90bae21b82eb272e259462742eb85d6124c23581ff086e076c19b822513ce0a766a98c5715822d7414e82012352369a19fc38115810cde24987af11690cce199833f2086545c7d742eb88d607fc21b862b05d627fc9cb8d4c85d7296423584930f561ebc3048465044a11544f38a0105d60c8c43c91630f76459a175ca5908d6124c4f38a01224e1ebc3d583c90f5a18241a0951705d61a1c7e086bb21be0cdc4fb434194b211ac24989e71402449c883874b22c627f41998341264a459252cc46b092610dc3d587af0c120a8422a8463060e0e741cc8319035a0f2452c895512ca41648288a0120e647349928d8b080640e252cc7af0f560f2423581ff086e18ac8208ba113fe2964613867d19552966213842d1699280659b8d8c93ff076c22e845918522a44590891b189d27f63d787ab079211ac3d68609021e27dc0c685db295216a407b49f79a7e1df43878d52835b1eac3d78793034e509435b827f002606b4a7849e78bca279a4f7c45d1aa5279e31e87871d9e14044d5495592aa315a487c78720e6345c7fe42a189264fa4235843703fe1ebc30d863d08aa118c1cc8319040e4d1438885cf0f8e0a840b6818d0312003c7fe89d28543186c10385cf0f8e1ebc3d59345079a1c441048ebf265e243c4f3870f1dfe0a82487c7ab0c1218f4342890f1ff9279e2e7877d20aa1dfa4e9cd832706379c22c819293a32e1478149b7a5a2001c9a9440d881a30b245cd1910ffe22345738411032e546456488b91ba526ce0ed8171122e262662e89778ed60ee24bac1710822214422e85231aad)) (q (ReplayFast.packedGroup 6 0x43e2e98685020b39cc2eb8b9a81ef00843c987ab0f5e0094000827304d20804235843703fe536c30480f70d0a174c0ed862b173605c4650880310663384216820281ef076c4e88d0d05d62e5a012c46b0d761ebc3d59447004a1e4c0fd810f0042069c20f88cf008e01043e3959906ce0ca422a402583f6043c01087ab0f5a03dc01287ab04e64d8c3c9846b0c7a04140c6849d0d69080e0db80771df631fa082c69d0f5609cc9b1870f0401009637c81fb04e609a4100810f004207fc31587ab0f5e1e9c3049447284a1db4a0f8025101223a43de81018ed639ca012c273040211ac21b81ff03b63bf44298b968003009430d84930f8e173c1038463004200943e385cf0b76509408781fb053a11ac3d7860908aa04040c694a9000104063d787ab07920084087829d04e6080430d86090d0a05ac3be92bb04a61c3a000c4930042186c01287c70b9e07fc21b846b040209a499d810f03f60a743d78455041a04142dd942503b618ac3d386130c1218f40b6818d03de408c3ff885904064d6c81f87fb00160404351848126e249ec572929d06520004a2882cb05460c22101c1ff0c5600843e3843703b605b40f7880911d21824087829d0b7611ac0c690230f4e1d943de874b0579040630b8609275900963d7802506d200841b1836b02021eac08781fb0eda1c843df861b09264cec1398269040211ac30b86090c7a1154104824d0406069c1e4825d0d0a4d5ca0f816b0bba4aec24482530a2e2b94804425d84ba1ad42ee927723a21b5c143c28f19c10976a038693050e0b0c670424d84e6043c23587ab0c361824103906b265e490ca0386990d0a0104194420989261194139877d08d606343d784550042040408282010f56186c10181a707921c3c0b58253049a0972012c7ab021e00840fd876d0e421efc30d8493267609cc134820108d610dc0ff87ad0f5e185c3d386130c1218f41049199041a0f340d5845508c600940c6877d0e1e0c3419082532372490a012c4550b7a07ec0ed862b0d0a408ca54935b02da0624506859503de00ec02087ff269613ec28f832910b215bc57280250596420c184ceb1087509ce3d787ab0c36124c010878720e64c4c139933b065a0f2408781fb053a11ac184818d04d2080430b860925de41542b7816b25761154129870f20121a6434f851715c90cb60d581a714b60832139c021021e1e1c98981fb053a11ac8398309031a09a410081ff086e076c1398d131d6a41542e9948513a22e54175cc8f19be10b4acf42738f561ebc3d383c904e6076c31581ef100612941758b65250e3782175c62b03b607bc3ff8ae7254626cc594427382e205e44b38b2684d3043c249846b27d2279c24993e90402008423581ff086e076c315860904d24cd43919313248e50945e180e504e605b40f787ff10062b9c41982eb155a07e454b879d18fd0bae595867d16cd09ce3d586091a7e0cb2134c49327d2043c010846b03fe10dc0ed862b0f561ebc3d386090c7a07ec14e865d04d205b4a23818d0af223ac2ed922b204652a40f787ff10122b9c47482730eca501c2ca87bd05d60ccc198856b1ede0cde3c98b6686674a8c59542eb83fe10dc3d3862b04d205b40ed849308d6063447581ef101223a4010810f03f60a742bc922b04e61d943de85950f56501c401884b0c12176c81187af288e080448282eb066346a498b8793084a1b342ba934b083d0bae21b820103fe18ac134816d03b6124c235818d03de200c4258021021e07ec14e8579245609cc3b289050b2a18242ed94a90cba4fa43d7863d0ad63dbc3c988b918c109ce9ed8b83090215aa134c26909264fa4100810f004211ac0ff843703b618ac3d587af0c1234fc19687c70e2609cc6788b971cd205c40f787ff111a552441a82210db24cac72592bf1cb909ce3048d3f0efa2e5c0b88273071e1152139c7131ff62e5c1398fcf1cd208843a985ef106909a624993e90402043c010846b03fe10dc0ed857f031a0bac196931304d10cb63be87ab0f5e1e4c1e4892912a2253a134c76b27d218243e3871304d219242e98f0284d3088477e83b90ffe2e4453c954916550806087849308d6080413482eba7d2279a134c10f004208043c3931320e611ac1848db904d207fc21b81db0c5605cc0f781ff086e00841008787262641cc08781fb0e4220941348803094a18ac2c484711b66076c3d385730c6a1ffc43884d51b5a1ebc175832d0e0a1152196c1fb0c2e1824782851685d707fc3158269100612942c48471004208043c393131b6610dc0ed87a70ae618d43ff887109aa36b4839810f03f61c8441287af0c2e182422a8705212509a62358b5a840311ac5ae81ff086e124c2358021040209a40b98dba853b1eac3d680f78eda03da134cb5d1b7e076c3d587af27d236ec62b81972b4a46cc8c8939b0ffe3634acc846515ce1e4c11081f92626475c0748db48403124c010843703fe080431587ab0f5e18246df93e91a7e15e462b816d15821f3c8c8939b0ffe3634573879312724c4c6da420188d62d72087c7ab0f5a1994336810f13c211ac0878925092607fc21b820113b627749f4850112e2254c4e74201892600843c3931308d6043c67f86090bbe45444ee850104021e8a087c437092611acaaf826908d633fc08787ab0c120a7469f8a5e853b07fc0b884370926) (q (ReplayFast.packedGroup 6 0x1d8415149ef93de396a186c7af061927be4f78c831c3e4fa472f49ef9c3e27bc5c58e5d043e27fa4f7ce5d1c3e27bc41a822113ff53b472f49f7873e11924f7cc0f13de39741398e5e93df27bc6b98e1f13ee33641c9844f022e34c438680df0dfa27f61c380c91f2127de08b8e1f0712113c698870d01be1bf40648f9113e7118c7ad49ef8c56076470f80e724962034169885313ca36ac2278d3093cf05c426149e181923ce2186c1e30c7e49cc18691aa93bf155c07392fb13b738ec92541bf837e397c1b48e76837f076c3d4862b1cee48ec2a1855d0ac21bec72688350bb23ca40398803100a202443388330fda23a49cf87bd070e1d3c6a29503037e113c6de49d58dae0a322dfc18309690cee346833a851f18b42ed92d920460a3a2ccc5d900ee24d2299c5db283a52a414740bb8c5e1662031c0630b7e187429980ba93a74f24283922a902b20548428b1293a30be479049cf9fe244cc1ee911886430c848848f7b05ea42fa4dec9b9136a0bf447949b987a60f5c9c749b59ece426417f90b2875f08141d749b384364ada4d8d37726e9266623782eb07a60f5c48b41b39e823b8c0d98f88932b181c30580c08def188437b498fa82e325a4c6c1db18d1038600c800b01c1242e4858fd2921f08140da446d88da06d2208c17108211a0e48786829317004c00381909313446485482fd229d25de37e905e92eb4ae48e246838d06426a4b9c04100861c3a45cc23f070a426a369c6d3117125c62a8847309e90b8e37e833f05c6413219fc6fd20890b8e1779030840b252c19f40bd85c6543405e820492df00f49e18d27027d259e17f90f292cb25947f4910b07ba43fa4b2c9651fda0f54882496587c60f5c7f3496187ae25424aacfe505fe3cfa4a8d0fd1f0a0bfc88b494f85e63eb249ec93d05e20be47fb493d9e820bcc7a4492983460892172c2e505c6197c68a42e985d2291c12f4927937a26e2025c04b0ff524968a9916307ae45d248cc78b19f2108a19fc33f12320c0467649199eca0bdc7bb48b991724272487d3d1121d245e7b982f1212d243e84782f3217d242e30c82f31fb923f60538aa327711f763ee88fd1d0d241617e93b106eb509c1ba48ff85fa3e641e98f9e91fb23f417e8ed307a63b6a47ecec907a63b1a3eec7dd11fa3adc17f8ea891fb0f4c1808ed2812b025436782c88db305c436c48fb91f623f47f883d9223123f61ef83d31fdd23ee84d90011fa523e600c800b01b516be2d78f8a917344dc17b90f6916b00249bf414b8166052a457c3d71d5522360e488798076062243bc3df1d0d209e06483831ec91f2e0d195408f7f0a4c84d43e587ca3fc41778fe885d3197c330921905d11e568b3900707ca42e23c7c1dd293a4a8a3afc6971b111b662168fd68da71b4c86182ef22191b4e17993488d9b1a8497c46b58562211a351c03d04ad1a1e17b8ff68d074f1c87a46199fd63f9417e8fd08bdf135451945af9f460bf47b545a9a0be14d637e81b4852f113c139428d851a40ec81b428d851a4174144902e851b0a3414b9028835b113c0d643c98792106a295d22328fa0ef41e4c6b7079114060cd945a89f718640f291df0a3d0f2613e827f0f2653aa1e3c69309990a86816905b07a6414a0d6c38f0732112c18c82a1078e33940d69236878f32e467088eb0efa33041e38cc70cfa30ba1e3c8eb268a19d41e3818d0e1d0a8618c844b071e0e6417682a1079213ec82c902b196e0f841ef8ba120d21a947e544fb8f1623ac2f2896b1d6a1e3a1e4c2ed07320e3c22582a104e60c6427d87850792140227dc2ed07320e3c22582a1063214ac9a283c709f514ae1768399071e112c1508319084a17943cf950709f72e8427d4501974232ea150c273054214043c5833b186206b41dd433ba68a06ac105898d0f2a484a150c33b176232b431582a119563a4c5988ca1100612949438cb10d0632ca150c98f08b632d461382a1085d14066648459198509ce3c38273077513ee65d94ed196d12d610d8087039d12760d091be892718c42ef87fa891308440cf890b242d10966168ce1197e33145dc842519c6265c4cc8481a7ae2944985446baa721bf442c843791ba1ef2212c45b19c62cd442895a5196e093c66f44218c624b4a207c21b011e0e7ca8582c10d2e0b1a206d5291a5110269f6821d011e179c69d839f177e06840ce875f008e23ac50d43e989b621da1b5d389039d0da62f28bf086831ebc223433f9296429487d82f51f210cce292842086630b9c05f82e503ce1872017c301005d0cb6810902b0812409a194c5cf0b76055c0aa81d486470c8c194909105f23daa194c30105ee3df2191cfa321860bd488643219ef60be4180908e861b170429a42eb85d60c3489283d3214d0c361f083d721310c267c383d71f250bae899909b07b6446215ed11d22560f5c8a042bb83564aea151d2af027d0a3e9ed91db108109a610988ae84bb46d45e04253919a1d52126c1b504131bf47ad904505ea40c2101c5df0ba1080634b82bb0da507fe4ca8f58821f07ec39493510e4903de34e83231b11009610a940e80431de440940018042000448a846b04e609a4391820103fe10dc5cd8e3d192a1044a128de6800309cc1348201086e000447f87ab004a09cc30480f71e1e18243d5846b04d209cc0878201086e07fc0ed8f031ce5) (ReplayFast.packedGroup 6 0x295e21891ab19221c8cad18e68940f2e14649494d837e1d54110894d140e4cb47264a078eaa0884218932d1c95268e6488431192525363aa8221037e094c4d18a071cee48ec2a185611cd6324c6c0894d24e21e02503c22113de49cc23285bb073a19340da870d029e2816067947a93471d5411086549123086408492ec911f268c64941bf8eaa224412989ef27d22e64705888f106a08649f48e772af6150c50281bf1cd528160ed84d50df62682447c7a903b608649f48e77239a182c3888647265a4cec7358de51c9a360422c8717257e223c42d886f2a72474c6de496b8f0e4c4a448c755112228145038e0b1d9e3822448ca490eaa224452b88350f52094c4f786291e521ffc4048ae711d225ac37d87bd0eca4fac5c5496b8f5218a44b587650ead295e3aa822114ae53b45cc4a57844248ec2b085e50f52094c4f78629161e2c447358a57101a1bec32b92970f792c46110932d1622393437d899323a62ec2588c2212476150cac086090c524ad43898a3b11ba1bec31489a50f792c3e110923b0ac25604304932d246e324c7268e6b032e261432a8d809123292412989ef162220d479487ff15ce2c3c12989ef14922c4441a8f290ffe39dc3d486290eaa509491b87130c122e5444894611cd12e562a48a3a962339dc5cb875504a627bc110932d172a392c5d98c911cd21bec2a88b110ac241c4227870c976718a426a86350f5232445878de3101a116c74f87f0972b088412989ef119648dc3048465089e192432581550e1a1beca1a83ed28592e2e64992a31bc92c9e3c393a92795296698d89a894af376c9518c88949307640ed8c668eab24dc3aa4a35a80a15b250dc1b50e1a037c37f8983870e3e424a6cd81122639aa3aacc1b1c0e076c5ca8e7304a627bc4a68de11306323c52b8a5504a627bc73a87870eaa0eec10a827320e6186c3d688351766032c2aa8f2925de16f44028e49041a1fb4039926e9307076c33e92a31b722034169949723a525367038e730f161ea40ed8b9514ae295412989ef0df639d4a1288cb1a260eec9878e490c361eb43d5943514360e9c6478297036a29644c98d7d2626399a465c001246d1fde0ed9496890318ac0ed92a72a7111ae3d4846a84a7094c5e387f714ae29542408e748fef094c5e38e7286d3522c0da426d84da2532129c25306d218bc94d87f7287239da3fbc25306d24cac41a929b235239dc9f4889086d324dc7398e07172a094c60d8a5714aa39d43aa8c8f06d239242f48d131bc219f46dc8eff0eca113c90e81b48eab1e1c95943699cea1e1c3d48c1b06d2399c9898d7d15fe11740da8851089e36e21b4c1971cea295c52a854b130a35f483982730e261c8438d8bb90ec2113c2328867027e06d41bc88cb0d7a1bf43aa42538fee094c51a83691491094e3fb8253146a18bc8d48221043220d463e8a49086249342a18982949346a4725477f827e1e143bf47f78fee094c51a836917e216ec9398e768fef094c51a8219149210c46498a350c5e292492685430bca094c2188221106a39ac3fb8b98949328d410c8c91172e28d41298e77183a07645c54a3584a624de73a84311ce51fde0cb85d90c6e12543fb48958aae176403980e9126e2a92129c253044220d410c8895235218bc73b8369249a150c6498983973239347358b270bb201cc07489378e6e12c244ac253044220d410c91a911220da40fd898306d207ec3c385e5112a24dc98148958c5e49342a18369235207ec1108835112a28d4767489583f61e1c2f287a30d7a2a945248ece912338245cb8c1d1c96324431585d900e62cc44488b0f101a0b4c58681b5089e2c42448c793284a4c4c3898e6901d212c2129ce071ce62e5452b8a551cea1e1c1298c8f042a0eec1399073106a182430b861b0f5a1eac38992ef1c9217640398bb30b7a083407284b11cce14c438f92eb0ec254c47b1813e8963155c24a95871122225443387ef09621d3c0964bb38f0e3bfc3d186ad0ec1286e0d5842314360832129ce7514ae29541298e491a2617a46f08bb30cfa36e2129c1f7044a39d460d87a903b62e542ec82531bc2269c9518db9101e219c5dc8e67296e35f457f91d29773065c52b8a55130a152c6be859913fe337a5d9c787261920063ba930a84a739d460d862b0f52076c5ca8a5714aa509414b82730e2606d498786fd15fe16f46be9485296e200466f8e67100a0e1435f854b04a52ec66de8de51c9a2ebe2ec89a69717065c110883508621ebc1dd91a90b761e0c7258bf10bb217dc7344b8593be36025b1c45b059a1e3a5abc5e51d9e1e1c78080150cda08dc00682350f461b5404c82c0969b07ac59bce7f025d260e4c18ecf19252cc672589df1afd2c9e5cc8e4d1cd62a946494b218c7e539c8808ca8963f4d1495c820a84db068c3c9842304da509423283ed1fa92c466f1867d1b752afe2f694e726f22afa19fc2cd067d20063c9907304e60eec989871b0e42557c304861703f6043c3b09531027e1a544004b0f9bc64a8c6484b0d83b6522a584c45928012b4e3b28f0a8f0303b43c04abf8bda4c3c1394abda74e0822551d559083d2a4634b86a10f412a261cb89ec9503035479649ff8f0e41cc1dd87210e361eac4ff4969842a25a253bc23f0db129be06481ea94db0e1c0648f8894b3077422e93472825286e35b82a913ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d2529c18d201d283e93b8a5281bb176c316935501ba1aec50748fd85ee23f2491c2ff124504ce09992d0815f1e2c75a40a58d0202ba017c0a5005d20de3d7883682970c4c0a54bb98b9e41521f8c3f1284116263128588878703fc5ff417b8bc20f0a022c0452b35023e047817a818f009c063449788d2125a547c4e5151d19a63349494896f197425b48f1aa3e53220f0c8f103c11636350858c97671a64ac74aa58a9a2a924f2c62b13c92ec60589488974f09041fc8596972f07d416146d1a0461b425cac54714752e2e1f683ef10812e0e3bc8b82825f01cc2a6812e970b061c14d4b3d83461e4c5e24b3b82fa4fd246fcc8b092a31fa1cdc39b03690a7614e88de96430b346a3467ba392438433d490782e23112437c1d7166d1e6e3d4886e891f177c3cd41858eee06121e1c18305350aee940955f0ed9061667c818482ff4804811813e8213177c3bb817e811704240fd85df0f16067c20f83c3084615dc31f85d11946078c08482bb1642149404592b0830b1ddc6828185120e1064247813e966f15dc46b863116634724a9b4b2182fa060c95c482f8f1220bc8e492508907120c2ce4b15842e23aa580d4e7220222da551c0771ca10a4614890e491ab489c46a4a599c1e36141668d4894af08dc11c836c8937159424d4a558b2e1b52524d20d0e110ede31283b6940f11c4503408f811e4aa250dc6352591281e269851693b707640ed8c6a93b3032c12e49d79bd2338c1318d8484bb09740f54333833e18fc2f6820f27c20ccc0ef8c3c93872cdc5864703834201f40ea447d8e06146c28e847d24d11fae3178c3481c7156491e40678ba2038c033410982121faa2bec17913ad0cce0cf85ed0f162c841bb953f13b215f40b3833293471e7c8f187a2876f0edc5e049758f16068c55147b987d60812382c7b909e11c0e38287028de316ec2e786f092d715fc3b5900e8f03152c3c0494d8ab247e2347c1ab0d1d24de3c98eee911f22249a281fb12e9222649f81090b9e082a41dd2730b9e498a41bc1e3088d15262a4894c87fb08144e2418b8476003400f823503160ff225cc4b90a491ff60bc8a388edb1c8c0fd876c8fd31db43aac825256919d60aa851a8c87076c4e1463b8f0e06ac94893f11d9d16666fb854b1c01163e2b391b68ac71c643b093ea8a6f1e1c3e3872303f6557c76744b5933e182c688412d80e61534096441d9a064a221e2c0ff1c61094e99e9271122500ceac681ab0f26158c3218033284a186c29b921e837f166403b87fd10f903fe07f8253183e06fc07f899d1835094e60e80ff837e03fc20e83c5096a24dc91d81bf01fe10c49f1825313de1bec31d844b1512163a31dcde5192618ec22f8d808c77324c6f28d8103b2066c31d945b106a158473543c5883a06fc1e280fe883b107473b458f906a1c3454745018342075220ec1bf01fe107425a84490f5e39cca1c860b08960eec23291ab0f1a4b1445a918b274e0d0225ac21f126d107673b80ff083a24da0c0c181096903fe0df80ff0cea39cc4168e7485b3033c37f82cd06f60c0c41b883b10b222249658b0881ff03fc524825313de06fc16c8835019614046338d5d0aaa18eca1b845f0fd237141698e072ae24f9a280c9ef0a02324c78f8d808a0327bc31485550f521bec3aa821f24b218241368501189232441c093eb27ae4ad43b286bd0e261ef4a408f2a8a03032c78f8a591aad0b660df82d91c16381c4ce8e0885b306fc10d80ff1492094c4f785011926360422e8e75265a39342a88e7705b224242b08de5266639ac0cd8b008a0306fc10d8a4904a627bc2c7899d05b209b42b08c911afe39a46f1845d0a01163e0df8a4904a627bc10d826d0c5235f44478de10f521bec73985ed1dfe1d943de846b11ba350442c844f10de36e207fc0ff12d606fc10f825313de20d40658f330b1d25ae54481be81ff06fc12980ff106a27bc7038755819626a440488e90f5218a437d87bd0eca39d45218e7281ff06fc3aa80ff253239d2447cc8f08b637823aac1fb1ce62954ab38e74837f06fc3aa888f27d2307a447c1bf111e2fcc0df8c1f037e10c460e488f934606fc5d381dd162a065c3aa825313de25ac110839717aa1174a2d888e9347268c4b5c1bf174e20d40ee87a904a627bc3138b1513e230540cb87550aaa25ac60385e328c2157424c8bc30c0e14ec07281f910221fb460f872317aa4ffc68c806910d925ae0df8ba7162a276c4b58bd493b70774791496b84a627bc0df8ba703ba1ea43138b1513e2305460e896b183d268e59d8754911f30542b0923b1839163e4f7870d01be163a0dfc2531346223c0df87550432112c41a865113dd268e0df8755111e094c0f1933b27d2191c3959333043221142de867913de193409b844b233a06d406786ff1f552536065862909aa47f459e488f911e06fc5cb84311731223e12989ef129a20d406581bf0aaa223c50389db1345281e6bf84311b01223e12989ef129a20d42aa8a07019606fc3aa8a571c9a223c2f18e6b0aba19342258a1a9623157432649db81ce276ca1b4b0f88be18ea50dc25313de1c3406f81ed0dfe3e9a503c25313de253441a81bf140e286c2258650940f128c50384311662324250dc94d106a01cc12989ef0aa6128c06581bf089620d412989ef036a1c3406f8a1b0dfe3e9c774839323e5) (ReplayFast.packedGroup 6 0x3ac13293e9025246a407f817502e646a422489db0faa200c41985831c8a322c0cb879c8b0711244ed87d50ffe2b9c2278625235250ac63f8d1918d631042a6831c84cb099473844ad83b2065c6a84265825203ac8d484ad160e23ac10c85830892113c4ed8c991a962794132942a8b0732646e189e71ca512b6583812901d603fc0b991a9095a1df40c6817504323f3c261c76b1b8505d60b98174895b03fc0b9844f036a03240f588050fda394c097c387025d05d66869287114220243ea81eb03b2276c064844b188104a658c80eb2352302c5458c170bb201cc31a854d092a30949f48bab032e03a4261925b02da219c2568471279203fc2b981750b0616143ed8be10f06112422792a117ee2f343f388dd0f5204b409482ff0f790c761c389c281d718bc8d48e3901d6038c2ac84db17e21c8c32585b90b76088c25f9273020e114c18e8d4d25062b845bf8e1919ee155c0398f1081d746a4075822311d60f145bf8c0302e62b8470c8e2b098631e2075cb7f1c7216cc2288d05180607ec8d48a2715c237cc70c8e2b1b9e18ac2ab81db0bb201cc24a819924f2349c0b683c527922e0c238829d095a35a443980eb0e2e25022d9ce390c5e16cc11194388b6738e43d780a30c5e46a431c927303c620ec8d585bb0b821e0c3c8861d01ca191465f84d30a8620dc67a83c516fe15cc2eb8e191c56373c31a849524ae06642d94d05a84a25f452d893699eb2e2c9ae4b998c4633d249cc56122ed238649c8e3b068502665c78627285e2e6427892451a090166470824100b202626aed12f23463e226adc30121390176386943e80b3016402e91ce9aaf032c6f647d38bae05cc3e981ea99f705b40b98cfb1c6535462eb87d502e61f4a1a1c54f0685353e11c8204938703244e142dd94ae0b740114d4d8a2e0c9c28c46d191c215dc04f8099253a0164368481f82e6207c7e64d1b9a362f326a3cf571eb5346e06f8d1b29363e426a2c5550aae384a6a0c1dd13e134ce6d284291ba134c622d8dd89a53500c20d4a0783b218dc1e28a070f5237ca40fc81f1eb529f62158dce940f15cc3128173140e07bc19387ff100621c425284d314fa1622693c5d702e61f4c8c846b99c6238646b48e2b1a22388a25bc4b70d7130ce9dd8dd09493350c9298a4894a730cc529496b97c22c640ba896a91372e043fa8c7a82274f6c16482c1097a1acc08947f5832e076431281730fea226a68fcba7078a18945034d1b979a0e1c5454d1998fe01cc54b454b8a9606fa653c17326c2226a503ca07194d345e1f6841e8bd72f3c38680df0bd534566fc8e091c063584688c717117d34365608c571b4e130c6da45ef9baa37942f78dde9a0b1dac94386f71711340e44f86f699ff153c91c4cd984263362503c803101212945034cf58c4e27ba4e8c9d11dc933662f392a893a327447844a038dfa3bda4d0c9a100e201d45c349a195d601dc53c44b7896e0bdc17a8faa8d7344547c18301212912de86682f91ee10a0e75e86b900b63a341418cd8891b076c4d040a58056029204ec72303f608e414e403f898200fc36a848d013a12da34cc69920ed1d663ac940685073cbc501828299df001cac94863808623e40c48862861f02cc187931887470bb41d14797886238d2393c03d283112ee3cb879909761c9a676c2ed01b501ee028807a9483290416b4ceb8a8215ba469c60911a52d663049284902b20545ac4ce78c164b0a672c7ad0f56063a66fc36120e533663d185e9013d332634b834e8cc7155c33144cfa3d6133a2e8d1ab29ee1f12101c5770405073658d80731819071e0e681c70ba12f463b7824686fb2f445db837d1509331e4fd813e91a3490c10648b18d5e22c2086c2c30d6e5452071c0e30b722fc202fc10d00be234203dc02700f5236e0ba80fe8e4f026c04f85ed11b5017e02f810c86171b9c185835d28360cc43d787270e11330e34d9294998337346b3826319a132fe29891ca86ff33441bf8d66996f2b7c1c48cd0996b2f441c08a849623178c5884cb3a75e390c2a88e54996315445784c479cde1c5c6c24bd39c1e37a422c8d84950f2a1c6b180e701da2b72543ca9318e603ac6234a7f97a62a1c0768a7e97a7039c0748bd2995f2f6c38b8c18995b304c2398c0c99572a140748bfc964338345908d82992733d46654c918df631c259cc6fd1671242e37e86fb1a651a1e37e897e8b3f0fdc1fa859e8c33242c30c82ef0d0d323e9de8c7099131bf47e64a078ae61624503860099072a4c0658c7098fb0bb422a46a38d46095c02381ce98cf2b4446a825698bb280cac5468d842a1a3262ac23f1d3131462b08fa7258e45da627c3d31f0d3136ad18e269893059c4524c458192033c56d4c3d8f16462a61ac0d5116e06740d08a8098631c049714c2f8e1a1bfc547436d84ce492a16ec2dd06e64f041b64c2d82f621ba0adc51d02b6137c5974bb18aee2ec2614c6b313452536ad18e2a863f10fc20f431d8c5e0c7c18e894c984f076c1db4c1f95c601c466a4c1d82da05cca6080fe8cf7164c33d4c1b82e6276260acab308962b5a607c7a91c21302637d8e2283bf1bec5bb41a5834a077c6754c07a25216148994bff81be18c49bd4bf3819e1bfc1814be78c4a18a44f74bdf874a3bca5eec173076d2f6610b80fb25d92f5610b87c2978b4ab42924bbf863a)) (q (ReplayFast.packedGroup 6 0x18ac6d28dd12452066c71981f9101a20441698657112607bcac3925702da1cc42fd93291081099600185e717e207ec31791a90c723cbc5e4878b0346539c18f869325b61ac42928707166109263178003133e2f1c63d41e98006179c5f881fb0c5e2f1ca5691a903d209246018a8512ae2fec5fe878707761eac3d68001157e2bf42cd8be50d7a4abc1e1819b176e175403a8b3e8493000c5e38c0483d318bc001899f178e2e920dccc5d084506ce07481d9019243b423b41958f26553c59e412fa6ce5522075d2a10fce0d0a001c0032656163c11085e516fe000c2c785e52656085c1108567245618bc07584531806281c63c40eb8b1e16ec939858f0bca4cac1108e3881771e0493892fc806717fc3de40038c5e46a405d85e50c8a2fc432481fb006608642318b57000629ec0fd8b570a86179431c8b1b165a07640758b9317122d7c074922901fe15dc0978b4b08962dcc33e8b6910c21e2c3b787a3034e12e43598195082e268c4c291d516a904be02c89e481d7150c224844f0c562e4c5b98b4b01d22c3402cce7f08ed000e31780bb0bca192401991a917e207ec2318b57043201645468aed0bb204bc54c81d900062b2c4d38ac280072a3431785e50c9208640978a9903b246a457685d908c62fc40fd863910c21e2c057955f0eca1e8c96d91b301fe1dbc57d8ac32b3e214c21687ff153e2b9c957924b1226039455d922f000603aa097c62f0bca192410c8a8d08922a640968edf2b4a03fc3bb8c1d0c561f3a096c86115421d948d980fe81d71e2c3d1841b23aa30a202cc62f01761794324803323522fc40fd846316ae0864322854301d607a42ec807300b204bc09681d9032e2254315927902e236da096c5d918c632340cc849518b205c421489a7025a06ea097c1e900e6176431785e50c92086432285430892113c0978197095a03fc3bb93db183a04fc238879d0d7a12ca097c0730a8618ac0da8387138631b202cc0bb006618bc2f2864923522fc40fd846316ae03ac0f4807304321914430878b015e1e8c12492db025e32344ef84ad01fe2f4402c81b50896069c35989a329b635ea02cc62f0c8a150c0648387169a05b44e98059036504be03985e510c209243c587a30d7a1d942ec85430c7206e45528f1910ea21f48dd87d90fde292c07f8bd1025e06d422581a709721acc0ca89a30f3a536c483412f819204ba124c7650f162a841f780ff083e18940b98195246107a631785e50c9208643228bf12352092422781e88493150c6408197036a391c0ec80e925e238ec23b41e99902391c0ec80e92496203416988531b5103ae31780bb0bca192401991a917e207ec2318b570432303407581e918322fb45d68be30852230a0f4cc0d0f161e8c35e8c19154a2eb2075d1a90bca2fc43178649181a112422780eb183217943178649043217645d18073092a2fe40f4957d0eee4f6c0b6813f08e21e7435e87f9095d07a60f6838711c22eb2075c44f00e6118c430878b015e2a841f787a303da106c35986d504de0adc3958387195e3c5a019c62f01761794324822301d600cc49685e502eb2fc4094c1fb1d9d00ce2188451049e00cc41a8a850c862b32019c43108a2093c2f28bf1235204a40ba80730bca2fc40fd81e903b600cc0cc8d51143a3b3a019c62f0bca19140198bf103f627ac76741b9870206e20f4c4310b5505d60fd817483731c5c786417592ae3b3a094c4510bca2fec6f581db1dfe093c3b283b91c2903ae5c080eb08a218bc05d85e50c92088c322854317e246a4602812901ca328c7168ae31c3637446d28d33092a176403981990376269c0b8812d947e1fcc2fe8737244104a67168ae31c36176403984b10e6e1cfc78c8f1d025903ae5c0862f017617943248223180a2b8c31585e517e246a407581291c5a386c6e88cfb1c6618d424a85d900e606640dc927904921fcc2fc91f482532a8471940eb81c6386c6e880730332349c3e98df501922aba071c78b0d561e7c3b283b903b637d205dc62f235203ac094855917e2192c91585b90b76174c10c80ff097e038c05d817516322d74ad88b2a82eb03fc0ba8c99095a56c4577417597562f846058a8b032e01cc94540e389b64c4c1dd93ff0002113c0ba40bb97e216e425f862f0ab2192c10c85b52456136c07191a90892113c0ba800900164ffc0f4871d01761ed4a2488570fd505d609992bc825303ac31791a9025205d45c88b8714f22e7c9f48b2b03b21534315826500022d7491b83bb24522d9c3c680ff033634fc978816d04cd0996224844f16e22d244f287ff15ce4a84951833682eb04a40fd80eb235209949f4817515f22bac54b85d903b2065c1b4840700022b0491b89a71591101e9f48a9723522bac488844917062b5414e898515710da60cb81d915d612542ec8635122203fc2b991b30fea569425687d500d2268454e87ff15ce228c8eb8913080e2ae4564829d07260c76128946a82eb03ac13293e9025218bc8d481752456150c315831d000248dc1dd87c5155a1e0c3c687131a7e05b493b8d0d06d207640f787ff100652d4419879d1c890da65568c7f1916346446f8c610bb21e7431a84290fe639ec451431da7d218ac915854303f646a4224844f1706276c18e819706d250ac0fc8a4f053a53421b4c62b101a0b4c1b4431d9a3231ac18e8c4082eb) (ReplayFast.packedGroup 6 0x38cc2b9808f18f618dc07181291c361754239813115c60c7c58e95791ba238b42a186fb0336135424a83270e161342098c47318f607640988f290aa637443ff880503362b9c44192e72b122abc61941298df604a4571812b8ad255e2094c1d9019615542a48f291c5a201432c91af0fda335407283890255038e63d81d90bca2e0444d8cfb23660edc3b28e1b0f3e04fc3c586cf1ba210ac66a408f80da05fc7198a2f1462179400180e32a8e14841098cd904d204a4654808f1d8905fe3bb834302fd038e6028b8100063894071840b8c8e54b471680f51c35038e602806d170233ec0018e250bca2b8c06580e313b207ac19b8dd11c36200c3b28199094a1f4c2c48069254a307a203c1fd03b20edc5ba85231b3d0ec66268834871b1d944018369894a292a0bfc7770bca000c316817e868748ac9ed84bd027d0cde52588a1101205cc1dc81eb03b63114691844d1aae2b32193c4d5092a1514451888109e10c7ea568605043a4cb42f286391e5e2f240d193ed2add099e58d81cd00e24bcc5dd41319792068c09883f92ad904a6aa38cd9025209a20f4d2d5232e04fa098c78b0f461e7c35e876524b904a61fc84c5027d01b60948e39184a01b42bc80ff00062f9c495813103d22e7cabc85430986394c37b84a511c60b5c0da844b04cd0b5e0678c3083d304c40948003184a38e4036857901fe0884495844f0e1a07a423981b5019e1c045cf95790a86091427a8fa5110a05242528671039d07a64958e52826304a471c8c2500da15e407f800317ce07a42618a4b2366129464c88e30262099e607875683d304a40018c251c7201b42bc8be701fe24ac22781e903690926067870124ca17ca0f4c0cf02e6394c23981e9178217f444e88830e0213e2036c06d160d07f62bf8173102907e606781ef8a8a286c44084f283d311cc0cac1730b1246d42f94113a32a044a0bbc495117504c610c8679108a16f49b781430c9904be26a858680db000c71c806d27ca48ac4758219184a04bc098844b13b63994794880310663264ad18b9f032e370c73881710aba1e747294131a456150c08b81b5293618ac732870102623262097cc251c7201b447582192456150c0018449089e276c3158c0f1cca3ca44028809110623a40da8701025d057e96580c4826327944028809110623a4965812fab120316a2f87bc817727c460c406d9c72000c5cc8c2501fe15cc05d821f025204bc3be80c50896303c0af806d064e4b1c09889db098641e48378f291d4613a46904131843e179c0018521033e04c40ea406d82be38e4612812f0252032c05d821f01fe000c3be806d0f763d7a0afcc25025238e405d821f162212d464c95a31ce1031661281291c7202ec10f8003018904be0018c251c72113c09480bb043e0312094c0031cc902ee71c8c2501fe000c05d818d0efa04a4097815f173e05d60b98fcf26721eec1938fcc82bf0314094412f984a000c71c80bb0252032c07f81170432118c09780df0896276c7948803094a2e7c9438dc2825f1df40c6812f16ba1dac0bc8f4c825f1df40b981eb1e9a3d043ff8cf115ce12b408f924a82531df40c680ff171a36bc67981730bae56c47e78219190902ee71c8c250006113c73280bb018b045c32840bb800638e461284491cca03fc05d8b9f1c22185472940bb9c72309407f8003089239946078b990432276c79485730ffe286c5738b9f193239c492580e5235d01b63be8f5f1eb61daca3892e11b4d01565ae876b25c62e1a016c0cb0c5215cc2c48601143611c42738e2b235e5044a3a400580e651ca001c62f000652b402a8bc7005a2b344cf8a9303d2001457085e717e246a456c806d157e2b14951880d05a6116c19581d90c6e139422884530b360bb431587a9232226a441a93eb0f1e05dc05385730eca1b8c520406d95ba2a4c55a8a87017500b60018bc70bce2fc401680051c562864094402d80aa00140f480030bce2fc40fd862f0c8a150c64d8bc7235200b43c3806d01d206cc69180c5077600049f583f70b5604bc05d89bb1d9d04be3c383bb0f5a1eac30981fb0bce18e476780150cda12844d181c7071a23c2062d1a900062f1c2f38005005a28440ba406d8c5e000c4cf8bc70bce2fc4002802d12f204a2016c055000a07a431780030bce19142a18bf1133e2f1c8d486391be6276c70c8c79092a03a40d981951b9e066c22d93150e2a37cc63c8dcf254620443f6880d10b60b4c22d8e1901d202ec5148a250f521e3c39f91911352467c1a1802d018a0ec43eb4055800a000c3178bc7295a1ebc02a842f15c1015600280030bce2fc45e38055086238aa02ac005086246a40018bc70c5e267c2f381e9000a1ebc05186450a86386463c8dcf03b206cc097819b0776348c3ff87830f1a11342fb85d50c560f140f7816d10310016001862f178e52b457180030bce2fc45e38e2d2352000c5e3862f133e179c322854303d207e471c8249036603a40ec84510b3609946198cff0abe07f43ff885b101e20444498e1b092a1e04ac392571bea1c542fd846909ae46444d4919f145a37447198439005a057c0cd85d505ae17dc418840b000a01b402a426597921e2c0d183ef083d07e63178003178e52b457180030bce2fc45e38e2d03d209240ec862f0006179c3228543178e46a407481b31a46113471c82651c36))) (q (q (ReplayFast.packedGroup 6 0x363c36795b9197506563148221043e2cb454c8c590196155437d817103d6200c4028809094a220c4749287018b13d496580c501fd03a605d808f08c6088410f805d01ea01b42f280030892113c0bf80df03da3d5c38680e9287e1bfc53d8fa3025a3b7a074d43f153102ee04784630442087c02e80f500da000c6438b8f15ea39040ec862b0176112c2278dff1b62104448d8dd925e6337205dcaf51a6e037c3868f570dfa260a02ec06d011e000c609862700ba48ec475854301fe02ec5f1876b01d2303465686f7113a220c0ca8a8d0ac247ec60c4195811e01b402e88eb01fe02ec5f1876b0006304c0748c0d0dee1294471889d110632b491d85430c4e56245e7844b11ea2fe2074c08f00ba23ac07f80bb17c61dac2b980031826189c07a8bad1622306437d84d501d2112c5fc87a927de10da074c08f01ea2eb44958a8d00ba2c4460c80e90006304c26a8627147a2f3a05dc08f00da017447580ff247603d45d68003182611242278bf9017630340f48cad032a15840978c18832b304c5e78701151a037c1c040bb80da023c07a8bad08922fe40ee87a900ba48ec0018c130c4e1794495819516222a3405d8b1a80bb01b404780031826189c07a8bad0bca087c110846316362a340cb81cd17c6099c07f836d01ba1bec02e844b17f21ea433e8bed10c21e2c3b2876f0f461ef40d388dd0d662b9c4d190c704de2f6a02ecc1300ba2f3a1b6c08f00da087c1108a8d01ea2eb458d8197039a2f8c13380ff2456000c60986270aba306426a80e9147a2f3c2258bf90f523502133cb1b12924a2c1338bec839b023c0018c13089e2f3c3808221039a2a32098c629019e04c21b4c0cf03d649f451b431f83b22f7216fcd2b05ad0926475806d011e000c22781e91091086607a808f00da1794001807302e612b410c8c65089611249db8c5303d646d49434219895a076c69383b903321d944308c5a839b023c231821f022e01b4001844f02fe037c386943d03d90656abb83f9027e1e7c26292aa82eb037c386943f036904f60ec836c81eb01b4047821911d6473407f860b01ea05d40ca892b0c8e4cec09e8b89172634445aa4195832a05d407a808f043201b447580ff2af6150c0e68249096a0a6653d8b8916be032c3b586fb25c5092604782491122086403681cd032a05d407a91cd0c161c4447580ff2af6150c0018449089e07a406f870d0df60a641da83f929a60da46ea429994f650bc0658fa484930734047806d043255ec2f28298839b06540ba80f5011e01b410c88eb01fe15cc8e6861f2af6150c001855d096a2e4c53d86fb0c6a135406584f7110206ec5b9844b089215f40c6831e83771ea416f419581ea12d458d417581ea000c25a8b8e81eb023c10c806d239a182c388861f11d603fcabd8543000606c40dd81751256191c99d81cd02e606540c6838d08e62f0444e88a11106202412481b508960edc07a8e05109a36da1dbc6fb0bdd0e363958dd51c8e35c46d486fb0e2e213480e919d1bf50656047806d043223ac07f81bb02ea24ac32391cd0c164cec0e681730e2255ec2a18449089e1bec2f7836908e628cc2fe819503690da66fd8d7105b206d20e6cc0d183232bc45f417580da023c0dd81b104324734305871111d603fcabd85430bca000c0e68369053222441c6818d02ea2b2c5768ac30ed6213416b8c14871b112422780df0e1a1bec44c8acb15762b5c16c8ab286d3023c036821911d603fc0e681730376175c0d891cd0c161c44abd8543000615741b4818d02ea2b2c57d8ac309aa1dac42686fb19d22b5c067844b15650da60e6808f03760864001844f01be1c3437d8d4703690736036808f037606c410c91cd0c161c4447580ff17da2a340cc86fb06d22c4460681cd071a2f8ca55842908c10e36036808f043223ac07f8003195a2a3422781e901be2f3c1c0c70d019a3e921b4c06d011e06ec54686fb04324734305871117da23ac07f85d72af6150c60c84d506d22f8ca55876b109a33a45fc80cd08962f3a1b4c08f03762a3437d82190006113c2f541bb811e01b410c88eb01fe06c48e6860b0e22000c6098dd902e606ec323933b1cb235dc395871706d206346d8842920190da6224844f1bfe34dc38684590dfa45ca0ddc003011e086403691cd0c161c446ec8c1311d603fc4a48db1089e037c69b8f570e1a06ea09ed57b0f9a04f4290434395522b1c56782d9156d05d60658173068607ac1c681748687037c4f081b4863f037c38681b50dfa3d2216fc1db10e106ee0b981eb1eb6200c3dd836882bf31cc51c8c6e82631bfca8d412987023592071c4d50919023e602806d000618ac712808f08a2115c6d280e318f604a470d813102be2b8c58e94ad2af238b431685430df6135471981791465057e0ec80cb0aa607c49148805101238cc44188e90df6057c27a41319c36038c63d81d91b4a28bc51885e5170205c40cb85d9080e329493c8e331a6610b4039922b11d61e2c66a8ae30f462f4495781410ac20b7c716945d04a635aa094cc7b1c4a04a463d8b81083a18b42918e3281c7369412a8b8102e204c4719922b11d6085c57180e30196200c40288330fda220c18f8e1b0bb201cc0dd93591872374218fc5430aba3c947164131970205c494388a11012102c071ccfd15c5023e60280031c4a18ac03685e502fe) (ReplayFast.packedGroup 6 0xbb406f919d08622ce468d84630261023e176805d08ad01b6239862102ed0176047803329da023c074932d11d6017403680331806112407f80c5266a1584304864d0b760eea074c08f006653b400180e9089e023c59c870d01be06d4098d49b1eb503a6074808f11d60174036803312b20f0c4ab8a8517de15cc310855503ba1ea460191cd15fa18241c592b50e26158c31b8cab17fa1354a2c852881d300cc2248130818b03145fb408f811e0884074803315fa3c044ac8957261503d613190d68043509420d955f053a0d9ca549535004103a604782211805023e019800301d205fc224844f043e118c06f870d01ea17941278eff16ae41cc0f683f703f61c8c04741cd8792509207ac0f502fd071e9c585d0838b08141fb8fad12a22a0c16688b282ff03a402e81f700da00cc1118c030f0e093c78587650776189c3d386fb0f7a239c5fd8d03078504c62188c0281d301740fb8033000603a4224844f043e118c06f870d026207ec07a8ecf046a08e410289468263178ca3091af178612642ae87230e32182431693ff29c2543400b886d077607b4a1888c704a2081207ac003089e118c59c870d1a3503a62f1805d03ee01b401980030c72088c601878715fa093caa28b271e161dc40748cb5074a03d4a3091af0932157430293ff038e21b207ac1f7022229fc5de40e98d921b0c84481fb12ae1fa2062cc0b025e305a047d38b0409017602e808f017753b4019405d80ba085c1108ba480bb00cc04788ab00ba25144a18ece80bb00cc1278afd0f0e1794036800327d22c9c37d805d013f4c1c322405d96262a141e187870dbe01745fd856b00e611cc49f8f27196a027c15f913880bb2a144ab89590d921b3c262829d176e0df41d2805c8133179431d8032811f2eac01993e9180501b6019800312b625747678c1080bb01c478a4033800601b404780f500ba02ec91d88eb0a8603fc5f380330132031407481d9026215840bf8db702f21dac37d8195978228cc25285fb168905fe239857309aa05fca6987650dee225c44e8a1b11061c120bfc57d147104c602e800300da023c07a80bb0066026406288eb01fe03a418f923b0a8604c45618a7b02f21dac4ba8bc105ae2b2c44b81b510b2112c56b8edf0f3504c60ec80cb1e52201437d888312e103a6001806d011e03d402e80bb0066026406288eb01fe2f9c91d854318b205e43b58bc105ae129462188e3089623d463640c591d603fc2ea8c872b6236c204cc033011e01b405d88eb01fe15cc001805d17ce48ec2a180f50892113c04c8561018a11cc07481d9063e06d416b80cf0eca1edca6981ef172503a66368c43191a1ea40ed81f8818b01b405d923b01321584047844f089223ac07f80330baa15cc001805d17ce150c07a85e5190e37fc69b8e590f521bf40628b8f121237640cd80e90eca0fe43de92b7039e239c66e806910f624d2074cf0b027e1e0c95586bd00d2499a062c12d1a62569204cc08f089e01b401980bb11d603fc91d854300ba03d404c80c5063e03a455982df14f503a602e80bb011e23ac07f8033013211cc25180cb0491031654c8c4318360b5c6958b2c8133023c22784490066000c02e80bb11d62f9c03680ff01ea321c57a82191bfe34dc5c78b0d12121ffc9888dd88067023c03680bb11d603fc91d854300ba03d400180c5006624ac2b08c811c8236a472381d90df605e43b584d52366026409889751a5a17bc225867d1bf500ce062800300ba02ec4758be7011e01b407f923b0a8603d4074803303b205fc5768ac3162205e43b58afb2366135453d813112ea2acc565844b0cfa2b5a0bfc1d90a86032cad181f1100a202444188e9032a2c440bf8da8832b36dc0bfc6fb0ed6247a019c5431532320462c80cb162205e43b58c8d0df6135427b888b11062024472803303e503a66438af51c8236c40ec8b112b623bf472c85a71a0d0316047806d017623ac07f8573000601745f3923b0a8603d4224844f036a031449585611c8232046fd8e47019e1c040ec80dd8f5234f2062c0bb011e113c0da844900da23ac07f8573000601745f3923b0a8603d47ab80c501ba2a645768ad703b21c0458887a91a7a2bea06ec0bb011e113c0da80c500ba000c61740c580da02ec91d854300ba03d40018c8715ea390458881b31cb102ee02e80f500da023c2f28003043e088405d80e902fe18a40628a9914f62b0c0ec92290bb205c442980ff134e20249158acb11d2150c43087650df61ef42fd87a906d23052062c21f044205fc31484a30196154c0ca81d903e22014404888311d2037414c86fb01890376065862903b207c440287ed100620cc2518197183601cc002879d01fe1d2c39f816d141e03747748eeb1a4a07120bfcc87171e2bd46d881d90c56065c03985d902e249e2074c0bb0946023c2318221043e01740368003089e05fc06f81ed01fe07a47ab80e908e609747c68173070e29ea074c0bb011e088410f805d00062e3c10c8af48177023c110821f00ba03d403680bb0c5203a40ca81d9039a2bb453d8ac30df605c4429813d1006201440480e5094a220c47491af250e2bec07f854709aa0da42788ab308e2112c9ed8ad70eca53620e6c1d90c5217940658f29100620144048833110623a42aa86fb09ea4b2c23887bd0eca21849ed813f01fe1dac2c08da916be)) (q (ReplayFast.packedGroup 6 0x200c252858908e200841dd87c50b82172c3c884c9099a00b43208465036a08049c68208805b0014227844900ba18e494491ef08c607b410280cf07ea07a2010c05d03b218dc00280ff0ae6000c5f386090f4e4a2450d887108c613a42758f91023e2be200bc00500ba03fc0018be700664fa464281d9171a05cc256813d0faa01a40728803094a1624238801728ea491c3918020802f001402e80ff0006113c01993e9190a2e340ec87d50ffe2b9c2568be702e604f40f7801702422bca010c1d917ce05cc09e87d5100620cc579819701ce1e746b6401795e606cc72b400580ba00cc002800308a200841398017295a2c74095862d078a368c7118e190ffa38aa00bcbd50146464c00b83c5245615a463c81d91b46373c5bf8baf1c310086019800504e6017400284510066000c01081f3005a31e2010c0a32326005c1e288eb0c5a0c3411140178afe07f4529400580ba00cc0018005002e0874a568b1d025655e447586090a86008457e92b527d63c041a783f9256d00863158e23181238ac70c83c509aa125423985d5117e28cc268871302da1afc3e086f119a5005e00285e700ba00cc0018639004207dc0ec802d0f0e2bf412793eb1e021dc41fb83f900ea005c04c8835025e287c50e8f2925d61ffc53592b50eaa2b9c30b940d1e0d02669f587651e0207643158099013e24044818ad925d61bec37b92b5094a1e9c5a2409f819615544cd8f288133179c3c3809e802f3c049f586bd0f0e07dcaa286c301322f0c8d787190e46005ca70876081331e1c0fd80991202340204cc1fb03b2568c2aa8f291432333440286fb0eaa0e2446694dc80eb4fac3b88f010f0e179c3158a17142a2b6c4f785730132384c6a2809f25d64ad43e487550c2e327c6f6849f0d8a37242a08ccb1926502c072807528dd027e2b5809e81332b6c50b878703ee5514361849d1996324c3b087550e361c641d28e8d1c3a0444543854f01d63eec1458fb4805b07647118ae102ee032c2aa8f290ffe201457387ed286e35a49b294e51be64a8c6e74021800a179c02e80330006008457e8b2727d63c043b283f904d231c45498c8319221554016824f18de4b8c63a402d92f225ec3c395450d8630ac3b0875507121c6c38c83a502222a1c7de4021806631e4109928e800b000c02e862b0066001401680990042179457e824f164e2dec50f8a1d13de038c70a80f51c4e15843228609256a0e2c2b140f58aa21bec0ec863709aa094c24a89931aca348c2188537072237bca5887a9278a203440887f111263b2c39f922481c700cc1278a1d143e038c57e402180ba076401980031c4628ac5bf8c09078a065c91588eb0bb618b42cf8b8b0a8615a42b08157029a054c70c8e2b02261764129899319a635a469181bf004229f204cc05d005a0014001862b006615fc04c85e50f0e2bf459386bd01762ddc0ef80f502722dd42a884730baa45dc2b0947916f103d6496892f01c71b2498540bb934a46ca04cc1d91c462dfc18f84ad0faa386403488030bc648d42b484a50c1216241dd847108fd00b60028033013202ec127802d18e902ee63c8b1507890266002809900ba00cc001857f017617943c38b2701c604e40168b23191e31bc64881730aa224e40af40e38066000c002857f01762bf4a9686c912f625e498540bb98f22f64a9686470d7102660018c711c4600b610b80ba800b01740198003000a07dc11188eb005a53b41e2402d83ee088c01694ed03ee088c570817716220922016d4ed1c45001612a802d01321bec02e80330006038c1278b7b18ea20d470a8431019615546f789a9091a201426a87ed1c4e001448a812881c72b8463c8b7f1c320f14065922b0c5a15ac18689151be633dc4d48e7f0009026612a802d0df6017401980030bc6038c57e824f164e1b2436786c318ea287c50e8835053a333c1d280991aca0e246e5827d01e9038e5708c79078a1554915862d0aba0c3471580e31be500b612a805d006600b41288ae114e22b642188173184e2b32128c02d04aa1bec02e8033019609241288b75086225c45b5888b101226a2124cb7f18363862016c05d006600b45708a9314e22bf421880990d9e2b345628a9b033210ac653402d805a31e41288b22805b017412a85550df600cc1248d23089a00b43c3930700662bf436186cf0d920174a3081fb04a224b45bc8b330eaa0a741c487131a122d3a128c03300ba000c128402d81962dfc6f9848d03b61ea44d485f50ffe200c4028809094a1fb4016425580ba00cc0018b771c46093c4f78251934a0cda124c03300060bb422980df0e1a20ec8d59513186e1ee441b42199582568c6da41f983b236bc9148e3e811f314c0478b2483e7095422841ef987634bc555942b168507ae3fa91b32b4a4cdc22f84291aa507a649e8f3e82ff2dc45c88b870f521c042a28d3c82ef2534570412f876231d2074cb8d2a76375a062c76b1b6a04bc6d3408f9292316a02ec08f018a0174019800304e615e407f85731256000491b93e901d2496458e861f1822302c2ea8473175618dc0bb8beb182e1bec939819b0f060c9a074c57901fe000491b818d17c22c644b5842917d5023e019808f018a03a402e8001246e4fa4139817797c22eac5fb867d17d503a6225843117990316019805d04e6300a047c05d05da1154019808f0006) (q (ReplayFast.packedGroup 6 0x27946c187ff15ce4a8ca158de729ca39b2002c44f036a001400b8003044a118c5cd844f10ae000c58186f90c56113c224802111f2143442a83870192113c22480031c1a2c34402883906062c8448a8d051cda379c1e7854f223a4e44200913480430e1c064862b089e11240018a6d1f16383458688050fda20e41818305059610d4590823d136224541f68e6d0fca153c9cc4017889e005c47c93a50186000c112846316061bf4315844f0892000c1c391371c1a298c586880510720c0c18282cb086a2c8411e937d122a0a746829414802f1bf40018463002d001622780210e1a037c00281b48043113c0da800308c6113c38680df0dfa005e4fe8b02800b1bf409840038066005c1398017006600144ce8003002e0014019822129d9000e00b80050bca00cc77f83f900ba093c07f844f00062c9c3c393e90c72037c01086fb005a26aca768017000a17940198eff07ee093c227846303da353c767402d8006001422780df002e17940198eff07de1d941278afd0862509429b841b271653b40e682b5038a07b2010c5e51dfe1d9421893e9005a02ec010893112664c3a016c0df152a2c9461d86fd276e05cc7a4402181762d845b6921d1685005e00b80552af2150c0198005005a2c74001805d0042013400092370af203fc5f3892b27d201b4225807518ae31fc3fe8c8a80eb1bec03a808f02f206546fc867d1ba5023e6d38cb91b6a1afc2554075818a3d4a036c0030066017400280170042013437d892b00aa00b436b95790a862c742bc877d01fe115438691ab00ea1c4c036876b22961d3c8c1406d9b4e01b46da40558066001400b8221004215e402e8001246e1954001804d01fe4fa437d80550896023c62b8c6116562134635408f83d62d745b3867d16e101560108005002e15e4019805d031a000c02680ff1256088422a870d036a49cc06785bb08ca19340aa8543285a0152026c001246e15e407f857317ce24ac9f48daf190a38fc6eb8cf302f217540cd91b30b162e3444b8b1d1cae23643c183ba805b088432a84088043001402e80170af203fc495822100664fa40018449089e00840168b1d2af209b42a18655036a276c07f857317ce1c040678d150f5234f46ee82d91af100b60da86ff036a1c344ed8be7019e207c2b98b8702fe11cc2a88c5080430014227844900ba005c495822100664fa40018c851bfa38fc69a87a9005a2e340748b1d0336395c4c28020805b2bfc010c6551ae9005e019800527d20174001801727ca49642f3821f17ce1824326826d009a0084047844b005a2a5c5608ad50cfa2b22016c6fb01964fa44ed854301fe15cc04c8cf1005a4b8c2ae8c7e8133032c9f489db0a86568c0f89519100a1574ab587ed110650dc4b88d6e811f0084026800500ba005c9f2800308aa1c3406f8075036a1df4067943f23ae1bfc7d64021809a001400b821f0bce19342a1803304da01749f280ff27d2000c6d78c851bae07e433e855d1bfa112c010407580660014939878d2356087c13692590c1618249f292c5116a462c9d38446809b001400b821f0bce19342a1803304da4964304805d27ca03fc0018449089e01342ae956b048a01d40da870d019e1bfc06f8fa508e62a3c1a140758066001400b92590c120134ab5844f08924fa402e80031a6a526c6ba8af3190a55a46fe404d80060174002844f01be1c3400b821f0bce19342a1803327d206d4a4d947b004100b664580dd18d500860168c84802f00cc00293e9000618e400b8577245623ac2ed862d08c60084000923717620eec3e285cb0f1a34fc49086bb009a1574ab585310a5a514c299828f0cd61874a92844b08860eba026c6bb0aee15ac271861d02ca4d6c44691df078e1dea010c005002e23ac231862d0bb648ac01993e900ba000c31c8449089e167c5c5870d01be01d4010855d0da2044c04794e50399008603a800300ba001422780df0e1a005c5c5862d0b3e11244758463245600cc9f4856b009a0084047c175152e2b545588ac908b6033c2d740758006001422780df0e1a005c316859f11d6118c2ed922b00664fa431c8c8500ea157436881130dae34d471f8cdb29361bf435f8fa880eb000c002844f002e48ac2a1805d005b2bcc72b81b31a6900860fd9425246e1e4caaf841f0836185c30d88cf272a296c0604017806600149f4805d000603fc00b8001246e008403a802d2ad607ac53c8b67161e2d4a03acb2b18ae2524630402d805a2e44ad18a78805b07642eb8f03043100860478daf0a462e3200bc00500ba03fc0198003089e005c010809900ea00b204cc00301be1c340da8a7900ba032c00286fd13e650fa03acbe7063e05cc09e80e5248e46bc3918aeb01ce35ba010c021005b005c001805d000a113c06f870d00ea00cc00293e9002e000c22780df0e1a118c0f6943f152d008600b8003000a113c386844900ba03fc5f38021005a06d40ec8573019e05fa016c00315ca15ac02e81d901be001407f831f0faa200c252858908e207fc0da8463287e2baa010c05d03b2005c0018005089e037c3868021005a026423181ed0c82033c37e8fa7287e151c53a40998e1a01d650281b4805b178c5f386452512150c0f680cf292e1bf4402888309ee13545c840218bc601740ec8003000a113c06f844901fe2f9c0198173095a04f43ea80690ffe) (ReplayFast.packedGroup 6 0x2cd4594876d08b61bf41c29531226e118c83240a18f0e4c4c0fd90730e421c6c12780ff089e11240508003084a1bf41c280ca8143000c05040cba0e63bfc09f85e9149a3324062846319be16a481e828920610316001912f214a10ac14f8be9095a317a02ec003168e01746874097802e00141278787089e112402a800307761eb404b81c7004a118c0f6809f00e20fbc1fb833526fa1b4c3418401086a03146ac407188c6085483987870776186c30b86091dfe04fc67c85e9149a0d3c664820d040a1a542988070812f005c00290730f0e0eec3d6861b049e03fc227844900aa000c98980672676025c39081fb08c607b403a89a30b7a0834991808f01431d943b0931f12c50096839878707761eb430d932f08ca1e8c1d086ad004a1ca204fd0730892113c3c383bb29ee1eb430d87290d5a0d3409f87a307ee16f4997820d042a118c4db8204812f005c00287870776186c839871b0e424c4c0fd824f089e112402a800303c2019c23181ed00ea268c539856f0b7a08340fa9323011e0fdc3b09083123901d630d86130c121e1c31e85e925de292411a823900e9023e00180050f0e4c4c2b784630776185c30481fb20e6093c227813f03164c2c5268cc90d2a0814038c51701bd019e55395b2802f000c00b80671be1005e00b80031c6a288c3c980550d1e0ef422687af28fa488c2958227286a348c047914706ce032c8c38a910d220b8a033c003002e38d45be806718ee01c46b3845d1802000cad28aa11c5d01c6001806718ee07745be8197086601546688a231c6a005c6008453044e18ac04b8e2f0fea12b40388077054a0aac56f8e170722028482540978006288c0658cd10bbe027c0508e170bb201dc93c816d0b3a204c30480968197557c3ba83ef1a52023a050d55f0d92538c04740978d2a0d3c940408f811e0aea033c01700aa0086010893680a715dc2ef806680435094154897c802f01540268017000631dc6e68b7d19a210ac60087f5049e38ba00bc003009a005c2188df0802f10cc0018dcd16fa0154668842b0332288402687871802114c31581db00a617a40108adf045632dc0388d27036e38bc0b685770eee005c050888f012e2f7a010c00300a630046e68b7d19a210ac0cc87870042359c1bf80e70bd2076c31587a90006288c5108577174e028471080e91c521c5c2a38a3b0196232435e8f2a81d3206c2708607021100866008dcd16fa3344215819914461e1c0d2839101f60084073cca71c5d00862f485770eee028401082dc80a730046e68b7d19a210ac0cc87871c2e039c66886bf00ee17646e6842b0332359c660837f08b20ab4414882b109e014c43d8415037a16b40b68173095e38bc238895e81cf176449f854b1c51038e21587f481971ddc24740bbab6e437a02ac0550176001406580dd8f2604fc3d183ef2869032e02a8793017600141dd955f00061b143658ce4813f1ddc2ef918681330a74a7281fa811f1dc41e04055800602ec002824f01fe023c09f876507ee027c02a898712c646cc49d4055800a0154047813f07ee0fbc3ba844f08921e1c09f81b5000641cc9c5810d08c656741dd8ce50d6e1a1a047c005049e03fc22784490006023c04c898712c628244fa89531275031637e93ce811f1b2c362824f01fe1e1c0da863d07761824309861b0f5a41cc6a1808f0e52009467289c712c6282448689f5127611640b984808177000c71a80bb0f0e04fc3b2824f1c5e49cc0018df116fa4c7c60040bb800638d45118a211359027e3c387a30b7a0eec997861b20e608342318b96811f015411a808e8133001400186c50d961e1c67283ba811f41cc3c383bb0c360e4c02a809d267601d69d2820480db1ea442c806d17ae2ea422f81dd2a7101b642c8ae716124a8c625405d800630fc4a98bca80ab1e1c98981fb13fd01360018e348067113c0da8003184211240018e0d0f52001422784490006298c52f86fd00662c0c0c080ef192a01346f3845b0436000c32a8d8316420dec584885d10be20e441e82d506062fcca2580c31cc2039407681591cda33842ad826306aa3272026c21b04d900ce0018a5f14c60014019826d1bce00b405b8c9480670324001862b04222c3464a87ff2ad22b9c6c192a31bce5094a7287132a9239b2016d31b13c900860c380178bba120a002c0031842113c0da80210892000c7068017000a1ea40ed844f0c56112400194970ffe2b9c0168c9515fe4a8c6c180331bcd00b610a802c80675094a728713172a39b200bc449000638340028003002e3982016d58d2b66379c07280fb01fa360c5908e6d06f62c2422c871706ae217200bc00314be298c3d4802d002e03fc32a8d8315fe013464a4017805a1ea40ed80030faa1ffc42c86551b062bfc5848017192900b60018a5f0f5218ac2318215192a2bfc6c1803300aa03fc31884850ef200b43fd816d07da1f3ca1a845b1bcd01560018a5f0066065c31b87a903b61f5469395a5100601a422d84a51bce16243c984710776182402a8e4f00ee0c7467040558aca347c34884ca809b03bc9978b84806752dc0fd829c805b18c4a494017ab1a379a002c44f036a001400b802180062e6a00bc003160618ac2248003002e56ccac680e51c1a379c3d48b0d0ffe201442c87ed161211dc6c1854f111239b200bc449000632544ed8e0d13f2))))) (q (q (q (ReplayFast.packedGroup 6 0x37042138389208d018e0968de9016e001409681030bda112c6c28bd304c6001474080632071040e2f68103027e1e7c12d92aa825b0a5c05b40f3835a119205bc0031cf209b400180f3192a298c52f80b71cf102ee73c812d1b06098c05d40f38006112c7068de70cfa00146df40ad8b7217340ea406f9bce104464a406b82e2066452e8a61160638349c181db0c561ea48c889a7036e1ffc40185a30b4201bc035885902c2212c079843b0ca60f9c0568769103904be5ad867d165104b66f38d8308b23832095c62b123504a64639272824319841e540538f16014c211410d8d4a1a9c08681d28227409c1ea9028822311ec2cb80e70aca1dbc23e410d80263d0a083c465071e032a081c3fb0e4e073a03bc5ed033e18fc651878b1676041c08184230046014c0c1957280eb067c10786dd0c7e01dc8808074813b001c009809c821309ec14640fd8e5e44fa07dc5bb0f1a1a12031d44304fa15dc03140f584e20d9c97f40f38c5606ea078c6c5198d022ea73808a80db0bfc03640ef800a08ca076c1170cc503ae1b388b081d3001463e40e78bd2126a071c005176503763c28bd08197001422a40c5800a115a05ec00508a102be2898cc28157001441f40a1800a184204fc005057102762f8818881331704417409786f226f2047c60b09f501de0d18b0080eb539c19940738f664382038c3e107c901b64df892280cf1e2478340638f1219a202fc5c500c50176949891680ab27ec96b40339d7e09ec0d49262805b1b3c26740178a22140a007c2ff1ab500160028003001e383c2248e36801f00140018e37000a000c73c80050006308c315844f1a921bf400787a90866299c5328a69030a09942f68e751bd215cc2448c97287600b4582821b03020174aab8e5100660e5c0788055002e1ef42e787850f124aac3b28d3b079e01f409f8ce3277e149c1c29531225e435c201915280ab0e5c02e821b033618dc2b985ed03b618ac3d488dd11ce195c573885927de201c44f944b233e10e405583b305960b4402a89b303a24b140d08bb90b624efc1a7837080ab17542b9862b02da0fe42c585f31e161d9c3c184970fa100ce0018d491bd2325c0168b05033610cca1d863703b618ac5338a691b0a2964235898513da221c3b28e6f09a63c2c07985cb065214ea007c005000638dc00180051cf2000c00287a9173a308c2278d49001e325c57f8d850c5610cc0198cf900aa37a4a1d92a30f9e203460e82d30fee398a02ac0050006308c3c58aa1025a482473a85e919c62a8c256400f800a000c73c80050006308c0ed862b089e352437e8b9d0f52017c3de876500aa37a4007821508c62c1458688031066129403680ff00ce39445d38e630e1a037ca1e406d8332000c2eb81731aa21624adc879d00d211c467191c71ca1003e0018005173a308c315844f1a921ea437e805f0f7a1d9402a8de9033233e42198a6714d201b40078b1f08ca081c1218b05000e0e4c3058b0d19c60424401842b12da39d2036c00317a6296405e904280ab00140018c23089e352402a8861042a17a45828e5100cf0e1c03985571385017e00280031846113c6a488dd11ce21644038b0d160a085402a800f1bd22c246c2405d84363bb45a083f919f101560d5878b084655041f7920f041500ce3b28777263e03fa007c00f03c100860018e36803b000c73c400f872a53a2002c0050042113c01993d714860fe422483f700aa017400e800f20e6071c9d28a4d121d00762318d550741003e02e800500421124227803314860fdc02a8a5127ae41cc98581c7149a007400780db121d017600280210066290c1fc8a5127ae26cc776834f20e50156528882d27ae1e1c2f6863d262641cc0fd930b07760274526801b0c262a2402f8a5708c64e941264021800638d43c380051446288401085b0804b3fdc89c8585229500864008f0a802f1ea437e8ad30f79001600b8005049e03fc22480550006017401280212abe33145058b6f17ea31a43118d130bae05cc0cb81d91bee01dc93c402580ba005c002824f01fe112402a8025000633145b78dc717ea038c634402580ba005c002824f0f0e113c224805507761eb48398067004a071c10a846303da027c38f80710eea0fbc1fb833526fa1b4c1028683274a10044f4882480cf005c00290730f0e0eec3d6861b00ba093c227844900aa000c989806726761c840fd846303da01d44d185990ade16f410681f52646023c1fb87612106264202ec017000a113c02a800300ba0374a1292370042293435686170f5a01b435781cd0e520fb41f783eb1dfe24642dc82a91d7a14ec0da80970dfa0cfca168b50812f000c2318225029a0812036c017089e001402e80dd284a2934aaf80550042093c07f87870892000c989809903f602bc3ba8bb90d2a1a5ca1a89191a2e0efc13a8cdf272a119411281ed040a433c30c8a810b0a242c88790c505de44e202ec01700aa025c050844f000a093c07f805d000601b45b28b5116521ea45b1406d8f52001412780ff0c46000c22484250142113c02e86fd070a03143b2931f0f7a2fa403688dc818b02842278005049e03fc02e878708923bfc09f85b90bd2032c9c58a4d0d5a33241a780c50cbe0eec23183a10e52185c09a8208819741cc00240a1800a1e1c1dd87ab20e6113c12780ff00ba000c050893b16ca) (ReplayFast.packedGroup 6 0x1f60c7805d24e646ac002802d030e06a486190a5217e018c0da84050802421c85980eb274603844a5402d831e000c016812b0006018c4858063036a08fc2318187206101760028003119606fa016c02d00ba0e7c001803b011a042a016c005031e000c0c38463073e018c06f805d0012021473c80f1000e0e4c016857125e61b3c162402d8006063c0c38463073e018c06f805d0012021473c81b500fa00b4024810b837206ea042c063036a2af48d5407d9cf22c1461191b1019203b47ac405d82ea118c0c78005001a000c03e805d02ce06240c885e1010a462c330866f01ba05aa042c0a3259e39e415f8f2e80bb01f40c7839f08c6000c042805d021603b415041bd81923db20b5c1291cf1042e0de85cf2379017603e8063031e0e7c06f839308c6061c0028003036a1aec0c493410a72082415080bf274e14f402e408580c60e7c06f839308c6061c0028003036a15b42b88499037a173c42191bd0d76248410493a7021602fc2a0407d80c6063c1cf80df0726118c0c38005000606d40dc870f00aa06ec0de85bb0b9e17042e385cb148a2e8410480bf088a110c30e86330b224a7c04284c70566106c4c081c502d601f451a41c580c6034c2d48405037f10c46f341bda4e63cdc73c41bb8ae203b480441b980c6063c1cf80df08c6061c0da843d041106de30c90cf07c61a0a0d9d33f27e5064e0c9830122960bec0c941ad9fda0bd47a641ab9fa23f7417c8f3a8353018c29a41a7834e0f641ef93b105ee43fa0d3c37505ee3fa41e98fe6834b2c0c2178b048333018c0da89b5033226ba0cdc19b029606940d38301189e3e220d3d12107a644ba0d2c2fb11fd066e48288fa83330f5414941979d4e23dc742419585fa3e1a0c9cfad05fa3e4a0c7c0630195062e85790c907ae42ea0c3c0630e19061609f86992aa221820a4cfe3068a3fe206dc9991361017657b805d0a9e2bc202ecaf71ca9007e87c8f7e803701748f890a6801b00340018a20801b000c4ee8185030e018c11a801f001a006c11b823b2a3e062c06d840f02920624804875311f5062e11a8063036a19cc11c86650e1208120c2c18b00c606d40c28003132d062e001955f13e9061e0ba80030cee19cc00f800d0036199413c89f500c606d40c28003132e19940318673073e1c2403181b5047208d40c393a50641061e03181b5274a08e411a823b270210041914185846a08dc11d823f084e42e44e69080830318249a7407d82ea08e445e4015802a01f40e7801182ea004404e417f858e531c16041778006063a0bac0032465058618b922c827b0de409e815882bf057c83d834b1f61057e1a883451f6503f607e913b22861ccc8a240fd81fa1d1439c914881fb03f489e4159a2f61d043a69180827b1cec3a8917e826b0f6c81441319e26068c3c581b8825f03247a7412d90c6037a025d227009504461f893630409036646b8a5480df10b445c406380de00140018dc1000601bc0988e79025e1e2c096813d173a05c42258e0f0f52076c3158111000a018c64b8a6714d204d48d9898f10a603fc40480dd0bbe23a4a6d81a70f7a09dc37d89a301b2398a088c15900c5036606c8631022104be031812f02b30854a90413180de04c2097c003089604bc037c00511960014139806e825b1d943b5812c80df04f4031839d29d2112c002800300de308209ed52300c504e6318959681cf11ec0734135973a1f3c64b40ed81da32c457441038d8a530a080c1011b7d02de36294ca81031dfc3d140638006018a035c0810a01018e031839900d602dc3c5810304de143c23289290845040e09a844b00d602dc031810302720a5c002878b0356107c1d392f30c5637047078d85173a2c140ed87a9194205c43ff8805032621643f6843b1ca20d1c43f4139820604d4225806b052e263c227862b1b822e74a7a8c968207112c03580b700c6068c2f6878b17923cbc3e584230d4a0adc8c740b7800a04d4225806b00c60e6413980b708ca08443158b9d1bd2383c6e08199194205c421481db07521ffc40181b7194a213c42580690b4a104c1f38261047a0b0205bc44b00d6041c097406b889e39e4465813500c60a14176844b016e379c6df8b9b085201aa037cde71c1a36fc0378102816f018c1cc950f089602dc6f3413598460a5c610412d848e03fa031c00300c6338c083806319c104ae671810d88623382031c00301e6018c086844b020e2e745828e0f03b604ac0028dc0821b03cc031844b160638340ed80051b7e04ac5cd4063825a39e42f6806303462f24797844b0f96001408695590eba511c353857b03a6002c26084bb0c064542031c12d00c60844225812f9bd2383c0028dc10cfa325a096c10700c608440968de7089e112c05b40f38006308c0798107800a09ca079c003184102ee3c485e92921018e07980bb00c604bc2258135000a041c19d8003173a2c14002898f1b8204ac428898c826b04bc098c003184504be05d812d800a232a05dc00301e604b405d8de8825b112c05d8063173a10ac096838f208e0e24582412d88562f4c82c40bb852e02ea081cb6f000a04ba05dcde70896018c2328005071e02ec2138a00816f383464a867d1b7d018e05b806300060a5c6714063800602dc2f6806303460ddc908878b08962184083828321a5018e05b800500c60e3c1398de9160a)) (q (ReplayFast.packedGroup 6 0x6c07b8c3d0359006e002806300ba1a6438486e70dda04fc0d7800300e2361407c8c2319f21bac374807d005a06d400694c101fe1c3c21f81490a2a006c23183930e5a338c53b8b9c829305d40bf81bc80371dac00d40f9aaa61ad41b7407180e2017467c813f00c61a6438486e7035e01f401681b5000a000c07c81850e1e25bc19295530d6a10645ce8c23183a1a241788148830b017403186990e121bb437481af00fa0d3406580f782ea03dc67c813f005a018c0da8005001a06b42dd844703ca062207cc17500ba05fc031834d10ae00b4002800d019610fc07c8b37231625d40c640f982ea00b402e94c100e205fc03186990e121bac37486e7035e01f442b81b5000a0034001843f184603fc0bc80f9030a14540dec09913821e7a07cc13f01f21ad40058919079506160c283491fb21e541f09012830b3d2c17a8fde80e305d402e817f027e018c34c87090dda1ba40d7807d069a215c01681b5000a003400180cb184606f459b80ff02f2111c0df9559030a24640c686b5056a3fb40388fd0837f462c1e58fe91fda002c1f080f91fa106f60ba8cf9027e00b403181b5000a003421f81e512ca03dc0d685bb03130714289804901b6075c0c4819108c601ac06c41ad848e3c2c0c6417f8b6e22a202ec06300ba032a075c0eb22160f4c88240eb87c20f6c87f405d81d601740df80031cf218f4002806310ae4d8c070802d036a49cc8d580a30f5e30842dd85cf0b821b9c384869b038a462c21f859d0a0a03fc0bc876b035903ae0708063036a017411f81bf000639e431e800510ae4d8c01686ed1016063c93991ab087a1704075870f19c20b0c231830b0c6205fa02ec1bf000639e403180e1037a071c376880b0196018c00191ab00ba10f4075842719c20b0c231832c838f06fc0018e79000a018c42b936301c2063c93991ab01461ebc61085bb0b9e1b9c384869b038a462c2ce80ff02f21dac7f041c580c606d400284470e1e182c0f287fb032222940c6803b01b6118c0ea41bf82ea000c73c800500c60d34006869d0e12209437387c4837b06f403181b5213606fc23786ed10161d3c85e41bf805a14343a990ba837b118c81441bb9d123a9417d8ec083733f441788f3a835f05d41a687090ce61b9c3aa418787ba418200fc18712a2007c2c28954830f0bcc17c848a80db061c0cd83d500da3f920cdc9671ef1061e49e82f305f20f547c341059fe20bfc7a2402d80c606d437e8175012600b40c38005001a000c031810523da1a8469c92cd0012002c01e836b033606bc094c175001a09cca1981288337024c0168063020a47b4002818723ce1194157839308360b944bf410581260214016818703360414002800300c61194078809f23b2073ca1688cb173906bea168b9c820b066c049808500c600140169227030e000c232809f2aa6073ca16813f173a2c5c93987c30b762ca42ce80ff020a56c20d4c43d01e1066e0ba8093005a0014006800300c6362433f918d0cc20a8c0c78e791196000493991ab231616ec0a9844708ca027c9d392ab0d7505fe03188b5274e11920a9c0470c1607940258190821f043c49340ed924e03b41ea810a81e303c40a9914f07ba45c20b5c00505d1054e07883e307aa457a087c0ed07ae452c7d682f1222d03b68908f9905e2440a049c00300c6242c016806301da001436680030126118c0c381b5021e2e744f68c2313fa2c12087c10f0006024c0428171184504ae1ea8f98821f018c01680ed259a002c00391ed000a015435092db1a721b3400180931cf225bc2318187001a06d474b8ef1127a3fdc7a481251fd62c14523821b042a032c1bd87530e9e1cfc6c29015202e40748ea82e10f32291408781af0a5d03b6031802d000a000c0498e7912de118c0428187036a04fc67c86970ebe097c97c8419173a03b45238c2302e21bf4085c93d1fd503b60318005005a000c0498e79027e1a5c12f80ed19f225bc3af8419173a02140c381a911b603c680f900307ae402a076c5df11a9024e231808500c600140169227030e000c06588cb020e000402e9273235630842dd85cb0eb21e340768c670b3a1fec8c6875f2316182c22380eb2a2605fca5d82250d76054c04982e70a7e32cc15e874b124a0a4420290ee81db02140c380050006018c07f817912161dac8ba901f231645c4200915e81c300140018dbe81bf430c2d782fb226d02564da912105f63e62016c02d010b018c0da80e900fa001400184311b7d01f600280031b8100b60c7818700c606d403e802d00ba109c042402d80c606d403e823f005a000c04a89ed1846018c0da80df104e2c1204ac063036a061c03e8003173a10b4042c23f0dfa42fa03ec02d031e061c0018063010a01f448590be80fb000c0c7802d00fa338c0c38e79010a03842328095088610f400280f100c603b40a58f3511f61d4c7ed40ed82ea003403181b5032e1f744da83d5137226bc0c680dd0ee619ea04acc231cf2018c0da821b012a037c582857101da06f2070c07d005a061c03181b5040a037c4f6802d030e018c0da82050006308c00288230c3202360b88b9c810b001403181b5010a081434180df07be18644f6882280fb00b40c78187000a018c0da88cb24e61e3403e808d07a60f7c042937d23161862046c07d005a063c0c38063036a4f44042c43d0335) (q (ReplayFast.packedGroup 6 0x4d4827423b8a1213f211bc0030467018c71b422d8ede165a113c6fd177d05f61f18c88804705f40114085800a000c0428da0844707b428f418f831e02f2102c073040906d680e874b1ff105664a8914b05f23e4a09ec01f004903f607e813d0e8e0562058c2ed0161051e176814682eb05d40da416b85da05aa0a9c2ed02a50886176939c80970bb4025406380c606d200bc2ed002d087e17686da825b0bb4096421d85da33ba10dc2ed10ad086617694ae842f0bb4a62421385da49aa108c2ed17fd070617681c0841b0bb4927420b85da1d7a103c2ed0d990816176833084030bb447c413385da04ca0ffc9e3036907f617686c683f70bb433f41f985da211a0fbc2ed06c907d617692cc83e70bb42c641f185da47b2071c2ed01c507be176850283db0bb491341eb85da554a0f4c2ed15a1079e17692f883cb0bb437a40bf85da02fa0f0c2ed0669077e176938c83bb0bb49d341db85da3a3a0ecc2ed2639075e17692d0839b0bb469c41c785da208a0e2c2ed045906fe17691e4837b0bb48c641bb85da097a0dcc319036906ce18981b4835f0c6c0da41a1860e06d20cac2ed04b1064e176825683130bb417340c585da0312058d26b014222d431880b081bf1e5c71b400f8b5e003c06f4147828e1b6a0c2c23f02ff1bf4818417792ee1bf481883df191103ae075908d212e0f5c847417580c633420afc3d9012a0c040ca415b811a3082065c063019606d2081c6f302ed032e0d989ae80fb040c0ae855b0e4900ce0018c97042a000c00a8b9d00c6032c03e868d12d2558c6f4872b188e10a44fb803313ae439a03bc17500ed03d60ba80f4829305d4468413182ea30b2097c17510dd02660ba8098822b05d459b411382ea2a02086c175054504260ba930a80ff05d403f40e182ea1bba060c17503ad02460ba91c8804705d40114015802a0e7c4f640158006024400a8ce2812300b400a93b5021a063a043cee11ec20a547b440498b6a170c0ea401582ea018c10d89ed050a0014351800d005a000c1cb801b022a00540a381550122021c09d811319ce01240608019116e1244097865f258a39e417381670682032a060c175010e00140068b2f02b62654065863101c21df421e81910e1d01262e7812e802b045400d8063043627b414280050d4600b400183972556073c00a8109033a06840808175000a003430b861b11a62d640a180490046030422294f68213018c10d89ed072e001401682850d46006c08a8015039e4aac0ea85e1021204c490a8b588263000c0804109850a04544f6821b16821b5c0318397000a1a8c0e792ab0026059c20f8108825f234c080401582ea073c955800d050a30d445280151892067420f8b4104f6275208ac175000a00344f6802d043617b43818115028e2a040ce81d4822b006c4f6802d000a0e5c142821b00c60454304860b019618c4098812f0a360504048808727564b0409f41418bda4aac0e781d51e1606748ef412f8bda05542b28329039e268c78583f3116a199ca434115803627b4016821b022a185c4698b592b7e055419481cf260a3c2a08ac175050a27b4016801b025e523c10d85ed0e060014006848900c61a8c0018397036a10bc6c2807d0e5608fc0a0851d017e137c19184b7022a0d4c1a48fb2828327b410d870300c60a1400286a3072e06d40aa814303aa4b3c2e185c904f60cc40af84b6825f17b433384dd2b7e147419489a28227051c33a4101877639e207bc193271d027600d80bd013a10c407b40f981f2229c08940f99f8e3f241e98fc481ef006c02640e581563abc76e83db1da102ae05588af1d7102ae1e983e11da90276001801b1c6d01c62f687a080bb0014001810080b301647d083db1f2901661e983e11f35006e031834d10ae00b40da80050006017434c81af0e1201f437386e90dda006c0558cd70bbe18c4025818f00e2016402080e508c6092c04e80f71b0a0e4c62a8ce2813b05d40208631001a21bc9c980b1013903de3728ec31d9a3a42072c05900e2063c02e806310ae001400d8cd701561a6438486ed0dd21b9c0d7834d08ca05d4020802d0c62018c002800d000604cc1b98d8506722cdc9c9821b2601016600d806310ae001466b80710b2a05b4001805d0d3206bc0c78c230bbe00b4318804b0e121bb437586e7069a06d428c854301ee11bc07c812f01ca0504582805914dd04be0ba88ed00fa0014006800306e636143728b3702d226c41e9812f06920cf4845412fa12a0d1c7dc40f98bbe0014031802d0c62012c23640f7805a018c42b80050036335c318805d0d321c2437580710b2a146400181af1846177c02586ed0dce01f41a681b5001a118c07b8ce3047e03e41cb8a1302aa00440a18d850f4a09fc0af8e7c81f304bc58240f788c6018c0da800307260e7c6c28b0501923d747a883491ea901c60ba800300c6017434c81af031e308c42b80050036335c2ef802d0c62012c38486ed00fa0d340da800d29fe0904289807108c603dc59b81e703ca05241b5808d01f1052667189a3047e1b649628b9c81f3118c0018c2300c606d41cf89e1160903de61185c90e5a2e740b88e9480e305d4002800d08de01c40b48b37037603dc17a82f11d5103de43b8e8280e326c447d846f07a60f540dc401b80c6032c031805d0d321c2437686e9035e01f41a68857000a) (ReplayFast.packedGroup 6 0x1e348c5804f8f0e03ea022c23900e100fe0b58b0a807b171c04c40338dc202a416d4031839a00140fa81ed007a00cc036803f006201e4778403f809e3fda018c1cd03e200140198031007e3474a66806d0cde01fc0fa803d0012081c04280030d4208d40f0805701da04940c480930212011471b8b0503b601f4016409381720b1a036c005007e00c40428003018a09cc057403f806200140f681cd007d01167fb873f036900c6019807f000a081c0f881f5039a1a841f8877d0eb24b5ca1980e9008a038c0bd829b24e650d40184045818a00f40048085046a03b40c491d5008a015c062803102f616fca4d4031810a000c018405782563d22022c0f501a100ce03681f5007a00140f681f10006073435082350eca011402b82c7018a042401680ab0065015e0fa800909b21be40f88085039a02f2022c1cd010a07d400484d90df207c405e81f500120014a19818909b207c403f91d50eb21df402b8045040e02140e680c5019e00540bd949b1e7a0f547ba4045808a01b637c807f000a081c04281cd0d4201b43ae8111000a073435081ed29aa00fe477803e808b00140f68003039a1d9406280c301aa09cc2328093006723bc07f8c23008a2e748d9803281ab030c130807f03ea002426c841b03e200f41638005148a015c06740d1805a09048e840cf810a000c1dd803180622e72061c26103ea002406281f1007a0b1c0028a4500ae0eec055c015008901fe00286a101d204a4002820700f2073404b80c503ea002449384d900fe07c40428465015602f615880b983b2092a055c0ab007a001416380b90f32533414d80928173021400180ab01ba02be07f8179184502ae042800302b5025e082900a80ff001435080c5002a03a40948045800a081c0018b0518460e1c064804480f3073400281ed009f00140279499043623bc66b40718d5a040a030d12106024262027c00528660782022c1cd1e820214022875d1f0e0f547c44045800a07cca668631007f00b4062402f81ce08b403f811480571e2c038402981624ba2008c0450e1e0f44008802b10f2058c014818d0bbe00bc074803b260202ac00680dd00ce0454016402b8056004438781c908c900a600880290e1e00fc0e49026807f00ac008802f0052000c813803f044a0514030403f87a21c3c01d93010d760634446800d042a0524100927b048e165ca4d40318852379a008c011005700a401f8044802300a401780110062025c38783d1216e3be40c582eb12e600ac3dd90b2805700ac03c81c680570a942728513215a1a2c01584a708ea21943f0804f1f6e04cc813409783160bac06d815d03b61d0485a4031805e1c3c1e8803104264ba445a86bb0166165c09c80af26f900c604b802e802302e41e880ab0e1e00bc008803100523be47db82470232000c04e80e9270211140d240b98172055c014902681730f44055870f005e004404bc02900c302744da4045818a00ba008c00d008a053c0a6801100c2052c0e3937d00f300540774061829e035428584ff0a1a044c9be81650c3a015e22281e4808b084c97488b50d76141c09c4031805e00c44b9813703ad00c60148ef9008a0bac152802f006202e40558247012e07dc18a81fd20fe0b04222823b2156106c2028cbd019e2ed2022c02f005200c41ad8143007e0e8a018c031028601144b981d6808b02749c0403f88c6409a018c0db26fa25cc286820c805f00a4001870f013a42cc0178247177e06cc17580eb0e9a062c0188747216201148568ef900560a9439a90b500c6409c0a6822b036200fc0308fb7054e047c03c403f858205d2018c06303fe049a017c029005e42c404e8743216500be04e80c3005e271407580292166000c38783d1027600fc39890b5017a029c0318057215a00c40688117023a3edc08c8154824f0914813411d8a620d8c81f840c80af1a5425e834f07360afc2b78ef90a62009c7db811901a100fe014809d216604ec01780eb014e030c4e2870f0316015c05e80d1004e00c477c90ad057e1a5401f40bd80520274859802f01d6029c03180bd0fc5015e08b8127023a3be48138fb7057e015c2ba413b8e1e1394277813a82ab409c1228ef8827713b48568d0b031500be0d082eb005202743a590b280530f841e98161013a23cc12a8029220a06841294029848e0274479806307a60f84001870f059627140148f1b005e04ec121402f9f7e095c0aa9155005e1ccc1449161090e437212bc063048a415a121c3d307c2090c47e828505120e941af90dc84870cac1d282bf048500a6053809d11e6018c01442438e86090a014c29f0052205c05ed1f7017a0a0212ac161013a23cc5df82538e960baa0b0c3d307c202ac129897304aa0bac17e82ef22be44140b0831510aa1114282425587a60f84062846320ad094e1e983e1048e0c0404e915e84a309441f083d31dad094675d83d71d59091e02c824682a305440a289c481af45341f980d6817b10cc05e424f9d323a741e98e9a849b03041a0424b84960934897912107aa3fda126c24d049e0f547fc872f1fe9093e896872f22610936891872f223d092e12587350e8e40648ac83d522d9092e8b5824b07aa405c39d901c8497455c39d915c8493000c0838e36846f018c05e8431046d091e7b383d71ee509160e4822a84870f4c1f0915a847b03e40424135a0c2)))) (q (q (ReplayFast.packedGroup 6 0xa4047851b2972111c2b78607012601f2027c0470bda000c77f813f19f20afc8d084631c6d011e02384650491011e0078236808b1a4c0704037a0ea41b477b89cb2079007e35d81391169005e0188085002e00dc00f40338dfa00cc4bb403f807e01147e783d520ad01161eb83e31f8d010e651878b0bda078c0cf863f0aee080c045805300be01dc2c98bc4807f413c0c38fc8806f10f401f403382fa41e2011c1830045009e002816727460eea012c0430d2e06ea00bc0f1002e0bfc02289ce803f00c40428927014e009200bc0af0d11004609a805d20660f4c1288010801f031400f8017000e00ac0138033001e0ff41c38036806702143a59428801f009c0158007003a005c00f800f0166084c08b8036801f063c2228443005a021400280030fba003c01980470f7e26d4200804f00de0e1c00a81a4809f001400182731196379a023c2fb05fa3e7c1e98094806706640af80ca803f005c00e80070056009c00f80c5000a0ff402380150402453446583870065011e0c783fd005a02140028003240a1864079817902e203fc5ce8631009e49ca00bc0270056001c02380c5010a001400b8015031e10f41fe8683029a481430c83df214a1d248504017808e0074003802b004e063c0168169000a000c00b877d1cf218c493988cb00ad005e0168085000a063c079843d08820ff434188ad005218641ef81791d4e03fc00b88ee808f0074003802b004e00140068085000603140c7802d11f6015402080a1006e045c10e8201042603048ff88a50166072c0e184470682183c3d88e7900ce04ba01bc041018a00b40c7801d000e00ac01380050006011c01b92d70efa50cc73c8b030b2649cc8d58015028a0fa452293010e520b241a08367050d011e02080c5005a063c00e80070056009c0428005000609cc5828015029a063498085930b2a011c306851680ab031404280f311f6063c219800500060ff46ae87dd001e111402a806107a6100485281970192069400a818d0afe164c2ca80a5213e0cac23c811b10d101be0238e7880ab313c7b24047801a06345ce876f022a01bc02a8ce2803b031400e80070056009c04282eb008e0214002818f087a11041fe868307c20f8c7548fd30052059c00a91fe808f007c867401d800e00ac0138085000a000c00e80c5031e00b40238445087a110c072807f01ee02cc0208ced002a0634318809704a2005c24987fb281239e204bd0c105fa45c203fc085000e063c023843d0056009c02e898907b61d2c85f405d87c20f5c03f4047803a0314016818f000e00ac0138085000a000c1fe90cf0d06028402083d707c204cc9be8c4902ce110421f863123fe04e400a81ef0a0e069475981231d150076003802b004e021400e81b7003f10f40c7401d8e1e0212003c02b004e0214002803103da031405c80b7017a063c07f801d012e001c17f81a8803b009c01580c5005a02e40c7801f017a00140f68b59006207ec023820b031a054c0c8898b027e52ec0b3805d003a111c8c288cb06ce4da204bc085027a10f40228c07012d011602283e307aa4492022cffb07ae3fba012c15907c624f47f2401f817a02e405b800503da00ac062802d16b2009c2dd83bb0b7600140f68031010a063c07f801d035a04fc2f68697003e0094078843d000d007e0c7802d16b2000c17f801f173a1cc4611843d02e63fe43b18044817b02e400281ed005603140168b59004e00c40018493009616ec08040b9818a00b400281ed004e00c4015800d0442079c0c7865d0cbe198434b810d0172017409c8631009604b41f485bb029a49cc39280fc809718c402540b9800a079c110802700621a5c0159185017a444c05c874f229502f618781c5028a0b1a05cc0310e86444a05bc027006200ac05b80b912a2253c0ac40b9810a009c0158031018a02dc05c8927000a000c1f180bd02163e047c88fa303f6085c1058167065e198409f888d07964bdc6c140bd924e02141f1874b1e82082c3a18f8e8173249c087830905e625840cd40b7804e00c40158085031e10f40578689041602dc05c83d71f321d0c7cb40b99f3e1d0c7ce40b79f261d2c7d640af815e3e6c1ea8fa0815f0f8c1ee8f94814f00c40428007015e24f417980a71f5902be0188007010a254479f80a787c6249a003c08505e20bfc003402b80360312003c3d1222e029c7f582170cc2082c888800707ae440c8c581670416011c0f68a0d032200ac09c949b002a0312053c3e32211029621e8443040901ee2f680b680f303241c38b4c80a3173c2dd821f0426074a01ac6fd04123a84108403380062c12013c4630189001e493832122123e7c11880a7010a027c04c89d122d212a401384670d02001c8b89203039a0a14157900b21ca01440198821018e21ac0b780a480670144354823104d608bc1ff82cf037e453c1d583ad0cb5001e04c91690d020214002876500f607ec0ca8193201603c432e8661000e002c01a83cd00f221a421983ff23d247dc13590e504fe3bd41b08fc3006645ba03dc4a9050a0abc87286a90d8212a446088c510d61f7c87480cd00f502ae939806303be1f1a054c207035d026600281ed0371016612380591ed1024e1ae80d280ff42a4756801080fb193c2a0406d817e01b4111407983260654005812080e300e402081ce80db0704004831080af) (ReplayFast.packedGroup 5 0x2140c7843d0012008c0038010801303140c78445087a003c0028463001218f405587c5085e16ec2e785c106ba07743be8759014a164c0e8801e8013063c0078463088a10f4004839706b20e4c1ae81f1005a02140028003049e03e439e80b102da03cc5828543007601a403c4009831e00b40078463088610f404280050006002412780f91cf2002c35d818d031215dc31880728013003c00280a900da07d431880091392062200fc085000a1aec07c401d810a000c0468c22800f008c031801d000e119200ec023087a0214231803f000a008c03181ed043206f41c9802d003e062200cc063000a009409f4013810a004623180108017002c3c581a3031e08dc02380a30846031400a846306ee484402d8018801f0144062400b803a013c0028013229a002ca0c9507087a003c00a80c5013a45340ce83f30bda035c0a881d2801f00740028013229a06741f9802100c6003c3964021803a00140098021000608a406b4021803a00140098021229a541c9a2843100a90086010819f0c7e004c00e85ed000a00343c58f2f2ab21a4c2bb86b1031e024402184228043004c00e800500ea083c06b4013802600743c385b10d26001400681088027004c00a80208027004c12481070bda013c031800f255607542e492110b6201240328bb9015a073c002801d03d2006c016800d0006063c0a0803d00e2075c6768029016a1d6c0488045030202ec675403d80c600ee04280031846338c58280c9047e021a009c0130073018c011c18f0006037a009c0c5031e10c4027802d0036003c0c78005003a1c9c001823d0072006400980831316477c2c994b88033001400e802d009e006c0c78039003200ec39385ed001a026c05d802312ea3b6401e851b0d3e1304040403d801e000c262828d19c5006600c88b523be108201cc01d009e001400680390402087410f80c1013602d445287730b26557401e9574803b013c2f68085000a000c02b8063002a290c785813f19f21e240fc805d003a003c582802d03aa0e0c06c82eb275600b4042870f00c60014079801f028e032402c401d80ae3c2c3c28cf900c62f24002918b003a1cb202ec04f1486000c67140578bda000c77f8e3680ab000c0078232809f0924027805308c63554aca405380c601460078464809f17b400180530f461e1c71b85ed00a61e8c3c285c70b9e013c79783f3013a063c023807b000a003403180150726118c016806b234246f40988089260a22d44e480c100a206245ac844680a7013c04e818f008e01ec2f68005001a000c36782bf0d964c14048824900c610c400a839308c61f34016806b2422468405680d70b92)) (q (ReplayFast.packedGroup 3 0x7ac005813f039a006c00e8c888013000406281b88003000403180031c6a08dc000c0c500a60314015800708c608240008463005600240bb80848013063c2318007000a003400180410012003c0168015029e06349808341088e39e43078181002600bc982400f800a0214001820123fe002c0c28ce08013001c0028441240a312400a85e1006900062318007000a0034001818f0012002c73c9273000216ec96292ab00d6009c044824c80130e7c231802b000e001400780090d76084c104400f800e0214002817f041225dc1ef9205191100260158007010a50a40d3822703560c841ea9380800f00e4062801b001e) (q (ReplayFast.packedGroup 2 0x1a004c20b027d001e083804c800b0024005801b005a041c23180010372027c0428005000e49cc2dd87592556012c0c68032800f002c08380031c1a002401684e50016006c0838463000206e400281eb0132027c00380030dfa0cfc83a8977140600dc15582af19c1002e0018e790012118c00081b9000a) (ReplayFast.packedGroup 1 0xc0038e370036001c0018e79000a000403180310032001400080310012005a003c00500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33152 : (runProg 6 (evenMask 217) (s33152,get4 s33152 0) p33152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h92 h94 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s33152 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7242,(R u1 Z5 1)⟩,⟨Z750,Z4526,Z750,Z750⟩,⟨Z1361,(R (R (R Z5152 u32 32) u48 48) u78 78),Z1361,Z1361⟩,⟨(R u45 Z2312 45),(R Z5733 u48 48),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z175,Z3671,(R Z7401 u92 92),Z175⟩,⟨Z986,(R Z4755 u78 78),Z986,Z986⟩,⟨Z1771,(R Z5284 u63 63),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,(R Z4010 u32 32),(R Z7580 u95 95),Z340⟩,⟨Z1114,(R Z4893 u63 63),Z1114,Z1114⟩,⟨Z1975,(R Z5438 u48 48),Z1975,Z1975⟩,⟨(R u62 Z2754 62),(R Z6796 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z499,Z4228,Z7843,Z499⟩,⟨(R u56 Z1211 56),(R (R Z5020 u32 32) u63 63),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2169,(R Z5576 u63 63),Z2169,Z2169⟩,⟨(R Z2998 u126 126),Z6967,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z7293 u16 16),(R u65 Z32 65)⟩,⟨Z823,(R (R Z4570 u32 32) u48 48),Z823,Z823⟩,⟨(R Z1410 u92 92),(R (R (R Z5184 u48 48) u60 60) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z5763 u32 32) u48 48),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z193,Z3715,Z7428,Z193⟩,⟨Z1004,Z4799,Z1004,Z1004⟩,⟨Z1833,Z5321,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z6280 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z4064,Z7639,Z360⟩,⟨(R u94 Z1138 94),Z4925,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1995,(R Z5463 u63 63),Z1995,Z1995⟩,⟨Z2831,(R Z6844 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z547 107),Z4340,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1250 u120 120),(R Z5058 u78 78),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u43 Z2210 43),(R (R Z5612 u32 32) u48 48),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3102 u92 92),(R Z6999 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R (R Z7322 u16 16) u92 92),(R u65 Z66 65)⟩,⟨Z898,Z4628,Z898,Z898⟩,⟨(R u94 Z1499 94),(R Z5219 u60 60),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨Z2476,(R Z5795 u63 63),Z2476,Z2476⟩⟩,⟨⟨Z244,Z3794,(R Z7451 u92 92),Z244⟩,⟨(R Z1036 u92 92),(R Z4835 u60 60),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1879,(R Z5360 u60 60),Z1879,Z1879⟩,⟨(R Z2652 u60 60),Z6404,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z388,(R Z4120 u63 63),Z7676,Z388⟩,⟨Z1159,(R Z4956 u32 32),Z1159,Z1159⟩,⟨Z2048,(R Z5494 u48 48),Z2048,Z2048⟩,⟨(R u56 Z2850 56),Z6905,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4392,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1284,(R Z5091 u78 78),Z1284,Z1284⟩,⟨(R u107 Z2233 107),(R (R Z5646 u48 48) u63 63),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u128 128),(R (R Z7129 u92 92) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3606,(R (R Z7360 u16 16) u92 92),(R u65 Z126 65)⟩,⟨Z936,(R (R Z4699 u48 48) u60 60),Z936,Z936⟩,⟨(R (R Z1594 u32 32) u63 63),(R Z5255 u60 60),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u113 Z2508 113),(R (R Z5829 u48 48) u60 60),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z7525 u92 92),(R Z298 u78 78)⟩,⟨Z1083,(R (R Z4865 u32 32) u60 60),Z1083,Z1083⟩,⟨(R u109 Z1931 109),(R (R Z5409 u48 48) u60 60),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6716,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z429,(R Z4168 u78 78),Z7730,Z429⟩,⟨Z1181,Z4994,Z1181,Z1181⟩,⟨Z2084,(R Z5539 u60 60),Z2084,Z2084⟩,⟨(R u113 Z2937 113),Z6932,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4458 u60 60),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1322,(R (R Z5124 u60 60) u78 78),Z1322,Z1322⟩,⟨(R u107 Z2272 107),(R Z5693 u48 48),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7251 u92 92),(R u65 Z20 65)⟩,⟨(R Z774 u95 95),(R Z4534 u48 48),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1371,(R (R Z5160 u48 48) u78 78),Z1371,Z1371⟩,⟨(R u109 Z2316 109),(R Z5740 u60 60),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z181,Z3677,Z7408,Z181⟩,⟨Z991,(R (R Z4763 u48 48) u78 78),Z991,Z991⟩,⟨Z1777,Z5292,Z1777,Z1777⟩,⟨(R u49 Z2529 49),Z6052,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z346,Z4026,(R Z7593 u92 92),Z346⟩,⟨Z1124,(R Z4904 u78 78),Z1124,Z1124⟩,⟨Z1983,(R Z5444 u32 32),Z1983,Z1983⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6808 u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4236 u48 48),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1220 56),(R Z5028 u63 63),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,Z5590,Z2177,Z2177⟩,⟨(R u107 Z3033 107),(R Z6972 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3508,(R (R Z7297 u16 16) u92 92),(R u1 Z38 1)⟩,⟨(R Z827 u78 78),(R (R Z4579 u32 32) u60 60),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1416,Z5196,Z1416,Z1416⟩,⟨(R u45 Z2338 45),(R (R Z5769 u32 32) u48 48),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3721,(R Z7434 u92 92),(R u1 Z206 1)⟩,⟨Z1008,Z4804,Z1008,Z1008⟩,⟨Z1853,Z5327,Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6304,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4078,(R Z7645 u92 92),(R Z375 u16 16)⟩,⟨Z1144,(R Z4932 u48 48),Z1144,Z1144⟩,⟨Z2020,(R Z5476 u48 48),Z2020,Z2020⟩,⟨(R Z2836 u120 120),Z6866,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4348,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1255,(R (R Z5068 u48 48) u78 78),Z1255,Z1255⟩,⟨(R u43 Z2216 43),(R Z5624 u63 63),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7027,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R (R Z7335 u16 16) u95 95),(R u65 Z70 65)⟩,⟨Z907,Z4650,Z907,Z907⟩,⟨(R u94 Z1546 94),Z5229,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2484 u128 128),(R Z5802 u48 48),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z261,Z3826,Z7477,Z261⟩,⟨(R Z1041 u92 92),(R Z4846 u60 60),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1885,(R Z5372 u63 63),Z1885,Z1885⟩,⟨Z2668,(R Z6456 u92 92),Z2668,Z2668⟩⟩,⟨⟨Z392,(R Z4132 u78 78),Z7682,Z392⟩,⟨Z1163,(R Z4963 u60 60),Z1163,Z1163⟩,⟨Z2053,(R (R Z5502 u48 48) u63 63),Z2053,Z2053⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6913,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z602,(R Z4404 u48 48),Z602,Z602⟩,⟨Z1302,(R Z5096 u78 78),Z1302,Z1302⟩,⟨(R u107 Z2237 107),(R Z5664 u32 32),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3263 u95 95),(R (R Z7178 u16 16) u92 92),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R Z7375 u16 16) u95 95),Z141⟩,⟨Z959,(R (R Z4708 u48 48) u63 63),Z959,Z959⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5263 u48 48),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5840 u60 60),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3879,(R Z7541 u95 95),Z309⟩,⟨Z1093,(R Z4871 u48 48),Z1093,Z1093⟩,⟨Z1949,Z5420,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z6727,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4188 u63 63) u78 78),(R Z7750 u92 92),(R u65 Z449 65)⟩,⟨Z1190,(R Z5001 u63 63),Z1190,Z1190⟩,⟨Z2093,(R (R Z5548 u32 32) u60 60),Z2093,Z2093⟩,⟨(R u62 Z2964 62),(R Z6936 u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z665 u78 78),Z4472,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1330 u30 30),(R (R Z5133 u48 48) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2276 107),(R (R Z5701 u48 48) u63 63),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3393,(R Z7217 u92 92),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z7268 u95 95),(R u65 Z24 65)⟩,⟨Z809,(R Z4554 u32 32),Z809,Z809⟩,⟨Z1383,(R (R Z5169 u60 60) u78 78),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R (R Z5751 u60 60) u63 63),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3683,(R Z7415 u95 95),Z185⟩,⟨Z995,Z4772,Z995,Z995⟩,⟨Z1781,(R Z5300 u60 60),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R Z6140 u95 95),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z350,(R Z4038 u60 60),Z7623,Z350⟩,⟨Z1128,(R Z4910 u78 78),Z1128,Z1128⟩,⟨Z1987,(R Z5451 u60 60),Z1987,Z1987⟩,⟨(R (R Z2786 u120 120) u126 126),Z6823,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4270,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1230,(R Z5039 u60 60),Z1230,Z1230⟩,⟨Z2198,(R Z5598 u32 32),Z2198,Z2198⟩,⟨(R u107 Z3042 107),Z6978,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7303 u16 16),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4588 u32 32) u63 63),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5207 u63 63),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2360 109),(R (R Z5776 u32 32) u60 60),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3738,Z7439,(R u65 Z225 65)⟩,⟨Z1019,(R Z4810 u60 60),Z1019,Z1019⟩,⟨Z1862,Z5334,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6320 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z4090,(R Z7649 u92 92),Z380⟩,⟨Z1151,Z4938,Z1151,Z1151⟩,⟨Z2032,Z5482,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6872,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z565,Z4370,Z565,Z565⟩,⟨Z1266,(R Z5074 u78 78),Z1266,Z1266⟩,⟨(R u43 Z2224 43),(R Z5631 u63 63),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),Z7068,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R (R Z7345 u16 16) u95 95),(R u1 Z91 1)⟩,⟨Z924,(R Z4664 u60 60),Z924,Z924⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),Z5236,(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨(R u49 Z2491 49),(R (R Z5810 u48 48) u63 63),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3842,(R Z7502 u92 92),Z270⟩,⟨Z1051,Z4851,Z1051,Z1051⟩,⟨Z1889,(R (R Z5377 u32 32) u48 48),Z1889,Z1889⟩,⟨(R Z2675 u120 120),(R Z6494 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z396,(R Z4142 u78 78),(R Z7695 u92 92),Z396⟩,⟨Z1167,(R Z4974 u48 48),Z1167,Z1167⟩,⟨(R u56 Z2061 56),(R Z5516 u48 48),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R Z6919 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z614 u92 92),Z4426,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1307,(R (R Z5105 u32 32) u78 78),Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R (R Z5671 u32 32) u63 63),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,Z7189,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3641,(R Z7384 u16 16),Z158⟩,⟨Z969,(R Z4741 u32 32),Z969,Z969⟩,⟨Z1731,(R Z5269 u32 32),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z5851 u60 60) u63 63),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3984,Z7558,Z329⟩,⟨Z1098,(R Z4878 u48 48),Z1098,Z1098⟩,⟨Z1964,Z5424,Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z6760,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z4202,(R Z7764 u92 92),Z471⟩,⟨Z1197,(R Z5009 u60 60),Z1197,Z1197⟩,⟨(R Z2101 u120 120),(R Z5558 u63 63),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2976,Z6943,Z2976,Z2976⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4488,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1342,(R Z5140 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2300 45),(R (R Z5712 u32 32) u48 48),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3401,(R Z7228 u92 92),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7284,(R u65 Z28 65)⟩,⟨Z813,(R Z4562 u32 32),Z813,Z813⟩,⟨Z1401,(R (R Z5177 u63 63) u78 78),Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R (R Z5758 u32 32) u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3708,Z7423,Z189⟩,⟨Z999,(R Z4783 u63 63),Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z5311 u60 60) u63 63),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z6236 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z4054,(R Z7633 u92 92),Z354⟩,⟨(R u94 Z1132 94),(R (R Z4918 u60 60) u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1991,Z5457,Z1991,Z1991⟩,⟨Z2827,Z6833,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z522 43),(R Z4296 u48 48),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1238,(R Z5046 u63 63),Z1238,Z1238⟩,⟨Z2203,Z5602,Z2203,Z2203⟩,⟨Z3092,Z6988,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R (R Z7312 u16 16) u95 95),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4612 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1490 u30 30),Z5213,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z5787 u32 32) u60 60) u63 63),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R Z7445 u92 92) u95 95),(R u65 Z232 65)⟩,⟨Z1027,(R Z4823 u60 60),Z1027,Z1027⟩,⟨Z1869,(R Z5349 u60 60),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z6342,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z384,Z4100,Z7669,Z384⟩,⟨Z1155,Z4952,Z1155,Z1155⟩,⟨Z2043,Z5488,Z2043,Z2043⟩,⟨(R u56 Z2846 56),(R Z6901 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4380,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1278,(R (R Z5083 u48 48) u78 78),Z1278,Z1278⟩,⟨(R u107 Z2228 107),(R Z5638 u48 48),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z7079,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R (R Z7354 u16 16) u92 92) u95 95),(R u65 Z116 65)⟩,⟨Z931,(R Z4684 u60 60),Z931,Z931⟩,⟨Z1583,(R Z5246 u63 63),Z1583,Z1583⟩,⟨(R u49 Z2496 49),(R Z5822 u63 63),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z289,Z3866,(R Z7512 u92 92),Z289⟩,⟨Z1067,(R Z4859 u32 32),Z1067,Z1067⟩,⟨Z1913,Z5391,Z1913,Z1913⟩,⟨(R Z2680 u120 120),(R (R Z6540 u92 92) u95 95),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z400,(R (R Z4152 u32 32) u78 78),Z7724,Z400⟩,⟨Z1175,(R Z4981 u32 32),Z1175,Z1175⟩,⟨Z2077,(R Z5527 u48 48),Z2077,Z2077⟩,⟨(R u113 Z2921 113),(R Z6926 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4444,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1315,(R (R Z5112 u60 60) u78 78),Z1315,Z1315⟩,⟨(R u43 Z2251 43),(R Z5686 u63 63),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R Z7194 u95 95),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z162,Z3656,(R Z7393 u16 16),Z162⟩,⟨Z982,(R Z4748 u60 60),Z982,Z982⟩,⟨Z1756,(R (R Z5274 u32 32) u60 60),Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R (R (R Z5867 u48 48) u60 60) u63 63),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z333,Z3998,Z7571,Z333⟩,⟨Z1105,(R Z4886 u60 60),Z1105,Z1105⟩,⟨Z1968,(R Z5433 u32 32),Z1968,Z1968⟩,⟨Z2734,Z6782,Z2734,Z2734⟩⟩,⟨⟨Z478,(R Z4214 u32 32),Z7827,Z478⟩,⟨Z1201,(R Z5014 u32 32),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5569 u60 60),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2992,Z6960,Z2992,Z2992⟩⟩,⟨⟨(R Z746 u16 16),(R Z4504 u60 60),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1352 94),(R (R Z5147 u63 63) u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2308 45),(R Z5722 u60 60),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3436,Z7235,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7244,(R u1 Z8 1)⟩,⟨Z755,Z4528,Z755,Z755⟩,⟨Z1362,(R (R (R Z5154 u32 32) u60 60) u78 78),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R Z5735 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z176,Z3672,Z7405,Z176⟩,⟨Z988,(R Z4757 u78 78),Z988,Z988⟩,⟨Z1772,Z5286,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,(R Z4012 u32 32),Z7584,Z341⟩,⟨(R Z1119 u30 30),(R (R Z4895 u48 48) u60 60),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1976,(R Z5440 u60 60),Z1976,Z1976⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨Z500,Z4230,Z7844,Z500⟩,⟨Z1213,Z5022,Z1213,Z1213⟩,⟨Z2173,(R (R Z5578 u48 48) u60 60),Z2173,Z2173⟩,⟨Z2999,Z6968,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R Z7294 u16 16),(R u65 Z34 65)⟩,⟨(R Z824 u78 78),(R (R Z4572 u32 32) u48 48),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R Z5186 u48 48) u63 63) u78 78),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5765 u32 32) u60 60),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z194,Z3716,Z7429,Z194⟩,⟨Z1005,Z4800,Z1005,Z1005⟩,⟨Z1837,(R Z5322 u48 48),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z6287 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z363,Z4068,Z7640,Z363⟩,⟨(R u94 Z1139 94),(R Z4927 u32 32),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2008,(R (R Z5470 u32 32) u60 60),Z2008,Z2008⟩,⟨Z2833,(R Z6857 u95 95),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z548 107),Z4342,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1251 u120 120),(R Z5061 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u43 Z2211 43),(R (R Z5614 u32 32) u60 60),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7012 u95 95),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R (R Z7324 u16 16) u95 95),(R u65 Z67 65)⟩,⟨Z904,(R Z4632 u48 48),Z904,Z904⟩,⟨(R u94 Z1500 94),(R Z5221 u63 63),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨Z2479,(R Z5797 u48 48),Z2479,Z2479⟩⟩,⟨⟨Z247,Z3797,(R Z7464 u95 95),Z247⟩,⟨(R Z1037 u92 92),(R Z4837 u63 63),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1880,(R Z5362 u63 63),Z1880,Z1880⟩,⟨Z2662,(R Z6420 u95 95),Z2662,Z2662⟩⟩,⟨⟨Z389,(R Z4122 u78 78),Z7678,Z389⟩,⟨Z1160,Z4958,Z1160,Z1160⟩,⟨Z2049,(R Z5496 u60 60),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6906,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z592,Z4396,Z592,Z592⟩,⟨Z1292,(R Z5093 u78 78),Z1292,Z1292⟩,⟨(R u107 Z2234 107),(R (R Z5651 u60 60) u63 63),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7133 u92 92),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3608,(R (R Z7371 u16 16) u95 95),(R u65 Z127 65)⟩,⟨Z941,(R (R Z4700 u48 48) u60 60),Z941,Z941⟩,⟨(R u94 Z1665 94),(R Z5257 u63 63),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u113 Z2509 113),(R (R Z5831 u48 48) u63 63),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3876,(R Z7526 u92 92),(R Z299 u78 78)⟩,⟨Z1089,(R (R Z4867 u32 32) u63 63),Z1089,Z1089⟩,⟨Z1939,(R (R Z5411 u48 48) u63 63),Z1939,Z1939⟩,⟨(R u49 Z2699 49),Z6719,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4170 u48 48) u78 78),(R (R Z7744 u92 92) u95 95),(R u65 Z434 65)⟩,⟨Z1184,Z4996,Z1184,Z1184⟩,⟨Z2086,(R Z5544 u32 32),Z2086,Z2086⟩,⟨Z2942,Z6933,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z660 109),(R Z4460 u60 60),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1323,(R (R Z5126 u63 63) u78 78),Z1323,Z1323⟩,⟨(R u107 Z2273 107),(R Z5695 u60 60),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7253 u92 92),(R u65 Z21 65)⟩,⟨(R Z775 u95 95),(R Z4536 u48 48),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1375,(R (R Z5162 u60 60) u78 78),Z1375,Z1375⟩,⟨(R u109 Z2317 109),(R Z5742 u63 63),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3679,Z7411,Z182⟩,⟨Z992,(R (R Z4765 u60 60) u78 78),Z992,Z992⟩,⟨Z1778,(R Z5295 u60 60),Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z6112,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z347,Z4028,(R Z7595 u92 92),Z347⟩,⟨Z1125,(R Z4906 u78 78),Z1125,Z1125⟩,⟨Z1984,Z5445,Z1984,Z1984⟩,⟨(R Z2783 u120 120),Z6811,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4244 u60 60),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1222 u32 32),Z5030,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2178,(R Z5593 u48 48),Z2178,Z2178⟩,⟨(R u107 Z3035 107),(R Z6974 u95 95),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3514,(R (R Z7299 u16 16) u95 95),(R u1 Z39 1)⟩,⟨(R Z829 u78 78),(R (R Z4580 u32 32) u60 60),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1421,(R Z5198 u32 32),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5771 u32 32) u60 60),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R Z7436 u95 95),(R u1 Z207 1)⟩,⟨Z1009,Z4805,Z1009,Z1009⟩,⟨Z1858,Z5328,Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6306,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z7646 u92 92),(R Z377 u16 16)⟩,⟨Z1148,(R Z4934 u60 60),Z1148,Z1148⟩,⟨Z2021,(R Z5478 u60 60),Z2021,Z2021⟩,⟨(R Z2837 u120 120),Z6869,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4350 u48 48),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1257,(R (R Z5070 u60 60) u78 78),Z1257,Z1257⟩,⟨(R u43 Z2219 43),Z5626,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u109 Z3143 109),Z7031,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R Z7338 u16 16),(R u65 Z71 65)⟩,⟨Z908,Z4652,Z908,Z908⟩,⟨(R u94 Z1547 94),(R Z5230 u48 48),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2485 u128 128),(R Z5804 u60 60),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z262,Z3828,Z7480,Z262⟩,⟨Z1042,(R Z4848 u63 63),Z1042,Z1042⟩,⟨Z1886,(R Z5374 u32 32),Z1886,Z1886⟩,⟨Z2669,Z6477,Z2669,Z2669⟩⟩,⟨⟨Z393,(R Z4136 u78 78),Z7683,Z393⟩,⟨Z1164,(R Z4965 u63 63),Z1164,Z1164⟩,⟨(R u56 Z2055 56),(R (R Z5507 u60 60) u63 63),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6914,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z604,(R Z4412 u60 60),Z604,Z604⟩,⟨Z1304,(R (R Z5097 u48 48) u78 78),Z1304,Z1304⟩,⟨(R u107 Z2238 107),(R Z5666 u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3318,(R (R Z7180 u16 16) u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R Z7377 u16 16),Z146⟩,⟨Z960,(R (R Z4728 u60 60) u63 63),Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5265 u60 60),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5842 u63 63),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z310,Z3881,(R Z7542 u95 95),Z310⟩,⟨Z1094,(R Z4873 u60 60),Z1094,Z1094⟩,⟨Z1950,(R Z5421 u32 32),Z1950,Z1950⟩,⟨(R u113 Z2713 113),Z6728,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4194,(R Z7759 u92 92),Z455⟩,⟨Z1193,(R Z5002 u32 32),Z1193,Z1193⟩,⟨(R Z2098 u120 120),(R (R Z5550 u32 32) u63 63),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 Z2965 62),(R Z6938 u95 95),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4474 u32 32),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 Z1338 94),(R (R Z5135 u60 60) u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2277 107),(R Z5708 u32 32),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3394,Z7223,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7270 u95 95),(R u65 Z25 65)⟩,⟨Z810,(R Z4556 u32 32),Z810,Z810⟩,⟨Z1384,(R (R Z5171 u63 63) u78 78),Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z5753 u32 32),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3684,Z7419,Z186⟩,⟨Z996,(R Z4774 u32 32),Z996,Z996⟩,⟨Z1782,(R Z5302 u63 63),Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6160,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z351,(R Z4040 u60 60),Z7625,Z351⟩,⟨(R u94 Z1129 94),(R (R Z4911 u32 32) u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1988,(R Z5453 u63 63),Z1988,Z1988⟩,⟨Z2787,Z6824,Z2787,Z2787⟩⟩,⟨⟨(R Z511 u78 78),(R Z4276 u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1232,(R Z5041 u63 63),Z1232,Z1232⟩,⟨Z2200,Z5599,Z2200,Z2200⟩,⟨(R u107 Z3044 107),Z6980,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R Z7305 u16 16),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,Z5208,Z1466,Z1466⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5778 u32 32) u63 63),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,Z7440,(R u65 Z226 65)⟩,⟨Z1021,(R Z4812 u63 63),Z1021,Z1021⟩,⟨Z1863,(R Z5335 u48 48),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6328,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z381,Z4092,(R Z7650 u92 92),Z381⟩,⟨Z1152,(R Z4942 u32 32),Z1152,Z1152⟩,⟨Z2035,(R Z5483 u48 48),Z2035,Z2035⟩,⟨(R u56 Z2843 56),Z6875,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z579,Z4372,Z579,Z579⟩,⟨Z1267,(R Z5075 u78 78),Z1267,Z1267⟩,⟨(R u43 Z2225 43),(R Z5633 u48 48),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),Z7069,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R Z7347 u16 16),(R u1 Z100 1)⟩,⟨Z928,(R Z4672 u63 63),Z928,Z928⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),Z5239,(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨(R u49 Z2492 49),(R (R Z5815 u60 60) u63 63),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z272,Z3847,Z7506,Z272⟩,⟨Z1063,(R Z4854 u48 48),Z1063,Z1063⟩,⟨Z1890,(R (R Z5379 u32 32) u60 60),Z1890,Z1890⟩,⟨(R Z2676 u120 120),Z6520,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z397,(R Z4146 u78 78),(R Z7708 u95 95),Z397⟩,⟨Z1168,(R Z4976 u60 60),Z1168,Z1168⟩,⟨Z2062,(R Z5518 u60 60),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6920 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4428,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1309,(R Z5108 u78 78),Z1309,Z1309⟩,⟨Z2242,(R Z5677 u60 60),Z2242,Z2242⟩,⟨Z3322,Z7190,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3652,(R Z7385 u16 16),Z159⟩,⟨Z970,Z4742,Z970,Z970⟩,⟨Z1742,(R Z5270 u32 32),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R (R Z5854 u48 48) u60 60),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3990,Z7567,Z330⟩,⟨Z1099,(R Z4880 u60 60),Z1099,Z1099⟩,⟨Z1965,(R Z5426 u48 48),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6767 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,Z4206,(R Z7812 u95 95),Z472⟩,⟨(R Z1198 u95 95),(R Z5011 u63 63),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5560,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2986,Z6944,Z2986,Z2986⟩⟩,⟨⟨(R Z696 u30 30),Z4490,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1343,(R Z5142 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2301 45),(R (R Z5714 u32 32) u60 60),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,(R Z7230 u95 95),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,Z7285,(R u65 Z29 65)⟩,⟨Z820,(R Z4564 u32 32),Z820,Z820⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z5178 u48 48) u78 78),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2327 109),(R (R Z5760 u32 32) u63 63),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,Z3710,(R Z7424 u92 92),Z190⟩,⟨Z1000,(R Z4789 u32 32),Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5313,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6252 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z356,Z4056,(R Z7635 u95 95),Z356⟩,⟨Z1133,(R (R Z4920 u63 63) u78 78),Z1133,Z1133⟩,⟨Z1992,Z5458,Z1992,Z1992⟩,⟨Z2828,Z6837,Z2828,Z2828⟩⟩,⟨⟨(R u43 Z531 43),Z4334,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1239,(R (R Z5048 u48 48) u60 60),Z1239,Z1239⟩,⟨Z2204,(R Z5603 u48 48),Z2204,Z2204⟩,⟨(R Z3099 u128 128),Z6990,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R Z7315 u16 16),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4620 u63 63),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1491 u30 30),Z5214,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5789,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7447 u92 92),(R u65 Z233 65)⟩,⟨Z1028,(R Z4825 u63 63),Z1028,Z1028⟩,⟨Z1873,(R Z5351 u63 63),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6344,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z385,(R Z4102 u48 48),Z7673,Z385⟩,⟨Z1156,Z4953,Z1156,Z1156⟩,⟨Z2044,(R Z5489 u48 48),Z2044,Z2044⟩,⟨(R u56 Z2847 56),Z6902,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4382 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1279,(R (R Z5087 u63 63) u78 78),Z1279,Z1279⟩,⟨(R u107 Z2229 107),(R Z5640 u60 60),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7083,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R Z7356 u16 16) u92 92),(R u65 Z117 65)⟩,⟨Z932,(R Z4692 u63 63),Z932,Z932⟩,⟨Z1584,Z5250,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z5823 u48 48),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z7514 u95 95),(R Z294 u78 78)⟩,⟨Z1068,(R Z4860 u32 32),Z1068,Z1068⟩,⟨(R u109 Z1918 109),(R Z5394 u60 60),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z6556 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z401,(R Z4158 u78 78),Z7725,Z401⟩,⟨Z1177,(R Z4986 u48 48),Z1177,Z1177⟩,⟨Z2079,(R Z5529 u60 60),Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z6928 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4446,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1316,(R (R Z5114 u63 63) u78 78),Z1316,Z1316⟩,⟨(R u107 Z2269 107),Z5687,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3343,Z7196,Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z164,Z3658,Z7398,Z164⟩,⟨Z983,(R Z4750 u63 63),Z983,Z983⟩,⟨Z1768,(R (R Z5276 u32 32) u63 63),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z5989 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z4002,Z7574,Z334⟩,⟨Z1107,(R Z4888 u63 63),Z1107,Z1107⟩,⟨Z1969,Z5434,Z1969,Z1969⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6787,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z488,(R Z4216 u32 32),Z7833,Z488⟩,⟨(R u56 Z1205 56),(R Z5015 u32 32),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5571 u63 63),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2994 u126 126),(R Z6961 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4512 u63 63),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1353,(R (R Z5148 u32 32) u78 78),Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R Z5724 u63 63),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3437,Z7236,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7246,(R u1 Z18 1)⟩,⟨Z772,Z4530,Z772,Z772⟩,⟨Z1365,(R (R (R Z5156 u32 32) u63 63) u78 78),Z1365,Z1365⟩,⟨(R u109 Z2314 109),(R Z5737 u63 63),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z177,Z3674,Z7406,Z177⟩,⟨Z989,(R (R Z4758 u32 32) u78 78),Z989,Z989⟩,⟨Z1774,(R Z5289 u60 60),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6042,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z343,Z4020,Z7586,Z343⟩,⟨(R Z1121 u30 30),(R (R Z4897 u48 48) u63 63),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1979,(R Z5442 u63 63),Z1979,Z1979⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨Z501,Z4232,Z7846,Z501⟩,⟨(R u56 Z1214 56),(R Z5024 u48 48),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2175,(R (R Z5580 u48 48) u63 63),Z2175,Z2175⟩,⟨(R u107 Z3028 107),Z6969,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R Z7295 u16 16),Z35⟩,⟨(R Z825 u78 78),(R (R Z4577 u32 32) u60 60),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1412 u95 95),(R (R (R Z5191 u60 60) u63 63) u78 78),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2336 45),(R (R Z5767 u32 32) u63 63),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,Z7430,(R u1 Z195 1)⟩,⟨Z1006,Z4801,Z1006,Z1006⟩,⟨Z1849,(R Z5324 u60 60),Z1849,Z1849⟩,⟨Z2575,Z6300,Z2575,Z2575⟩⟩,⟨⟨Z365,Z4070,Z7641,Z365⟩,⟨Z1140,Z4929,Z1140,Z1140⟩,⟨Z2017,(R (R Z5472 u32 32) u63 63),Z2017,Z2017⟩,⟨(R Z2834 u120 120),Z6863,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4344,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1252 u120 120),(R (R Z5063 u32 32) u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u43 Z2213 43),(R (R Z5616 u32 32) u63 63),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7018,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R Z7328 u16 16),(R u65 Z68 65)⟩,⟨Z905,(R Z4640 u60 60),Z905,Z905⟩,⟨(R u94 Z1501 94),Z5222,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R Z2482 u128 128),(R Z5799 u60 60),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z249,Z3799,Z7470,Z249⟩,⟨(R Z1039 u92 92),(R Z4839 u32 32),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1882,(R Z5368 u48 48),Z1882,Z1882⟩,⟨Z2663,Z6440,Z2663,Z2663⟩⟩,⟨⟨Z390,(R Z4124 u78 78),Z7679,Z390⟩,⟨Z1161,Z4960,Z1161,Z1161⟩,⟨Z2050,(R Z5498 u63 63),Z2050,Z2050⟩,⟨(R u56 Z2852 56),(R Z6907 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z593,Z4400,Z593,Z593⟩,⟨Z1293,(R Z5094 u78 78),Z1293,Z1293⟩,⟨(R u107 Z2235 107),Z5657,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7173 u16 16),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7373 u16 16) u95 95),(R u65 Z128 65)⟩,⟨Z957,(R (R Z4705 u48 48) u63 63),Z957,Z957⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),Z5260,(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z5836 u60 60) u63 63),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3877,(R Z7527 u92 92),Z300⟩,⟨Z1090,Z4868,Z1090,Z1090⟩,⟨Z1943,(R (R Z5416 u60 60) u63 63),Z1943,Z1943⟩,⟨(R u49 Z2700 49),(R Z6721 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4172 u48 48) u78 78),(R (R Z7745 u92 92) u95 95),(R u65 Z437 65)⟩,⟨Z1186,(R Z4997 u48 48),Z1186,Z1186⟩,⟨Z2088,(R Z5545 u32 32),Z2088,Z2088⟩,⟨Z2946,Z6934,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z663 109),(R Z4468 u63 63),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1327,(R (R Z5128 u32 32) u78 78),Z1327,Z1327⟩,⟨(R u107 Z2274 107),(R Z5697 u63 63),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3375,Z7215,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7254 u92 92),(R u65 Z22 65)⟩,⟨(R Z776 u95 95),(R Z4544 u60 60),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1381,(R (R Z5164 u63 63) u78 78),Z1381,Z1381⟩,⟨(R u109 Z2319 109),(R (R Z5744 u48 48) u60 60),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z183,Z3680,Z7412,Z183⟩,⟨Z993,(R (R Z4767 u63 63) u78 78),Z993,Z993⟩,⟨Z1779,(R Z5297 u63 63),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6120,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z348,(R Z4030 u48 48),(R Z7608 u95 95),Z348⟩,⟨(R u94 Z1126 94),(R Z4908 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1985,Z5448,Z1985,Z1985⟩,⟨(R (R Z2784 u120 120) u126 126),Z6812,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4252 u63 63),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1228,(R Z5033 u60 60),Z1228,Z1228⟩,⟨Z2195,(R Z5595 u60 60),Z2195,Z2195⟩,⟨(R u107 Z3037 107),Z6975,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7301 u16 16),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4585 u32 32) u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1427,(R Z5203 u48 48),Z1427,Z1427⟩,⟨(R u109 Z2356 109),(R (R Z5773 u32 32) u63 63),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7437,(R u1 Z213 1)⟩,⟨Z1014,Z4807,Z1014,Z1014⟩,⟨Z1859,Z5329,Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z6308,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4082 u32 32),(R Z7647 u92 92),(R Z378 u16 16)⟩,⟨Z1149,(R Z4936 u63 63),Z1149,Z1149⟩,⟨Z2025,(R Z5480 u63 63),Z2025,Z2025⟩,⟨(R Z2838 u120 120),Z6870,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4352 u48 48),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1258,(R (R Z5072 u63 63) u78 78),Z1258,Z1258⟩,⟨(R u43 Z2222 43),(R Z5627 u48 48),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),Z7032,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z87,Z3569,(R Z7339 u16 16),Z87⟩,⟨Z922,(R Z4656 u48 48),Z922,Z922⟩,⟨(R u94 Z1550 94),(R Z5232 u60 60),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2486 u128 128),(R Z5806 u63 63),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z263,Z3829,Z7483,Z263⟩,⟨Z1044,(R Z4849 u32 32),Z1044,Z1044⟩,⟨Z1887,(R Z5375 u32 32),Z1887,Z1887⟩,⟨Z2670,Z6480,Z2670,Z2670⟩⟩,⟨⟨Z394,(R Z4138 u78 78),(R Z7691 u92 92),Z394⟩,⟨Z1165,Z4967,Z1165,Z1165⟩,⟨Z2056,Z5509,Z2056,Z2056⟩,⟨(R u56 Z2856 56),Z6915,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z609,(R Z4420 u63 63),Z609,Z609⟩,⟨Z1305,(R (R Z5099 u60 60) u78 78),Z1305,Z1305⟩,⟨(R u107 Z2239 107),(R (R Z5667 u32 32) u48 48),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3319,(R Z7184 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z148,Z3637,(R Z7379 u16 16),Z148⟩,⟨Z962,Z4734,Z962,Z962⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5267 u63 63),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z5844 u48 48) u60 60),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3976,Z7552,Z320⟩,⟨Z1095,(R Z4875 u63 63),Z1095,Z1095⟩,⟨Z1959,Z5422,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z6742,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4196,(R Z7760 u92 92),Z459⟩,⟨(R Z1195 u95 95),Z5004,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2099 u120 120),Z5551,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2970 u60 60),Z6940,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4476 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 Z1339 94),(R (R Z5137 u63 63) u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2278 107),(R Z5709 u32 32),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3395,Z7225,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7279,(R u65 Z26 65)⟩,⟨Z811,(R Z4558 u32 32),Z811,Z811⟩,⟨Z1385,(R Z5172 u78 78),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R Z5755 u32 32),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3688,Z7420,Z187⟩,⟨Z997,Z4776,Z997,Z997⟩,⟨(R u43 Z1789 43),(R (R Z5304 u48 48) u60 60),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R Z6172 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z352,(R Z4048 u63 63),Z7627,Z352⟩,⟨(R u94 Z1130 94),(R Z4915 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1989,Z5455,Z1989,Z1989⟩,⟨(R u56 Z2790 56),Z6825,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1233,(R Z5042 u48 48),Z1233,Z1233⟩,⟨Z2201,Z5600,Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z6982 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z7309 u16 16),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4598,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1477,Z5209,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5780 u32 32) u48 48) u60 60),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,Z7441,(R u65 Z227 65)⟩,⟨Z1022,(R Z4816 u32 32),Z1022,Z1022⟩,⟨Z1864,(R Z5339 u63 63),Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6334,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z4096,(R Z7661 u95 95),Z382⟩,⟨Z1153,(R Z4947 u48 48),Z1153,Z1153⟩,⟨Z2038,(R Z5485 u60 60),Z2038,Z2038⟩,⟨(R u56 Z2844 56),(R Z6885 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z581,Z4374,Z581,Z581⟩,⟨Z1275,(R Z5076 u78 78),Z1275,Z1275⟩,⟨(R u107 Z2226 107),(R Z5635 u60 60),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3153 u126 126),Z7070,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z113,Z3582,(R Z7349 u16 16),Z113⟩,⟨Z929,(R Z4674 u48 48),Z929,Z929⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R Z5242 u48 48),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R u49 Z2493 49),(R Z5818 u48 48),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,Z3854,Z7507,Z277⟩,⟨Z1064,(R Z4856 u60 60),Z1064,Z1064⟩,⟨(R u45 Z1892 45),(R (R Z5381 u32 32) u63 63),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2677 u120 120),Z6526,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z398,(R Z4148 u78 78),Z7721,Z398⟩,⟨Z1170,(R Z4978 u63 63),Z1170,Z1170⟩,⟨(R u56 Z2065 56),Z5521,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2863 56),(R (R Z6924 u16 16) u95 95),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z616 u92 92),Z4434,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1310,(R Z5109 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2244 43),(R Z5679 u63 63),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3324,Z7191,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3653,(R Z7388 u16 16),Z160⟩,⟨Z979,Z4744,Z979,Z979⟩,⟨Z1754,(R Z5271 u32 32),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R (R Z5856 u48 48) u63 63),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z3992,(R Z7568 u92 92),Z331⟩,⟨Z1101,(R Z4882 u63 63),Z1101,Z1101⟩,⟨Z1966,(R Z5428 u60 60),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z6773 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z475,Z4210,(R Z7813 u95 95),Z475⟩,⟨(R Z1199 u95 95),(R Z5012 u32 32),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5563 u60 60),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2987,Z6948,Z2987,Z2987⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4494 u48 48),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u94 Z1350 94),(R (R Z5143 u48 48) u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2303 45),(R (R Z5716 u32 32) u63 63),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,Z7233,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,Z7287,(R u65 Z30 65)⟩,⟨Z821,(R Z4566 u32 32),Z821,Z821⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5180 u60 60) u78 78),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2328 109),(R Z5761 u32 32),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z191,Z3712,(R Z7426 u95 95),Z191⟩,⟨Z1002,(R Z4796 u60 60),Z1002,Z1002⟩,⟨(R u107 Z1819 107),Z5316,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z4058,Z7637,Z357⟩,⟨(R u94 Z1135 94),Z4922,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1993,(R Z5459 u48 48),Z1993,Z1993⟩,⟨Z2829,(R Z6842 u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u107 Z542 107),Z4336,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1241,(R (R Z5050 u48 48) u63 63),Z1241,Z1241⟩,⟨Z2205,(R Z5605 u60 60),Z2205,Z2205⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6996 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R Z7316 u16 16),(R u65 Z64 65)⟩,⟨Z883,Z4624,Z883,Z883⟩,⟨(R u94 Z1497 94),Z5216,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5791 u48 48),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R Z7448 u92 92),(R u65 Z237 65)⟩,⟨Z1031,Z4827,Z1031,Z1031⟩,⟨Z1875,Z5355,Z1875,Z1875⟩,⟨Z2628,Z6352,Z2628,Z2628⟩⟩,⟨⟨Z386,(R Z4104 u48 48),Z7674,Z386⟩,⟨Z1157,Z4954,Z1157,Z1157⟩,⟨Z2046,(R Z5491 u60 60),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6903,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z589,(R Z4384 u32 32),Z589,Z589⟩,⟨Z1281,(R Z5088 u78 78),Z1281,Z1281⟩,⟨(R u107 Z2230 107),(R Z5642 u63 63),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7114,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R (R Z7357 u16 16) u92 92),(R u65 Z118 65)⟩,⟨Z933,(R (R Z4697 u48 48) u60 60),Z933,Z933⟩,⟨Z1586,Z5252,Z1586,Z1586⟩,⟨(R u113 Z2506 113),(R Z5825 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3873,Z7520,(R Z295 u78 78)⟩,⟨Z1071,(R Z4861 u32 32),Z1071,Z1071⟩,⟨(R u109 Z1924 109),(R Z5396 u63 63),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z6562 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z402,(R Z4160 u78 78),Z7727,Z402⟩,⟨Z1178,(R Z4988 u60 60),Z1178,Z1178⟩,⟨Z2080,Z5536,Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R Z6929 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4450 u48 48),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1317,(R Z5118 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2270 107),(R Z5690 u60 60),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z172,Z3660,Z7399,Z172⟩,⟨Z984,(R Z4753 u78 78),Z984,Z984⟩,⟨Z1769,Z5279,Z1769,Z1769⟩,⟨Z2522,Z6006,Z2522,Z2522⟩⟩,⟨⟨Z335,Z4006,Z7576,Z335⟩,⟨Z1108,(R Z4889 u48 48),Z1108,Z1108⟩,⟨Z1972,Z5435,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6790,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z489,Z4220,Z7834,Z489⟩,⟨Z1207,(R (R Z5016 u32 32) u48 48),Z1207,Z1207⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5572 u48 48),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2995 u126 126),(R Z6963 u95 95),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4514 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z5150 u32 32) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2310 45),(R Z5729 u60 60),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3439,(R Z7238 u92 92),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z7249 u92 92) u95 95),(R u65 Z19 65)⟩,⟨(R Z773 u95 95),Z4532,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1367,(R Z5159 u78 78),Z1367,Z1367⟩,⟨(R u109 Z2315 109),(R Z5738 u48 48),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3675,Z7407,Z178⟩,⟨Z990,(R Z4761 u78 78),Z990,Z990⟩,⟨Z1775,(R Z5291 u63 63),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6044,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z344,Z4024,(R (R Z7589 u92 92) u95 95),Z344⟩,⟨(R u94 Z1123 94),(R (R Z4902 u60 60) u63 63),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1982,Z5443,Z1982,Z1982⟩,⟨(R (R Z2781 u120 120) u126 126),Z6803,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z505,(R Z4234 u48 48),Z7849,Z505⟩,⟨(R u56 Z1217 56),(R Z5026 u60 60),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2176,Z5587,Z2176,Z2176⟩,⟨(R u107 Z3031 107),Z6971,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z7296 u16 16),(R u1 Z36 1)⟩,⟨(R Z826 u78 78),(R (R Z4578 u32 32) u60 60),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1415,Z5194,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5768 u32 32),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,Z7432,(R u1 Z200 1)⟩,⟨Z1007,Z4802,Z1007,Z1007⟩,⟨Z1850,(R Z5326 u63 63),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6302,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z4074,(R (R Z7644 u92 92) u95 95),Z366⟩,⟨(R u94 Z1141 94),Z4931,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2018,Z5475,Z2018,Z2018⟩,⟨(R Z2835 u120 120),Z6865,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4346,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1254,(R Z5067 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z5622 u60 60),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,Z7023,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R (R Z7333 u16 16) u92 92),(R u65 Z69 65)⟩,⟨Z906,(R Z4648 u63 63),Z906,Z906⟩,⟨(R Z1518 u95 95),(R Z5225 u32 32),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2483,(R Z5801 u63 63),Z2483,Z2483⟩⟩,⟨⟨Z251,Z3823,Z7474,Z251⟩,⟨(R Z1040 u92 92),Z4840,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1884,(R Z5370 u60 60),Z1884,Z1884⟩,⟨Z2664,Z6452,Z2664,Z2664⟩⟩,⟨⟨Z391,(R Z4130 u78 78),Z7680,Z391⟩,⟨Z1162,(R Z4961 u48 48),Z1162,Z1162⟩,⟨(R u56 Z2052 56),(R (R Z5500 u48 48) u60 60),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),Z6911,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z596,(R Z4402 u48 48),Z596,Z596⟩,⟨Z1301,(R Z5095 u78 78),Z1301,Z1301⟩,⟨(R u107 Z2236 107),(R Z5658 u48 48),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3262 u95 95) u128 128),(R Z7177 u16 16),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7374 u16 16) u95 95),(R u65 Z130 65)⟩,⟨Z958,(R (R Z4706 u48 48) u63 63),Z958,Z958⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5262,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5838 u48 48),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3878,(R Z7528 u92 92),Z308⟩,⟨Z1091,Z4869,Z1091,Z1091⟩,⟨Z1944,Z5418,Z1944,Z1944⟩,⟨(R u113 Z2708 113),Z6725,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4180 u60 60) u78 78),(R (R Z7746 u92 92) u95 95),(R u65 Z440 65)⟩,⟨Z1187,(R Z4999 u60 60),Z1187,Z1187⟩,⟨Z2090,(R (R Z5546 u32 32) u48 48),Z2090,Z2090⟩,⟨(R u62 Z2963 62),Z6935,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u109 Z664 109),Z4470,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1328 u30 30),(R Z5132 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2275 107),(R (R Z5699 u48 48) u60 60),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,Z7216,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7255 u92 92),(R u65 Z23 65)⟩,⟨Z808,(R Z4552 u63 63),Z808,Z808⟩,⟨Z1382,(R Z5166 u78 78),Z1382,Z1382⟩,⟨(R u109 Z2320 109),(R (R Z5746 u48 48) u63 63),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z184,Z3682,(R Z7413 u92 92),Z184⟩,⟨Z994,Z4769,Z994,Z994⟩,⟨Z1780,(R Z5298 u48 48),Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6124,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z349,(R Z4032 u48 48),Z7614,Z349⟩,⟨Z1127,(R Z4909 u78 78),Z1127,Z1127⟩,⟨Z1986,(R Z5449 u48 48),Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R Z6819 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z509,Z4258,Z509,Z509⟩,⟨Z1229,(R Z5035 u63 63),Z1229,Z1229⟩,⟨Z2197,(R Z5597 u63 63),Z2197,Z2197⟩,⟨(R u107 Z3041 107),Z6977,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z7302 u16 16),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4586 u32 32) u63 63),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5205 u60 60),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2357 109),(R (R Z5774 u32 32) u48 48),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7438,(R u65 Z221 65)⟩,⟨Z1016,(R Z4808 u48 48),Z1016,Z1016⟩,⟨Z1861,(R Z5330 u32 32),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z6310 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4084 u32 32),(R Z7648 u92 92),(R Z379 u16 16)⟩,⟨Z1150,Z4937,Z1150,Z1150⟩,⟨Z2028,Z5481,Z2028,Z2028⟩,⟨(R u56 Z2841 56),Z6871,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z559,(R Z4368 u63 63),Z559,Z559⟩,⟨Z1260,(R Z5073 u78 78),Z1260,Z1260⟩,⟨(R u43 Z2223 43),(R Z5629 u60 60),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),(R (R Z7060 u16 16) u95 95),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R (R Z7343 u16 16) u92 92),(R u1 Z89 1)⟩,⟨Z923,(R Z4662 u60 60),Z923,Z923⟩,⟨(R u94 Z1556 94),Z5235,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u49 Z2490 49),(R (R Z5808 u48 48) u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3830,Z7484,Z267⟩,⟨Z1046,Z4850,Z1046,Z1046⟩,⟨Z1888,(R Z5376 u32 32),Z1888,Z1888⟩,⟨Z2674,Z6484,Z2674,Z2674⟩⟩,⟨⟨Z395,(R Z4140 u78 78),(R Z7693 u92 92),Z395⟩,⟨Z1166,(R Z4969 u32 32),Z1166,Z1166⟩,⟨(R u56 Z2059 56),Z5510,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6917 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4422,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1306,(R (R Z5101 u63 63) u78 78),Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R (R Z5669 u32 32) u60 60),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3320,(R Z7186 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3639,(R Z7381 u16 16),Z152⟩,⟨Z967,Z4739,Z967,Z967⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5268 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5846 u48 48) u63 63),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,(R Z3980 u78 78),Z7553,Z328⟩,⟨Z1096,Z4876,Z1096,Z1096⟩,⟨Z1962,Z5423,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z6758,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z469,Z4198,(R Z7763 u92 92),Z469⟩,⟨(R Z1196 u95 95),(R Z5007 u48 48),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2100 u120 120),(R Z5556 u60 60),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2975,Z6942,Z2975,Z2975⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4484,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 Z1340 94),(R (R Z5138 u32 32) u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u45 Z2299 45),(R Z5711 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,Z7227,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7283,(R u65 Z27 65)⟩,⟨Z812,(R Z4560 u32 32),Z812,Z812⟩,⟨Z1400,(R (R Z5175 u60 60) u78 78),Z1400,Z1400⟩,⟨(R u109 Z2325 109),(R (R Z5756 u32 32) u48 48),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3707,Z7421,Z188⟩,⟨Z998,(R Z4781 u60 60),Z998,Z998⟩,⟨(R u43 Z1792 43),(R (R Z5306 u48 48) u63 63),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),Z6220,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,(R Z4052 u78 78),Z7628,Z353⟩,⟨Z1131,(R (R Z4916 u48 48) u78 78),Z1131,Z1131⟩,⟨Z1990,Z5456,Z1990,Z1990⟩,⟨(R u56 Z2797 56),Z6826,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4294 u48 48),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1235,(R Z5044 u60 60),Z1235,Z1235⟩,⟨Z2202,Z5601,Z2202,Z2202⟩,⟨Z3080,Z6987,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R (R Z7310 u16 16) u92 92),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4604 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1489 u30 30),Z5211,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5782 u32 32) u48 48) u63 63),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,Z7442,(R u65 Z231 65)⟩,⟨Z1025,Z4817,Z1025,Z1025⟩,⟨Z1866,(R Z5347 u48 48),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z6336,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z4098,(R Z7663 u95 95),Z383⟩,⟨Z1154,(R Z4949 u60 60),Z1154,Z1154⟩,⟨Z2041,(R Z5487 u63 63),Z2041,Z2041⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6897,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4378,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1276,(R (R Z5078 u32 32) u78 78),Z1276,Z1276⟩,⟨(R u107 Z2227 107),(R Z5637 u63 63),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u62 Z3159 62) 64),Z7071,(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R Z7351 u16 16),(R u65 Z115 65)⟩,⟨Z930,(R Z4676 u48 48),Z930,Z930⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(R Z5244 u60 60),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨(R u49 Z2495 49),(R Z5820 u60 60),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z286,Z3861,Z7508,Z286⟩,⟨Z1065,(R Z4858 u63 63),Z1065,Z1065⟩,⟨(R u45 Z1905 45),(R Z5387 u60 60),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2679 u120 120),Z6528,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z399,(R (R Z4150 u32 32) u78 78),Z7723,Z399⟩,⟨Z1172,Z4980,Z1172,Z1172⟩,⟨(R u56 Z2068 56),Z5526,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u49 Z2902 49),(R Z6925 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z617 u92 92),Z4440,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1311,(R (R Z5110 u48 48) u78 78),Z1311,Z1311⟩,⟨(R u43 Z2246 43),(R Z5684 u60 60),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,(R Z7192 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3654,(R Z7392 u16 16),Z161⟩,⟨Z980,(R Z4746 u48 48),Z980,Z980⟩,⟨Z1755,(R (R Z5272 u32 32) u48 48),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z5861 u60 60) u63 63),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z3996,(R Z7570 u95 95),Z332⟩,⟨Z1102,(R Z4884 u48 48),Z1102,Z1102⟩,⟨Z1967,(R Z5430 u63 63),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6775 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z477,Z4212,Z7819,Z477⟩,⟨(R Z1200 u95 95),(R Z5013 u32 32),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5565 u63 63),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2988,Z6959,Z2988,Z2988⟩⟩,⟨⟨Z724,(R Z4496 u48 48),Z724,Z724⟩,⟨(R u94 Z1351 94),(R (R Z5145 u60 60) u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 Z2306 45),(R Z5720 u48 48),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,Z7234,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,Z7288,(R u65 Z31 65)⟩,⟨Z822,(R Z4568 u32 32),Z822,Z822⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z5182 u63 63) u78 78),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2329,(R Z5762 u32 32),Z2329,Z2329⟩⟩,⟨⟨Z192,Z3713,Z7427,Z192⟩,⟨Z1003,(R Z4798 u63 63),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z5317 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R (R Z6261 u16 16) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z4062,Z7638,Z359⟩,⟨(R u94 Z1136 94),Z4923,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1994,(R Z5461 u60 60),Z1994,Z1994⟩,⟨Z2830,(R Z6843 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z545 107),Z4338,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1244,(R (R Z5055 u60 60) u63 63),Z1244,Z1244⟩,⟨Z2206,(R Z5608 u32 32),Z2206,Z2206⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6997 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R Z7320 u16 16),(R u65 Z65 65)⟩,⟨Z894,Z4626,Z894,Z894⟩,⟨(R u94 Z1498 94),(R Z5217 u48 48),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5793 u60 60),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7449 u92 92),(R u65 Z239 65)⟩,⟨Z1034,(R Z4833 u48 48),Z1034,Z1034⟩,⟨Z1877,(R Z5358 u48 48),Z1877,Z1877⟩,⟨(R u56 Z2647 56),(R Z6372 u95 95),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z387,(R Z4112 u60 60),Z7675,Z387⟩,⟨Z1158,Z4955,Z1158,Z1158⟩,⟨Z2047,(R Z5493 u63 63),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6904,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4388,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1283,(R Z5090 u78 78),Z1283,Z1283⟩,⟨(R u107 Z2232 107),(R (R Z5644 u48 48) u60 60),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3248,Z7126,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R (R Z7358 u16 16) u92 92),(R u65 Z125 65)⟩,⟨Z934,(R (R Z4698 u48 48) u60 60),Z934,Z934⟩,⟨Z1589,(R Z5253 u48 48),Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R Z5827 u63 63),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3874,(R (R Z7523 u92 92) u95 95),(R Z297 u78 78)⟩,⟨Z1077,(R (R Z4863 u32 32) u48 48),Z1077,Z1077⟩,⟨(R u109 Z1925 109),(R Z5403 u48 48),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z6620 u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u78 78),Z7728,(R u1 Z414 1)⟩,⟨Z1180,(R Z4990 u63 63),Z1180,Z1180⟩,⟨Z2082,(R Z5537 u48 48),Z2082,Z2082⟩,⟨(R u113 Z2934 113),(R Z6930 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4452 u48 48),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1321,(R (R Z5122 u48 48) u78 78),Z1321,Z1321⟩,⟨(R u107 Z2271 107),(R Z5692 u63 63),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3357,Z7199,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3665,Z7400,Z174⟩,⟨Z985,(R Z4754 u78 78),Z985,Z985⟩,⟨Z1770,(R Z5282 u60 60),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6008,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z336,Z4008,(R Z7578 u92 92),Z336⟩,⟨Z1111,(R Z4891 u60 60),Z1111,Z1111⟩,⟨Z1973,Z5437,Z1973,Z1973⟩,⟨(R u56 Z2750 56),Z6794,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z495,Z4224,Z7837,Z495⟩,⟨(R u56 Z1208 56),(R (R Z5018 u32 32) u60 60),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2155,(R Z5574 u60 60),Z2155,Z2155⟩,⟨(R Z2997 u126 126),Z6964,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4516 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1360,(R (R Z5151 u32 32) u78 78),Z1360,Z1360⟩,⟨(R u45 Z2311 45),(R Z5731 u63 63),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3451,(R Z7240 u95 95),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33152 ok33152)
