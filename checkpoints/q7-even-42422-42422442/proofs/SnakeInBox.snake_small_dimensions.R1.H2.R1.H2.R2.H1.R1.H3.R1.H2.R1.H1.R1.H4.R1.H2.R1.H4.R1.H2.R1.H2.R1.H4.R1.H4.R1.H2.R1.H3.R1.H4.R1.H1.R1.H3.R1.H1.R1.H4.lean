import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s40475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896633) (lf 1153022668266995724) (lf 57349)) (node (lf 417827) (lf 864780748316999696) (lf 417827) (lf 417827)) (node (lf 140200551866551) (lf 7527046284777389129752) (lf 140200551866551) (lf 140200551866551)) (node (lf 14564270233) (lf 927841587118587958) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499207) (lf 70926889525313) (lf 8707709960891962720276) (lf 110510650499207)) (node (lf 1044936279962468488) (lf 13087719478) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512007) (lf 102265185058846) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163))) (node (node (lf 13892706439) (lf 3211559) (lf 9445588740936546369574) (lf 13892706439)) (node (lf 7583670313) (lf 1144024267454660680) (lf 7583670313) (lf 7583670313)) (node (lf 130306960629957) (lf 819747499480105000) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 950363986925699122) (lf 16175145161) (lf 16175145161))) (node (node (lf 1677910025) (lf 3359067) (lf 8781532989073698357310) (lf 1677910025)) (node (lf 12416524441) (lf 9371720687753653223440) (lf 12416524441) (lf 12416524441)) (node (lf 132505178546321) (lf 109963377180726) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911055) (lf 8707691939896383438856) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1335431) (lf 1153056760913395896) (lf 1153029265336860684) (lf 1335431)) (node (lf 8412490009117514285188) (lf 918841536568459288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532541) (lf 8264961083723387158552) (lf 532541) (lf 532541)) (node (lf 2056403) (lf 9371954898024021098554) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 6936741473815424745508) (lf 7379454313395251101828)) (node (lf 3020251173) (lf 15033172035) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 7379535385880762466334) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1004392885984198664) (lf 7047258149) (lf 7047258149))) (node (node (lf 139277) (lf 3326257) (lf 9445588743135569625130) (lf 139277)) (node (lf 11289668611578869858322) (lf 1144037463741677664) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967755) (lf 8855355982071061905448) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 1153044114113036368) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822186296669536392) (lf 3211625) (lf 9445777915210640457808) (lf 7969822186296669536392)) (node (lf 138001394393259) (lf 9371765723749927010320) (lf 138001394393259) (lf 138001394393259)) (node (lf 102762974726248130400632900) (lf 139650460008506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657969233) (lf 8707800026287440527368) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 4630683653) (lf 68727329366077) (lf 6936723447322287325198) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 864780749256523806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 7600959361861928157208) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 8265069192104676802624) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217674763) (lf 3244301) (lf 8781496945983028166692) (lf 42334217674763)) (node (lf 33538124849165) (lf 1080971125167358006) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 900806795214782494) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 140752454680588) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3350935) (lf 7231979461982978293816) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 8264825971336519286800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535523123217) (lf 113261241024556) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873101) (lf 6936615357632695353352) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12684845205) (lf 3228021) (lf 12684845205) (lf 12684845205)) (node (lf 1423172670715281452) (lf 9371846788543219826704) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 974919) (lf 113263388508236) (lf 974919) (lf 974919)) (node (lf 1153054011597586640) (lf 765693303332175884) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 13355786375) (lf 141304358887615) (lf 9445615749340171108366) (lf 13355786375)) (node (lf 3825541129) (lf 11544059948) (lf 3825541129) (lf 3825541129)) (node (lf 117111478853765) (lf 92369580261406) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 8265069196502723313736) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9961593097067841052682) (lf 3359007) (lf 6936741474914936373286) (lf 9961593097067841052682)) (node (lf 16040419495) (lf 954870336271843392) (lf 16040419495) (lf 16040419495)) (node (lf 59928551710733) (lf 102265856147496) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 950352991003951142) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 3490125) (lf 8560172059089269456956) (lf 954846693886673028)) (node (lf 1515577) (lf 6862945479326081286160) (lf 1515577) (lf 1515577)) (node (lf 132505178595533) (lf 900814491796176940) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438291535) (lf 6789149491433807593480) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8191210140077751713934) (lf 3441023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 7084261376612771282968) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076798002143725928598) (lf 15033401440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 1098968476816801804) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 155655) (lf 17248985321) (lf 1044938474622779404) (lf 155655)) (node (lf 1466531) (lf 1080971122617221136) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 9371720692151699734552) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 7600923351756606799930) (lf 680011) (lf 680011))) (node (node (lf 84122371432581) (lf 17249067233) (lf 9445795896623801139220) (lf 84122371432581)) (node (lf 10994520700901422022666) (lf 12886237248) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486430125394151096454) (lf 113260301500446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1008922873085821012) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3162411) (lf 9445777892120896274470) (lf 9346855575561)) (node (lf 4362412049) (lf 112163273277516) (lf 4362412049) (lf 4362412049)) (node (lf 1062970472298815690) (lf 9371783751342576058408) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8855486620552901755048) (lf 1062965522885083192) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825410057) (lf 3318163) (lf 9445777905315035807806) (lf 3825410057)) (node (lf 34638710399019) (lf 109960827043856) (lf 34638710399019) (lf 34638710399019)) (node (lf 8855378520966094717072) (lf 123157516910646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 7674692286165279014920) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1597579) (lf 2056315) (lf 1071986461069115404) (lf 1597579)) (node (lf 56628540137479) (lf 1008913529116033048) (lf 56628540137479) (lf 56628540137479)) (node (lf 8657575993) (lf 8264979098121896673304) (lf 8657575993) (lf 8657575993)) (node (lf 2056347) (lf 7600959383852160712768) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3285391) (lf 8707664933691781955620) (lf 1138699)) (node (lf 33538124898341) (lf 16107724912) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 837756400431480862) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1004403881100640264) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957257) (lf 3359031) (lf 8781713122063677227050) (lf 5435957257)) (node (lf 133603213631667) (lf 1144046259834699888) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 8265096200508301541416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 639585914816921608) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959676955) (lf 3178861) (lf 9445804936808404729936) (lf 3959676955)) (node (lf 102816351084699) (lf 7600896307069098344464) (lf 102816351084699) (lf 102816351084699)) (node (lf 134704470204565) (lf 116561118134336) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 8707908112678497615880) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221568645) (lf 114852675792889672121417788) (lf 7010609502809062080526) (lf 13221568645)) (node (lf 22542605918217) (lf 954870333990141982) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 9371846792941266337816) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 8265096213702441074752) (lf 778319) (lf 778319))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 8707718976887310499876) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 900827140340645946) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7181279307) (lf 8265069173412979130398) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 950363984912433172) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3260741) (lf 8707800052675719594040) (lf 1220629)) (node (lf 105015777091751) (lf 6198817656675055681552) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750395977) (lf 11543740460) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 6272559592575707807752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 120958896783508) (lf 3449251) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115557187757) (lf 8265069165716397735952) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827033) (lf 13691224140) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 1153002877057400844) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208417415) (lf 9445881521099733975230) (lf 9445669792535699652622) (lf 11208417415)) (node (lf 92919941079177) (lf 900827139401121836) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 756691607138664478) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 9371954905720602493000) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3490079) (lf 8707691956389057855526) (lf 113809185431691)) (node (lf 12819161231) (lf 1080971125838446656) (lf 12819161231) (lf 12819161231)) (node (lf 51132458639373) (lf 113260972589096) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282160193960349040712) (lf 950357389318963242) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3691241495) (lf 3457359) (lf 8560226102284798001212) (lf 3691241495)) (node (lf 35737953443865) (lf 8264898028930557345808) (lf 35737953443865) (lf 35737953443865)) (node (lf 114912858284177) (lf 8855355984270085161004) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541540430) (lf 8560036922513145774088) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 4362330129) (lf 123158389325859) (lf 4362330129) (lf 4362330129)) (node (lf 106115691405495) (lf 8855148807692109463576) (lf 106115691405495) (lf 106115691405495)) (node (lf 5973385241) (lf 17046683772) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 1062940778772611084) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580601) (lf 1153024867290284044) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 774708756306296856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751548574) (lf 109961363914776) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1827037) (lf 9371810782835944980538) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 17248952545) (lf 7231871364596804927524) (lf 110511187370117)) (node (lf 11611234443) (lf 13691543628) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 10604216350) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1144030862041382996) (lf 1925283) (lf 1925283))) (node (node (lf 1140973577) (lf 3326251) (lf 7010591503803715354666) (lf 1140973577)) (node (lf 1369129474045837328) (lf 1080980471888609364) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 44535523106831) (lf 7822284270745919422504) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742763) (lf 1071972722408276028) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094462613) (lf 3473761) (lf 8707800059272789360708) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 123154966773776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728595) (lf 105565599039546) (lf 1728595) (lf 1728595)) (node (lf 8657969263) (lf 9445579717244617195528) (lf 8657969263) (lf 8657969263)))) (node (node (node (lf 872488965) (lf 17114816755) (lf 1153055653616320524) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 878294296917508126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 7527136356769936703512) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510321741) (lf 900825486912454720) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885804043) (lf 3514795) (lf 8707691955289546227748) (lf 2885804043)) (node (lf 59927477723179) (lf 17047249022) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 7600923336363444011038) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 1044951121154342920) (lf 16443580645) (lf 16443580645))) (node (node (lf 114358941237384) (lf 3178809) (lf 9445579740334361378866) (lf 114358941237384)) (node (lf 1089971177395601554) (lf 6198790635077291409424) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 1080956277868068904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662989) (lf 846751500762972168) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1269907) (lf 3342701) (lf 9445804950002544263272) (lf 1269907)) (node (lf 9224227824150619963546) (lf 7527136352371890192400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9002984002601856041108) (lf 139650862661696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 738668406630367244) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 882795696851320965) (lf 70927023726655) (lf 8707709957593427836942) (lf 882795696851320965)) (node (lf 7046766631) (lf 107212987924510) (lf 7046766631) (lf 7046766631)) (node (lf 42336097181701) (lf 8265096191712208519192) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827023) (lf 1008911877969543232) (lf 1827023) (lf 1827023))) (node (node (lf 1171471) (lf 3195157) (lf 8781532974780047196196) (lf 1171471)) (node (lf 130304812884133) (lf 1008913531397734458) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 8855446048566051340318) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1004403882979688484) (lf 16577798375) (lf 16577798375))) (node (node (lf 1243039678253408260) (lf 3408201) (lf 9445795916415010439224) (lf 1243039678253408260)) (node (lf 105015642841255) (lf 7084261372214724771856) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750395921) (lf 7600878308063751618604) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152620) (lf 6936714436824497684488) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 105565801365676) (lf 9371954874934276915216) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728711) (lf 131955220676686) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 828752495148040204) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40133852274697) (lf 2105473) (lf 6936714443421567451156) (lf 40133852274697)) (node (lf 128104447402121) (lf 927848737165393964) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 7379472335485979164702) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 8265069198701746569292) (lf 942183) (lf 942183))) (node (node (lf 10671497359) (lf 3277089) (lf 7231970444888118886438) (lf 10671497359)) (node (lf 104465014505614) (lf 1144021520621748288) (lf 104465014505614) (lf 104465014505614)) (node (lf 100344827885064449117683724) (lf 11275305000) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960214593576) (lf 950363986388828202) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12282175639) (lf 3391829) (lf 8707908141265799938108) (lf 12282175639)) (node (lf 106115288719513) (lf 94567664025616) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709085556937) (lf 8855364991469339918380) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 6936741458422261956616) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6509764625) (lf 774708755769425936) (lf 6509764625) (lf 6509764625)) (node (lf 12953575607) (lf 6862945483724127797272) (lf 12953575607) (lf 12953575607)) (node (lf 15101272277) (lf 9371783759039157452854) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 846770192460890124) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1335429) (lf 17248755897) (lf 1071961172301299724) (lf 1335429)) (node (lf 125905692598437) (lf 878301993096364056) (lf 125905692598437) (lf 125905692598437)) (node (lf 532543) (lf 123155503644696) (lf 532543) (lf 532543)) (node (lf 1810587) (lf 9371864826031473524794) (lf 1810587) (lf 1810587))) (node (node (lf 110512261177481) (lf 1157564758318907584) (lf 8781397866791225835556) (lf 110512261177481)) (node (lf 15772115115) (lf 14228414548) (lf 15772115115) (lf 15772115115)) (node (lf 99135754491495030974873608) (lf 8264961087021922041886) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8929278100447367282850) (lf 1144046255204171888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435957263) (lf 3211569) (lf 8560136020396645777450) (lf 5435957263)) (node (lf 1369155863667081232) (lf 1080987068958376032) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 100949364644900102929465414) (lf 9371810772940340330536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 1153044112770859068) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007061) (lf 3228003) (lf 8781713136357328388164) (lf 119309428007061)) (node (lf 138001528627387) (lf 6863008529720864587792) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990867) (lf 116560715481146) (lf 1990867) (lf 1990867)) (node (lf 8657969261) (lf 8781505937789120135176) (lf 8657969261) (lf 8657969261)))) (node (node (node (lf 1409392645) (lf 16846250171) (lf 7231862345302922264590) (lf 1409392645)) (node (lf 15503532199) (lf 13087522846) (lf 15503532199) (lf 15503532199)) (node (lf 140750441922748) (lf 8855301930079440338968) (lf 140750441922748) (lf 140750441922748)) (node (lf 8389369933) (lf 8855355995265201438784) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3293449) (lf 7231970443788607258660) (lf 13624270987)) (node (lf 7315234853) (lf 954870335600754742) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 864777998195752990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 122606955347980) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3506491) (lf 8560136028093227171896) (lf 1204243)) (node (lf 31339772796967) (lf 7084234350616960499728) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843434573) (lf 102266124582956) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 1062924286097981448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671579275) (lf 3375473) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026797) (lf 9371810759746200797200) (lf 35738222026797) (lf 35738222026797)) (node (lf 974937) (lf 123158724870216) (lf 974937) (lf 974937)) (node (lf 1153054011731837160) (lf 936826793187459084) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 2617368583) (lf 115457138711701987074490430) (lf 8560145012202737745934) (lf 2617368583)) (node (lf 2751766537) (lf 819747502097350696) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115943859833552900) (lf 9371954879332323426328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8657838161) (lf 1144019866925105216) (lf 8657838161) (lf 8657838161))) (node (node (lf 43432789794823) (lf 3375385) (lf 8707908128071660404772) (lf 43432789794823)) (node (lf 1062952877763674276) (lf 900827140743299136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 9372026940224896368670) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1044951123033391140) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3244363) (lf 8707718990081450033212) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 711647914283483152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62127843385361) (lf 7527172396562072010796) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994217999302828) (lf 8560027915313891016712) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 999886538786652302) (lf 3506557) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956091) (lf 6198817661073102192664) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826967) (lf 131955623329876) (lf 1826967) (lf 1826967)) (node (lf 1675407238955417700) (lf 936838887815544844) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 79791760605869320014209030) (lf 70927023743073) (lf 6789167512429386874900) (lf 79791760605869320014209030)) (node (lf 128105521160329) (lf 1080971124496269356) (lf 128105521160329) (lf 128105521160329)) (node (lf 6912860231) (lf 8855211861385427648542) (lf 6912860231) (lf 6912860231)) (node (lf 106994141370981130044981282) (lf 9371954907919625748556) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124955787) (lf 3260709) (lf 8781496947082539794470) (lf 113810124955787)) (node (lf 130854635749518) (lf 954873085252239432) (lf 130854635749518) (lf 130854635749518)) (node (lf 130305886871749) (lf 7527091329569755938856) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 1062965521945559082) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282224791) (lf 3359063) (lf 9003074060844199149628) (lf 12282224791)) (node (lf 12416639129) (lf 7527046280379342618640) (lf 12416639129) (lf 12416639129)) (node (lf 123709085556881) (lf 9371954890327439704108) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 6936804508817045258248) (lf 17114734831) (lf 17114734831))) (node (node (lf 1297089473536049168) (lf 9664225296) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 17114341567) (lf 94568200896536) (lf 17114341567) (lf 17114341567)) (node (lf 15101272265) (lf 8265006136212335362102) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 1153014971685486604) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 17249001705) (lf 855787287454646284) (lf 90117)) (node (lf 1351843) (lf 878307490117713936) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 7600833261072361553944) (lf 12819325087) (lf 12819325087)) (node (lf 1777817) (lf 9371954895824997842998) (lf 1777817) (lf 1777817))) (node (node (lf 92919001325703) (lf 70926889394241) (lf 9445579723841686962196) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 12483584058) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503843527) (lf 105563719991326) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 1080977168588996686) (lf 1876131) (lf 1876131))) (node (node (lf 13892837519) (lf 3227943) (lf 8707745999584586399782) (lf 13892837519)) (node (lf 4362444817) (lf 927853686511222860) (lf 4362444817) (lf 4362444817)) (node (lf 8707854109071898132676) (lf 9371765736944066543656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145129) (lf 950363987328352312) (lf 16175145129) (lf 16175145129))) (node (node (lf 1677893641) (lf 3391835) (lf 8707908142365311565886) (lf 1677893641)) (node (lf 864792845495894168) (lf 100065222246416) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 132506252353681) (lf 112162400469046) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 8781478916191355863048) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1597575) (lf 1108019664322756792) (lf 1062963868517138444) (lf 1597575)) (node (lf 1026913085091496068) (lf 927848735823216664) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8657575997) (lf 819738703387082776) (lf 8657575997) (lf 8657575997)) (node (lf 1728667) (lf 1080966173472718906) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3227907) (lf 7010528450110397169700) (lf 7379454317793297612932)) (node (lf 4094009387) (lf 15033983072) (lf 4094009387) (lf 4094009387)) (node (lf 110514274869385) (lf 7527109338470707314718) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1004393985495842824) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435957261) (lf 3162419) (lf 9445615764733333897258) (lf 5435957261)) (node (lf 11289920815357227327522) (lf 131952335093872) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967751) (lf 918826691282436136) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 1153049062921994344) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667656) (lf 3228009) (lf 8781713142954398154832) (lf 972878684850667656)) (node (lf 105015911276715) (lf 7084387473004291375120) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762089264516544363790356) (lf 109964048269376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991999184976) (lf 8781587002582412951560) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 4630814725) (lf 114852675792889672658419804) (lf 7674611224670521081870) (lf 4630814725)) (node (lf 1384489) (lf 878307491057238046) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 7822320290746845429784) (lf 614467) (lf 614467)) (node (lf 1810645) (lf 8855365002464456196160) (lf 1810645) (lf 1810645))) (node (node (lf 42334217707533) (lf 3260685) (lf 9002857874867945439268) (lf 42334217707533)) (node (lf 59927477723173) (lf 107214598537270) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 9371846796239801221150) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 950352989393338382) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3547567) (lf 8560145035292481929272) (lf 12013723795)) (node (lf 105015777091763) (lf 8855121781696298680336) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192783) (lf 116559775957036) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 7010402333927667777544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14832607381) (lf 3277173) (lf 14832607381) (lf 14832607381)) (node (lf 11658900736126696767532) (lf 7600977371862391160848) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 974871) (lf 116561923440716) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 846758097832804364) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134610055) (lf 140204578824383) (lf 8707800029585975410702) (lf 10134610055)) (node (lf 7046897705) (lf 13087637548) (lf 7046897705) (lf 7046897705)) (node (lf 125908377247941) (lf 6715371534432717832222) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942040) (lf 8855365006862502707272) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961593097067841052678) (lf 3408159) (lf 6936804525309719674918) (lf 9961593097067841052678)) (node (lf 12819193999) (lf 1008911880586788928) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162629) (lf 105564391079976) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454243913) (lf 1004403883113906214) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1237015) (lf 3359055) (lf 8707746011679214305340) (lf 1237015)) (node (lf 35737953558569) (lf 7084306408210998558736) (lf 35737953558569) (lf 35737953558569)) (node (lf 114912858316945) (lf 9371846803936382615596) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584177088541573222) (lf 6936723444023752441864) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080579601) (lf 3473791) (lf 2080579601) (lf 2080579601)) (node (lf 69823216705591) (lf 7379409281792660979736) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777753) (lf 139653010145376) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 1153011673150554124) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 548871) (lf 17248985305) (lf 1062952873400696844) (lf 548871)) (node (lf 1351717) (lf 107212048400400) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 100065759117336) (lf 17114325175) (lf 17114325175)) (node (lf 1007699) (lf 8265006138411358617658) (lf 1007699) (lf 1007699))) (node (node (lf 92918464454789) (lf 17249067201) (lf 6789149506826970382372) (lf 92918464454789)) (node (lf 10994736881380184383522) (lf 13087801408) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1646665) (lf 116558836432926) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 9371954912317672259668) (lf 1892515) (lf 1892515))) (node (node (lf 1140973581) (lf 3195179) (lf 9445795906519405789222) (lf 1140973581)) (node (lf 7583834153) (lf 1008919579315667022) (lf 7583834153) (lf 7583834153)) (node (lf 1062970472097464516) (lf 7379562412976084877352) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1925227) (lf 950373883201585212) (lf 1925227) (lf 1925227))) (node (node (lf 5973155865) (lf 3375457) (lf 8781713133058793504830) (lf 5973155865)) (node (lf 33539064487979) (lf 112159850332176) (lf 33539064487979) (lf 33539064487979)) (node (lf 8855446076609906966672) (lf 131953610063926) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 8560136001704948105224) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597587) (lf 8523849851) (lf 1099008059235991564) (lf 1597587)) (node (lf 10846928731713944436742) (lf 1080971123154092056) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1056833) (lf 8855274908481676066840) (lf 1056833) (lf 1056833)) (node (lf 9224371956932425629850) (lf 7822320312737077985344) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1006739467) (lf 3293443) (lf 7010591500505180471332) (lf 1006739467)) (node (lf 24741897609229) (lf 1335420) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 9371783745845017919518) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1004406080123928584) (lf 7852564517) (lf 7852564517))) (node (node (lf 663569) (lf 3408183) (lf 9445795908718429044778) (lf 663569)) (node (lf 133602945163411) (lf 139648916504700) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 8855446054063609479208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 738665108095467528) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959644179) (lf 3195245) (lf 9445831958406169002064) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 8264979093723850162192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9003002018649834406084) (lf 123158187999296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 8781695088973470040072) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11074183301) (lf 114852565098911132447113276) (lf 7231970431693979353102) (lf 11074183301)) (node (lf 57727112241189) (lf 1008913529518686238) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8265060162915189489688) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 954868682440998976) (lf 1040479) (lf 1040479))) (node (node (lf 9887797121270329483274) (lf 3211535) (lf 8781505953182282924068) (lf 9887797121270329483274)) (node (lf 103915460059301) (lf 918841538850160698) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181295691) (lf 927828392979054622) (lf 7181295691) (lf 7181295691)) (node (lf 7986798631) (lf 1004393987374891044) (lf 7986798631) (lf 7986798631))) (node (node (lf 46730922074117) (lf 3293509) (lf 9445669815625443835960) (lf 46730922074117)) (node (lf 105015777091735) (lf 6346391609265000529936) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843418185) (lf 139649520484396) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 7674512142180183867400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14765490330) (lf 3187075) (lf 14765490330) (lf 14765490330)) (node (lf 12953559227) (lf 8855364976076177129488) (lf 12953559227) (lf 12953559227)) (node (lf 1777863) (lf 139651667968076) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 747687700647411724) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13356032135) (lf 9445881521099197104318) (lf 9445795893325266255886) (lf 13356032135)) (node (lf 128104447402149) (lf 918828892922937388) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 94568603549726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1080973870054113352) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 3522847) (lf 8781478932684030279718) (lf 87420906365063)) (node (lf 16040583335) (lf 105564056027200) (lf 16040583335) (lf 16040583335)) (node (lf 59928551661581) (lf 116559507521576) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040680) (lf 950360687853895722) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10268893331) (lf 3490127) (lf 8707800054874742849596) (lf 10268893331)) (node (lf 1405158271937331240) (lf 8855193839290336739344) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 132506252353743) (lf 918828890305691692) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 8781397851398063046664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6509813777) (lf 878285499884830736) (lf 6509813777) (lf 6509813777)) (node (lf 12953575611) (lf 711652312329994264) (lf 12953575611) (lf 12953575611)) (node (lf 6510288969) (lf 7084387493895012302902) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 1153012772662198284) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1106053) (lf 16443449529) (lf 936853181466918924) (lf 1106053)) (node (lf 10773348921001831055364) (lf 878296495538143256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 112160387203096) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 8265042167208377647162) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111941) (lf 17248952513) (lf 7674593222366639472676) (lf 110512261111941)) (node (lf 15772000427) (lf 13691805772) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 139648580960286) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 1080987064193646688) (lf 1990851) (lf 1990851))) (node (node (lf 1140973577) (lf 3457325) (lf 8707691958588081111082) (lf 1140973577)) (node (lf 1369155863667114024) (lf 116561319788628) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 61028331806735) (lf 8265006128515753967656) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 1153024867290472508) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094462601) (lf 3490145) (lf 8781587035567761784900) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 131951059927056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 696403) (lf 109963645616186) (lf 696403) (lf 696403)) (node (lf 7584211025) (lf 7674701293364533772296) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1409359877) (lf 17114816747) (lf 7674512145478718750734) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 774708756708950046) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304824) (lf 7600923333064909127704) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389402717) (lf 9371846814931498893376) (lf 8389402717) (lf 8389402717))) (node (node (lf 5033287691) (lf 3178761) (lf 8781478931584518651940) (lf 5033287691)) (node (lf 59926403964941) (lf 878304194132918326) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 7822284265248361283614) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 116009482878988) (lf 15638241477) (lf 15638241477))) (node (node (lf 13959831694) (lf 3211577) (lf 9445795913116475555890) (lf 13959831694)) (node (lf 1089973376418857106) (lf 6346364587667236257808) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1712209) (lf 9372026945722454507560) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 855758700151930888) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269899) (lf 3162479) (lf 9445804952201567518828) (lf 1269899)) (node (lf 9224218816401005428890) (lf 8265006115321614434320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003002017000365523092) (lf 112163608428616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 765690004797243404) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1105927) (lf 115457138711704186634747998) (lf 8781496933888400261134) (lf 1105927)) (node (lf 31338833174537) (lf 1144021518340046878) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 954846692208443416) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089183) (lf 9371954901322555981888) (lf 2089183) (lf 2089183))) (node (node (lf 17043571204103) (lf 3227925) (lf 8560226089090658467876) (lf 17043571204103)) (node (lf 103365704237220) (lf 1080971125435793466) (lf 103365704237220) (lf 103365704237220)) (node (lf 13758980235) (lf 1008893186271871006) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 950362886474530852) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876947) (lf 3424585) (lf 7231979464182001549372) (lf 10268876947)) (node (lf 105015642742935) (lf 7379409277394614468624) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418129) (lf 7379535393577343860780) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 7010501413119470108680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 4228112399) (lf 3416479) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 1080943083728535568) (lf 1564735) (lf 1564735)) (node (lf 2023635) (lf 13825441870) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 846766893925957644) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40134926082057) (lf 70927023841393) (lf 7231862348601457147924) (lf 40134926082057)) (node (lf 101716168319113) (lf 1008900885470511148) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 7527046288075924013086) (lf 5302198343) (lf 5302198343)) (node (lf 843843) (lf 8855365009061525962828) (lf 843843) (lf 843843))) (node (node (lf 113810124972175) (lf 3178789) (lf 7674692302657953431590) (lf 113810124972175)) (node (lf 130854635782310) (lf 918844288233209928) (lf 130854635782310) (lf 130854635782310)) (node (lf 100344827939109294114947084) (lf 139649252048936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 950367284923760682) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671546515) (lf 3424597) (lf 8781695117560772362300) (lf 10671546515)) (node (lf 12953526455) (lf 6715389541134645952528) (lf 12953526455) (lf 12953526455)) (node (lf 132505178579145) (lf 8265096202707324796972) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 7674611221371986198536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6510092313) (lf 878296495001272336) (lf 6510092313) (lf 6510092313)) (node (lf 106115691372703) (lf 7084306412609045069848) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564368585) (lf 7527136373262611120182) (lf 14564368585) (lf 14564368585)) (node (lf 2023607) (lf 855777391849848844) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1597573) (lf 15638143161) (lf 1153025966801928204) (lf 1597573)) (node (lf 125905424130181) (lf 878304192119652376) (lf 125905424130181) (lf 125905424130181)) (node (lf 8657575999) (lf 131951596797976) (lf 8657575999) (lf 8657575999)) (node (lf 2056415) (lf 927843786141843514) (lf 2056415) (lf 2056415))) (node (node (lf 110512261243017) (lf 3162371) (lf 9445480653445977653284) (lf 110512261243017)) (node (lf 15771984011) (lf 14228676692) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485877768) (lf 819742001921966110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 116009886015530) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957193) (lf 3244337) (lf 8707709972986590625834) (lf 1140957193)) (node (lf 11216124835160998084624) (lf 123156242071648) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 100948774286038799349235726) (lf 7822320299542938452008) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 950367286265937982) (lf 16846266603) (lf 16846266603))) (node (node (lf 828746454143238280) (lf 3309923) (lf 9445795923012080205892) (lf 828746454143238280)) (node (lf 103916399648939) (lf 7084369458605781860368) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728659) (lf 123157785346106) (lf 1728659) (lf 1728659)) (node (lf 7584194641) (lf 9445588724443871952904) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 2483134469) (lf 1144052310303654074) (lf 7674584203072756809742) (lf 2483134469)) (node (lf 12282290311) (lf 819744752982736926) (lf 12282290311) (lf 12282290311)) (node (lf 140750441922744) (lf 864774699660869656) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305045) (lf 918839885421969472) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3326217) (lf 7674692301558441803812) (lf 11476885643)) (node (lf 4094009357) (lf 1008906383028650038) (lf 4094009357) (lf 4094009357)) (node (lf 7969930299079227113608) (lf 9371810767442782191646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 116011093688332) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3178813) (lf 8707709980683172020280) (lf 3422724115)) (node (lf 34638441930791) (lf 7379382255796850196496) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523155985) (lf 105564659515436) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824881924623630630956) (lf 1152996279987568648) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12550660251) (lf 3441009) (lf 12550660251) (lf 12550660251)) (node (lf 68723839311931) (lf 7527172381168909221904) (lf 68723839311931) (lf 68723839311931)) (node (lf 680007) (lf 131954818023496) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 1062927584632881164) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 9597689991) (lf 115457101795695841518534718) (lf 7674728318260832927758) (lf 9597689991)) (node (lf 7046766629) (lf 864783498371137576) (lf 7046766629) (lf 7046766629)) (node (lf 117111747322053) (lf 1080947481775046680) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194929471084095537232) (lf 7600977402648716738632) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9961376916589078724614) (lf 3408153) (lf 9445777891021384646692) (lf 9961376916589078724614)) (node (lf 129754989961380) (lf 918839888039215168) (lf 129754989961380) (lf 129754989961380)) (node (lf 8634004080183119200394) (lf 1144001175227432990) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 1044957720103157796) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295441557) (lf 3375437) (lf 8781505966376422457404) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 9371657637358869921808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192721) (lf 7600959372857044434988) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 3359103) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356211743) (lf 6346391613663047041048) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023623) (lf 14228095060) (lf 2023623) (lf 2023623)) (node (lf 1675403390463279188) (lf 1044925280483049484) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 79791760605869320014209028) (lf 70927023743041) (lf 9445498659048394145812) (lf 79791760605869320014209028)) (node (lf 828755251310133384) (lf 107213927448620) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181895) (lf 774706005648179230) (lf 5302181895) (lf 5302181895)) (node (lf 1892581) (lf 1080976069077368908) (lf 1892581) (lf 1892581))) (node (node (lf 13892706443) (lf 3309861) (lf 9002857875967457067046) (lf 13892706443)) (node (lf 1071961176328683662) (lf 1008916280780783688) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 121510062301381) (lf 7600878305864728363048) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145189) (lf 1071972721200316458) (lf 16175145189) (lf 16175145189))) (node (node (lf 12282159239) (lf 3424599) (lf 9445795918614033694780) (lf 12282159239)) (node (lf 106115288604825) (lf 7600833256674315042832) (lf 106115288604825) (lf 106115288604825)) (node (lf 132505178579089) (lf 1080958476891324460) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 7010591485112017682440) (lf 16175194319) (lf 16175194319))) (node (node (lf 303139) (lf 13087408144) (lf 303139) (lf 303139)) (node (lf 140200686117023) (lf 6715389545532692463640) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843417) (lf 9371810780636921724982) (lf 1843417) (lf 1843417)) (node (lf 17114783927) (lf 846777889042399244) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 155653) (lf 17249001657) (lf 882808885621522444) (lf 155653)) (node (lf 1368227) (lf 918841536031588368) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 8264916047727113371672) (lf 17114325179) (lf 17114325179)) (node (lf 761931) (lf 1144014369366966326) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 70926084087873) (lf 8781505944386189901844) (lf 110511187370119)) (node (lf 1400875) (lf 13087752250) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 109961766567966) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 9372026966613175435342) (lf 1925351) (lf 1925351))) (node (node (lf 7600770206283894702214) (lf 3309863) (lf 8560226090190170095654) (lf 7600770206283894702214)) (node (lf 7583834157) (lf 1008918479804039244) (lf 7583834157) (lf 7583834157)) (node (lf 990906280989769924) (lf 7084387486198430908456) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789159081) (lf 1044957721445335096) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3825410069) (lf 3440987) (lf 8781695118660283990078) (lf 3825410069)) (node (lf 1531963) (lf 102264245534736) (lf 1531963) (lf 1531963)) (node (lf 8855446076609906966728) (lf 113261912113206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 9445561702846107680776) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1204363) (lf 1153056760108089528) (lf 1153035862406725644) (lf 1204363)) (node (lf 1026915284114751620) (lf 954870333587488792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8657575997) (lf 7084387477402337886232) (lf 8657575997) (lf 8657575997)) (node (lf 2056395) (lf 9372026955618059157562) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 8707628904894762926116) (lf 7379454317793767399558)) (node (lf 3020251149) (lf 16107462768) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035271) (lf 7600896314765679738910) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 950352988990685192) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435957261) (lf 3195187) (lf 8707800044979138199594) (lf 5435957261)) (node (lf 11289920813158002606098) (lf 131954482577520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858267791) (lf 9371864816135868874792) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 1153051255569743955) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850651272) (lf 3309929) (lf 9003074071839315427408) (lf 972878684850651272)) (node (lf 105015911211163) (lf 7379535378184181071888) (lf 105015911211163) (lf 105015911211163)) (node (lf 102762974726248130400632852) (lf 112163071557696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 9002947931467330224136) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000343173) (lf 114852675792889672658419772) (lf 7674647253467540111374) (lf 10000343173)) (node (lf 2751782949) (lf 900827138461597726) (lf 2751782949) (lf 2751782949)) (node (lf 1614019) (lf 8265042148516679974936) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 927847084676726848) (lf 1810637) (lf 1810637))) (node (node (lf 9887652990688889487364) (lf 3293453) (lf 9445579732637779984420) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 1144021519950659638) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8265060166213724373022) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1004417075643023374) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013756563) (lf 3178821) (lf 8707718987882426777656) (lf 12013756563)) (node (lf 101717107957927) (lf 684626316519211024) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750412305) (lf 123156845821996) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 7674485120582419595272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12617728148) (lf 3309941) (lf 12617728148) (lf 12617728148)) (node (lf 1423205656064114732) (lf 8265060158517142978576) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 103367511432038938879508502) (lf 123158993305676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 882786895388639244) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208351879) (lf 140204310388927) (lf 8781587005880947834894) (lf 11208351879)) (node (lf 7046766601) (lf 878301994438541356) (lf 7046766601) (lf 7046766601)) (node (lf 117111747289221) (lf 7084306415907579953182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 8855446071655795523656) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 87420906365067) (lf 3440927) (lf 7674674288259443916838) (lf 87420906365067)) (node (lf 16040583339) (lf 1008913531800387648) (lf 16040583339) (lf 16040583339)) (node (lf 44535388872717) (lf 109962437656616) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 1004406082137194534) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2080579607) (lf 3408207) (lf 8781532987974186729532) (lf 2080579607)) (node (lf 35737953558553) (lf 7527028265980833103888) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085573321) (lf 7600977387255553949740) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 7010510420318724866056) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 4362330137) (lf 3506559) (lf 4362330137) (lf 4362330137)) (node (lf 69823216705567) (lf 7822131139562495524888) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288981) (lf 16107143280) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615636) (lf 828753594659684364) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 155659) (lf 17248985273) (lf 1071960072789655564) (lf 155659)) (node (lf 10773096719422698307588) (lf 1144021517400522768) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551833759) (lf 102264782405656) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007691) (lf 8855301948771138011194) (lf 1007691) (lf 1007691))) (node (node (lf 110510650499205) (lf 141304358904033) (lf 6936723459416915230756) (lf 110510650499205)) (node (lf 10994736873683535806474) (lf 13423108168) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 123155906297886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 1080980467123880020) (lf 1990891) (lf 1990891))) (node (node (lf 1140973581) (lf 3244331) (lf 9445804913718660546598) (lf 1140973581)) (node (lf 7583637521) (lf 113262784905294) (lf 7583637521) (lf 7583637521)) (node (lf 1062970472298815684) (lf 7527136365566029725736) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449976939) (lf 1044957721713770556) (lf 7449976939) (lf 7449976939))) (node (node (lf 84628054252196339615170568) (lf 3408225) (lf 9445795919713545322558) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 113259361976336) (lf 34638576115755) (lf 34638576115755)) (node (lf 8855446076609906933904) (lf 12214829110) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584211053) (lf 8707709954294892953608) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 7158066364012550996100) (lf 8389615675) (lf 1153051255569743884) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 107212585271320) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691421881) (lf 837753101896597528) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 8265042170506912530496) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3318163) (lf 7674674287159932289060) (lf 2885787659)) (node (lf 59926403964965) (lf 1597564) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7379562407478526738462) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 950373879711924232) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 3424567) (lf 9445831937515448074282) (lf 114908697059465)) (node (lf 837769598262853778) (lf 139651063988348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297806) (lf 1008898683830009896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 765686706262343688) (lf 1941613) (lf 1941613))) (node (node (lf 3959644171) (lf 3244397) (lf 8781713156148537688168) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 9371783738148436525072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8117540287063797563540) (lf 131954281152576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 8781713103371979554824) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 13221666949) (lf 114852675792886373586534460) (lf 7674692289463813898254) (lf 13221666949)) (node (lf 3825541159) (lf 1080971123556745246) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 8855355973274968883224) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 9371900858127027437632) (lf 778271) (lf 778271))) (node (node (lf 9887797121270128132100) (lf 3293455) (lf 9445588739837034741796) (lf 9887797121270128132100)) (node (lf 130303739125925) (lf 954870335869190202) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 8265096195010743402526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 950352990869733412) (lf 6912794663) (lf 6912794663))) (node (node (lf 1243006692703223812) (lf 3342661) (lf 8707908139066776682552) (lf 1243006692703223812)) (node (lf 135802505339063) (lf 86871082516496) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535388905489) (lf 6863008545114027376684) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 8707529810309797806088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120958896783508) (lf 3219847) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685107373) (lf 8855446040869469945872) (lf 12685107373) (lf 12685107373)) (node (lf 2023641) (lf 116562057658446) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 765702099425329164) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1122313) (lf 9445881518900173848766) (lf 6125057704176870785044) (lf 1122313)) (node (lf 101716168335497) (lf 918841537910636588) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 6715389548831227346974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 9372026963314640552008) (lf 942181) (lf 942181))) (node (node (lf 9731956871) (lf 3211553) (lf 9445561719338782097446) (lf 9731956871)) (node (lf 16040386703) (lf 107215269625920) (lf 16040386703) (lf 16040386703)) (node (lf 59929625468941) (lf 123156577386536) (lf 59929625468941) (lf 59929625468941)) (node (lf 108807456308923179341512744) (lf 950362886877184042) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671562903) (lf 3539279) (lf 8781587031169715273788) (lf 10671562903)) (node (lf 1405158271937331224) (lf 756683910557270032) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709085573265) (lf 9371864818334892130348) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 9445480638052814864392) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6510092319) (lf 878288798419763216) (lf 6510092319) (lf 6510092319)) (node (lf 106115691405471) (lf 92369177608216) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288921) (lf 8264979114614571089974) (lf 6510288921) (lf 6510288921)) (node (lf 2023667) (lf 801734195516096524) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1138821) (lf 17248887001) (lf 1044939574134423564) (lf 1138821)) (node (lf 10773348923200854310916) (lf 10939990040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592317) (lf 113259898847256) (lf 4362592317) (lf 4362592317)) (node (lf 1810635) (lf 900822188377571386) (lf 1810635) (lf 1810635))) (node (node (lf 92919001391241) (lf 17248821441) (lf 8560036937906308562980) (lf 92919001391241)) (node (lf 102815948431499) (lf 13825761358) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 6863008537417445982238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 9372026976508780085344) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 3506477) (lf 7231970447087142141994) (lf 44531361898505)) (node (lf 1369155862324903952) (lf 1144030866671910996) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 43435743043599) (lf 8855301938875533361192) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266859) (lf 1153037515701092412) (lf 8255266859) (lf 8255266859))) (node (node (lf 101715094446217) (lf 3514795) (lf 9445669822222513602628) (lf 101715094446217)) (node (lf 105016045559987) (lf 9664692240) (lf 105016045559987) (lf 105016045559987)) (node (lf 1745107) (lf 112162668904506) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 8560145008904202862600) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2483101701) (lf 17114816699) (lf 6125057700878335901710) (lf 2483101701)) (node (lf 12282306727) (lf 878296495940796446) (lf 12282306727) (lf 12282306727)) (node (lf 1153027620231151800) (lf 7822284261949826400280) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820749) (lf 7600977398250670227520) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3211529) (lf 9445561718239270469668) (lf 10403045515)) (node (lf 4094009381) (lf 878307492667850806) (lf 4094009381) (lf 4094009381)) (node (lf 119311039013001) (lf 8265006123018195828766) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 122606552645644) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358941237384) (lf 3359035) (lf 7010609525898806263864) (lf 114358941237384)) (node (lf 1499191) (lf 83572547584016) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 1144006672785571880) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 882780298318807048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1532059) (lf 3285391) (lf 1532059) (lf 1532059)) (node (lf 9224227823600260169882) (lf 8855301925681393827856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729171) (lf 113263120072776) (lf 729171) (lf 729171)) (node (lf 141303419314385) (lf 846754799297871884) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1006706695) (lf 115457138711704186634616894) (lf 9445579720543152078862) (lf 1006706695)) (node (lf 57727112241161) (lf 11275624488) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 8855446045267516456984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 1080969472007602240) (lf 1826975) (lf 1826975))) (node (node (lf 43432789811215) (lf 3277077) (lf 8781587017975575740452) (lf 43432789811215)) (node (lf 129753983303844) (lf 107214866972730) (lf 129753983303844) (lf 129753983303844)) (node (lf 15772278987) (lf 9371954882630858309662) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 1004406082002976804) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 3457353) (lf 7674701321951836094524) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 8264852992934283558928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192777) (lf 7600896322462261133356) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218401956012) (lf 7231862342004387381256) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 86441664369572064459407374) (lf 3441021) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 9372026932528314974224) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728663) (lf 139651802185806) (lf 1728663) (lf 1728663)) (node (lf 68727329415253) (lf 855774093314916364) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 79790579942186610048679940) (lf 70927023841377) (lf 8707601874500905631764) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 1008913530458210348) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912811079) (lf 7600833264370896437278) (lf 6912811079) (lf 6912811079)) (node (lf 942187) (lf 8855446073854818779212) (lf 942187) (lf 942187))) (node (node (lf 13892722831) (lf 3195173) (lf 8560136018197622521894) (lf 13892722831)) (node (lf 130853293572238) (lf 927851485340483656) (lf 130853293572238) (lf 130853293572238)) (node (lf 100344827939109294114897932) (lf 7084369471799921393704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 950373881993625642) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282159251) (lf 3473749) (lf 9445777904215524180028) (lf 12282159251)) (node (lf 101717107875993) (lf 6862963493724590800912) (lf 101717107875993) (lf 101717107875993)) (node (lf 114912724066449) (lf 8855446056262632734764) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 8707628889501600137224) (lf 16175194343) (lf 16175194343))) (node (node (lf 6510092305) (lf 9663963152) (lf 6510092305) (lf 6510092305)) (node (lf 140200686117047) (lf 7527028270378879615000) (lf 140200686117047) (lf 140200686117047)) (node (lf 1777877) (lf 7600923349557583544374) (lf 1777877) (lf 1777877)) (node (lf 17114783987) (lf 936842186350477324) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138823) (lf 1153056760913527000) (lf 936856480001851404) (lf 1138823)) (node (lf 774711505958748292) (lf 878307490654584856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362575929) (lf 10201563160) (lf 4362575929) (lf 4362575929)) (node (lf 1826971) (lf 9371873833230728282170) (lf 1826971) (lf 1826971))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6567806592340562624548) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 15033172003) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 9371765731446508404766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 1004380791356112904) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140957193) (lf 3260721) (lf 9445579735936314867754) (lf 1140957193)) (node (lf 32439284424723) (lf 123158389555296) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929465358) (lf 8265042157312772997160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1062953972912513086) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 3342691) (lf 8707908152260916215888) (lf 972861642219094152)) (node (lf 103916399648923) (lf 7600878292670588829712) (lf 103916399648923) (lf 103916399648923)) (node (lf 1744981) (lf 131953878499386) (lf 1744981) (lf 1744981)) (node (lf 8657969257) (lf 7674728314962298044424) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 4630618117) (lf 70926889558125) (lf 8707601871202370748430) (lf 4630618117)) (node (lf 15503646887) (lf 878301993499017246) (lf 15503646887) (lf 15503646887)) (node (lf 140750441906360) (lf 9371810764144247308312) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101305037) (lf 9371864829330008408128) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624500363) (lf 3178765) (lf 8560136017098110894116) (lf 13624500363)) (node (lf 7315365933) (lf 1008913531129298998) (lf 7315365933) (lf 7315365933)) (node (lf 8560226109437932765320) (lf 7600959365160463040542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 122608163454988) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3244349) (lf 8781496956978144444472) (lf 10134659219)) (node (lf 34638307680295) (lf 7526956208386795044880) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412361) (lf 109962706092076) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016382146554406048989228) (lf 6051171642093026263048) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12550627475) (lf 3457393) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 7600959357463881646096) (lf 68723570860077) (lf 68723570860077)) (node (lf 974931) (lf 13422788680) (lf 974931) (lf 974931)) (node (lf 1153054011731837136) (lf 1152999578522468364) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 10134560903) (lf 141304358985967) (lf 8707745986390446866446) (lf 10134560903)) (node (lf 31338833158153) (lf 878307491728326696) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 9372026936926361485336) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441489) (lf 8265060189303468556360) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81605370651179753903570950) (lf 3424537) (lf 8781713118765142343716) (lf 81605370651179753903570950)) (node (lf 12819194023) (lf 918841539252813888) (lf 12819194023) (lf 12819194023)) (node (lf 1679437) (lf 94569274638376) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1062965521542905892) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3391821) (lf 9445588753031174275132) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 92368640737296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912858317001) (lf 8265042159511796252716) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 8781388844198808289288) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 999903581552459918) (lf 3383707) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956087) (lf 86871619387416) (lf 69823350956087) (lf 69823350956087)) (node (lf 1630359) (lf 139652204838996) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 1062939679260966924) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 84122371432583) (lf 70927023611969) (lf 7010591491709087449108) (lf 84122371432583)) (node (lf 1044936279962468516) (lf 1144021519279570988) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893181639) (lf 9371720695450234617886) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 9372026965513663807564) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3326245) (lf 9445579733737291612198) (lf 10671480967)) (node (lf 4362444841) (lf 1080973874818842696) (lf 4362444841) (lf 4362444841)) (node (lf 130306155323589) (lf 7822239234749645635624) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 1098994318964588586) (lf 15638241449) (lf 15638241449))) (node (node (lf 6715326495144419672198) (lf 3473751) (lf 9445804925813288452156) (lf 6715326495144419672198)) (node (lf 12953526441) (lf 8855211853688846254096) (lf 12953526441) (lf 12953526441)) (node (lf 132506252353737) (lf 102266795671606) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 7674674271766769500168) (lf 17114718443) (lf 17114718443))) (node (node (lf 319523) (lf 878301992559493136) (lf 319523) (lf 319523)) (node (lf 12819325111) (lf 6862963498122637312024) (lf 12819325111) (lf 12819325111)) (node (lf 15101272217) (lf 900819989354315830) (lf 15101272217) (lf 15101272217)) (node (lf 17249001717) (lf 855785088431357964) (lf 17249001717) (lf 17249001717)))))) (node (node (node (node (node (lf 90119) (lf 16577798329) (lf 936852081955274764) (lf 90119)) (node (lf 1400995) (lf 1008913528579162128) (lf 1400995) (lf 1400995)) (node (lf 140200551866527) (lf 8855211858086892765208) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007709) (lf 7527136375461634375738) (lf 1007709) (lf 1007709))) (node (node (lf 110512261111943) (lf 17249067249) (lf 8707800032884510294036) (lf 110512261111943)) (node (lf 58827831861259) (lf 12885426211) (lf 58827831861259) (lf 58827831861259)) (node (lf 15503777927) (lf 112160789856286) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 1144027563506499662) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3326247) (lf 8707908129171172032550) (lf 1187857)) (node (lf 7583670289) (lf 1080976073842098252) (lf 7583670289) (lf 7583670289)) (node (lf 1062963875027697860) (lf 8264979106917989695528) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15638012073) (lf 1062950674377629752) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759285257) (lf 3490139) (lf 9003056047545201262654) (lf 31337759285257)) (node (lf 34638710399027) (lf 105562780467216) (lf 34638710399027) (lf 34638710399027)) (node (lf 8265082710607389065360) (lf 116560447045686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 7231970428395444469768) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335435) (lf 1153055660596461752) (lf 1062977062656868364) (lf 1335435)) (node (lf 1368103) (lf 1008895936929988632) (lf 1368103) (lf 1368103)) (node (lf 532537) (lf 7379535382582227583000) (lf 532537) (lf 532537)) (node (lf 1663131) (lf 7527172407557188288576) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399556) (lf 3260675) (lf 9445498667844487168036) (lf 7379454317793767399556)) (node (lf 7315234859) (lf 16107044931) (lf 7315234859) (lf 7315234859)) (node (lf 114912455614601) (lf 8264979101420431556638) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 950360685572194312) (lf 7315693605) (lf 7315693605))) (node (node (lf 139273) (lf 3227955) (lf 8707908131370195288106) (lf 139273)) (node (lf 11289920815357025861650) (lf 1144046257687216240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967695) (lf 8855364989270316662824) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 1153052361456877678) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 3342697) (lf 9445795929609149972560) (lf 1269787)) (node (lf 138001528610987) (lf 7527109330774125920272) (lf 138001528610987) (lf 138001528610987)) (node (lf 119311307415701) (lf 113262583201856) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 9445669789237164769288) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074084997) (lf 114852675792889672658288700) (lf 8707691943194918322190) (lf 11074084997)) (node (lf 31338833174565) (lf 918841536971112478) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 900803496679899160) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 9371873836529263165504) (lf 794719) (lf 794719))) (node (node (lf 9887797105876965343236) (lf 3326221) (lf 8560145024297365651492) (lf 9887797105876965343236)) (node (lf 59927477723149) (lf 878307492936286266) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 918821193724297246) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 950352989795991572) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 8560226100085774745656) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 9371630615761105649680) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843434513) (lf 131952938975276) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823949) (lf 9445372551661757775880) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14765211796) (lf 3252619) (lf 14765211796) (lf 14765211796)) (node (lf 1423205656265465900) (lf 8855355968876922372112) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1777875) (lf 131955086458956) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 1062930883167813644) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 9445881521099734106334) (lf 9002947934765865107470) (lf 13355835527)) (node (lf 101716168335525) (lf 900814494413422636) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 8264898036627138740254) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564909264) (lf 1008916276016054344) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9731956875) (lf 3473695) (lf 8560118003799113007142) (lf 9731956875)) (node (lf 16040419471) (lf 1080969474624847936) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162573) (lf 112161460944936) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 1044957720237375526) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691192343) (lf 3440975) (lf 9445615774628938547260) (lf 3691192343)) (node (lf 31339772715033) (lf 7600815242275805528080) (lf 31339772715033) (lf 31339772715033)) (node (lf 132505178595529) (lf 8265060173910305767468) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573198) (lf 7674593206973476683784) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 6509813785) (lf 3539327) (lf 6509813785) (lf 6509813785)) (node (lf 69823216672799) (lf 8264852997332330070040) (lf 69823216672799) (lf 69823216672799)) (node (lf 5973385289) (lf 139654083887216) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 846767993437601804) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 16443580633) (lf 1098981670956531724) (lf 548875)) (node (lf 10773348923201055662114) (lf 878288798956634136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325151) (lf 105563317338136) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608356753915930) (lf 864793391358541882) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 141304358904001) (lf 7010510435711887654948) (lf 92919001325701)) (node (lf 12550774955) (lf 13423370312) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 131951999451166) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 9372026969911710318676) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 3309867) (lf 6936804527508742930474) (lf 44531361898509)) (node (lf 7583834129) (lf 1008922877850550356) (lf 7583834129) (lf 7583834129)) (node (lf 1695823) (lf 7600923341861002149928) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 1062965523153518652) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122774184073) (lf 3440993) (lf 9445804926912800079934) (lf 84122774184073)) (node (lf 34638576050203) (lf 116557896908816) (lf 34638576050203) (lf 34638576050203)) (node (lf 8855446076609772716176) (lf 139650191573046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211049) (lf 8781496930589865377800) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1089541) (lf 8523833403) (lf 1153052355081388044) (lf 1089541)) (node (lf 10847144904496058220550) (lf 1144021517937393688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197744829) (lf 7379562404179991855128) (lf 141300197744829) (lf 141300197744829)) (node (lf 6510321749) (lf 8855337980866691924032) (lf 6510321749) (lf 6510321749))) (node (node (lf 5033271307) (lf 3350935) (lf 8560118002699601379364) (lf 5033271307)) (node (lf 33538124898317) (lf 17046986878) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 7527136360068471586846) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1004417075240370184) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731948680) (lf 3522871) (lf 8707709977384637136946) (lf 9731948680)) (node (lf 1089973376620322978) (lf 5829855753602429288464) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125265038) (lf 9371954888128416448552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792478797) (lf 828737101985054728) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1302683) (lf 3309933) (lf 9445795942803289505896) (lf 1302683)) (node (lf 9224227824150620029082) (lf 7379562399781945344016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002018649834406036) (lf 12885917760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 9445795890026731372552) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221798021) (lf 2089087) (lf 8560136005003482988558) (lf 13221798021)) (node (lf 2751782921) (lf 89620801880094) (lf 2751782921) (lf 2751782921)) (node (lf 55530505183301) (lf 918817895189413912) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843423) (lf 8855446067257749012544) (lf 1843423) (lf 1843423))) (node (node (lf 9887797121270329483268) (lf 3178773) (lf 7674728330355460833316) (lf 9887797121270329483268)) (node (lf 130304812884139) (lf 1008908582051905594) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 954849990743326750) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 1004396186398179364) (lf 16040927463) (lf 16040927463))) (node (node (lf 1243039678052057092) (lf 3375433) (lf 8781713129760258621496) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 6862900443329807499280) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192781) (lf 7379517379178834346028) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 6125057697579801018376) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14765490324) (lf 3375485) (lf 14765490324) (lf 14765490324)) (node (lf 12953559213) (lf 1008885489690476560) (lf 12953559213) (lf 12953559213)) (node (lf 1777815) (lf 123159127523406) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 801730896981164044) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 22541666230281) (lf 9408965512754617893054) (lf 6272631656766815633428) (lf 22541666230281)) (node (lf 128105521160359) (lf 927836092177694764) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 6862963501421172195358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 1144024264971616328) (lf 876647) (lf 876647))) (node (node (lf 113809185431687) (lf 3244321) (lf 7010609516003201613862) (lf 113809185431687)) (node (lf 16040583311) (lf 1144019869408149568) (lf 16040583311) (lf 16040583311)) (node (lf 100344827939109294114947140) (lf 131952670539816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960348811304) (lf 1004406082405629994) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268893319) (lf 3375445) (lf 9445669817824467091516) (lf 10268893319)) (node (lf 106115288719529) (lf 9371702673355143708688) (lf 106115288719529) (lf 106115288719529)) (node (lf 132505178595473) (lf 8265069181109560524844) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 6789167505832317108232) (lf 16175194347) (lf 16175194347))) (node (node (lf 4362280977) (lf 878294295977984016) (lf 4362280977) (lf 4362280977)) (node (lf 140200686117051) (lf 6715371531134182948888) (lf 140200686117051) (lf 140200686117051)) (node (lf 5973286937) (lf 837769594571014198) (lf 5973286937) (lf 5973286937)) (node (lf 2089207) (lf 828755793682972684) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1204357) (lf 17248886969) (lf 1062953972912341004) (lf 1204357)) (node (lf 95119098552453) (lf 13087473688) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592313) (lf 116558433779736) (lf 4362592313) (lf 4362592313)) (node (lf 2056413) (lf 918836586887086138) (lf 2056413) (lf 2056413))) (node (node (lf 110511187435657) (lf 141303419248833) (lf 8707610890496253411364) (lf 110511187435657)) (node (lf 12550758539) (lf 13826023502) (lf 12550758539) (lf 12550758539)) (node (lf 99135164195684672269221896) (lf 7084369466302363254814) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 1144037459111149664) (lf 1597603) (lf 1597603))) (node (node (lf 139279) (lf 3178801) (lf 7674692304856976687146) (lf 139279)) (node (lf 1369155863667114000) (lf 1080987066810892384) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 61028197556239) (lf 864783495753891880) (lf 61028197556239) (lf 61028197556239)) (node (lf 7181262891) (lf 1153024867290570812) (lf 7181262891) (lf 7181262891))) (node (node (lf 119307280490633) (lf 3162467) (lf 8707908145663846449220) (lf 119307280490633)) (node (lf 105016045559979) (lf 139647641436176) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728707) (lf 113262180548666) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 8707718961494147710984) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4630585349) (lf 16846315707) (lf 6936714440123032567822) (lf 4630585349)) (node (lf 11342766215) (lf 10940039198) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231151800) (lf 8265006119719660945432) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389369941) (lf 8265060184905422045248) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3227913) (lf 7010609514903689986084) (lf 11476787339)) (node (lf 3020201997) (lf 918841538581725238) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 8855301933377975222302) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 116009885581324) (lf 16443613413) (lf 16443613413))) (node (node (lf 13959831688) (lf 3391803) (lf 7231970454783723536440) (lf 13959831688)) (node (lf 34638441930803) (lf 6862873421732043227152) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412365) (lf 100067101294636) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 936823494652559368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671579283) (lf 3342703) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 864770301614358544) (lf 1548349) (lf 1548349)) (node (lf 729159) (lf 116561655005256) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 855761998686830604) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 2617319431) (lf 115457138711704186097745982) (lf 7674701296663068655630) (lf 2617319431)) (node (lf 3825541157) (lf 13087604776) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 1008889887736987672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 9372026958916594040896) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794827) (lf 3293461) (lf 9445669804630327558180) (lf 43432789794827)) (node (lf 129754989961386) (lf 1144021520219095098) (lf 129754989961386) (lf 129754989961386)) (node (lf 13893197963) (lf 1080950780309930014) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 855774094724415524) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295408787) (lf 3490121) (lf 8560145037491505184828) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8855148803294062952464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53331750363153) (lf 8855274919476792344620) (lf 53331750363153) (lf 53331750363153)) (node (lf 1067481769849749676) (lf 7674584199774221926408) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 105014031999119) (lf 3473789) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244511) (lf 1143993478646038544) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023647) (lf 123159530176596) (lf 2023647) (lf 2023647)) (node (lf 68727329300565) (lf 882795691481792524) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 79791760605864921497911300) (lf 70927023841345) (lf 6936723450620822208532) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 1080958479508570156) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528711) (lf 8264916051025648255006) (lf 4899528711) (lf 4899528711)) (node (lf 876611) (lf 1008918475039309900) (lf 876611) (lf 876611))) (node (node (lf 10671480971) (lf 3227941) (lf 8707709970787567370278) (lf 10671480971)) (node (lf 130854635782286) (lf 927851487487967304) (lf 130854635782286) (lf 130854635782286)) (node (lf 130306155323595) (lf 7379517376979811090472) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257833) (lf 1044951123436044330) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671546503) (lf 3490133) (lf 8781713131959281877052) (lf 10671546503)) (node (lf 12416639145) (lf 7379472327789397770256) (lf 12416639145) (lf 12416639145)) (node (lf 132506252353741) (lf 1008900882853265452) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 7674647250169005228040) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1297071879068254224) (lf 10939924496) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 12953575583) (lf 8264898033328603856920) (lf 12953575583) (lf 12953575583)) (node (lf 14564368537) (lf 7822284278442500816950) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 1062942977795899404) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204359) (lf 1153056760913526968) (lf 1062957271447273484) (lf 1204359)) (node (lf 1026915284316102818) (lf 900827138058944536) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362575929) (lf 139648178307096) (lf 4362575929) (lf 4362575929)) (node (lf 1728715) (lf 8855446063959214129210) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3195139) (lf 6789167521225479897124) (lf 7379382255801213173892)) (node (lf 1417261) (lf 15033720928) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7084387480700872769566) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 950349690455752712) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3309873) (lf 8781505956480817807402) (lf 44531361882121)) (node (lf 63225878470707) (lf 1144037461594194016) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929432590) (lf 8265060171711282511912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 1098994320306765886) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667668) (lf 3178857) (lf 8781695128555888640080) (lf 972878684850667668)) (node (lf 103916399583387) (lf 8264961079325340647440) (lf 103916399583387) (lf 103916399583387)) (node (lf 64327135043605) (lf 12483264570) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 8560226073697495678984) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2483200005) (lf 70926889558077) (lf 8781388847497343172622) (lf 2483200005)) (node (lf 15503515783) (lf 878304192522305566) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 7527172385566955733016) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 7822347334334842257472) (lf 1843421) (lf 1843421))) (node (node (lf 909820593553129611) (lf 3195149) (lf 8707709969688055742500) (lf 909820593553129611)) (node (lf 7315234829) (lf 1080963977066709046) (lf 7315234829) (lf 7315234829)) (node (lf 8560262138234951729288) (lf 8265042151815214858270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 129756532932620) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 3277117) (lf 9445579743632896262200) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 7600743184681767469072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434569) (lf 112161729380396) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824868412175078228012) (lf 6272532570977943535624) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12550627467) (lf 3482023) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 8855337954478412857360) (lf 68723839311917) (lf 68723839311917)) (node (lf 679959) (lf 139651399532616) (lf 679959) (lf 679959)) (node (lf 1153054011731804368) (lf 738671705165299724) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 11208302727) (lf 141304358985919) (lf 8781532962685419290638) (lf 11208302727)) (node (lf 57727112224777) (lf 954870334661230632) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 1143997876692549656) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191888) (lf 8855355999663247949896) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9961593089371192508422) (lf 3473689) (lf 9445795905419894161444) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 927847087293972544) (lf 11476983951) (lf 11476983951)) (node (lf 42336231399437) (lf 100066832859176) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1153044111160246308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408773) (lf 3457357) (lf 7674728343549600366652) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 6715371526736136437776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573325) (lf 8855337969871575646252) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 9445471630853560107016) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 999903581552427150) (lf 3408255) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 6862900447727854010392) (lf 69823350956063) (lf 69823350956063)) (node (lf 2023575) (lf 131956428636256) (lf 2023575) (lf 2023575)) (node (lf 1675407238955302996) (lf 1071946878649925644) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 92918464454791) (lf 70926889525345) (lf 8707691946493453205524) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 12215148598) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503794375) (lf 100066161770526) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 1144026463994871884) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955783) (lf 3162407) (lf 8560145025396877279270) (lf 113810124955783)) (node (lf 3020234769) (lf 109964250021960) (lf 3020234769) (lf 3020234769)) (node (lf 130306960662733) (lf 8264961092519480180776) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108474212521) (lf 1153037514493132842) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 3490135) (lf 9445831947411052724284) (lf 1253401)) (node (lf 12953526425) (lf 774698309066784784) (lf 12953526425) (lf 12953526425)) (node (lf 123709085524113) (lf 105565330604086) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 8560117987306438590472) (lf 17114718439) (lf 17114718439))) (node (node (lf 352291) (lf 878304191582781456) (lf 352291) (lf 352291)) (node (lf 105015911309471) (lf 7379472332187444281368) (lf 105015911309471) (lf 105015911309471)) (node (lf 1777865) (lf 918834387863830582) (lf 1777865) (lf 1777865)) (node (lf 16577896681) (lf 1062950674377408524) (lf 16577896681) (lf 16577896681)))))))
set_option maxRecDepth 524288 in
private def p40475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c7ce804b1e960f144208fa1059a3dcc2cf8f7d04063ab41a1832d070a499c91443c58b3e1aa47be820311520f1c1e28415070a3e4c46187dd02763ddc1a1832c9187080c3e187c51eee0d0c19848a98b3e24f449f88a51152234c461814f001a4a12456c6250a111f763ee814f115a271293cc7dd09ba4a0a39dc70d0d8a1cea111c20304451cee39d86791352272c4cb42238d6a088a4a3d2731f1249347d2820304461ad435d8f9f1f4221044a387c10f7633c41288f67112636bc20a927785d63e4a4a3d24d1f4a49cc7c48fa110821e5c6f24351a49a3e941a886a924ba3e723efc03925090d4693c92731f1249347d28ead0fbe20fc7d3928d009e012c7ce8f4b0b3e4a3c7cf87af1d5a49347d2928d00963d2c0278f9d0b3e4a3c7cf92731f121104017801b0fbe20fc7d392790d7610741018eaf252209347b392870daa1c242458457128e252493b88a511523ddc49e89c306a20f043ed8f930f860e2434c871f1ee54a46025804f24514a3e025804f04c648a69148ceaa51b49e4945c6bb2513080c11152878daa0904034806b102a200c2f0528582420312941c59d0b3e11bc7ce528180ce178293fc0ad03fe24ec49f889d11522424461828d019a1c2c38984dd1f461e9c3a747dfa4f21aec10187df04452706222846e8fbf49cc7c4841d249a3e94027804b1f3a3d2c2cf83c7127a22944e087dea4f701ac2f05279a4ba49cc7c4841d249a3e947d0884124f23cdc1018f9d24f63d2c0258222a4fb26d44e1527b89d600f422088410d46167c1e38459242e24f24d5c73b062649bc4d552798d6a3e7c1318cf0a4ef1f1493ac9491152270c3ed5273a49a3e9492e8f9d0d5249cc35a86bb1f3e3e843cb8f370a0e13ac69f82cb1ee649ae38881ff015a13ac9355273a49a3e9492e8f9d0d521104101821f04460b2c168802f00963dcc79b8fa11e9607fc056871109d6167c14684591212272c4a2524d84061afc92692731f120b2c10f5273a49a49b41669273051e3cdc7d0925d1f3a141c2758d94a4e749349368f37059a3e8435f8203070a49741118f9d0a0e005c27592151eee0e1c7c982e31e8a04c40868b8aa4e322fc937c9cd123149b635f92698406087a926c6bf0406087c7b992691f421c4492681ff24ba3cdc7ce80ad09d61a94935d203051949a67b986bf04060b447c49269070a0e2c7bb9215002e088a934cf3705a23e247b981ff246a10742118f7d101a3e9a933cf3705a23e2401780ad03fe490491a890906122274932c8bd018947fe10191fe9363050490a48af915e26c2931c9cb11fd49867d082bf1e6d497e4088f9ea4bb080c02786c1044549369268fa0a4b704840645243a48623fa904c8a5120547e610182250d823e7435d8fa11e6e141c275920923f126769298711122219e4457899ca4b30a7c1018015044a495e79b86bb057e3e8292ac73d09ba13ac2d48f9c91e326d4478520ba4163dca929c711051549463a7924f8e361c74315524d8f2e1e647cf88091f4d492e0e1862aa4930c4c923c8ff1396245a46bcf37002a080c15d82bf1f123e841cd88d6a48b080c35f87cb044a005c1985243913a267c37552419e6e48fe05682a5051148f64e6890aa47704ec1905239845a48de2868320a46b02b415783c10512489c49d523389d634fa918c203044948061019200a45f111402786c108d548b6222804f0d8211b246bc71f053922b645688d6a457080c35a821ea453190c2d9522793962422912c71f0ea5143648089cd1249141e28686150a0d488e2698508a44347640e6521f935e23164c488c4a43b17cc90dc6430b5d48664609217938e251a90ac7cb06650876101821ca427080c02786c1044148464d6920f938e23da906c729017a0a72905c39b1f1148263708a6b044a1aec7d082e70f2e1eec6b452078e3e1d5a4ccc8a5133219e2902c2e323f1480e39e8909139626a2900c39523ff0cb419780170cfe08928fec6c50dd547e679b8f45026204345bc47598c7617c433047558eaa19f43ac4bcb83fe016411748e193ba23825e1d1fd23f22f0c2a58535179547f68fe8bc3177e14e45de51fda3fa397c29d8e62a3fb154c2a38e5aa3f708240d881b5066547e62ac854d0a8239ca5e1cbc3178e14fc5dd51f780ae1b1c11751f583a62d2a2e4c5c90b8e47ce0d980bd0c5525564df8954a3e3193c2fc857f0cc147be07591e4a3db193c2ca85f10bc13d6612882451eb147ae32785fb1122198a8f4c01f002605840e351e78c9e157c267852aa3cb06bc0ec51cf8ca2473a257c4af094217828f1c79f0f3645328f0c7210f09477e41c88370d31130e0dc802c897b130c2e584bc8b5311142d486bd08dd1c8e10186c104491c8639187210c55477626a862b0e4214c28edc601034147660d881b30059475e30081a2a3ab2634378c9d312e11bbe37886690ddd474e0dc80be92d7274c4c648b1916225aa8e8c65108fa133c2ae852aa39f11f429751cd906a21aa281c4cf0a05472e1bc91c98c06068a1d6c8e9132a27920d2c7290c55066e0d285cf03350e7e1cf80bb05390eae1d686290755471e0b981b703c147160dd81daa387176c2e6809b097d47060d781daa37f3e8c3c68fa0a37b1a4433e91bb809608928dcc1ff07120a2a8dbc141066146d60fd82109e6b46d401d80351e6946d67eb80311ea9) (q (ReplayFast.packedGroup 6 0x3df411982871a7608a445149f583fe23fc484822f114b001c14648a387e20fac8ff4287882610747c4839507a108a60058f7d00123d9c7b981ff0466087c12182291f461c4c143822f000e0a34484889d122e109c10f8233048619ce188836b82423cda143c0091ee63e8c38981ff04662404450890b23f908a610f800b1efa00247b38f7303fe08cc1218229066a08b448088a112160bbc7a280b1051a1c447d082d11f123cdc098841d021a0fc45c3422980123dcc0ff822924820dac143920486d7080c10f80091ee607fc1149241070a0cb40a08f4b1efa08cc121828d0e223e841688f891e6e00e420e836b062249c406244f9939a22fa1b5c10d13e908a610f800b00123d9c7b98243121622844808bcb13e9002e7be80091ece3dcc0ff866f0ce647e41b58335067208a47bb92051212242c486889d1142229448b8901114613e420e8f8900163cdc09c8141015a48a600880391e9548160048f7303fe08cc8fec931051913e67be8f6706d60cec7c9821f0d923e8c119824306220bbc27c436b80123dcc1b58931815a3cda1b5c21f1ece1b247d1866f1efa00247b981ff0466090c1468909121622744508931120208ac02c8f4505de3e4c20b836aa3f33d9c3648fa30cde087c7be80091ee607fc11982431e6e248c05682ef051a3e4c4848417067646ee44e893106d52a9e7d189f585de3d124d5c0091ee607fc1199241051a0e2c3888f8905a23e824cec21f00123dcc0ff82330486080c47f8901113a228448b890b24820a341c283890e260cb47c98fa306860bbc7be8f45083a234a005c2d11f42087c0048f671ee608cc1218203065a0cc41c283c9072a1f0c3e58f931f4a1a8c00586c71f3e09d47be8417067635fa005c1ff045e002c4ce48d3821a0c42004c8d313561ad449182e705c63e4c0048787237e271638f875092473cdc1198f45026204345b84009843e26ac1358f6700123df41198243082e248a4d5c8d300123df4119821f1f3e0a0416e82e11f263e8c20b878f1a76351c44987be91a700247be82cb1f1210741668233043e090c46982e705be0b8c8df8f671f26248e18992471185234e0048f7d05963e2420e8f37043e0b3411982431e8a04c408689f50622245c44e88ff044a3d9c13582e1237e1eec5c94225918601647c988d3045d0026119821f0486099c13a8f671f3e07f4363822500120b2c7c48f3705ca0b9c7c98f45082a0164086822f0e7723fc4e5891706210026112872500120e1410f82751f3e08cc101829d002a47e21b7c89f0021089610f82751f3e3e8c3c78009070a08cc101836f1a8e1eec35d871f044a005414e436f843e09d47cf8fa30f1e002416582cd1f123e843dd8f3706de3ddc1c38f9305c63d141d4c131021a2e4a1b7c21f04ea3e7c3c78aa70e1a1a6c1c282671ece07f4119820306de0eec20a873b1f261f0c1a1832e86df087c13a8f9f0d3608cc12182031b5a26ac1b78841065e1f2c7d24009843e248c13a8f9f1f461e3c00482cd051e1eec6ce4009843e09d47cf89231f461e3c0048f770466080c69c8d4707360ea43dd86bb044a012c0e2492380123ddc10f82751f3e099c7b386c703fa08cc121872505ce3d1402c822f11fe227448b82e51f26248c69c839b1f12105418987870f2e3e844a3c6bb0ea1248e7a2828f1e6e04c40868b848013087c1338f67048609d47cf86c70012227447f88d68643271c49e4009843e099c7b38009067a3e4c13a88cf06423e7c11991f91a7200bc027804b072e0e947ce84bd1e9634f409d814f089a073432292048643267c10f82671ece09d47cf86c70486248a004c947043e09d47cf82671ece1b1c0fe82330486080c191923b064219b433a87c51e9600247d2804b04621afc11288ff059a22747d08f3713521e5c92a4947843e090c1338f6704ea3e7c36389251142240446b4923859a3e843cb869b0dd5235e0fe822d045e0cf402c8f9305c63d12119d25704663e2415d8f3691a71b241728fa2918707f419d822d04561b2402c8fa305ce3d12454c78f0dd520fe41f87511f4e1e1c3d387af1f4647f47cf4233853e080c119802f044908ce93082331e6d1f76923831889f3045c7a2435188821aa42cf845884670a7c2808f4b043e090c10182a51ee61c7c1a88fa5044a49643ab88d7053a13747bb8385072e080409d8f93046613e40868f4505ce0b7c7d18f670d920cf491c44f98a0213e47a542338402001c0558f4505ce0b7c7d18f670d920cf491b823289f304ec10080c709f222f42ce889d0fca248c3e183268a03080c8dd4351853e0a947b982030e3e0d4411244f9829e031c46989c711810f1628084f90c550d461528f73053e080c00a804f11ae0a747ce8f77070a167c10087c50276271210fc20306a20a7c10f925706a349347d292731f120d444a38017005e013c0258f371f3a3d2c1e288411f421aec9398f89249a3e941a88947002e00bc79b804f1f3a012c7a583c5107e3e9c4208fa11efa080c3ee87c30f8a230c7bb8f930666105410f8385059a0f0493f8f728fbb49cc7c4924d1f4a0d444a38017005e3cdc0278f9d00963d2c1e2883f1f4e21047d0859f0406087c1668f7303fe49fc4548f930fba3ddc09d838b138b053c19388cf127f272c49148a9882a0e241e047dda49a3e949398f8906a2251c00b802f1e6e) (ReplayFast.packedGroup 6 0xea610480091eae07ec1508713051624344e388f7042200fc8db8f4a82870d14104801f066104e60048f570d5607ec15080b1051224344e388f71245034e1098345041204e441f80d28273084c1a282090d0e0cba069c213068a08240048f5703f63abc120826f1f3e1a841d48f730542227c7c4832f065a1f0c09c8145028605047a5803f041a23cc47a89cb139a226c48489971232003c7d182eb05da3e4c0f08f4501620a344508677002224c418983110f3a034c7d38431190524c61eb83d518fd003e38986c5001d227e0048f570542227c47989cb121224c40588f4505da0ba47d18f930e2646e21d4cf9f042624ec1a280091eae0b8416f82dd1f463e4c3c783a91f120ad449e43a99f3e3e8c3c78f4504120cbc346829d059e1eec1d48f36927b227c20a88f524de0c4a49dc34504120094196493180123d5c15a81fb051a2284389838924ee3e8a109c0091eae07ec10989cb11e60f04451892388de0842451c0091eae1aac7d280091eae1a8492f489f80123d5c15a889d80123d5c0fd820d0e7f00247ab846f80763cda109cf6708de084a339c0ab021a0312237c90911fe00247ab81fb066a2274115866f0d92001c02c8fa31e8a0f0414682e71ee50f060048f5707470adc79b42139ece08240048f5704260cb419887cb1f4a228c0048f570d560e140fd83c11ee60e8c1cd8f931f12105410788f5139a246433943c1921223fc14582890cde001c1174213921208240048f5703f6009400b802b027205140a181411e9600fc44f83c1065e19fc34687c30f9e1f343e58fa50d56084c47b88f9138e26d44d688d51386248c498829d0e7e3e241678fa1029e00247ab86ab1d5a3abc2ce859f1f3a11b423784af09ba3e7c3cb873c8e7f00247ab86ab12763e8442092790e7d24ee0048f57007e3ab4757814f0b3a167c7ce83c508dd24c60048f5703f624248fe8f72924b205c7d3492380123d5c14f82a1053a3dca1e0c0091eae0f04451c2b50542482a1e0c38500123d5c7a5803f03f60a2c7b983a307363e4c7c484150782083244fc0091eae05047a5803f121223fc7b381fb0cd619bc116822f000e01647a2889f070a22847b983a307363e4c7c482b5082a084c1e0c8f7138e24f41e048a183f60a84144489f82823d2c0a18145004a0824197867f0f9e1f3444f8fa100123d5c01f81fb0cd6084c47b89c7118223d44e689190e163abc4508f730e260a847d1828905de3e4c1c483d507c20f8c7c488a3086221a40ed8c929147470464148a180123d5c01f82e3053a3e4c14f82cf1e6e3e2420a80cd062613743c3874e913f1c443868f7305ce3e8a44ec0091eae07ec19a83451ece0914116483f803e0cb2413c7cd10361782119c257046516a635887088a1b12bc384441d8f4a1c22119c8111ef908a60358240843f1b742f0400b809a16a2004c21f048608cc0048f7303fe002c133826b1efa3e7c1148f89083a14347c983892482242444e891706260c443c78fa31e6e043440fc2ed1e89143679b821f0016099c7be82291f1210741358f9f00123dcc1198243015a207c484889d122e0c4c3c7850c903f002c0048f7303fe08cc14687130a1b0bac7d14229843e08a4005826b1f3e099c7be80091ee607fc119824305a23e8479b87110f2e02b41468909113a245c21383128453002c0048f7304521c4c7d182ed12450f0e40f85cd104d08a610f800b04ce3df41e18f93082e08a47c482331a7608d469b83371eee0f2c8ff43c380160ba4491400f851a003c33c438b92360a1e4e389a2837f1c643a841bd837e06f40164229843e002c1338f7d083a0edc0048f73046634ec1148f77071634e41f583aa8453087c00582671efa10741358f9f00123dcc0ff8233048608a47c98389051608d44849245113a3e9448b893b133e1a7418983c30f1e1e5c7d18fa10d761c6441f422984660a1a005c2291f1210841148f89043e090c11980091ee63d9c00582751f3e1b1c28689f5113a245c18883130f1e3e8c79b810d124a3d141778f928453087c121823300123dcc7b3800b04ea3e7c363850d13ea227448b889f045234ec18984311145227e10f8243046600247b98f67001609d47cf86c70a1a27d444e89a9133e0b447d08f370f2e1a6c93586ed0e7a3e7424584dd245d08a6114800b113e0d0c900489f88323e4a286c0091ee608cc38587110e263e847d186bb113e14347c988a11a76106c7d387a70ea12286005837d043d227e0048f730e263e8c3888fa10cee08a47b3821f001609d47cf86c703fe090c1688f891e6e02b44928f9305de3d1402c8bcb1202267445081390282227c914492580123dcc0ff8389082a48d2114c2291eed228e3ce8fa684533d9c10f824300123dcc0ff800b04ea3e7c363822912162284480822d067a3e4c5e58f451212227448b823305de3e8c3c7836b062908a67b3821f001609d47cf86c700123dcc0ff8233048624c4114838d1f2647f4286c0091ee61c4c4518fa2845307fc14582890cea001c006822f0a1a0c9a005c0091ece3dcc0ff821f04863df414086b5001608a47bb8339045a2404450890b124a24c40048f7303fe08cc2808f4b02760c9433a91fc926300247b98931135508a610f82431efa3d9c1148f930676105c0048f7303fe002c11691bb11fd228e1778922850f228c69d42298452))) (q (ReplayFast.packedGroup 6 0x480632983fb10d218a40ed51ff8ca60fec8e051fd906620c434c51f98b3220c43e851f581e614aa2d7c5950c8216ba8f7c5950b5d16ae22d85aaa39719142b184cf0a0946fe3578750a37713142854fa58b2a16aa4c9c9951325029e329840f0ef221b2052c0a50026029a44dc6fb1135107636786af08393e7e3be877f0d313df61bf843c9eef1dac3b886989ee7180c0cf4f678caa0fcc0bc81da9e8b02248ec47598c061d6279bc1af03953abe0bb91ee9d5b06e407281d8954f08f48ef492f928624ba4e8c5ff0e022092481c64f0bf6240a4d1c98b12e727744ed49718c961fac1ee885492d7056c0e4493d8c961fac1f38854924f0a6434c46758fd60f7433a492582b2054c016490b8c7e198a484c9d313a1240e31f88950cc523fe24e88f792e223a64e9895091af180c1bf88a0918727244b943ff87fe05e48e246758c9620ac43b867510aa22fe4e889d313bd22964b889d311b50fbe41a87ef0ca6222c1f78868914305b40cf489d92d6274244dc7ef0ca61bcc34c88330ed6219a3acc171033d1cfe4ca88e88ceb21dc336c82b108d0f060b691c48753193c3ac43a38bea2082108c04304210dae2f986430b590cf6320845b0b590c8e03b822991fe272c459421f840a1b7411442138fe2087a007c0091eae0e8c1b582131f2610641d482131f26003c7bb80091eae07ec3368f7d07823d141918f6705da0b7c7d18f730e260a2c48589cd12320c4418b825b0f2224947cf4323867a0914188891b138e0c8c39f43c184263e4c0078f7700123d5c0fd83c11ece0cf412280590622491c11543c18cda3df41e08fa70cea271c44d46758cda3df41e08fa700123d5c48d86750621226e0048f5711ee227433ac25b102e3e7a336c0091eae095c1888f9d11390f061d482131f26003c7bb80091eae07ec3368fa305c23dcc05888a1121a242c4e389cd11ee249c48c83c11f4a1aac3e28215000a0c9a336c1fb0f22214418b891b122e271c4e588f7124e26cc3368215000a0c9c33a86710ec519b6334866b0ec50f060048f570622096c92f43a984260e1e7c9800f1eee0e347b983a905c20b7c09880091eae3cdc15b8f45021a0f0412182571efa096c7cf86d5070e46fc01d866d062e24644e688bf0ce519b60048f5704263e4c1e082571efa096c7cf841b12490e1e7a28f93001e3ddc1c68f73040e0e1c7c483851d5e1c7c167839f053a0074120834f03c247d21e0cf3700123d5c15b889d04263e4c0078f77071a3dcc1d482df1e8a3cdc08680ab00123d5c01d82b705c23e8c1c38f8911ea23dc4e689c71232230418a80c90f0e46fc3c784dd0e3e0b3c7cf86af0ea50ea61098f93001e3ddc1c68f7300123d5c0fd8f67067a09141d48f4505ce3e8c364822d11fe272c4798f3700123d5c12282b711390ea60048f571ece09140078f7704263e4c19e81fb00b208ac47f89cb11e60f0444e43238cda07ec493832284670a7c3a8422583f60e341569252842700247ab82251ee60ea41094225844a00247ab82dd048a3d9a109c22500123d5c0fd8213138e24341228f6705d60ba44d14213846623dc0048f5703f6084a119c22500123d5c35586a11f4a08cc7cf422580123d5c0fd82251ece0b7417582e91ee63e8c7a282a1129624344e388f711391cfe0fd88f712060844000822a844b08947b980091eae07ec44d873f1e6e02b409080c5118222f44e389cb11ee2424108866b0519226e1128f7300120ea47ab4225801e3ddc0048f5705ca3e8c36488d711fe272c47983a31139003e0048f5703f6003c7be825707823ab447989cb11fe46ec7b388a51f26226c7b982e3044a3d1244dc8a51f2646ec7b383c11d5a23cc4e5800f1efa00247ab8257127a226c55348a5a3763d9c1e08ead11e6272c48488ff001e3df40048f5704ae07ec19d88c3045a08ac7b9866f114946ee8dd8f9307823ab447989cb121200247ab81fb05ba0bac17489a31ee546ee1e08ead11ea273448c88f3139624240078f7d00123d5c12b81fb082e0c4479b810d1e8a0bb416f8fa31ee61c4c056828ca3730c447ced26f11e93d2e35b87569d5b003c7be80091eae095c44e49f5817618aa190c32111ed270e3468750936305c48e549ad8c061fbc41149ab841226c249ec7131279268e7d18f4512971c4c4a5489b80b207ec4d1822f0cd219bc107889b1295268e0fd88ff1202272c4e688f31216083c335894a933b018c2f0499782820cb6104832c929702c4146493d8d9227d249dc63b0b5d248e0b088a38c86072a44fc44109d6116244dd22711e520fe10487cf0661209e4c4894a903f1abc3a74677a4c623ca237c61503950ea61558f36842711bc10a41439b220f946414139890200b2069c4410b3e115a007c0091eae003c1228f6704860d14104825b1f3e1b54120806900d6007c7568eaf104e0cc2007c20900123d5c0fd8213068a034c1c286771ee60a8409c8143048209bc4518f9f07521f0c41f88f3139624244cb88a1001e02c440f8fa2907f00247ab81fb12450ea60048f57054208240fd91b707523d2c7d1803f05da08447a288f30162272c4848288828700247ab86870db21b547d18f9f0d420ea209cc38500ca050c7a287cb02723e9233bc21301a60d1410480091eae3ab475782e105ba0e6c7d18f931f120ad449e878f0f223e7c7d3826f250d) (q (ReplayFast.packedGroup 6 0x20d4434532b93c2059c4ac53298b3a113498a919aa64f25a447353259056214a24dc8230dc2126a991c5db10494c864b9894ea47f102491f531f8c1a214a3b6c2970761135626a876d0a514c76022809e916322c44ec531b88fa14aa98cc4d30a094c5e239851aa62b012423453138d6e208a988c6b70ea14c3e2fd88910ccd4c3631f91f082eb05ec0ba530b8bf648a2984c5fb1122197a8ead1d50b4149ce322927292eb11342d184ef12be25d2983c15f02ae00b4072812ea60b168c378898d0cb54c0e0d781c691d3125447484eea60304fc0ec52ff8c7e49ca97ec17300594bee4158854a5f317fc38391dda3ba12fa97bc95913c2216a97ac6bd08d54bce2678528a5e317ec977c63f0cc13e768da8f9d06354bb6263851aa57b06bc949c643038d051e0b9814691571bc42d14679915619e2935c6b308d548fe11a835ca46f1c9414e4723809e1c8a8fbc4c70a3147762ed8822a37701342354f59899e14aa4eec23506a9274e27b862a939b1d7428c49cb91f6231406749c98fe6208a4e3c045009216b24dfc0610bc1118e2318fa482eb05d401649b78a721ccc277851912c6256a4dac649237526ce30192bc9137221c44d49a7856649aa4cdc65123b9265617e92929313194491b42118d5a084244fc6a5113d261e1278f58930b09548fb41ff83fe48fa115c1fd04550c961008324864f0804193422f83fa08ba116c1fd04590a360ff828c851307fc144428b83fe0a2a22ac44108a9115e220845688b3110422c420f83f6083a10ac1fb0429146e324851a8b4b164c2d245a18b26168232dc6470cb52156325885483ab19340ea48578c96215a429c64b10a5216e325885a8a3f192428f45198c92146228ec6490a3908360fd820c92ff26544bf48a7932a229a4abc99512ad22de4e388b686df27341b748d1939a234247ac9cd11e9257e4df895e922726fc4894959939225624bdc9d312f525764e9895c92fb27744be493593ba24d24a0c941136d260e4a089a6929b25044a648cd9312233245cc989117123564da88d49303272c4d948c99396232233cc99b0cf1183e4c2860e92ff261c307497d9302183a4bdc9830c1d17164be85c492b325ec2e248a792fe1712266c959099900464538010846307f411852458c8e4912975c025066516ae2f986410b554ba60d7816d03b521663258858a453193c91452a78c064a9a956c60125591d661bc875886d716541b5435180820d424a5c1ff12953abe32a8eaea3cb19548f25215841248528e6c6532399119e222846688db111423647d18b321f421cfc207073d051e2cd81468443080c1104241840a0902332c64f0cc9198632786608cbf193c32f45b38b2a16ca2d6c5950b5916c62ca85b089b7112426d4469888a11a2235c44508d514ae328852a8ccf193c3334489888e122214ec207053914b6328852c8a531944294452f8ca214ba298c6510a6121be329886e90cf194c433486b8ca621aa7abc0091ead0cce104833286630824198432f84120cba8dbc209236d077e32a81de83b319540ec41db8caa076a434c65310d121b6329886ca56717e495951f98fea47e2906c2072419471e32a91c6a5cf00b4492816b03394b9604b8136a5c718fc92b52e18c7e198e32785f90cc54b7e438890aa5bb193c2fd8662a5b7012428252d98292071a96bc3b703954b562ba8136a5a706bc0bc840903c319540f051c18caa4702968c645038d4b3e02280a3259b007c0b052cb899e1422964c70110394b1e07881bb0806077632a81dca58b194c0bc840d23814b0e321815f038d4b062ef819ea57f194423e85e0a57b067c0cd85df00da208c370849c9d5b195475652bb89521782959c64f25654ad632785ff11224ad295cc9d912c326544b0497792ee2762474c8e912b94ade35a8708a56b15f433340eb81ca03ac01652b38c7a15c433052b18a7a4a824a9c9c912a54abe14282270eb60bca956c16d012e0672955c5351acd276e4ee864b13b62152954c82f0c960f8c3f58854a54f1fcc1bc8824a4af193c92b51bb8f46146439691baa3eb195423e856923e94a964b1894e8b47164c2d152a38c9e198a950c47309354a7e41286d30bc14a763f78820915700444c488aaa5371abc34c5299812e160409a49558bba067246fc95511bd25de4ca8976a52f193c2fe866292c727744b152958d9e1e12949c30b06122df2948c81d23f2226a2d5c5950b550cf62ca833c937b26fc4de528f8b9e4a362ef8820a50f1fc4379881c8783101c32983c0a38b19548e24357894e17821aac3550bbe0d5a941c15b02e217dc0cf527f8c2e18641d743ff8caa0ffa93cc09723ad49de327889724ad49ce8ec81c6a4df022403e802ca43b19540d781d91d5e03940968925033924ae2ca921c867f0cfc1c8892b126f274c49b5267905624f2494c9dd125125ae321896aa4c31df492f497993ba25e42e2525f8fea1fe434c521b8b2a486a92cc9e312d326fc4b452578b061992194d1df065149561f49253879610ca926c1af1ecd49162f585550cb5249e2cc862a86530ff41d783b10652249a920c6d50e1148ee022807d23b2072a91cc0f70059242e32785fb121548de2b7852ea46b19541f691c4928703d48e8493b8b2a24ea475c94311d548a631e85790cc124b64e4892ca417263c46ec9c911b948163f887ed0d31) (ReplayFast.packedGroup 6 0x4ea60f381ed186939ce2ef886705d621a2731c68f27521e1272fce631cbe14f47394e5b8a9e396a72ec5390a7e397272dc5430aaa396a731c5370a92398aa57c7190e9d52b6096858ea95701740c782b28ee71dcc2418528a95303e48e954a789661acc024846ca3bb17fc8ee54a58d5e1adc40e54a38bd614f432d40b5827e02d401654a18bd6527e319865aa93b05e41f981dea937150c3ae949910a616e42e0865b13221462a4cc9e313ca25a44c985190b6e196a9a3c75d139a1fac9a3415d8bee02240ae819ca92f056c94954958bd615544ed46fd8dfa208aa49c0490d6612cc2355149a2921e5c8a347538e3e1aec1668752a7db4fb474a50a1859a52327e2c15b0b592f7e12d825104ca3d3a160c2c1217a0adc80442c185760ad47ed42b3808a028a156c2c105663fc41568fd285670acc85042c1a01642fc155911a85530aa415782c121490aa67fb82a91fb9010e01f804300763f1257ecbdf29262bf42a78af2a92715542a48b0697bf2c6457d853f16152eae5d58bdf03e2079c5a75491a1760adc80350a1858a4282a47cfe3057e437a890d121054a406a84ec2a505423f3a7f6cfed056e4272a46c6bb24d1522e31d85f125455226435886d0ff247f2a43c6310cb55216318854f0cb5520e31885490cb552063e085270f7151fe102820304fd51f6025804f0b5951ee3218fa4a8f31ddc2b787bea8ef18cc3188dc8a8eb51d439a87331a7d51d66e494738e6e3522a38c643283551be473896911ca193406a847312b2182428d546d836a072aa35c60d0a3151a60ef86270bba14c295ec9e312d2273291cd43f257a47040d781dd02be05dc91c54678c2e18641d8546589ae00b219ec5f30679518e1fd8438839f190c0af81ce81d750fc0755461877a3782451d1d9114503ae07584c3a87e077c0ee81770985517e92f886ca8bb039c076802ca8b706cc0d89459811601fc01641c5838a18640e75457905a211aa2ad1fd24c321a4930886aa8a70f2c21c54518cfe0cbaa27c1f1170551360798132a897026409a5449930623f2a23c54313b5511641789daa887078c5c854418376077233bc6a1236a19dc1174bdf97be07ac59b540b8132502aa1fc1b702e6076aa1ec581026d051e0db8146839306bc0e4543b851e0b5a7cec6a11f3950e63768077286f22e44d254358a4e162aa19c4c70a394bf60bb92fc939b152c2638473139950c607881dca85f0fdc07881dea40317342e79200a85b186430b83fb267650ae1fd8868a8530fdc0ef54278ef21ee2332c63d0cc9509641687331091508e2fc857d0ccd508608181dca83f06c426d862aa64f4c9c0ea541d83620722a0dc1b507960722a0cc1e71839505e0f88b58a82b25fc4ec5413906621baa08c1f11729503e90788c0a81b1ce4424540b8e0a160425e5409a8120a8415b82b51fe15026a048fcd05764282a04c2a505463f4aa03c13d02f94b3600992cca80b012ca01c6bf2461316662c8cd503c62f42a00c015004a05829ffc12f27fb03440ea53fb809a27029fcc0f502694bde23992f6934721644d1865aa7ef1b4c36885e0a7eb1e1417a53efa7de14aa9f9c62f0b494fc62a588fea7df0bbc29453e598aa4f9466853ed98ba079c66c53eb83d60f1e0f38b348643083c19083c6a7d32e5c0f88c1ea7cf1fac4edc9db0cb52e7e6108c9903c62e7a5d5cca71852078c5d553e583c62f329f1c1e318314f860f38c1aa7bf05040b053dd8b2611cc9c853db889a168a4bbc9770cd94f660f38c90a7af264c32d53d58f9a46da144c0b105114f4e14783b0a7a319140e5523d88624a8a497c92f13cd19962bb866488c348f448c436b88c2057c1b553cf915e1cf29e6c77910d9276e4ed898aa79717fc38084b8a79315ec09853c7802a027a9e2c3f1086925d62f38974a78702dc01644cd933213324a3c71f128d4c9e993851ea78315442ab8d58a77f112431551cd8ef247329dec44b0a094eee44989d0a77311348af53b787f21e0c43653b58d9e47f29d9d1fd10cd4ec611a827ca75f08dc13d53ad8d6e4eae38c8698a7530fe443453a791164a729d2d21908a94e8e383882485330a641d853a18bfa4e529cfc70307854e7635c846aa73706e407c81d8a73320340cd5397891217829cac63f25454e4e416897ca72305a4933938f8fd625644f0538d906a21ba9c5c47d0a514e260b881a2a70f020c9c2c16f03394e0e30684f2a6b7020c0b7935aa703025c0cd537f898e25f23e8c7ed0fa14df6301838125824dda9bdc6270a114de623991f6a6ef180c381838110494dd631785e50a9211349825373809a11b29b8c70307020f0a9b7c46d0d7214229b6c0f701fa00b2281c5610a054dae1c09369812a066a9b3c72d0a154d960b68ead1d5e24929b1c7ef10cd4d8604a81a2a6bf1fac97d535d8dfa1a629adc603070206829acc6c113814d5e0b691e4a6ab177c0d1499192d226429a9c16d03454d460b792e6a69f11f42c5534d92e6258c415875d10a6170428f521d82da48729a5c533026d4d262ba92e4881b10340ed534792d2278c42c48ff889a18d447f85a2a5af18fc96b53458de24b642d153438c96059c3f588a713ca214a9a0c51924b2214a99fc0ff23c94cf631f81caa677177c0ed5339809a071a99bc6250a154cd6024809ea66703440f0533180b6027a997c407265b)))) (q (q (ReplayFast.packedGroup 6 0x288e1e983f107ee0fe41718133025e065421e8871144555c600d868124624a247e2837b012a10f4219813710e20f4c1f883f707f2288e3d9844514fa05fc34786810e9e15d4a598a231492294c5268a51149628f4522882b0fd618dca4a528d85a6298a7e2c01b0d020f3c16b82db25120dec04a95250865398e2fa947a96172c2c399873914f12c2e583873514d92be6322919e94fb190c7e24a718be218ec7d249e98892111c2b680f50a5526f65388a7d0eba29e24dad28d1ee526662fd87e98c7a4a8a372c5752ad11b8e2bc8504899720ec315443f9206111434786810e9e191422487510a0a14cc1e781cb036a18a414f8413087e1a4c34b86890c9a2be40bf816503ce078cab889e916322b4458e91cb0aea55444168b0b15f617bc2398e6316420f943ae885713c2278c4b489bd136a146437386e30dca1824265831112b2246c3f4899895f3111434786810e9e19143a883cf039618a457c95752396398e34487ef1116398aabac4450d261a04ab88fc50fca2c361bf8603274d2be65118aa303d627ea511c4450d1e1a043a7864508921d442828533079e472c2ba8ab10d1e1a4c34b86890d02288c4389551087a0dfc5154a23839606d49ee861d034e07142cb844715f2262c4708973127a2c343f385c32aea0f9442b81d501a204bc5118603031e1782511ca2b0eba288aabaca1b2ac22aca9eec82f10562b52586c855127a0f4c1f2843306e62aca57cc4450c9a55d47e2956115f22c745858afb161e2af42f393dc95f32be45868aff162618bca514af98c665284aa28af8aaeb28b451494a1143d467e22284490a1546768ce878d233d55ce2ba8504aae355c450381e3145155c60f381eb13d5398e7318866930f2f7c4c3909504b23da2ab7c445088e180425f556d8b2e111c40988010bc155ae38182808587082c15682c30551557e1d2862a96070df421e4af78ff6557a579caf30a6e152457b4af3960614f45794fc58bee3f12ab4c445088e025c30084baaacf14d49dc555b9ffe0a9c7f755578036008c051858101394f2e222844727955546aa88879110a21fc34c887115da556c5969557285a4c0aaabc653088a1fbcaab95638bea190c2d6555794a21f94aab860303ce28b2aabd5572ac555962fa85acaac7165c015844700461784410837f02f9556e43c887f10e2556aab0c6030b2e111c3f9955f82e21782aadc699003600ac596955b02b628b40f881e714162944aaec1af2969556e3f2816106fe180c94e555986fe3dcaaabc373104155560b685e0aaa71fcc436555195461a62aa7c3eb0871553656e844d15c1552e07484d70a5555264439362aa8f52bc3a7871b10cd55162f2865aaa8718ec2d65541846a0ff41ae553f90ee25c29aec4052659213637b935c908b2114303884caa7b07a4649553b83ce07ac599553983e22d2aa9bc2e904f535361f383e51a9954d60f58b388edf1dd43b78698aa6708d41ad4badaa26290a5d0cbad07c22e82a98c1eb16e954be7288cb903ce30eaa96cc651a26079c5f954bb8412081c1d9498580b252ea0fec1fd130954ae02f809caa5351243755527840e0a74347802caa4b0b8c0974c0583ca07b46024eb5aa4a3af415a8eb4aa4b0adc15d8ed4aa47194c32787031131548635a8277008e0882a84c2712a11547e2738b78aa3b22e447d54c7854a531aa8dc4eb1ab1544674c887d1d253aae75582591da953e614982912a2253e4120540f85e21b643c24ed18db20902754d40f0ce53a86754826104ae3a82754ced104b23aa2a8cc4b70141545e1f88432aa2b53f410a551383ce2872a88c689047e00b2a87c6d50481542e02f805b05e92d6e5ad83d7175953fe329865529fe542ca78950da9da32eaa85d4ff0ca6195464b8dfb1dc70f946f54ecbaa163b2c12b8ee2aa1709341228ed0934f1a944d355098daa541e02f8240aa0b1c4414654e99ca207ac65c4ea39d4609141278ea09d473a8c12c8eca9dcf1c3439e4ee59daa09147724edb808a0282762cec51d96096c7734ec584a2091476d4e9d8ca2193c083811d024a3a7476287b129d1540e90794d0aa03122c2c24e2b8bd638aa3ecc6ab0f8a1f62a7fc65529fe32561ef83dd07b23252a7fc6530caa53fc6f883d7193953fe329865507aa0f6c65554fda81e0312a7dc61d0c36194c32a8411051e0ecaa7cc0230d3153de46280c4a9eb0a4405f54f387ca3462a78c3e707c6327aa77c05729b953b61f08e10a9d70cec1164e97910a21ec4408e968463015c11854e9896e1632a73c713051953963c786c50dd9538e02c94dca9c314dc4ed54df8d9e194432987190f4a1e12923c007248d5376364822ea97f02c4a5f54db8f0e52baa6cc7450d31535e363822e9a4f15142ad8d2697b3016c0824b319662319c5ec81f116912cc6a6b81e703d62cc2a6bcbf703c62da2a6ac0b108c3118418854d180760832782d4d11e0a096c76854d38c062092a68c25704c63b6aa67c5ff0c06028aa66c18f280d3eae7d5878d1f51532e01e84552432031aa64c0352369484635394c524221cf2a63c0ad297d531601d91b4a98748bc235804905055306256922ea97f1c4c18a846188c20a32a5ec0592979032618a9271019152f636394bb862a491e923822ea97319a4337873ca96f02b414654b587ee50c2a59c5fd245152c6239853d0a35) (q (ReplayFast.packedGroup 6 0x119ab35c60102b60dacacc8a7d088a59aab36c3cd0389569e23e85692b4d59ae8ec9496a81b18e41df940cacd313144bd5667a4122302394c72909b5599631f8df0acc71ccc39b8b7ea39b10148e6493b8be224ea09cc4470271598635c86af0971597e0f18b86acbb13e445a565b8ff6102c43753cd8ff6102c9e6565988961f4c53856578ada0ea2b2ac2a12189594e415882d1c21223644692e2aca3131c03d55d98c725762b27c3df07b6380ab26c1fd00ae0c8ab20c6172c81592e11b827eac93189c0e6564783ca36aab22c569239d16ee263896312fa16ec8fb5643ac86382c1ef8e20ac870f5c1f28e52ac8318a40e64c05980a34eab1fd393139d58f60f28c18ac770794728563984260902b07c67b2c1d4fd610293f489971a4c34784490995135e22484d7124958dea5782f2ac6b05c41ae563387f24f32b18c35d06aa1fdc199543d812e50f29acc04f26b158be234804d038958b62348467245e01243598282ac5701ec4ef460f92b2183ab14c04b2511589e0259600ac4b19f433f883aac4705041995621890a1782b0fc5f112764bd4a35561d895a271c235561ba41a18aab0cc71f05394ebe03f93ae8c0b080c10382d289eb0f3c3aa44f189e2181427a507fa0fe0f941f08e02a0ff38841f38dec9e9b3d3483f55edabda315ab0bc3e5183d49ae255926aac2b06d441a83b0ac270acc09756118e3e1d3ab07c6850e9d58362e685cf06b1582e2b684da97430f941c94b9997420f941f38b98ac13016c04e4d09905a20ac6844f4d830a06247a6514fa29a1e3c8a74e25905a20ac7125607905a20ac71056058cfe1a343a7507fa0fe060c7c053938c9a4e4ab01c537290d580635d9230abff0df414055fd81de04d2afdc0f5026557e6447843aabef1afc94455f581a204ba495c6430b6724ac2d955f3a23a0ad485355f1890a14c2af7c6430c5557b60f18bceabd71dec07a852cabd30a3c17955e7816e0be2af2c1010059578e1e781c4abc30f3c16d55df83e22d325a2c1eb1689576641695d8abbb1d0c34c55db8fa64752aecc3bd2819568639c80c309e5159e2b395a0a55b4d949564ac181e6479255fcabf158200b29a7c4bf269e12f2aebc82b13b54fee35c93faaa9711f4aa555d580be02828eac549089a475432d5413a95e504c3a745b3a45e16caae9c549177d56562fb9594aba30f94a2255cf86160c3c5b64df1836a0f340e54c9587b60f5c6f84be7992a2f9c6555383932a0c0c66e51a586160c1466e5087a34a421c2cf91908c0f181c9c155cd82ae057c01655cb840e4bfaae4c405106a4f4e0da83cd27a54fd634582070d224fd2ae3c1b30395571650181e31485570e14e867d2461570622385970bc1507e012859b283d56fe0f18bb8ab7b29f42fb92f52b294d462e79350a583173496055bb8c2e56e631481c6a7f315bc9fc55b79f36462412f90ccab6b06cc26b80beab673f1c15c8fbeab630824102835aab5f174c2cc833306b556b609987ad05ed56ae8ac915309c645524aac5cb12a956a62138421227d44d62138419084244d25f3c3d717cd569e26084bb0d662702ad1d5a303d256960fa8c8cab472e440f68b4c9793154c2a78539179101ee2c9863512f501e603c800100f556863bd938aab3f1d7442c925928654e4e0d4939282bb29f4aca815d25e956760b8809506ea068a51dca3b147a00b2acdca4f14a200b2accc16f010a0672acbc08900fa4bfaacac15b2435471620191c4ab2703d498dc569263556462fc85650cc1563e5f581e9168956362e58660ab1705e420491c0ab132ccc0f48bdaa8971604a2555878ada19842e585cf0a56189c0ec53db8c6a4f6a64ec68b040a081c348878505e52f9e1ea83d919392cbe59781e903da2d02597cbe703ea2cbaa5ec0ed00fe04ba74ec10d1d3948461629210a9370944a5e51e390f2526a8a4d1e32291509631c9424a7e3179c9f8534d90e64d3247fc5e711fd55ae1be956aa9e30f74a785585854a52da72fce5b1cbd39762a18e5caaff05cc0ec55458ca655faaa1c62f2a8954fe415953ea99b0174a6654a989ae52a298cc645263110360bc840c842307ec108489f807a227a91ac16d246951ae2f89542a8cb1d74a3588568ff314bc296848528c91fd63fc87f523fa3ddc43555838a7a11cc28c558180c2128c24449b7898e18e44db557f8b2e111c30187ef0bc155f6417949aaaf70eeca125579a2763fec2759136a86306bca184a57879e0b5a511c5ed0bd22c3a4dac44514fa1a4c34486810fca180c52b8a2327024da44da819f0e12177c4114a578796295c554c8930879295e0da83cb27a255e400d868125121a3c3a782db14c6295c1808aa8aaf30f2c0da844514fa1a4c34087e5120602549b492f9029210f443881cb0c8a2a6c5498aa326ea2a3a585c3cf087929ee5858a7b16121cdc59249b58c06224c4da5577812a1c22ab8c68f0d022be43a88fc5888a1124322857b0a09288e511829f088a29f45428a9b155a0ef44168fc510e22ab431b868f0d02224c481875115522a8c57c94750bca2a4c424854f251b4f5c4ec4fc5905a0dfc2228a7d153618dc0a4844927422a8c2f28603161a208455885df0fce1fcc43a927915022a3c1f19375087a276c54981c30a661412511ca23079e298a511c68f005255c4946829d1f8a288cabac37f0865) (ReplayFast.packedGroup 6 0x66cb0e83a882bb17dcb35938502b951c60ad9470ab3f14e4acf445992921162bbfcd3b17f207bc5b85589ab1207bc0f28b4a829b04ec0a6577dab46320c5c381eb1b555dee60c8b3503ea303aa9ad777269e163a597cb2f17c254d461b57799f2212448b357778bfe17ec2c757758f1e1e5c8d95773802a5dcaba4c3eb2e915dce05b9706abfb131cabe551daa3a0842338c5692bf908c6931893f046219c41925771a5160b5c10e51ff82da47fab47c1a3033e016c02280b4a3132a0453f936ca203080cb4792889f374404128824f048a46247cd90cd2edf011c111576da6d20254280827aaed71e4c3c791a0aed31f2c19752d9a5b24f6abb3c1a902d20f840ea445d8c8a1172bb2c0550062042403b5705ad9a012c94582e305ad42feb8290beabcf579c14e54eb849a53aabb1c72705395bb60cd81a302b217542ec816f2dd95d860f58a4caebf19540d793beaebb05640e2575b92c625ccba0528386e24a0abacd2e9039210b44505757a296095c86b57558bf6199aba9c60310415d46ab287e4a0e7096ca624fd780b208ba7dfc05f04d2028a021c04320e63efc0208fd6a0e700e401e9072a15f42bc128908aae9f06bc0ee570585720ad415b900aa17f42fc15e9704a17f3f7415d90beae9b084c9cb574b8fd60d02ba4c3c908655d1e324863126fd5d163f5887d13b55d0e2ca85990fc91fee3fd886eae83147c28e85c1263d561e07995870c2a186429585dd03b15cfe1b89278ae7b20d4433573b802e00541cd82cb053a1a341995739836a248ab9bc0310d3613acb9ac49108a95cce1669600ae63018c03385e1033217d4966572f86fe534ab96c1ef1a7549de31f9276ae57160c98757298bf6222495157278fde221c9bb57258bf622249ca572382e25c863f983792b615a1e8fe96869c3b38741f283d71c8d387670483df1c393836708875d1c195c7eb8f887d11063a42b8fce4b10ea3932b86d70d10ea220c719571d80c6501a64ac63310fe16b2231c7e30bea118a5f3cc9517cd55ee440957aa7e717949f955e58bca57929edc5e727b556663009598aaff06dcabf53458c6a4d12a7cc20529f14ca62459328a92b21e4a4a546f8a8251ba451c1cf11454e463259390aafb21e4abe557b8c7255eab19c7ef111658cab8dc7bf09fa1ee2b8cc5c110b51cae268872aae2f1f2c3f253238b964c8a9e2c37327895c56b8a887d110a2f52b8acbb910f22ed21d7c3af05c60ecab89d4a7009211b435e8822ae23208cb87c7b50f5e141aaa0c3fd2a820d7411d80a09c87390c62f570d9c6221f4737538d880a4e32b85c7792a915c2635f87e4ae0f0b5c94582d2ae0b0afc7e957038d6a1402b80c39506b95bfe35b87e4adfb20ac42456fb8e060a0ab7cc11d1f715a863c196a0adef21642e09464adeb221c3f7929d103a5bce3818382ade35bc472c887f1cad5bc643c88751ca95b76b6e8de910fe379ab6ec87910ea3792721c8791c5f21d462d47618ec2390c71747618aaa5b7206bc0d70ec219e2303c54f0c0d552e2b4954aaddf134c05f53bf8b2e4efab76d1d90c555bae2858507099e1632b74c17106ea54ca336c6330cd95b9e1ba9540ad4303d42b1852d899e14b24a4c8d51291579631785a08b5b20b439a96a088cb11942d64567899e159a9ded16f1082469a9c5c0fb2bc9477e9de85a28ee719143a682db0d82142a2aed2db0399140e038800e89ab133c2ae938a88bb158426787730ca211f426a89270e8e117428149278d32477c4935649ac921412b72c47d13115b8e5448a8b23b1390e2aa8e42adc3517409756d1ada2277ab6fc0e712495b762a18e28adb71d6c17a43ad875a07529aac15b0335259e2e693548edb259c4a996b6837b06f43b6802cadb3112c0a485a2adaf026496a460b8a9627343ae84c708e6259c9a0860b12b11fd63fa8868adab079c6d556d3846a09ea713c5550a9e389ab68c9370725390e29e8e42ad9f1ae44e054bb836a52eaa76cee329da37ea9c3c5f7270e16b4232802cad9b0b8c16956cb889a3142b64c53302655b1e2bd96aca5eb250448351ef8b5a4bd48f756c580960872b61c12f026e0344299851a992b0f7c64a56c1849e53bab5fc209040e0eaab5ec04b2bed262607a877b13115aee3a582daad7317f42c192eead6f11cc29a8496ad6b019412056b38d721adc7d248df831a237c95056b18ef2219a7acc5631eb15abe3428750ad5706d4b5543f587ea57e2b56c095026d5aae1e593d0a5b7191431392db23b15aa61fa843aad4f189c0e556a5a4ba142ab51c72d057e556ab50c3bd109116fe2df81d4933b019c4ce569f93b2264c922569d826604dc073969b80b600b2b4cc6010aea1302b4bc57b026d5a5614782d2a6df4dbc28256938af20ea2b48c57b0a0d5a3e340802cad1715ecb45568d8af604ca4bfc97f12714e0e26785630a1115de31e85770cc126564ca9383234a2daab45d2d128b604dab44c4ef2cb2210a9bcc53526f15a1e7cf965aad0b116c53e568383ca312a9c2d4970bee056c53e81b303621194016926f27095a0622d85f30272020425d558d8c7a157cac692f2acff157c330567d836a4f42b05c5792c1559ee31c88490c1a13bab3cc5810f814bb629b92ecacef0f5c1ed8d7caceb29f4ade815b0092066a771c3e71dc559ce0f48b92ace30c24695566f8d72))) (q (ReplayFast.packedGroup 6 0x538454097d92f1e3754336815b1b9a18bc2f292e907a6493491a8d851b2e1fac417982113b52a06bec978f1baa19b454b8a9526ca2e340ad8dcd0c5e17941f98db5029214cc2a88dc11502112c2d1896f12e607d46d3924d246a36146cb92a9304321d46e9578fafb219b454b8a9526ca2e34c1092e89503054c0ac93192f1d0fce33697d925d22a0454b8a9526ca2e341f98dd530430feca70581f8702068a1f9d7d9150219b454b8a9526ca2e342ab815b1b9a18bc2f592e907a6213c6e9981f1056276c3f58d8503ea0fcc6d34a8195025f74c0f52918fde4a42c0fd80b301a36bc43e8de8b01b21d44418db0b0170fdc97454b190ea2aba540d2e907ee19b40ad959f2946262c4b992e907a61954bee94b115622ab49af9561150152c62f5866d02b6567ca51816d23ca03444c589630a7a52c430697dd02a6056497483d33007562c9b69189155e5d1454457218c062a3e3f788872f7a2072336c16d2ab219b2546ca8f151a14dc2a28db330062e22acfc62f2e4119b6548816d23ca3dcc1c0980b0cda05b48f297dd01e2567c5cb54e183ea369a336d80d02da5f648f280f10cda369c0fa8b8c8cdb05b48f280f125d2100cc0694e1170e36442a2866d10ea36ba336c7591afe60340d792a913be279448489932a8636a4aca896b1b5e1f4c1db866ca9c36034bac947702da479407892e908061d641e981af038e190c0fa887d17062e145c78b8b0fd620bc2f294e0b01b05b47b9838115224794c05cdab19da0c240788b90afb305b408191e4aeb306bc96857218c66376ab0ec64302b617dcbac559f83ea36c2548d7bb14aa37a452a97b90a664e84438863f02da479406892e907a622445558aad1bca2a446de959f1ba61d74239851f12d2278c42b8859105e1fac6cf83ff1b19567e31f816d23ca06bc99f80f930152a4695995911b92374c263875d2b3e14743f589691b1a278c1ff8857105e367a52ac63f23d65eec9d081d115222abc52a8a992b2a2034b0e4a918c7e5eec97481af0396603453fc1af0caa165cbaf83990995295648193a110e25ee42fe816d23ca034497483d315122a94b908a7f152205247b9819d070204b452a830913ed2a4629987eb26be277c4f186f112d25f6454a959f0eba2a4428f92b308e62a32becc55f0aca2a449ed8a8cac3b056c31f85fd2c3a067c45084652fb14c7e98f9582b03b25bc4b19378b0372224c0cc7ef26595ffe38397fea65f1fbc444932eb02f225496e57ed87865d4c37097eca85305b4a145815808e066ac09c3f906fe180c9d35811857e3e32c07d595101a5872c06c63f035e05b48f280f701fa602e49281c6b01317fc412578d8c8a5e32c03d3510345601643893a0b00719140d79365038d60069c2966b2b795ffe2ff84c0affb19146f857fb8c8a5a9c28544a98bc212a40d157f9841208141aa57f790f221cc69657358d3e5cd2bfac11b01895e5636487132f29490e921822e9e6b00dc79a47b7af7a1edabf9cbb310ea2ee2bf8c7f306f2180c95388210d625c5abf7d54515e14cfe0b7933e936711342f386350cb64dd44c7814912a626cabf6d2c112ce052403688fe93eb483438f89f505395fae64883bb19015fa6642844d19155f9e2cc8332afcb05c41ae81a3033e017c76d57e382da0762a37d46f03a95f860ac81c6afbf5f7c68a830716c55f7e17f830117695f7620792e8a433486406657d9946e28e4bec4af78ca62bda520c1af148629048ec57db82de26fa109c2410326084aa8ac0ab02160b143539514ad5f19ecb5757d982de4bfa26dc7210a42136abebc89127415f564818d3a8da315ec93544af8da24fdc25797d38bea11b2be8c15b03895f3e36787192aa14c9e239854101aa4c9a9d1c60307024e8abe6c96312e647dcbe5c5c110a55f261b987f306b15f1e0b88358acff18f4b3f54238fca208a44bc89728455f161fb8438a5734ae44254665912e1992be1c3f70865521e2f585492bb2227644e9486a74f222c43693a710d220943bf86b123f95f061f8843aaf7f18fc8f557bd913620c4aa457bb91124e82bdcc5fd25dd5ede17787beaeb75d6c4c557b582f247028ebc16f010a475abd9c7470d3147be4e391eeaf6318ec4e3961eaf5f1abc1e157ad82f2076aba3c537290e5d1c4c557ab906a0f42bd4c31312364824a7157a787d60a72bd2c05f096e029476d8f7302e25422bd1c7ef10d95bc6b788e4f1ca621cc72857a18d6611b293ac59f24ea034abcfc5cf069e01a2bcec6850e115e6e4418d74af331b5403457978e96141a034c21f048201a42f048d58f221e843cc91a28f171b24122898488b3007400a80a088830b34a9042b1832a0712156c01d002a0272154c2ad05520b1c1588fcc83f71e34773414fa172091487840c18f163b9a008c59f03f61aa42209797042a030446a80108183030422c814eaf2f167c47c88d591aa053aa8ec0372a3a01da118c3390461244648389112f2b08bc003828caf2718a40f0579190ee5bf2bc7c601027200b404284baad0304dc09981cb038a023404080b4867b15d41b5833d08b64c640ab96812b995e361e78f36a8430fdca10578b87ce4d1abc4c9252eb15e1e43a93e6af0b0dc4a8b56f792e6258c3ae975b03a65bda96cc6f125b15e0e0db81d8af031a1c19955878ada561ab0ed59514fa1af40ad86430bee) (q (ReplayFast.packedGroup 6 0x17ecae0576f84ee5dbac3bc44514f961d63f9865502f25702c39c1490eb161c61bf89b48c37188430d85e0a7ef184430993f6a56317ac958586f811a04da7f9c2b705423fca3b4c3cb07551d9e3b3866f0ed161b631e865eb0d71a04347874eabbb1d24aee5869a49e46fa069c69d0922034a4dbc473089a26da28ec7330c72131c29c81170a3a25944ae812109e55c5e35f9716b0cf09ccafb58658e225612c31c1211fc961863f595d6899b11cc23a84ccafdb0dfcbf648a58bce22949ed585fabee2072c2ec1171e813fbe7e882a11fdd4a96239844d098e5adc952851ab0b7224c7be55f98c9217162398593089a25e42e2894f12d257e2bcdc16d15815e463a587bca8a35144944572d835e4f42b31cf51049e4232a5ac3f7066a195407892c7296a50bc91b86230372173c2ef80690d0a1b6414e82f6a46f03c496394b505e20be40dc9236abb705b4b7354338eba5f3254cc5430eba2a62a0ac3f317f106f6a5d81bca43b1fcc38183771049353e2ba8132936718bc2f585492bb626ca52ac5f52435198e6a7866314aa240c69d921d03d24ad41878d6118f148769868b709ad714e4399882b2f221d746b1d7cd139d29564818a54970320ac31c87330aa6131c3ae97cd0242256c2794b7fa82a509252acd4f0cc64874bdd930d1a7629545ba81e90c7e358c6374a5594aa4c3469d863f2f7256442998d6316fe2e040f48c7c96ff29cc1878b7b16fe2d2cb7b89cf2af529569868d3b256635ac5bc81e914aa31ca90ecd4f261a34ec95a8b7d0c7e07a463c8d63835e0f440e54d6182da47126a7c9031a76353c5bb8d631ac229543314d6383d231c26a7c663274222446af8d612f76358c41597b90a66240c69d8a6714d217f453994b3243a15b46ac8c711ab60f7c3ae885713c625a4a1991a501a25682331c6631a9e357c5ff89031a7607bcb958b769a9f198c5ff89031a76598c3318d4f261635626a7c6632f3631c4b968d61120634ec96392d31aa6353cabd89cf12e654fc6b19859881e50c2bcdc66317fe240cbcd572d8cc62ffc4818d3b2cc707bc5bb4663920661643318d3b261a0c3c5994663b0b2240c2fc863f0cc214ccac88663261a4acc69d8a732e5a2dfc5bc966316f618e44448b8110561d74be689cf08425e42c2cc903256a34ec603930d03de2df2afcd6b700da57e291fc1790fe648faa37c0d528dd615e31e9296b0ab51f4a01574d840a080c13e4a73a5be29ca93dd27b2e994f069e08b790a922dda0d2c1a50769614e4d5835ab07f05bc0d153ad8fe21bcc41250e58fe21fb49d650adb07e439412290acb07f095c1269092a3b7177c8e1809b0016476a9d6c7c1275a1efa539ca73307d61360a481c4afeb0fdc21d553b81565fd2a9cd53b2a722f6ac21c1eb16e129ce5398d48ae6b00dcb9a5839804600ac0be95c0b02717d441253b58e6645126bdc25b21cd31ee2ba8508980b1fbcbd193b510d129ce63d8c0514e621fc4418d3b07f21fbcb19860314ee29e49d34a73980a31ec4388a7314ea35ec3bc87ef2f7a534a6bdca7514e635ec69d933b8fde604a900c8710875301663d8c0510fe220c69d95451a760fe463d8871180e29dc53c87ef274e4804c1c4c0598f621c46028d7b1a7635de1fc843a980b35dc6028c769aef21c43bc840f014e4cec4354c05ac66301263dc87130864b7cc268d3b1af631ec4418d4498f71fbc0538c7b1aed6136c21963306fe4b7cc268d75180e60e4aae81f116f96146310936298f707b463d584b9a8a612c5fc584f8c52185c0e5584d9a8a21fc6a4584b83ce31aac24c1b1308f01140b05845809a11a2935d26b1039610e438890b307f3514c1f8d4ab0830fb4a29583f90ea3522c1ec3cb2a9d60ee1fb9238a67718a499d542b833206442f041df83be07742ef8629285519963328756914b22940c6579b83ca34ea6bdd79b1aee22146bd579b91025e6ac1ccd7503ce31e2955d8390a7a4aaac1ccd5d0a6e3562c1bd4a50ead559e245966f2acd60d635787a50ea12f2e02c8bcb01b660ce4668904b063304c39c8c1cb05f17dc7d2582d9b5621dc6f140d38082034a118c13b046125262cf8948b0573d340cd8c16b053588c8fd81c6b04f01249ce58258bb62072c11c4e5177525264a48150b043122c04f56e7812a5d6a8c9c1712dcd3e8e7d184912325607e0e295bb086221a298ed31d038d6076c0e93dab00707bcbecc66d18315e3e449843aa5a703c496945a98fe6180c95385a910415d6e301981eabf311cc26396c289e3030c39c84f0ab430254097554587f257e2a37c1690fd60f9ca37466d82da4794548866d02b2054c1f98aa3153e4db22a0c4730a82147aa70c7ef0a361474238875b0bc21884aa453e79bc621dc6f05189917e215a1f9d7dd07e52a0e0b6954487e7602c1f98db103ea2a0a54dc4c72b412a0e3368ab1155e4d945cb43f38cda054c0ac816d23ca4ba41f98a8330162a2c9b64a99aeb6550a546c82f27cd2a0e1fb8a88950321d45ca43f395020fcc54185330a8a2a3454d8a992ad227ea54dc16d23ca03c44fb4a998cda054c0ac816d26da4792541c66d02a605640b691e525d207d4541866d02b62a6c54c9365171d2a0e43e9543131625cc20983d32b16100c8c48a8325522a12541c62f0bca213cc01936d105e2a0a540c66d2fb22a5c54a9365171a) (ReplayFast.packedGroup 6 0x1b8c3a7518f93d607a4507515b81e25f8a851c1ed03ea27b27f9d11d054e45ea7cdc1ed148d353e2bd979696271114aa18a7d15c11db63ad876c95fb51aca028a70957307c45724aad910e4f32549c1eb14a1146e2f291d482fb2a4c55c817d154607c450b42c383e228b20bec9fb0a360b0c5588ab9152605f252fc88b087905f652087ef1116194c222801b00561a2434080232c660fe4aae9547087210ec1e7837306fa29ec918817d30720904a67956d0bea17fc40d816115fa16144c3908714bd290644583f92ae20f3c21c451b8a362a2a4f7c44508921914ab942c395722a4c28d8385105e0b0c5728a1d140617b44f78a4325a62ad43f583e314862b944278a9700361a3c34986970d121a040118a4116262b743188ff315d261f45798631155a276a589c6550b2e456a556c87515d9292e07891e493df2ae428d82c3143a2a4c0f38ae485872a5c00d802b0052008c6a78a4b05862ab44f7955d14760dcca8b843b079e566c44995710c662934afe8a46955b27f492689ec93df006c015802900460fdc1f88a3a8587353c1618a4b162627b41fb865507c6165c34491c10bbe2ab444997f506fa5e7c50589ef10ea3e6a556cd4f0586292c58983e30fd617b44178a93152e1a3c34986970d121a045568a0896270f8c3f585ed105e2a4c54b90a32aba2c4a556cff30c662ab2589c68f0d261a5c3448681149a3fcc3198b12a1470f8c3f5882f003600ac01480231f8a557452385370c62276c43a959a9fe75544a234a4b9a9e2a4c503955d1495353e1618a9303ce2a8a50cc639163910fe57c8fc5087d0b0e4278ab90d1e1a244f582c30f0a224caae8a0f1a9e2864792c3732f810b0e55c82c31432353caae8a0e9a9f2ae45498a29105e2a5c0d48a2d0c6621d493389df13ca264c39f94a32ece287c0688f251a9e2882792c649098e3c94b0142c395722a5c1b983f105861d74bc78a2a85872ae49698a0f07ca0fc41b98ab9152628a490083f106e620bc42b918f13be224ca8b8909145a28ac1e78c9514250aa616182a8962b3fcc85182a51fa92ae655c8a93162a602c55189fb03d628e294bc4490b2e492e0e0924a95732c54549851b152e11145728a030a8a4a5c5218a7d15c2179455c8aeca52f07ac572518181361c1cab7508591264dda792c5b512f52ca644597a2962b146cc388a8a960f180cace8b071b152c4e00d802b0052008cacd4b0991260dfcbe04b0791260dfc30193770bbe4d8255cc633105a180cc3a816d156a5fbc1f197869527146c4818a8a944b1d744db4a2391d6279c47389690eba0f94b8c851e8a37288c5498a2d144a2a4c28d864f2ac22b0a512ca930a362c1c51281a907ae288c54b8335145a2ae458484c70c9211149d08a7d2f7622445899085165a58acc414b09961252cc0f48a0a9573288c28d8a93300a28b2549c51b0bf6193c5838a2507ae288c54b8a9315722864c1c87ef145e21dc0f489eb261a48a4b958a1f14424d1c5154ab98bf62ae451081e9245227aa55ccab907761a3c34084dd098e18e458a8a2b0e9e35acabd8733145e273c4448f2527252c560f4972b13d52ae6438888110ee28ac9e68a2e9527146c3278b07144a2a5cab08a93157222046c58b11ae5607a44fe4ab98776193cab08445274229f4bdd88911572362c562863703d235ac4fe94b3156d2a4e28d8b07144a2a5c58881e913f652cc5494b11905a06a432484c70c722c442c9807b2726277c4e7953f2af64e84444889116512c460f483bb088a46049d08889112229f431c8b151ad62c428c0c87111024604588972b171d460631d92968b4318e42c9844d0bce4e4c4ad896f09de20f42d0451b8a362a8a583c51b160d456e32284ca960f2a8c1c28b0e95f72beca59972b160d4216417882d16592c3e2fd86550b2e18fc0d793951112132a512c51b1496288c50797d70056006c01180290c9e558451d83d5070a566c1dd98771492008c014801b0056566c31b8a4d1476193c2098a97088a1a3c2cb86890c7e5eec52987850822132c3ae86752302456c2cf81c12109146e28d8a2495ff0f64c3f4a2583da28e228dca230a362a0c50b451ba666288c1c28a970d1e1a4c57f882d0c6620ec1f98a2f07b206bcbaf86430c8a289451085e50a6e131cb01974513b6262c50c85c10812258c28d4affa666195451183850d1e1a4c5968a2d1076558456192a913ca264c57f862d2ebd2bfe54b94a315fe4f2c29985450a862c3cab48bd2a7971114aa18a7d16254cce4418a2326662a0c516533390fa288c517816d23ca03c40fa8a0c944707cc51192df15451db622685e9303a4de40c1876c961f2a5c29e853327962bfa57dca050aee2822511ca9730f64ccc1dd8a2315f607bc0f281f313da292cb9585fb149a48a452386391ad515de2fd857695f707945294a238d2661ec1c2868f10765d7c31f9881152e61ec34983850d1e4ccc41d975f0c8618fc51186450c5a0eec0f98b0f160a164c6b58b19310a19249c7847303de2bec503987d8b024f2a999d87b070a1a3c34981e514a220ecbaf863f30f9146e28d8179266562160f9958b15794e3e0b3938f2551620e954987f1b1562060f98b20b0ff20bc3ae8856814f1fbc053587bae4a61ea053c887014d61f60f98b1cb0f707cc55153bf8c9e18fc0da93beb0f306d420855c18c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x222c07881de8a3f2a0c0f98a1a887f10fc16184bb0a3e05f429e85c501e207cc9ab8a1a8b8b2a5c0be85c50a6e2b1c37293dd26b91b9632a85970d121d6c3ae8ad307ee224c078942f2fea0be42ef837d2f3d171643a8ad48a7b0b0c96384ba8a3f05f49638aca89770b0c21f84bb0a7a147c0f381ed1525147e21f82c3097614f40be851f087e0b0c25d89b30b8a1fbc4278a970a7a05f41f7938d0eb628ec372844503da257c53e8ae1136e2b648c0830114b928ee1f781ed15d926ce2e2853d02fa2b4c1f781ed15d1171629e85c503da2ba40f39871145520f61f592528b8b1a3c3448a970a6e14f432b84450d261a5c34095510b8a079c0f68a1d15e229f4b7b8ae10f4f262caa146e583da544a2e2c53d0b8a079c3d345c5952e2be40f386e48a7b05f454b8a47147e293429e8a47152e290c41e85c514a520f65668a4c8b8b17140be8a3f0fde4e322e2c68f0d1229340be8a3f0f0a20d420293d3060a28d229ec3ef20c912ee161843f02fa61f4579853d0976291c51f8a9b14a661f4522801b005600a401185c5147620f49998a42907b1fac2f5863110fa0f744ed882b14a11716c3e8a45088a2ad452181f310fa283c1bc8a7d1366292225dca9702fa10fc161987d0a7a11140f381ed152620f42f584bb0b8a2ad450e81b52ac229f44d8861115c2553403692d920c72544b5b4ab591260dcc1f4843a8b8b07b40f38a9b0b8a1e9c57845c5b0fa079c0f6883d0b8a2a4a41ec83d15b12a4e56e98711441171699985eb03da079c3248445143a2ad453e81690fd61714570483db0e2287a3d3d871145d1b96c388a2c8a7b61f40be8a970eb614f43728a47148a18c49bc89631316528cab783ef14a621d452846e58dca07b49998adc8dcb61f43188a97098e1d6c579844503ce07b49998ad9143a17ac9bc8a7d12ca258c570954d12ba1bc44c584ef2bca196c41e8aec8a7b28fc28fc1e703da12ee3728a1a858710fc0be8a970052008c85182c3020a12ec3d3853d15260fbc0f5851e95271d6c54b854503d6291c5288a5310ea20ac9ae47a78f4e2a4a54dc7ef110e5cf24afcac71a76572457847a78f4e07ac3478681148e28fc8318a350eae1ce40618fba8f4f151406a8a47147e2944589863114a621d441587a726ba1d6c8318a3515361ce4061895f205a275c449940d14854d7631884c729325f34429898b0b72196a3d3c0d514a221d42a2868f0d021d5c3d39063851e0bdc1f5851e8f4f1ea43d3810d204912ee25d86570b16008c0148105152e428c2a2868f0d021d3c9ae90632ec207ac523873314a14d7606a851f83ea290a25dc6570b16008c0148105152e428c2a2817d0d1e1a2425d83ef0f0a147c06a8a47149a41965298acd95f2294228fc6810d1e1d3c2a2906320ca1e34bb044bb8d021a3c3a78acb15aa28fc56980d50e66418a161c43f214612ec28f8acd246a0b0a566c43f09762bb421f81f52145147e25d817d15a912ee32b817d152e111400d844700462b342c5935d15962b4c28f8af915922b5c2ff84bb09722a0c383809ca6bb2b348518a971ac207c40fa8a2b1442287457c83ef145d2b36851817d159a50a40f881f51ac228729a6c5ff097d2b3685191e302fa602c56651e387962ca2851c17d13fe478c50490a32667224cc1e531f86fa0902851ca03214605f499989fea3c72a5c502817d13fe282c57c8a0d07de280c0be89ff263e428a57cc631098e20ac8f1443f95f210fc4fd533394164c7e6b08633152e4ccc4f58a030bda0fbc1f68a0d28820f2c43a80d116524d84504865b269a262a57ccaf903d607c40fa9395141e2874bfe83cb14262ca41838a2a9653224cbe24a318fd628c2589c7ef110e4d7257bc305142529063ae87eb10a5147e34986970d02195c347868902fa2b4caa88a9713fe151498f8a1b0a3e262c0fa8a411625147e23986930d2e1a0432b868f0d1255442a2896315ee147c594942983ea2b1a57bc97312c6180c06880d5147e2a0cc3a942915ae2acc57b8ac6a63f07c44ff4af9887e05f44ff81f5158e2904566c1f1143529060be89ff301614f60f58a3e887f3f1457c817d087e27bc564443f952e05f457c8ad30a861a4c34b86810cae1a3c3449551159a14f450d8a4115ae10fc4b1898b29422b5221fc4731652150c34986970d02195c34786892aa217b428f958301a2183430493431566527421f8a3e96531d6c3ae8ad707f22ca2566caf902fa14f450d81f3158d28c63ae931e8a7b2be40be8a970a7a1b96c388ac68a7b1a4c34b86810cae1a3c3448fc515a655443728ac90a7a111453e8acd2a86262c4b9896308e628c45598af715ae2a0c0f68a3e95ef0f74a324a318d261a5c34086570d1e1a247e28ad32aa21b94564853d088a29f45669543131618bc3018597088e61d457b8a312dee2b5a518c4450892180c372956113625674522861100da28c42f5853d294614144c7857b12a6293437392a0aacb1904ab255738fde4d72ab8c37f087555be528888314852cb6ab7887d11062cb2ab7caed10ea2bc2ab6c9732a7d2be634786811f8a2be4bfe8750a8f722fc42443f586e20fd2a23c2752c514cce0f99332a79707cc51053958cda28e29b0c5450a862822999c1f513d548062f9947a95ff21ec57f51d583e628aa5bfc82d0c92131c5bf46e38c7e1114224868f0d02) (q (ReplayFast.packedGroup 6 0x3e92563c6b72e852b162ca95ee958719149b748658bb6219429444e389c640848ca84e72335138e27191a709ca40b2271c4e309d6409255fc48b27390a2e389828a874f0e9caaf4ab78062047c03b4ab59fde0adc152909e8ad715ac9874ab382924dd2558c5df2f3d004601f8010953700eca8a4a97859619a2549c57530dd2a0e2f897b08ce302043384a7591262c0a532c2b720e529763ce9774867b27bc19e451b8c62146a4bac59b12e90e76153839c928f0b344a34a198c622862528c719306929360368f349477011c7df49e993d205f23afc04730cd1ca605e872888c7190423140d78ebe035a515c641270d182e325860a91bf17bc46f45bb8c9216ea504c4dd265125d62ea95ae8c6b18d44ba491d87be3b8a429cb9303d607c4647866d1835150642992590a8123c6bb7813691d31fc436a94d2912f604c3f248518c721374b958de70e665ee498685330ada36fc6ea84c708e6603c3dacddd0bce11344ba88e902921b9c9b58cf28c5b106c18944658c8a190c4e043db8d4e46d21cec0b12a0905161ce8145242907de320846481fb18b41e782430cd20f3c3da842d0dc60a7439282f90e3e19f491b80fd005e5d8c218862d241a081c20988d7123a21440fb83db22163fa415b8a7287b7104c35382b914e608547f5910d11ea04843c683da90a310c4216824500364984121824f11e229cc44b82ff06023d6c86490dd014a214425b87bd17a923c6a478fe302422dc244bc01b24c2090c539879905fe0afc7ea8fdf1e5621440528bd5112e23c248eca09048a2472504c1f704b6441c88482b914e5247612890db1fb6247486c4a05940a091412890d2940b441412d90928f6b0f3c3da83f7246d1ed6502862d13fa5d641e7820708265fd421786e3053a1c7c39282f902061ed48568a0903ee095c8748fe530c60ae4a8f41f7a13241b484b8fcb057e07da504c24514111ed63da88950b1528265048a0d849a282e85882bf1fa1282612690b11fa20484a8f4a058c5a090c1e786688d531aa493a49ff93fe281413182611ed128164ff8f6104ca439a4ffc24d049e09447bf49fd93fa091412690ae93fb27f412b8d7a93fb422c131909481fb081ca1f86e32a4e008c07e84c283b7195431585d503b526f638f8f4a923b0afc53946e58d1a19f43f246e3840e005401480b7098519a6934821d0cfa005414e462d8dc60fdca1f8669016e0f3c07e952706fa18b413e8047050118b61e7920d07ee19a405b97630dc62474103920d020603c405b9763287e03f4a93829d0cfa1c7c1be843b10e205f432a8703247e1c1c404888b0b1a06bc8e0983b0baa18ac316864508ce2f0c4de86e5008e27f4a3a8d470e7237924fed087305526f66e48d831b8a36cc6e38dcb1b2a20b41f189b38fd65252372c58d0dca35246a28d4b1a8e2be46a046e58dca030c5c28b91172a521c5c4495f8d4e532248ec655035e470431f85d50c551b8e48183cf0cd202dc14e871f07ee5d8c173920d0dc6224c478c10301e219543de87b9035e47042ea862b0e0219142c346e3879e19a405b829d0e3e19f41fb81032ec603c4173920d19ba19540d791c10baa177c934862b10de19142c586e311e2349c67648f182421b967ec82b920451b8e5b28b6f16ce2dac5b48af916d919a61fb974e8b8b2dbc5b4887516d9147e12281170622246c9079209099746d43348fd687f7232445e43db92320c5a0fbc03902421e340e8943f062e246448e84f911e219cc94280cf03ee40d405484eb030642447a7844500925a6a161c3ed01e651020efc597099505f60ef8903058605f41ed8a3f03be17ec54b8a432f7e29341fd8a530eba21ec9df882914a2147c97792292cca14cc5238a352f9a273ca06451f87b60b0c0ef97bf149a290c18789ec87b7077c31f83db1516605c0ef43db8a3e077c32783db2ac217140f2972b145517160ef83db03d2193cab081e513d5147e0ef817d07b6193cab0830503ca286cb328a1287b7077c2fd817d152e006c015802900460f6c5598b11157e0fec56283df0eba21ec561882b10ae277c48481e913fa59949148a65281a2ada1fdc51f03bd0f6e0ef82c302fa2a5c1fd85c515aa2b5c1ed85fb10ee18fc0f4866123d627fc2bf8ad324522b249a38aca8b8b17ec32787ef11124e84c1c43fb83be0fec28fc40530350fee1fd851f03be4e844488b252cca14f61828d488a3f079451643fb95620f6c1fd81e92a7e277c48489fb0d1e1a240ef863f23d61e149df882b10ee17ec54b966524521b8c53d851f0eba26f4a068afa8a3f462c1cc9177077e298a1fdc1df0c7e07948f58a2b2cca2bda1f7c8930871077e0ef8aa28587077c0be83fb15a20b0c6b08a288587077c16183fb140e07bc1f744bb8186408a1fdc3ef05862c3c1fd8d61061e18fc8f581ef14550fee0be8a9713fe282c0dd932f141a0fecbdf8a0887f70fec50297fd060a27ca1fdc63911024b5c6b543ef85860fbc48183fa887f21cc5c043fbaf7e05f454b8a03158e2ba457693bf106a2bc43ae83071a765ff428e8adc87df077c57281df02fa2b44161843f02fa077c56883ed07de1a3c34483fb0f0910fe1f683ff140e10fc53a830723c62c6221fc68900465d2498f95e88587077c0be92c7161e2b420efc2c3097610fc96381de87f7224ca2941df82fa2b5c28f8ac707f6) (ReplayFast.packedGroup 6 0x19b474f40f7af7e03dc4f8d1a51a8d03de1c08e9b26d24d6c07b89f113e6066c04792fe81ef03dc74fc1e918d53a6e1c08e9b1d3e2dc41878d469d3f0e0430189e9012a259c37e8095034605ac0ac923104f60814b7040f7870205b4bad808302da3dcc0b681af03b22984081817d01ee249274dc891273d25fe4bf83929a4f12b498a4d1b821a0c525fad27106292c9615f8f0e958f231409080ce928b1e3438684eb0e79165e10385990b2e25124bcc97904b6096475849799d3e099476c49458e3e4a6a454c2510c590836754820c8fb30944b33862c8d9b1b1434e8263115108b6364822c8343539ca7b890e81a71c4c146890f118a496a002c0051d9a034cbb780051d9a034c023861f0b2a184c0d08ef31d6e1b3477e87d91dc609cc763928b0b3e3be428584eb1b851f660028ecd1a4e1b362cc85952e1106862ca80051d9a48b406984ad26b22c4430f86130a120b4439140d3800a3b3458881a11dd63a9406986b5102209d43658efd24564974b14802f1d6e0a7c1688ef31d8e047477c84eb06a21af64a688c7019d034e0028ecd16223a9477b82651d6e0474069829f05a23be434d87970d7a3bcc248973709d6209c4d789a529721bb235ec0051d9a187c2ca861326b248b428485730aea2e4a069cef7000a3b3475285d10b8e1c8c77984bf09221af456396271dfa034c76346bd9de63adc30f86131df2142c15f951a81a73a940028ecd03423bac3918ef3092209942ca859f01a6346c4a2826724c607f477041a19d6e1b3477b8ea5000a3b3458883610d7a3b1c0c385c70baa06842ca85d1023a1f649ac922d0e46130416885730aea3be43cb8b428fb33a943668ef7000a3b341b086bd1d8e061c2e385d50342174477984bf09223042366cea5000a3b341b086bd1d8e061c2e385d50342098475b86cd04d63adc58880051d9a187c309922b24ba0b44779850b1df213ac5fa46cd9dc2015c018811d04c20d84588818700ea22cc36682311dd11b362cc859b0ba61754199970106611b2e13a82228d7b16542cd85d50b8e012c0d181608d570e040b0465f8d7e208a316c6c71fad164602496ce84571a8412586c70dd9001635e8eeb000a3b8c6bd420989160292002cea5006a001414f82590d5623d448c82091dea04a41158efb0f260c52115cea504123bd401a82590d5623f44c1822b1efe3bda115cea504123bd4094803504b21aac47d88b90b2a1b3c5928edd040a0064770805700ee122c24797a11de50826752803504b21aac47a891911f622e447c927d11e6498c002820b0a663fac7b08ef70c5a1b3c32f8ec300aa044c03a85ef04123b841028edd05a9082677b8005053e1af47758e9b0b223f5c36686cb04560c4418a816712f226e41048ef90f323bc2104cef70d9e1d6c35e8eeb0e5a3b743d188110412220477e87d91dd1197e7528feb1ec23bdc31687ab091600d412c86ab11f6231432f8005053e149c2c68585020e13740678eb68c5b3a947f58f611dee122c01a82590d5623cc93186bd1dd63becb608fbf1dc2044c13786d51d863bb4316878d1df118b677b8ea50d7a3bac77d862d1de3205c77f465f9d4a197c7788ef71fd63d86002820b1ec20b527f5cea5006a096435588fb11722314002829f1d6e04747e8c0771f9b001c0624ef18cbe00d412c86ab11f622e44799263000a1af4775820b0c46188430985c71f9a35847618fd11df65b04770826f0daa01941208349068a596c77883b51fd615fc75b82d3023a48f45b18b6f07b22d827f5c1271f7d3f4612c80350d5623ec45c8d611d860bb47708057024e01da7e6c48b024e3f32316c03504b21aac47a891911e6498c002829f2d8218b477082e91de13f3632f803504b21aac47c927d0d7a3bac7df8efb0d9e1eac5928eed1dba0df4104881710223ba477f8efd0fb22a244408aa4964b2c940024fbf806a096435588f5123223cc9318005053e1af477596c11dc209bc36a8eed1df21e3418a4eed8d5e1ec4384465f806a096435588fd13061af477586130b8e3bd432f8eed1eff09647b4c79f09261bba7b0c5950916124477984fd2cdd1aae002829f0d7a3bac8da86ab0d423bf44088ef69e6b1b3c76e4eed902e3bda771c5950b360c9e0ca9846800b1af477580051dfa2b1c77c82b914e6203477f4005800a0adc75b40059dc61af47758a731dfe10c435585990b36205c77b825b19ba0ddc19883d11dd20e143e2820f11e623ec49f88c5064e001400692851d6d3b8e7718ef704b63bb415a86bd1dd633741be84211a753b8e77682b514e63bfc35e88171dd53b762cc85970d5e4eaa35ec6bd162135ee3118613038d358602a811300ed349e2e985c710451af675b803b0d7a3bf43558d27053e085447a82570242109c48c83109a4f35ec6b084271a4d35861e58d609af70d842e985c7104135862cc859b06663ba41b085d30baa10bc7788359056e0cdc69b4d27856e34ea5c0c1f303da50546354b2584160b5235eceb704162b1c77c82c505aa2b1c77c8eb70c3e184cba186bd1de6142c9194b118c46184c0e54b0f8c8a142257dc4f9018d2bde2898af3a9c62bc648288cd01bd2b5e24784e516ca1c145dd4ad58546402a569d6a32ab60a948894acd959a0adc15f82a521492b365668fdd05423fda566c2a705723f32565c2b7057e3b72564d22f2d7a))) (q (ReplayFast.packedGroup 6 0x178295ec3d9257a61fab32c5952d664942b2ad71f1d155946295817c86d30d941b48cfeac9b22046f0563186ca363a92bd24f0ea1199e2c180f124ae186433385cf03b14a962f38535254958ae4b992faac371d74c0e55fd82fa51729bfc44d22cd1926324937eabe70e5c1cd8358a8fb1fc43f695dca3b7176c381947d23b557be66f92a919c137b61ee83d91bd950de1bc87f30c065c44a6440798dde50dc03c55eb86ee4e7a6bccd7905fa34baad7c7f32f8d569e0b7807d0345567609791d30116516497e9782a7e35fa464351938fe6464a990c55f25e52bfe57f932125413a5e20497ac92ef335c6638c6927e233022d2c9770b493a5674b8e94aa231fcc0b883792fe20d6274ad511110621dc74a53f18dce4fc2a6cc74d29b121b68ae8417227d024e049827e90d721b443585df2f254e5e1bc817d0c06221c3f786530e02204444d92910b320cb4610c01f02d64e5a1b1c3631841281e50381f313d50d8e1b18bf69f3f1e0c0be8f9eaaef47f49b1556f861e0c2c5b4555f8bfe20727acc0f31eb1556e3c1938ca177091485d554d8c02025cad3445187d610ca227c56f2bd5035e06c8451089e035aa8fcfbd023240929dbc7ef276d546e3f79515a94a551aa89c0f5241a0bda76cc3c30fda1f921d6c1a9105e0f941d647f59db21fd22a0c75d0a8154161f897c8a9df0dcc44596a8a9930de43f99752a973012428554a38c2e1894282549d8af61d2c6a794a70f81526604b95769d7b3af416a548f91263c927c2cf8513f91d063a097b2a8fb15cc04d97fe8cbf1ad432f54659a9e4974b5d545f8a6205f2872d0e5078551563a2829305ad514e3f7886ea6870df4219534185b60b4cb599610869f0d3c93d4609a68218249a154398eba20ac31c8733098e5f344ad89cf2d1150be1f2987e95931ca431545b3a8fa2b24afb85b29dcf17f477353bfa77e04c40239770a77f080c9df542993fa27fca0ac04725154f767c890c504be45d29dfd45902694eae43e88831bd14e56b8f8e48a70f345c9b0cd1910ea344a9aec0f30ade04ca7f0cfe1056a0adc8074fe1a1860aec7f050a98bee06548f74fcf9f9e0afc854509d86f64da27f6d09d1fd918b612887dd0c594d6e02b86c728713aa634e8ea8a4eb112493a50ed8c2a186405f438b87160c62870d6c121c142d613590b49ff343b488e82bb1ff143b615282a3202142d636a96b49f0b42d47c2950904ae091487650b5a16a09841268f5f2a12426a999cf85216a09847af4f8584b2095c7c2532f919a247a994d5f30546595298fc447089214a40be530fa61e0aec15e8ffea61f3fec15f913aa5d75dbc09752d984e610f296bc5cb30494b2605b8132a5571ef417381329adf4aac6b78d650a92356a93ac44724ea05f288dc7dd04593f8e88d82b505763f8a88dd011056e43123b7c77b02fa1dba777c6492ca13af609882e70f792b5656a8eef05763ae256ac2a505463af2153c2a722360a9456a511b854e446c15d8ff6854f0af415f82a71fe14a169429600a58733b40f38c6086570cac1af529b843a4a16023812ea4eb15bc2955271808e580292dd36d0985490e0b889dd046a58c41ae8141258141e610e96c520c93dbe43c94849e933d240c181851edd3d267a4818920f148fe1f183e7190148f6023952128060f0a91bc04704d20872919c5010cfe588a8f1d60115a5470ec2a8fa485430a8415b8ff8a3171fcc1ae51818e0e0a0a853cfe3054a429a8a0c67d0cfe4bac14e511384d648aa886c047043944262638634a20f0df414150e7a1ce0ae415f8f2aa1cf3d6c15b8f38a1bb04a408996f89fab405c15c8fd4a1b7523c15c82b7205943666a48307172942be1a283aaa14b1fbcc0447c790621f1c43750a396ba31840f181eb17da4e84676509f8bca2a32690d6bd2ede0f0a34ac6830d2a1f9241fc3ab107e0ec25b2cd2116d6153c5b24d218ab6154469050958096588c33f9288a117156c94650878fde21a2839c54f30c141b643f8d349dc73b8c67850658112066a431c62510c614c27f7c6410bea3e927f5c5fb0cc13efe04a976d04f61ad414043ad8a5214ac3ad80d1075a216a7bfc32f2ed21f34ba940eb81d606bc9614f7787ba5d12773c16d0339269e8a09111228a450c7fe8797134d2cbe5978ee71eee07c40f18cb49eef2cbc0f78ee69ee70e7cb0d46ff8dfe470a7b0c5ff0fde221c96447218ba61c84902484d86fa21341e14f0f94e246ec49d4eff8e6622044224ee7965e3b9c0f981e516a93b9e5d981e716a11e263c48ee69dfb1a9401e8454845301d411494ee95f72bec45a4efb8d42097c8da4ef99cf221dc73b4ef78062593277ac5f50bc10d2e1a585e09de7409408d8fa69de305f4a2a87849dd71aec1688500913b21fc44e4ee985be04ba419c83110663e7ca2f4ee390fe33b2770c33918153b368ae8ecd22613b76102820705e53b6641888331eee517a766c38d223922762a7889d28493a6eb5e8e9a9d8f1ccc72746b18bea1ac43f1881c8d631acc3588fa49d87005c0504eb782e25cfa498c9312cee3202758c2d3281229ca754c0590d8e490a752c6bf23f93a7e937819c9d37497435f97509adb012c11149f382f203c40f049f18b365f9a07bc0f713e65cac9d08809101a27c49b594051d3521464f98d49296635b442893a09d37025414149f396e2) (q (ReplayFast.packedGroup 6 0x4d5c5858daa963f37b458f8e2096172c2c5a0c1ef17212c7e1ea8e0296170c3c5a045a9aaba16a24bfcb1f1cf2228cb178b0b22cd16a62d485478b1645bc2a38e75179a14ec74045478b1645bc5e485468b5306bca10446188c225fc2d4472b98965b2c62245a9af7e38642d4872b1c3e590c8ae8cc903ca56a41bb8cbf17ed33262d48e1f2c8645743f98cc90e060ddc90e939f2762173c2fa97172a65332661b87f31a2632fc89f89d1030a09841268cc92105387e65a95a908320ddc8ae8cbf18cd1cae1bc95a91b5516a639585a919693866c27970a99933e4487e805f056532fe1a4885521f9329e65a8b2f16aa0c241ba8c6692ff11844bf89031e4a29d421e843906fe329c65f8c191b7233b442a807321fa3e44a848a3b22ea096c8624cbf8e021604bdb8132994f510c60c4b0b9d161134734497f9206323242ac251048a093c8ba9711218916a620894ed22b912a69bf8e4888c312a47be84608953118425485a92742334c4bf8e1922f516a625484611e2a3c649d08cd5196a334c6538cd1198a2c2c41587b712fe0f644e78cc922f645744b9960f0822215c42a81710eb61f9c30192a706f24afc2f0881f0b5232fc38f82350a960bd4292916e895312a423093a1202207140ac8dc50fde180c70c917b09ce13ac8b79167001649aa70cc6032a3512a623093a12c86457420881711e2a3c6430187f30eb253249538379253e26ac25496e90b5130a60d48b7e88c330a462c84609aeb1d54276917a98b30fe421c4bc58fde5ddca8a4547978a162c738854722dd30a62308c292e4a40440e2814919a625fc8bd8cc50fde551c35b86b9294a459c73185ff09ca137c6668635197d30a66ba84611e2607944858c4b1852315c62a87ef2af61ccc31c89cf18b245ea6bacd75121632d26bac46112163c4c71b8e4f1ca2382c7638639284a45ec4e787ef18b34e4caa386b92022137c8b34bab9862078c5d84b4f87b22d3a5cfc6392df91c2e6578733197113862708e3d07ae386228fc3e507be383a230c90b08c113861ef83e51c0d1186b1d84e1173e1d5421c8107053e104caf190110a3e1d4c35d81a1223a1d3cb1480030e16090c230451fa0220a7c86282d300760b8c16e90550a3e43f25cfcc5917564f9421c83f1173e4aa44ef89e512121cfc5859767022e2f3ca128bc49617334ca128cc489c358ec8bd84e109d925fe6688733198913b66ba8e9328e639da270d17b1e263c5c58595e12bc6295c808843900960a141e986cb22ea1e5c73a8e1f19a23a4c71284e109da06a44bf563b965e58ecb418755053e041c808975927f6459c01e81a105a6431438f881f22ea096c3b888fb11ea231448c86730622415420c978385c64572bacd0110eaa420c01c81a105a61c7c3a786b70d7245fc8b3859f1c9233340f28c5083431d5414f87530d764474a5780ad034245f2b41cb2f0bea1d5430286430396073c9a096b325161d3ca5e868f23b158ee8bd963b1aea5a0c8bd963b1d8e35d40e782db2eb256a2763cec71c6d5d6636591750f2e393c62a81e519a15a0e8bd901105b64d648b384eb1c6e5a0c6624d75aeb235d43998d66ac77315cb1d8cd2aeeb32a49548c9aaedb29c427e83a8938719fc4e147278e4e20eabb4c6e32c311466263875d0a721462bb0c82f1dde277ca17575fadf20d6a28cc64b12f625944ef97cb0a315d6639a87391ce95d16b599256a137093c84d573fa21a0874025819a91d323a42d44e17853e385a9fec8e127f95cf62fb872330aa60ba626d73d18b61ce4626573d8e6a1cdc6275259a4b21cd439b8e3aa4b3395439c8e38a44b30c4a1c8c329c2f42fca0496b3244938564e69259285d342e70b8e152f16386a037c07100de342a706ce0d1c115cde29f86098bde1fac30454398a7250e2304c75d08e61822a34c3f72842040ca34571f9afe0f8c6c85719912610d2b15c5b92c56273ab88d76f1f215c063998c30ade303d465254e18e26015c364822f25ea1d8aa4ed39d05b54ede236850a9f4b00547d242fb8eb60a1417d536f8d7652ba75ec74b293a3af27d2c4d326dd3bf60f48bdc9ad717c431d8fa51e1e48bc359827e8f6f18e46b54765910e1eda354c6c90ec9010602086a889b7187c26d47f9a63e1fe23c4c69b0f112ac62ea8ab09d2b3a54b784efb91164eda532c0351df527ce2758efc881310244f949bd859e26f23b8c6a114c91dae3b8876b0eee05f434c44cd8ca65382221c4430999559e26e95668953180425444af8cf612ba9d3c7ef274d28c643c8a30944720bc5114d6b90ee35aa3dbd31f0f6d4a464439290ad1709c4bd24fc58d5e5f3a26dc61509b52f2e7e2968a8463094c11840b181622f2ab7cc64f256659fc93d56db83ca336a7a3c10d1e8d5b3e0f28c8495fb1c8c57e56a9881e20cab2cc1471d3d488e2bd922286d3131c1b44e9f82da3ab474f43418fd620bc494893512e60d041c9965910b521ae207877901e221aab51d1fd10dd4986223844928bd20ce4199260acb3089c14296da9dff596477f569b89a653d2281c5570a055a263d88136acef004c244531782fa15bc98f47e38bea1f8c37d881c86d314d498b436386d20d8ab2ad26f2dc11cae2088be722b91906320872b29b26152744d6552e3e21dc7445671861e59c28f0c88511062f4a390c7772a911b5e39091e10dae) (ReplayFast.packedGroup 6 0x22bc4a2877b22f9292e023805b290209dc050497f90aa45bc808917b011a431416d897f025a2a6c82a497fa2f613ac15f812116f1250642a916f202245ec27586a5057e00f404680390cae163c083812d019e415446088bd118e483c91388af073a251488e917d1282151c8ba879729360b8487e45478d9e151a4a0d01122f60afc10a90c490ab40448bd84eb0d4a0afc01e808d0072195c092879b0182033c8be88c1242e27cc24691750d9e2154bb7901122f60afc16d877b1add21566b482db0a8f09dc95b408d90aa459c2a38f9110aa459c91790c504b23f8c222808d202200c408e917b12be23ec4628673018a4154056911d038a58bc103804d02ae517242ac85522de3e44808894122f625fc3c38a278f621ea48ba853b22f925fe8088f9110aa25048bd916f0062047401c86570b0a143c4bf8753223a3fe405680c5117a489c46494e722fa149c82a805501bd25fe22590111f2200c408e90c51fc6096435691b511f6231445c80c5000e02b403b911d2ef21c7c40f9174928345bc018811d0072195c15f86a509d6033c46088bd118e485c46488af2e6a25148ba917d0f561614287852720aa015405580de90ab4d2c0464521800e2ada046d0111f22047401c8657011a14848b7858f0f621ea43c3917522fa099429d9167245e43147f1883f90aa1dc229dc265023a531c88e803109221a7ca72935b134a43f445c976505be4152290d011023a14ec8b3922f218a3f8c12c85210f0e0c54a81891a8a4314842a795d28a77123cc11408da0223e4408e803922f60afc29d8787011a45bc41f9167245e431412c895f10ab23d448c8314907f00e47c8853b057e00c408e844b09d61a945dd80cf2ef2231c8ba88af0f5625148be408da02245ec15f811d09ce4f045dd82db091e0232403c6152d4d1cae246872a8183033c90f80c08e57139434f94ca8b530a7c3aa4547acde073c9ce453b8cae163c8b7811f09ce14865e38555177511be27384e522f6609c8b3446189ce13ac8b783fb895a459a1b1c80700d10c268be82e720a90a2e36a92b6811b48bc8b340399216023401c92c7007202341ff83090072023420197c525d20a2c23797c508064ba41b1828baf8a1e1c121870322ea0fec5d98e370b5238dc5d9829f05160c4c720891b0a760a1c8b786ef0916161a1fdc4030e550c2601c808d07fe023401c92c71aea151c145c1b50806040c14791c7107d00e60468039061247346d5828b07fa4574b5f886d06ee0fec1ef8b211a5e35e442a828f27a60b5c3a48aa721f90fee1fe886d18ce0bf442a8c7721fa0a3c857428b9b560a2c64683fb128258f21fdd1cd07f645741b181b512d6148468f8d29287a58bc2304521836a25ac17e885521fa0ba416e92992c5e459c290966d02b25c1a4a0c0950702259c9bb446f9bf230dc689836708dd1cae20c915c8e27179cafc45219aba359c2268d7286535b140e24309aa9e0232145c1b51e32553c597828b07fa5afc1bc8603254e55849d686fb06510a2eaa78b2f036a0a2c1c0937126ee476c4b5962d22ce56a4181428baa9e0a2c5c891cd07f6457418481e91a250c2642a90fd05d21caa145d54f165e47346628b55196a33541848c6719a618e414586751932329c1fe886c85171f4c9b84039811a06d41c28f191aea0a7c145810720220a3ca1d9695223a1aec05681ff121e2314062802f007200c401e90831f22459c8dd93fb09621194b324461a6fe3472181ce371c921134716428b811a35d4ae4954f165e1184290828b22ba464c1fd428b88c2090c0468d75051e44742a3850f053e0e144bf905505de0ba48be90fd0e260a2c3648911121a250490486a92d821e4c181497f88c225fc5d983812b5125fe08c8113060514866688b55061e32d2230c4612ce2393c1868d1288c32f34ab78bb287f7593c72983e71bf10c0e8b78f910136163a046c461035e4cf4230808d0f0e0c0caae80f107f656a42909055020e04bc139827904da3f8c8ba86e9a93643f2290d55d01e20fecad481af0812456c1c143fb9d5e0fec2c0813286071184ac5852108c21ba458f915d12fe040c17782e305d245f488e90fd06062e424bfcb910e57045c82a46e9af8a36aa181c7130d920c24181812b024e24448b78f911306161c24584ad096e459c8ba869f29c90d8e1b1846e8b5334ec06190108a431184053808c89530a1c3744477905e5cda06ed77922e90236485846101ba151c046847581e204ca237c383227d038e72e8e610a9639c2046c0dd0b0a11842a38eaf02fa06bc0718a4b02e603c49fa81cb025e35d4046802d052243b2071c0dd08c261642a340dd88c206bc5858eaf158203cc0ee85dd02da11bc98d852b0a62037458b8b1905ca5674b0981c481bb118458580f3035e07741e99055158205cc0bc816d02c63abc083850f0b5207447898f170ad203741fd84a90a4236e42f78427061611dc0718ad1159e11d468344779d5e2af455d8cff08eb228c0e2812f01160582071c7eb2552278449689592e9611d423b8fd73066038a290ca29144e228cb17872b22cd12a6590897e87f738dc5718ae51c5a228cb1784a881bb15a482a85df0bba041c2878f1910c639cc43390fd0a420164562962f1aea459c14f9011007a02ac06283fb01b92c2e2d48b0b179a393c081935703de3152585c5a90206)))) (q (q (ReplayFast.packedGroup 6 0x474434ec2eb1de1151e2908039006a3e4422a9011006213748b78129019e230490488bd244e14ec3d289468a7740447c8917d2d8243f44a2917d1f2245bc09482cd05be4154098852d0a262dea22ac03909ba13f48b39011006e047406788c1117a23149049217116e489c48f973522ea115487e8057049e5b048be853b223a52dc337822e88ab404427e916709ba1b541358eed0916115433594b721424472290c0351f2245ec80882bf006200e426e811d019e231c45788bd1182482445b88c5123e489cc32911d09ba0afc290917d0a77232408e803105ce415402a80ab05c243f412780750622079406d452183f65b043c486a50d4643f48ba916722fe09ac02795f689cf21b421a8d3a806b3e4401c84dd218a00d412c90111fc604740678461aa06230222bca5122f90b1601a94fd14c90a363c7853a851312ac917422b8f56151a0d0d11d265252fa046c6a10d8e08ac4cf89a124c623d411780012369014eb6092f50d5100e6808808d091606848b382c5007212b4024949322de45d40299733223a02b4092879f08c23fe418a891b122e0a1c913828d0cd619bc37640538342459c16286b920224314029829f0556481c88e40538342459c01c949322ea404404684ad22de049412d879f107d00e60d09167058a0a2402797331ff2404404682c50342459c35c8289009e5ccc88e80ad1f22118408e8465040600c4222848b007245bc2559175018a230445b885500ee1a74029917f0016488201cc2c51f220a240d09167009e1184808811d011a122c22b8039134a45d43cf86ee88c3090c94540399f22404408e81a122ce0a240278031058a0234245803908ae247c23088c1116e2adc02b928b04d643f2230c0cf0a9e0c52144d0111f2200c4046848b218a3f8c08e825905124314a68901088af00c446288b90a4203121c7d53b2cba3582162c1a122ce0234808917b071e12b4a49846122de45d43ca82c50f8204945e3809924b90b168ba917b22de1e5480890c5058a0b6c3e08d68871f45ec0d09167088a023424590111f2200c41c78203009e1b049ac8465023a0afc22b905509ce45bc255917504ca1e5c34d935b21fa019491095cd016e0b5c39144e79f22404404681a122ce45ec1c782bf08ae415408e86c1009e11949ac82030062111424584e7019e230445b92890e46090c16b8ab7016e014cae6922089530a7c39144578342459c360804f202200c4046848b2a76230445b976504864a221c7cf910062122c86282c5023a09644af828991f6231445c8fd08343023480881a10d5a011c387917b149602340d0848b0d5a4044387917b0e5612dc8ba869f0a6600e432b873d223a02b41449055025a25348be878f0d8a539c254890c85131a7c05688bb09be18c401e8f131e2e19cc46088bd2412485c91388a908ae0a34a73828921fa550c38a917d13160bac4be838f22b91cf635d871f059a1d5a395d01122de049439e829f1ff254843a991750f7e1cac17380ab20a91cf62728125007a2504067866b0d3e22f48ba9227088252dc88e470f8916118435289f3057e1af44138941117604344d7916f015a4154387911c8d5b0684808803d011a122c01c8657218a1ab439e917b1fc625048b784b722ea1dc412d88fb11fa23144c1867329ca41548be812d129b1ea4a1a4941807a049427293a5019d22ee01e921908a91cf6862803d091611844f982c5104e25344d788c7019e033405680ab223a4154387812322dd1c3e25b82e722ea1e248be41a18896023424590111f22047438786bd22f606847fc87530f0e289c39e84bc83434044046848b1f22047401e81a122ea099434f8855118219cc0629055000e02b403b911d11760b9c4c194e522f921561328287116e539403b8d6122fa015c82a82ed21f90686808808d09163e443878855023a1af48bd803d0f62068242ac48b1f22047435e917b007a112c8b784bd09ca033c46088bd242e489c22a866b296e44743a9873d8e0a428235ec03d057e13ac35e89f28e1f404408e803d218a3f8c12c82112a3a23ec00394f688df012c0e2408da02202342379167245e4c540249493218a3f8cade917500761dc447d88c50ce6215482a916f025a4cc2237c08d20221c3c39e8941008e11bc525c29f2c0125fe05588a900b22bc2237c0470f0e11bc8b787b10f5245d48be897f117a2314913891f0242292c82a805b15362a9e09680a09537090c18a4a4b8d76252c88e8315059a090c110497f8d8a011c01e867320aa016c09680a1048609a487e8121018a491c18a446f807a11bc42a88c1117a485c913897f22ea1a7c246845492ff1e94220917d128b447405694e692831cf43c3870f202200f404690c51fc6227c47d88f5118a246442a916f0f6245d412d81210629227e86286ad007a085239ec70f202200f404680390cae1cf43a9911d1ff2227c8b7858f020e068244fc0ad007a049442a872b117a45d4913854729ce45f239ed011007a00e432b90c51fc61cf447d88c50ce6415442a94ad22dd2156092846f019d1cf61088771048609148ba90fd0d5e4902387d011007a023401c917b057e1a94275885522de25043c3897f1496041c096856f019e415446088c70156485c45794cb113e251439e95430e1e262c4b195831b81292e8bd86a5057e00f401c86570b0e292c82a8673118e) (q (ReplayFast.packedGroup 6 0x3be4441887d1cfd1c3e71d8e3d10ea38da386c5f50c8616ca066c309019a1a966b681c4819b1c1c1848275087a00d43528107061209ac13a922f0e1a10a435a80df04061c0c37b8ae92aee0332386cf791ff64c3c89e957921c600c4b609667019d1a9618486b50d4a1ba6b1481c48d5b43ec878859f20ed1aa674a964126c51a9601a830904d609d43818707245e10f43524053a45e163c0298bc7177e2f342a4900722d613ac8af405380a61a9e798812500111a9606f86a50d4e014c094811d0a1e162480346a7978e2ed421495788d4b3cc47c68f791f0e10a42758e3880a70474806900b00a63f9a351c2d7054e29ca34dc11d0d7919bec088f308cd704747c745478362058229dd2e1014914861e193630fde20c444b44e78142029430197da8997099412790f488d7018c0824457824e11567b88f8f1ec60c4c48d891724121106913979487f74924b6043db87b63e2c130913887b709941318f78873b049cc2e436390ea34ca18bc6d510360d8a184c0e100690a3616e8438845f08bc7a88265217908be12d82591f1508b6b318259048a3d8a115c48b0b1104ae095916a844b09b421e41ff888e517a0fdc48b08d5068609481132099038685f82db14e5014e386805281bf1e643c89176819b242c74a40c982260c52060c0bb27a100e602a811501bd00d601a80c1019245bc06680e1008e1aec0d091750f3e00e414f8221048609a413990fd20223fe409282e720aa22a4931891706320b944364039819245bc0d091750f3e038406680c1006a00e426e9011024a07ec88e80ad019622f44629227123e07fc18a824304a2098c87e913f00be3b4417583451d9907ee35d8047059a0b9c110905504d21ba20d0c30901c33f8c86280e122ea03248b7803909ba08ba070d0c501820334070829f14a1038601c8035018203340d090fd048a03248b784dd01c24474808803b024a033c46088bd241e489c8da866b2b0906863d286cf0d5e1c641028271083a0bb435140e1819a03248b7803909ba404401d8125019e2304907920905ce415417090fd048a132a066c0c1006a033414f92711fc50336064916f22fa00e426e80cd223a404409280ad01c2539a066c0cd018200d4023973281c308b448740cd819245bc01c84dd218a0a3486280c922de45f43c980cd20aa0464070878b21f90386064916f218a033482a811922fa1e4c01a950901c2068417b8257069244fa070d17d20aa03248b7851302321e4c01c84dd05ba457480880ab019622f446288c91302247c070876707be0c5a066c0c922de45f43c9803909ba033487e8245202200ec0928bf5019d03368be803909ba0b7c88e90110076034a064c03503f603040238a4b018207ec35d8035008e00e480884fd22ce00f426e80c922fa1ea438c822b22ea1a7c112911d015a033445d88c1091648241ce90fd1152415409685272662615c2c6439d808e080c02f82690db2028417585631de1089601a81fb019245f4115917501821aec0238039202213f48b3803d059a0b9c110905504d219cc3ec90fc842b482445440c9818207ec35d8035008e00e480884fd22ce00f427f84f709ba3c5478c80d3223a1c7c22082cd22ea08843c7824304e6139c1d3829d05c602a482a810d0191034e05680d283f7030401c8fe3202213f48b3803d09ba227c56388fa818300e426e917b073a45d43cb869b03f645bc80882bf024a03048be821521fa0944363949b044a4154173911c81831a6c3c480c1135e000c116c8c5019508568bd82ed20aa0b8488e8ff3042907ee8bd839d22ea1a6c3cb81fb006a00e426e9011057e0f6c116917d07f643f412886c7044a44741739055021a526a1fdc05f04d23b449538a3a845b45ec01c803503f60e7480883db057e45d43cb84dd0e1a1b143c489a9135e22bc93192271302231449083fb21fa09444549795045a1d8c1899055223a0f74bc143fb808e00e426e805f04d20ae40509055020e02ac06543db806a1c3c1fd421d853e08721cec1fb06135dbc01a42b980b62a9a115c4b704550a368ba822fa022049401d89cb0ee1089638893cf122108563889203073907ee8bd90c50072137480882db03f643f410a91750f2e096c908870d0e2245f4170911c83f700ec15c86a70072137412283db11e623ec47e9227118a22bcc3281fa842b00d4862803b05721a9c01c84dd2a1209c466e8257227e0d241a2915d2262085447988fb11fa489c46288af044a07ee33981fb06124472063c195056500d601c84dd1f2200d4290822f051a45bc09490111ff2031c8ba82650926115482a82df1dee43f222ac03101562becbb240c79f2200d4290822f053e0a348b78ff9222643f422b824f00ae00e48088031025213743c996c11202241493184f91172245c0638ab7063202ac247905522ce0b8c909827510d90a3614f86bb040600e426e84fd22ce40447fc8037023a1c7c146917d0f520b9c82a80550156031c46088bd242e2324b9a91750d9e037c28782e51de10a3638f8039202213f48b3828d22ea1ec48df422f8a4200d47c8803909ba11548b78129202200c406788c1050e08bc8ba82651ed108be01c80350a423e4422a9011006213748b78129019e230490488bd244e14ec2a3911d296e19bc35290fd00ae093c11746a58f4a1b3c38c86bb04060bb4135841d0d47) (ReplayFast.packedGroup 6 0x1143b34bbf97a22f344398bce977742ec8794b5591022f3a596cbb310fe2eda137c26f08792c8613584b7008e575258fd4cf30bd1f763ee96c0963709e421e4b17af4e10e2585c7dd1e625b04806458f8916163a57dc0a3137f01744df4af18e022b8e7be80a4901f011cafb47ff8ffe203c95d84e695a309441278f8a959f093c1268f78915b185c4564ac78c2e4cda4f9c61926f515f632980470afa139a1b1cacf06c5272e4f989ca89732b1c25c4acfafee41b46974ac7958e22044428d2c958f344c43f8d16957b19149c14abba4fe51b255bd3e5168607ac5f44aa79c5e317254dd6dd1bbd299634984491f3e07fa513d5630fc927ce4f98881110a2c6a4f9cae310fe2baa4e5cb23162e220c5734715af462302351c6a30e2926061018980935f195459749a9a2e6252c827490f921e3e3a246c48d22c2124c7c3448d891a123c7c5494d9f6a4104827894d206d24464a686c712223cc2460c8c126c2220c43b8d2e934b0f0ca0281c493433a249ca49818fde4d8c1e193230dbe3a924a6c6c70d421baca2494c4928b2b143f2494186fe2cc2351d70d0d4621dc73449118d42097ca948a64921f3dc44a58f40921b218c59748c19a5a34d443e8d1690d3165477a48338a624d342c347ab91fa113474446b18906161a355d3ab1bc11a9e17288328d475c3473343a38f0605f410382e51809086e3f083a281c31e2435340df81be091412890bc81bf423412d90f480a71eac06f8053006a3164070821b0d461e0c0be957304061fbc17082e510d220cc35a86bf103a0f0c2e786032c8242541af838284371a8c07082030fde1c94ab982e50f061dfc4348ef10c2e086435a821b0d7e1ac414e83c3004a1aacb204855979a47845da483f83c630e23d5c0df00a600d4351890b0e223a52275cbb910e62eda10acb031d29037e029803509d61de410a80df01c1085653a87030f821a8c17080e10ae615ec17282e7042a1c3639197fa842b080c38182430aee1e1c14f821704321dbc386839d113e0c5420d891b2092455c10a90ee8e1b09cc1e187e108da5fea275c0530ef213aa2bed5f71ec113ae02980350d461c4401a86a301c2014c3d587c10e1a59e42be80cf10aa4974170857d05ce0b94275841b113e20fc9c348558afa078406785ff0e4a080c17388550d824d64902881d0fc21dba42ac1e10e4a080c17284eb0836227c1ce8273247a274410c92048e1b00d402987ab0d4603843c3922f11821c3442a810725c6033c17082e705ca13ac20d88fd22c6401415f88f089d7454c8ac84eb200523f638a844d272923c64789160918300d4070922f00a61eac3e086a30f0e1d6c42a92e30ade033c17088c104e60b9c09748c183c2041c29980e104060a04abc806d00fe04b421488a3038a1c549ca8149089a23fc46088f1a096526c87848558f565efc3e08587290210ac44f811710a9231e802810d20951eae35180e10f561c0c37d87012eaa1c3423380cf11e2231a464ce1d1961231e463841b05ca56aa463c89f272a1c542a693b891831134c0e91630e72391245ec75f1039218e97e91e483c32cb45908b1d10ee218a049c27d070209fc049808723b2078459748bb8856227a0f0d2fd03c122be68981eb18c9227ebf98bb6912f5104597486d8d265d42431cb2d15c921560908fb4907f2154086883e90ab40241288fe6907f413c12890408f2b0bbc21c478982520474803471185ca10e20d0c1a11f1204647a0470fa11a40dc85e8ea9218514be023952a8973345469588831a610c260ba835a819f1c4438740cd84ea10f2065c04f0a15014e0298309006a12e4066852f06fa037a001c0cb0006033a297c64525ba14ba3b1c0b708d7041423592808a5f3a542979362819b10f406646a997aa2f4c43a8bcc819b242c066452f8c524f42066c035061212e42978053006a0c2425c8e950d6a19148cf820326c655dc37b80cc8a772ed45ea887717a512e602987b906121c0c06fd25d2ff5033632286252d49014e01a8309019a014c023876301be4e8425c930d29161e5405144b981be4e843b1853a81bf1d8c02387b901be1e2435486e9087a1b0435f81c51cc60dfc9668161299e028c09e881d0bb61fbc25c812d23ca377c41f8c5b03ce335a41fc87527d91aa6023852f1d2a1d7c35493630fde0654b1486170d622074413d2cd299d1e263b180470f721e2421e875f06fe497404e8e630f2b4b340e24789808e14bc74a86a926c61fbc0ca96290c2e1ac43b3d2cd01391d8e48582730f7210f4139852f8f2a3a52029c0cd006a0c243b180530d4614bc34dc12f05c610e21b1cd3106c634aa297c90b0f723a5435497a326c61fbcb5e96c5103a5c142e585ff0262218c2c240538ec603343dc80350d460c2402993a10c7e0714a4581cb0096151a029c767006a037c3c4837324ba54d425e869b00a6087c16f852e8f130f6c1e18d311a565af443a964126c634ca3b3c90b006a1e243b3869a8ec72c0c3b14795a6c61fbc418879480a71a6c28780528ec7033401a87b912161d8a3cac825078617d4b84478b8816554a2e6c5cb0b9a1b7c9d947898bfe1aa474a934f0fde002c40e47678a1e037c74a805305ba5e8a34dd22f178616248b4915f200e45ac00484910d351d8e74a8753b09e4d8a395d6292c810336184976f01991c56b868e2c8e23))) (q (ReplayFast.packedGroup 6 0x5104bb443a781be0e9c16046a58bea1f8440e467f835e61e22e6c4470892594226ac4d51f690e9604680530f4a037c460408d8ea60232069c7b1026503368e69618811b014c06980cd011a251a066c3a5019a2f4c06680df011a0d8a2c3c2b70e1d135608c9006874f13547f043a5811a3a520ddcbc92e2a2ecc43d8bd0811b014c06980cd011a06ec3df857b0e7906ee06687bf01a6014c04682cd0d761c7c3ab856109fe0b3435d97330a02004c00a9619074a04140dd81cc874b0be41d281cc83c304845fa408d819a014c069808d0e8e1d2c53987bf0af615cc2b084f709fe3ad43c481e104fe09f40be871f040e48141c083fb2c320e9c17c8bd90376249c8e285dd0dbd0fee00e93c683c3014c046874b019a1efc2b0817d0ae615ec06f874701a61c7c10388c10b8a4814b9780a503c102363c380cd01a6081c02987bf01be0fec13f827d0cfe0a7c0468107262e1604096982711e210ac189837d06ee173448d8919129a483c27c80ab05220a3c17c82110fbe51642089071027a4c02046c67f053e03341fd827d0f7e1e1c1be8381011a10ac090889e811b02342458b2f0856161c08185cc8d37005c196467f819a0fec13e827f01be1efc3c3805301a61c7c53987570d721adc33f8581025a0b047f084d506fa033c3518e630f560adc85c467f80a6034c38f87570d6e1a0433f80cd07f609fc10395eb109a4dc438f87570d6e1ae4340867f040e1a6c05b961905c60714a3691b724fd1a6e0e28e63008a500448644d59fce3aa47da43fb819a037c3df80d3040e014c46086a507f64c5cc2d858128fa135421e95e30cd7011406394ab259a007c03088690c3a248a26ac0cd01be034c34d88c087f7014c352874901a60a7c06680df1182104c3df87870e3e081c2e283fb087a0dfcaab80a528fa17fc26a881d0d321f843b3408d81be3f9c7e9808d20110fee06f866b0d5a04741fd8fe68d5b3d447b189111f151a9606680df1182014c069871f0eae1ae435b8bc306fe10e40e28e6328025e9a26ac6df094e1ac2156c029055a4814b97414f96c62dbc43e8b68819b034c029814f09aa3a5406690a089ab014c38190a0829f1a940a78b1b09a915764398de289ab271402986a5029e2b3c26a84fd087a0dfc4088fef0a9b578cc2493d089ab1ab402980d30d4a153456782070d5e13542ae46ad8d4a053c2a683630d5a2b4425b8ae295a30d8c5ea8bbb024a1aa2567c05301a615343579610938b153402986af138a034a26ac68902fa1354384454d829e1a9458d854c934b0494086904c8a9b014c3d8814f0a9a269421c96cd026526963528af1029d26066928d2310ea347a2e6d00d1fce1ab4bd48fb48a9b053c3528b1b00a61ec40a780d30a9a4b2438f8b168a9b014c2a6814f0d4a034c3228f370b9a07140ca843c8b9b1c7c15680a52f4e13545ec82f88a9b014c357920701a5053e74a86a500a6034c38f82070f621bcc2cb85cd1dca2eec2a689810e96524c067814f09ca1ab24c0c0530e3e1abc3ab87b1263e081c2aec13327a2016c96d454d8e021a8c35787b1263e481438180a509ce180cbed80450aba1d2c067854d0a922f1c44f455d8f624c7c35787570c8a1572356cfe7048a3f4a352c6ad0d4a0df413d46a58d4a08b41b147899da60adc75d46ad9d2a1a9611680530e061ec422a81370b89173638188c088ab115409287891f1107860f0843888ab1e2479841e18e3e5e9c05b839c81a73ac406981e125b23262069c1e10826014c75886bb01a61a94427865330a24d8c30b862924ae0a7c2e684cb16162b4422a811d18a91a9606981e10b9a132caff83628b9b078458186a51d61115e5e78879177d034e0f0963300a63ac40f087870826034c0838457053e2b44029968901a70784ab580d309962cc222bd56b2919034e0298eb103c255ac35d820b0f6203842e28acf2c52204440d948d2516497414f802f0b622e3c63b86ad049e3dc47c78f871eae139406941e180a63ac435d845703c23a54a85976f0afb1fbc0ff82730a4107fe0238b1e83c33ac422b804700a61aec10181e10fde07fc98b97bd0b9a2604139985e83ff4d8c31287ef30a2011c2be827704e65c9c4c090a5266207fa0f0ceb108ae014c17a81e1025a5dbc3df41e180b60784023820317d2317413989a528fa27449bb9330934b011c02d8be904e6269262ec0470d76080c11094cf28fa617a5f4c7030e02028222bc0531d62115c35d8e9526c618a43f793d12a8d115e3a98ca717d20a7c22b810718b9115e5f4829f194e132c3c3842b08ae227a5f4c05317d23ac2653c0531d621aec10187030f621c04379931f2aee23043518acf2c52204440d948d0e96033c91785b113421eac356824f1f0d3176585842b15a12c2e3c8879d22e52b462658c5d1615132e56884ca8cd719ac806494ba01a3fc44a58fb499333ac437480528997132c7b14c5d8636115448d920918ba43e40fe91728dd31aec3744c779f8640142cf900e98bb531c8704acf959e3d8c13090e298ab40347f38ff129c23cc261bd48d00a530163a18bf7a4be613c4334b0b96163f9a5fac1271e612fa635d850103892196294886509064eca1abc5ff06ad2f563d0879122d92f4e1be827c979f2f5c43f8bbe97935c545e64bc797a221dc5e74b3185e60fdc7be8b3097871adcbd74767838a) (q (ReplayFast.packedGroup 6 0x1abc069c719050d03361378016811b08fc10a9261011a005c102805301a64f3418d80cd0fea0b7475882210026011c12093c9074b1a143ab40cd8cf61aec1208eb1003a033218dc23f042a005c029874924c2081460280d3863608fc10a808d002e014c1d280d308561efc2c088c1291a12e2069c3a5063608fc10a808d002e014c46080d30f7e160421484b9845e017c358442980a6005c046821524c208fc069820528fa04bc02f81fe874b08fc10a808d00a610a421587bf0af630dc758871f074910ae11f80d300a510a618d823f042a49840468017040a014c3a588c1019e51f44e886a30856534c1ed88251476609c2fa87ab085110ae029823f063608549308017040a51f44e886a30e96033c04688c10daa1ec4aee81310436524c3d5913704ae5dbc85c428d851a3ac211fc215011a005c029842b2f460b7475884b90d761e2cc28865324c20814abb8317047e15f409744b980a6005c10a831b08565e8c16e8eb124c2023410284b90b0e1fbc11f86d503fe0f6a215c31b1d29084e02f860304250c6e00b828d063510a68b0825b21710c6e0468c98855b1ba47584215811a005c02982150f5204c417094151d61085600b82e100a61c6475886bb042a0a1e1608e94842b005c1758438811b08540468016842b0a1c53982ad042a005c029831b04d209c4a0487bf0e3e15ec1d2cbc30ead0c6e0298215055a0a1c53987870486041c09893c90f621604141922f0d76481c1d283a3063610a41c5869f0dde1bac24886c51f1d0e8e2e59004850f0ab410a92750f0e090c0838017040a014c14f87490e861d2c143826904e20264c13843d08560e8c5fb874b019e51f4c0988fc8747401485c83a322c10a1e10a8053055a005c3a5829f0f0e090c08381310f620a0c166828708520c6e89e8ffb298e443a143c7870486041c758813104d61604917831b1236245c14388b7244e252c48785210b961a7c24894e52eca414a2e5d165298e4452290c9a922310ab610a82ad00a50e8e01d8f9c842b005c04683a324c2085400b820500a62f0c2c386d50a41161e5e195768747085400b8053011a0e8a27bc2671d6110761708eb087471c645e182c18db208143c1869c8127172c2ed94a4811b09b40974017802e02343bc8092855b1ea409940938126023402982ad083a161c1d184d5002e0b0426584b707390e8e1d180938b0e0ab404984b88747023402982ad083a1c6440f8575002e1abc16083a302625dbc75844d590aa2cb48f08b54855b005c046805305820ab21d3c14911490b063c1877f05de0b9c26a8eb0855b014c0468719058213dc5398a510ea24c4415686bb074d13de029808d0e320b042c384cb0d522154156881f002e173435789cb0e0e3f143f784f707465aa47588275042e086cbd08b2f2eb6066c0b7931912491aa6160813289ef1abc13b83a31d610b0600b8053011a1c6416087110e8e4c4435484f68e8f0b040298017178a1d3416080170b0e1fbc04687830d4e0bc42c6840f27462cba388c017011a1c1c27bc7830b190b06029808d0e321c4427b8a730ea24c4435d82c10f3a0e9a27bc5871396014c09787470e9a13fc2b184f702fa005c329808d0efe3e7c8fe859928b618aa3a3c12f0132005c04687830b091c4600b8053011a1abc1d192eb1d611a9e3c1817d040e1a9a387ce5f1cca39d429a8e808d63031c0e246ad8d761d3a354c7ef2abd161e62c801689ab1c6410186bb1de1005e00b8b0309a9115e22b86a8802f135400b87950119037e8b48f890922457a00bc01701be0d8a156c7a10559024e0498052855b1e748b440e39cb6038a06fc05301be1aec2c382ac81bf161c00b80df06c5161e00b8053011a1c6435786cf083a1e148e8874e89ab005c74a40938dd2037a00bc09314ea005a265c9a509a9005e049808d0f2a005a156c0df099603860239288802f014c0708749011a1ea43d285cd055a0b349448015002e011c9df84cb073a1712156c0e10126023438882d281c3014c070927101261ab415643a781be161c1d342ad80a602343d48a7328120b9c099808d00a61e9406f8a7328120b9c10380e101261e1c38c85c50d621d1c1568b168d63037c539875713021adc06183a68d5b014c04687a517a50386049956b01c10eae1529006874b4464152900881c3014c0468719074a1aec3ab87a90f4a038426596970b890e96029808d0f4a132c53987a904fe502422a82e7026217121acccf119e621d4676409381260344029808d0f521e9417782e70ef605f435687490e96033c1d2806d00b61ac4101804718ba1dbca3e82730d4a4ddc41289d1078627044d085cf0d464cc4b8b8591254a0d6407883ab17ce2322358c093011a0b9c75846ad811a024c1738053074a49c475843a5811a014c3d483a501c204dc45d4591a2aa400c2729152874b014c04687a5099609fc460409380a602343d487a50e32173404982030d760e943a580cf240a1dbc35293590b2217fc4e888bd0979164635186b10f56412a1d2c053012649c4046805301261c6435d8757073a4f2445d4093874a014c04687a50f52173413f80df0f0e1dd4758820705ca1ab414f874b052251f4aee894d019e1a942c886b10132024a358c9a10d461eacab3900521e24584463897e8d5b023475882e500a61e943d483a5026609f41c08053165e) (ReplayFast.packedGroup 6 0x19b418d83052efd0d2e1a589b1085113c63998b9e869704441e681b5037622442fd863f076e0d2c7f595912cfe14cc21483db09ee15f4a9f89df03d225746358c8727e213c22bec1e918fd13de5c48b8317162e3c2f3953f089a4d144ef434b90e20e9421483db09ee0c146354111822219b4146834a8a7b5994ae68203040e0b52215c82b086a14f4a9f89df121250946098db30c1237021a5c1bb02220d2c1db842a89ab2ea43db8ba6885717ec438857d2cfe10ac26a953f13be2424a1285908afb18fc7f58533085615f426ad58b09a915f6415953f13be2424a1285870afa164660981ef171515f6959857c8b0f30540f78b8c8afb0c3c59a86091711135660581ef170504461a581bb076e1354bdc89b1022252cc2b68435091a14f4a9f89e50e7e57d4bb3453d9b061edc6c2411189aa06ec4d885fb07b60d2c43883b7109e104c2088be7022259fc2908c8118fe14f464345218a4207a45c18b8b0a7b54fc45f957a8a4307a45c24111905613dc5a68c89091a31fc95987eb190a150408581111e6513de29087b703d213dc9598b8a8a4307a45c644f783d22e245c18b8f08e6164c2f3939089ab0d2c0dd85fb0c7e0edc7f58429245215b424684bb83ca12e660a87b71825123664487b7190d10d66cb87b71b2910ae60681ef170910a62148b4d03de2f72214c1e5083b07a459a434b837622441a597b91362362c1ed866d083754fc4ef882b191e36741d28dd9035252cc2b68dc71dde37421edd59502b64e621d2d673191d0d2e448834b051a0d321d1d6c3025e25944b680d112f623ac2df434d98360794647434b91220c6e60d81ef17250b061018acc837706ec44882c12f7618fc9748a7f02da5d6c0d7831b22b6573a18dcee702a605649ab8b2326d90b060dd88912f7621c46f28de9058226c464883172f7252cc986856d0636374c6e4978b1b790c6e6f78e011bfe38546fe431783d22e520ddc1bb183a0a34162c1ef17290a36078812e8377222460e828d03760b061e6853c83773074b6d85fb183a0a3431f88711fd607bc0dd930d245215b4156c1e51952330466392bd19950a36448828783ca335a141c34d069509c62a98737097509be1f28ba2847f192c3f5932b2a7d08be4588368844b07bc5cb421583de2f920ffc6390ce9078631c8dc2837707945ac41a18c6e169208cc119024a3ca20a7c1ef2b1d037e31f91c10b9e1982067cc3d03c632ea046c0ad0589014e0298ff5022a3eca029c109023e410a01ac035002f005c04680cf00a60b7c15640d3891a037a067c08d002e0b7c0a78017011a0b7c27b8017011a0bb417497a301a6033c0f09135113d034e00b80d30119033e00b808d05be033c0a7c2691d61033e00b808d05d20bb4bd180d301ea05f408382df0486019410281a1029e2c2c1418e950f7e15ec2c080cf245e44d41d188a311f9068600b808d05be13da0a7c23505be42d475840d385d210e2066c67b07490236066808d002e014c069814f00be06ec93081ff044a31740d088c1045e085402f92a70c06090433d93ad250e5d0c1094215802e0234069814f00be0852117cf0d04b63b52112c017011a0334069814f03fe068474a41ff8376017cbd187ef05ba07fc7584215813a01140e241bb80be0b8476892a70a5e3ac20d0c017029e017c06980cd278a090436d81ff0519053e10a81a101a6033400b814f045e3ac416e8714829f033406981a1037608543df808d002e014c35d814f0e565c2a0a7c39d029e0f6ca4686bb2c521d2c166925d05ee0d2433f821f039a1854419421581a606ecb1980cd011a014c1ce85c50dd208ba0ddc1bb073a06840668b0b01a602340298b6b179a08bc1ed837f21422d0c17b83f703ce2d5a0d0c0d3019a023400b820500a61c6436c82eb042a1ea43bc85cd034208940a7822f0d7658a434c92050d4a227c11f874b0c8a484cb24423f819e4d6420d8590844b005c02993c50482004c945822f0b89085600b82e100a61c64046839d1d621aec160845681a7014c00b8205011a033410a80d3047e498413682390b0e08941e18bc304d208dc758871f05ba1a6490287e126ee274435189a107f64cd4137844d019e1d2c44b961884df231c45d423f84d21072069c017042a09b40298239040a08fc06992610b0e3a52069cbc301a508fe00b8225042b023410a8b03073a08fcbd188ba847f0e740298017040a08e410a926116060b7475886bb2aee08fa10ac2151606023402987a90ef2068445d4215960606ee046839d09a9033602981bb0f4a498406686af002e1b5404682050e02085402f80a52a122fa41bc94c9008e3ac438f82dd0d321f2cad7421580a606ec3d881a1002e08143d292612f7a085411fc08d1175085606681bb002e081402987a524c25ef404687b1278a54240d085c52a1e004c357821514e608843c48eb11d560b7418b8434842b03340dd8017040a014c3d292612f7a02343d893c52a1206842e2950f00261b54aee8599042a3ac475582dd062e5c6210ad28b00a506ee02980170daa1abc10281bb042a4984abb8e948377005c10280530d5e1b5406693c52a1e008c0dd95772a1202341ce84568377543c01186d50d5e1c242ff82050e323cd4a6f920500d1033638180cd047e498400b827100a61abc36a808d040a55dc1ce81ba847f033400b8053042b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c566839707420e6c2dc862b034a0a5cb058b868b732b2c75f449f9122044448180710c7e3fac0fc8111120601c431f8feb00de205c1e881b5100a17ec438849f070616e431f81c70c9e2bf4025850123d2058433d94070b3617845c3930d0ada12222dccd3b04fe2b3411382df025e2d445dc8bb716722e6c0b283e724ce24bcba5449f8222240c69d806f0702127a2c3c75d1b4d150692c87350af22eda24fc30119c50d261a48377093d046e08e8129202501c603883cd00de240c40b811102360b441ad83771b62050c1998349093f261c671435b882216fc199c121024e3cca08dc90300e20f3403788170222046c1bc837706650d4e63294f31a090cce1868710823710442df811b0f2e049c7ca41819b5236446bf8da31b4e179c0d4946e82373e5c08d901680e30444481818080df01c4037890302220c261468b8684775c0461d40718242049c797406f920622440378111079a01c411d8333079a0e5c18443338c7e3fac0fcc1f90ea90c265698d3a84770444481806f079a06061838d3a828b20bcb68406f920601c4208811100de384465d8111120626c461e8e590c7e21c41db8feb03c62ee4986856d0af20602037c071120610444d883d30c7e04447f5806f1c1e32e461d81650a660512037c903022201c4208863f1fd601bc32781df2ca6240c438889102220f443f989b10bf618fc327830905a208ec0fc96652c0a583c5c396ff261a04bc41195371dd908ee2fd863f0c9e08ecb3296052dfe208c40f924f024e3a9a184c63f038e240c438889102220f443f989b10bf6193c19981f9170e04bc07682e305d2039c16a853d0406012c9ef83088667041c2c3873304762eac385423b87a64acc2af86a501ab2f846178c33047603542e18540847730945f081a90d4501be481863f1fd614cc038841113620f4c088806f1c1e32e461d8165028b078c5db856d025e391406886d880df240c448811100e2104431f8feb07a207043f983b7028a0b3c168806f03f25814b07823b23f60d6c174812f170d08ee29983d302c60d4c13d8b87261a15b40978eed01a227fc6828c650db2343a0fcc579170d01be39696530362188c0d3863f1fd614cc20887f3136217ec1e988710c9e07e4ae085e12b6211c4199960523f60d6ca99823b23b2014422586b9093e119c78787d3108a273c4ec897312ae4bec2dc8c0f03c601bc24b8cac86671fcc2fd92b32ebe5be490a833304f6208c3438eec83f3041c4d883d310e2058c1a986b103f11c4663281e317e507e638884f1139e23844b988570eb60bd406881d519050516481887102220f440d881c10c461fcc4d885fb0c9e0edc0a281f90bc22e1c986856d025e49ec076835b2f0212220fcc53307a6058c5c3930d0ada15e409780d105c60b54917946b03f21ccc3858e350db2381a0a2c1b10382189c31181a70fe626c42fd83d31206044408385870e661c5449d81450e565d7c388472b820e0f4c35887108e2b041c3f989b10bf618fc32787112566157c28586b12ebe178490a833310461a1cb3b97a08e232eac65746b182c64acc2af86a30d4b078c35246a397c230bc619875d264d175645f96fc83f33d347838587167215b42bc86a280e3240c31f81111122193c03881af01be470432e85d50bbe07e41e686b10e220f3469d92c70d391c461e68d3b0e6a161c375d2c7170d07e60388903022236c4bda81d10cae0f44b8f8f7b1ffa0a7c08d81f9006223bc476920f09f20314056911105960b3c855914504b2257a2dfc5bf2a1a37ea374c26f17711ac6c34931324ad01c603889030222224435846db8b2a5d12358c63f1fd617ec1e68d3b036a18fc32785c5245215b43aa92591e120d2c569469d860e2eda2e2c3cd0a3f34ec1838b8680e31a749aa89030222224443883b700e239647088cbb187a56fc117d30d2d26595c0c0ce331c7a04bc723942501a208ba038c3d1053e4d541d4853300e23dec2e2851f2d26595c09780d10d62383c61d8e45030232e436cc1a914460752358d65713d217c431f864f244a060c83e81c102ae057cb3291450e662b6ca2e451f8be218fc3278b39176e060c83e81c11ffa147c5d896652769147e26e92b300062ebc4628073123e0c42038c0712d26595c28f84e189c232bc354d4391961138627094391c3901c69aa861504de078c0388cb884df09bc5a84071a6aa185431f81e30d4a32bca1c8cb12b2201c2352d2b300e332b403881211e5d1a76481863f02221a72351cc3b184a2f8461a8c31186618dc614451f8a3e32e22dfc91d0b7d1a764388c831b2236c46d483e503523fac7bd8127170e15e42b68da52ec2369a30acc2507ca2f822e5d43f24b517160938f7a8b7f53c464b457d8e66242477f857c8b4b0f64415897130fe562c5ce41bb87be2d3a088c5a5261a044431f81bb112222242fd89e91bce2abc7f58dbf245214cc2b68dcb1baa18e439984c708e616fc60f81e5192606bc75781c7029218d49838ddc8b7f0f6c3da45a5822222245cb85a50cda07bc60f45a5822222242c8d53d172d161e7c0811b1ffd15f64ae89092cf50d2e1d08ac8822306ec4488871076e17ec08883cd06964bbc914856d0afa0c146a087b71a7d15f62fd92291056351c6e3940d139e25cca9f8d8b07fe26c41a644f798e61edc63a434b82220f3420988910696) (q (ReplayFast.packedGroup 6 0xae417480b92a6625d42d2c62b0f9e588a273d2b302fa17f431f889500de193c3ac81c70822188c0d981b117b232742d29595138e28ac3fe84e68b4b18fc0e38627256605f40378c9d0b4a142c024846d25fe19ec33e805f0f0a0be22d2c2cf0e8a503c17b43a5858a0f3444884b901ee0c141d244d58fe605c43ac8379008a550225cc66d05890c6e0b6859b02a6178440288a0858b10a418d863f00de0edc18492b52566564416284d509724ad460d44d590e207bc5c984d50b4a277c48484f117150b161628c1c86370c6c214451f862e324218dc3cd0c7e01bc184848b256a198c182831a8a3b071c0b9984687f7478c55a4309835e0c24011931c861306bc98e83fb0026008402d8862852f19244b7422f912230e20a1c78f2541037eba7812d01bd044692197e4819f549c566407183525d82037c903022222446d68903022236bc28f8071261a21c408889031112224431f8feb0a6615b40378361052e0edc155835b020e14743998639019e0f34b298849139e0d3c18486390e66594c42489cf11c208bca1c84e1196205940d493fe819f165431f864f1a760f443aa80cf15fa06d41a581428a3b147c08889031b490d6e6d78da5069236c46d18da70b0e26da1a4ce4d10560d2214bc63f1fd615b4299930d076e4d5414b819b0a3a05241e6835b1a7649646d28da91b46170e31c93db0c6a230c30689d510910aae61e8c3b186230cca1c82aa8a3b18fc7f5856d0a6627a42fd930d076e26c49aa819b034616fc0a481c102b20d6cb2983490a3a32bc6588cad0e16442228ed653069218dc2c981630a3a21244e788e1126a25cc1a781a9272607541c986b1098a03441428aef017e4d4228fd30b00e10d6e72c8e4b1c623914b0d8e3a869f38447038e0d2f9a38221a4ce4d1b861a9471f42ab987a30ec6188c2f186a2894619414383123dd41558f5a80e322244818111112236b4438811112061824038851f2b160edc1e68daf1b625c7c6d284f1139e25cc9af8d7e819f34ec92c8755069101c64818111112236b444480710c12240c31f806f02223fac32e85d52b222e1c481863f1fd619740378361022217141a7811100de0d84481863f1fd619742e280cf10e20444037890306c218fc7f5865d0b8a0d6c2e1814303c61c2a0a1c903112218fc7f583cd00de0d84088861505a2583c1a9814306660ba4b698eed28521c4230ac18902423ce22e1c3cd076e30945f08615186206a4a1289cf11c225cc97d85c303aa03441a9435b879a0d6a2e2c3cd0b8917565c385d5069e1a8c61e8c33087e30c228ec7331b4901c608889031a7618244488871076e496428e8e55176a38e465b88891cae20ac5cf89cf12e624f4038434f869e30ea352c75d1ac613c2304c90300de044444888711112147c6d683cd0bf659fc31f8feb0a664acc1b086a5052e562c6d78db12ca6303c6d38da30c1235fa352cb87079a175406a86a383c6320a2eac3cd06c217169c4835a8a3f240c08888911b5a147648181110a3d0f6e1838b388743192c9c740d5987a185459c8c3d184a20bc06a434f83c632e21a4c1891e710a5e2fe935280df222403740719b1626c441f406f9206224403781111b5901be038828d00dd08ee97e91c080df240c03781110b8901be0378071035e18fc0e388171206044432783d103be08ec14b82d1170e36c41a783492f690d3e1a9838304fe0ba41a74353824e045c0908f28869f5c7c19942978222240c0378071102e0a5cbda817923ca0bbc1a742978222240c0378071102e06bc31f81c70c9e077c11d83d1076e0e0ca3f82970596085c1a98dae869f0d3c5c3435390e20c242e5834f07a61d6c177886323a652a4269965306a6391c28e8e3c86a7215c4ef890909e236921a7c12702423eac3cb8f38852f0b5413f82dd05be5d3a11dd2e926ae0e040ac815326da0ba4101898714b50696906829d0a1619f49b9408d96a22ee45db8b9b171e499c31b85d480e3240c037808d06ee0de40d283cd0c7e3fac2998071102e20142fd81110c9e2e1c98689e90ada04bc068835304760b444c38979069d08ee299837906ee15b409780d106a617ec91488170c7e21c432786a31b62050c14b870b047605941d08203009658a4a2e867d2c4a507a1d0c1c7034e07543c688eb13ce239c4b488572e8220ac4178e1a852f14cc2b680d106a64c3435282ef07421e3c3ae82971f510e867d6826523590d4e6328d051a320d4c5f98d0f02ca1b62046c1a5079a0a7c44889030c7e3fac038806f102e17ec0888b870ada48a41d0960f059e0b44097808d19c65ad44c3408d8b7e104413f8db105da161c7cc9019230a432c046911e8743240c44885fb10e2044403881a5079a2e1c914863f1fd615b44f4930d082201bc40b880d100a0e841c183db19c616fc208812f01a21a8c10180e701da24940e3819d034e058c352870b03aa23ac4f386b11cb21ccc71e46b18d624aa49338d0a8d6337d46f98deb2ec237da352cf9704ca460a351c2d50a830b7c4c343a18bf648a44f4930d0c7e193c1c0947f025e0e841658267042e08646b58541038e4bfc311899c8a830704b8e81610b36127e36b82f287430b540fcc2df04fd069644889030c7e3fac038806f02220f4424f837703f218fc0da81c71fd634ec2a081a4852f30cc0398e28834b5b140da8d3b0c7e) (ReplayFast.packedGroup 6 0x9c44a834b19062254156863f00de0b140bf802710e20c24ac88db11b4a50e46d3434b912a22440138dac859f222415682c503c222440bf80270c7e22540378871076e320c6d283091fd656442998dad0e660c1c69d83cd2ca636c46d388490b0e358a0f0c63703c10b16037817f02e6009c44a86a3170d0ab644a80271b5d05ce31f92b30611009e31f806f10e20edc013889102e64c3416288890bf627a47f592290a6615b415682cf011256f41a5834d0292372c3998dbf0b8637721a6caaf2b2d0d2e98680892b7a27a40368e6d164e3a3c73e8e852b2e18dc22685e70292168c47b96b6859f009c1628889183d0ab64f4930d00da0ab47378b2b18be39fcacb80950292056c69a8e910dce23fa162c173261a2244013863f00de21c41db81e5058a22242fd8feb245214cc09682cf23de324c0a4930d00da47940b181791bce372c2be88db2c6206342f78dbe859f05fc64982cb835e14748f242c583ca05cc9868891004e18fc037806d111217ec1568e6f1fd6336c91485ef0a6615b409681af1cfe071c74391e5029211cc0b181791c0a0d940c688df11b2258c3c791f684334b4410c862700262b0a156c8891d3105ce4448172852f05c4b91875906f247643064287a6ae040c2c4422582da1624981939b124905ce0b980270b2105ce3368027183e0894013c027050e01bc044889113d205cc43883b7055a0b1414b930d29660224ade97b90ada14cc04a806d086a0b3c3db87331b6a2a546e682cb0b850b3e6e18ce71b66370437385e715fd0a5e415930d296656f4bdc856d08361d640a48c8f1bb236ec6ce8dc71ba2164c31b93db03520a5a162d30d29660224ade97b90ada27a403682c5059e367c6ed8dc900e2374a167d30d29660224ade809500da333c527897705970524acb42c59c46335c73d8e831cd63a3441781a90bce11347779062855b01bc0138287012a0f348d2806f050e009cbdc863f036a071c0a483cd261a52cc04495bd0a66224443883b7055a37646dd8d471b8e1ce42e142ad91223792143c2ad11220a1c1db81730596009c31f8feb0ada12ec1a642ad91220a1c1db81730596009c31f8feb0ada12346474287804e224431f8feb0ada0ab41658286855b0b2c013889102e618fc1db83cd1fd615b4167834b058a0794156434b80de06d4013863f11223fac0e380450ada0b2c1e68755261a193c18b92cd02c2028c2cd834b159a09cc21383fa859f22441e681731a920b3c0f28c1c862f193c2ca8afd05a30d2c56642cf860a335a165d30b004d0b166008c030f6e301a156c4f718f10a1e0b9930d10e23074156828684334b4431392db00322b0a0ffc85710b220ac41787eb1bdd05ce0378027033e18fcb958feb025a47940b981af038e011410c8161261a4c2c32785fb2cca05e41e68eaf2b0e05f429e829105aa48bc53887d30a6621c41db82cb08560b140ff8d8a859708641e6802700de067c31f972b1fd604b48f281792b0e4c344388de51b3e30746c68dbd08ee374a162c42b1b8d086644a83d1258e009a0cfd7b9025a4d5a047c82f0725009e162806f09720e9432788950c7e213c2fe80272b220104047815b2cfe61140ca83d108222f9c0cf82cb05a25dbc24f419f858a213c1d284b90c9e01bc44a863f0bfa22440139591008210440478195033e020c0e081df2cfe0f4410c808302b606542d282d5040e0a44492421990065d3449280fb04270a44ada419f80de0b1431f80272b22023c76d84b9074a193c44a884f0bfa01040ad967f308a06541e8841117ce084c401819f05960b4424f42138c125f6a0cfc06f058a18fc0139591011e3b6c0308021008a5ee415c8459074a193c44a884f0bfa056c0e081df2cfe61141e885d310061ff43f887ed133620ec34c862b0d86136c167950a811f0b1425c8891074a193c03788950c7e213c2fe80272b220104b3f8a830836084c0cf805d258210441e881c7036206ccbdc8d270a3e023c10c85a5062d086631f82032ede086497f886d10450c5e18b82d52b96148451c45a5ac0a0b3cb7f88230dfa5424b1b4317862e566a28fc51f0a42148e1858c6088375ee420d8de4842701bc327863f058a17f425c8895109e009cac883a5008210440e38623100a0e04bdc81930bc2148c292821305f101063f981712e461d641bc85d509ae070476d953313e21692013c895112212e416297b90bfa01bc32783b702fa009c2c48085095a12dc2538a7d0b8a01040ca818f03820f44306851f08361484246460d8fe65c8c41185e1124a26ac30f89752b5e0ba4a7a40418b8a0b14bdc806f1122009c2c484ad14fa129c25b80850122122c0be8895109e12e42fe864f0eb22f9c20880412582208c34a92fe8083064c402880d0bc23c7c4f88ec91e363c043e280408b8b0b14bdc806f1122009c2c4809b079a265224fc427134d106e20d8d8a804f0b1425c8891109e0e9495988952f7217f431f806f0c9e0f442738045032a063c0e0815b02a604445f38411004e5a6c0ad819502fa3274492805f05e20be414987850cf61a1c3f886cf2845009e959817d0c9e2f64013829101721714b89850b0e9a127c304c4271e05127e0be864f2df2127a2e2c5d30fe21fb431594d92c4a4eda088c18f032a01140be87f32e4604442e285d52d3600b22eac05f12ea5f6a2e2c04517b2))) (q (ReplayFast.packedGroup 6 0x179419e8c168db30dcc1bf89030872222c6058c19181a2f74416863302d20f840d48a17183e1fac954949513ca304439f86a503aa304c0688af9026615a460a46d79bbe079c64746c392060dfc358c6b10d2a07c40f38b4c8d6330645ee81eb16691aa668381f116c10cf63218605067a17cc9a0925d2bee4802352c6450aea5a02351d59923b11a760f58b94865b265ca0e832c8d371fac38942598d365142122c24504b2426a122cf5f048a3db21e4c37307911a56a218c8c87930fac1e4828f28ce1da49e98837236e506a324c1e7282d1906320837f17d519061bf8b448c2b21fc55345cb82fa03d42e542ad8e9615ec6a782972d1a5ab492e82ac8c1b1c643c2460982e254122eac01f1d8517062e08cdb10f2335a2e5c68114c9171644993bb0e0243922e0c87f10ea33622dfd6bd101e066a2dccc7f191248fc2a1944488a7114c2d145a58a9e51122d0c549294103ce0798e9e89c3200c95d432f9b3e21d46d041d995022e5a0dbd4b11555051e1fb85ca81e705b432a81b7028e076419780f30d0e1f342704591ae0a04ba2c3c12d215915f641789b28acb07c45c24103967a040c57c8b3e830306042da889c8a7b1c04b3c453ba45e527211cc23905c25a8a137c5392865053e083814e837706ec137452f821a25fa290c8791531038e071870e8a3f00c4a9d451d84d214ba28bc3792b5d086e3f6821a89ef176455844f18d0a19021a0c3e3068113ae379939689cf047c56b44e18b36308226dc25526b50dd61ba924289ab091450644bb87f24e9a25cc8732871127e12194288937095477b437b86f63efa24ac10302fa4db214cc83905311236a049619217d11de04c9180802f21c400b44598aaa4914a4a898f0fce17044a9849a88871d2c2bd89f2886b4fe4227898901ea1dec04a920d043e0bd218bc5e7062d10ae3bd946887f7179c1fd43498b020d24b4e441b83ca33121fdc3e5105618dc18b43db8ade57ea18bc1690fd6164c325831725ed0e960fa8bc0872f3e14a83933285430a84853435b8af61ef43df86f30e810d3e0f981e719750d3617787ba8697061483782b71f810d262c0986e86371deca89844e862f05a42c981a90bce11cc4ac860f11ca145cbb34309ad3e3252168c5e51c55089643f8224859f1554373844309290b1656085dd1eb10ab617382d485570634905865a852f15ecbc8428783de315a117c5930c6e25ea112c633192a150c94641ff8e7218e4425419f90fe067a0f0c9d90aae4f5a0cfc633211632520c0c63916fd05ce152912a828717b444e40fd85be03f2088c1ef16a5037e09b95211599035643984f0811b14ec04684ea804f009c48540c38c724ae4277409f9e8e3cea048c4c70a6a1682046c53b10f622045eb406f821a0494834404197ce16fa013c64f076e21c403788950c7e009c06f809f00824c3404697bb2f720254044819f0a66160c2b695bd012236b408880d503c20d242c980c31c7a391c6148e10818703541a4811101861d640a48da50e6613c42e189cf2dee38a206ace5901aa38ea088ccaf197632b46588cb3144a32e2048c1b5079a34ec3aa910d24b216e4168408da61a18fc4388889045e3fac2b682aa8083222404f81ff301e07fcbdc85fd013e009c31f889500de21c432783b7011a22440488589050e01046d880c39b4a36bc6418dad09e2273c4b992671afd0246448808d03fe5ee42fe809f004e18fc44a806f10e2193c1db8091010a564425b84a702fa030c1e882971b6236942df80d52ca636b42788587231103567078e551c9639140388cb8818705f49ab831b26da2bbc5008ae715d62b7c21f8ada811b01bc0ff97b9013e349c29980270c7e225443883b7079a34ec448925901aa159408880c31b4a050c5c78baf011a61cc2e14143879a34ec1838dac818734ec92c8755176e392c7188e3b089a030c80f4111879a1d54974933f14fe0e5c160822481ab009c44a83cd1a76027c44881ff2f7201bc2c4809b2fbd027e9858889112222540a181d10222027cbdc815b292e157c0da84e707a1027e08892b30c7e17ec03789c70286074406f8027112a21c41178173013e4cc406a806123cd04460a181d1004e18fc44a806f03fe5ee42b8855f055a0f4416281c102a604446d88181170d04462af85710bf6193c08842c5912a0ab41e88891028607fcbdc855f03a2139a156c3b710e222540138891028607fc6d683cd1a760b14156869c858b5ee42b884d500dd0ab639a81d1060e02320ffc0df004e22546074173912a037c013822f079a0f6c69d414380de225401380df028619b4641414382e62f8206fc889058a4c34156817f004e18fc44a806f00da21c432783b7059e22447f585fb0a6615b41848a830382599418b83d12ca6037c6d286391b5a1ccc42489cf13b2258c1a7895703fe38cc72385ef02864de20ffc1a90c72594c3998849139e25cc49a81d1025a15b42708857011e1d6c14282f514760b5206fc63f1fd615b40bf8da50c72037c65b86a91975037eb29864f0c7e59949868a831fd604b44f480df1d5e47941e9853d02f20a4416a922f147629c417a87d30eb6211c4e7897303fe36c218bc0270c7e22541e683171a750c2616288950c7e22447f5856d0a660b3c986802710e20edc1ad8dac859f4c2c162c2c5004e2254b2f42c5804e22545c38889059e) (q (ReplayFast.packedGroup 6 0x7946038c030e1e30023a3c78126411d063a08d450e8e03dc599474783d21cda3a0c1e50e6f351438a872b0e82198c31f87370bf61984ac4930b0ada31cc3878c748e831a946a247378c7e47ac63c47158e2a351439b885118111cde6a287150c7e009c0f28f3718f91cae3368c6a8e2b5c946a247138c8204ba388c17106e2462a1f4c3e906e6494a387cd4909721d744db8d428db318ccaeb46d79d5e228a361c0272fa11aa691d89b08d4b18fc0138f368c93192434a41c982b60722351d76b23621e7c8d44695a33a1e4c3cd91ac8c931e3c3cf91a28a9b1e443cc91ac879f0fc41ba43c9ad5e1abca4c413f8e46470a08ec44327a101c608e83cf00e1031e3f9817111d2614ca644071818e5f0c03841138bda527a038c113018e10f448195e310e2222c30281490a9a0f2409f95170c9237840388643039e17d40ab81cb26821904099812f24c25304a2d95f71cc5192609f80c708660b9452b936f05a501c66f18ddf1bae366c6e28c8d1b1201c49338dcf13be03d4378813327b615a46dc454d82261814063843d2bc6192409f854d0c86073c2fa815703964d0430e95170c821a522a6c13f079219242a680c708660f4c21e888b10e2040ca8b86a30bda079c66d8cc71952335c64d854f15191a8e0818c4f185a317c62d8c2318a6153c84f413f8c9204fa2a6c6490226031c21983d32bc6181421e888b10e204fca8b854d0c86073c2fa8157039619049a0861d0d2b04cc09794c11cc61ff43f08e9b3072516a2a6c54d03ce324c6438c8f105617b4319854f13b61fac63f454d983e304c60d854f182e20ac31985e513b61fac605413f82261814af185c127a216fc30e8627027e1dcca2a92050a9a073c4518641297a04bca55806110d1153608995e327a204fc06384330a9a0584097804b2d99192608986052bc65d740a986410c9119c629c826f0eba26e43d146498226031c21995a10c2a04ba320c0f52bf91856302970705220b8c172926124dd17064f786a48b7f11148e5817c8227044c1e780c72a2d16e60f58de08227240c08945a5b09a4f6a089c5a5022636240898c7f03d62e0a06ac0d52c5622722b2c54f2a85044e0898de10b4a0f3c0638aa9022616e42b28c8d018e5d241f38b910c2a4d7c4f2873f1b36045cbb345658b72378c089c5a5022616fc32441138b4a16fc08985b9079e031c66d8beb16b22aa466b85c10ab60f24bba89e51326550c2b28cce8b7f044c2df85a52bbd16fe1e780c7155216942df8113169a20ac3f588750c660f3c063843307a64d7c4f2899317ba28dc51c8c8f0ab65254aa18c8519160aac4b545bf822616e464983f3183d04761e780c71551044e0f3869d079e031c55483c90b7218540f583cf018e2cd45cc811d022617945c78a7d12d659d422289f70555047631983cf0c8a4f440e286270292056c5c785e5172e1fac415935f13b6277c29986f123bd044e5c98633172e41cc5c5409f813e044c08e8fbc8b73031c1e78a5e8b4b0f3c06397c2878f0f1c5a64565879e5f422aeced9104914ee041983e8793031cba4436b878627fc40789fc86c715746ef41678c0616fc1e188212ede259a081c6310c5e370a063c0c702060f3c59440c78206059c1be80c682cf059c08182430d86031eaf183cf06fe224ca3284392e0a164409980450b0219ac29d80c71002398c96642ab82b60dac3514103879e0f241b9837f06fa240c08185652f1a55741b18cf1120616941558bec86c721c4a3183628557337c4818ced0c6617b45b2865b0556262c4b992a919e516963548bf08acb040c481837d06fe4b0c5f6416792060df44a0410382ce557408189031bc20dfc0b3955d0206504460e41038206240c6ef8903061a2e42081c3730206513c1b9837f1815040e0b3978d079e159408185a510fe19c22d2c8530bda18cc0f882ab172e2e2c3f583e30b49040e1bf856506fa0f3c1558c1b07ee5e34ba78103238205dcba7943f079e5dcc50b8a15183e00b41f181c5008a0cca081c103168d15961e4856506fe0f24615830d166d0aae0d7888b285a072a0b3c90306fe059c2dc86410556378472181e70b8119062dc890306fe1904af68cd28c8316e432486408b73240c0b38615055616e230aca9b10e621fc6f145b982ce16e448186151bbe19c60f88b928c2b059c2dc890310fe1a522dcc90306fe306443f861505562ada0b3c90306fe059c1abcc1d067b32440f38de082cf240c1bf81670dae306a155d5e306fe0f3c588837d06e6194c3f7888b08721644b8294cd0cd60d5c099416792060dcc36c86710d860df4af183cf079216e4b8281330a661644022806d0db20524481836102ce0aac1fc8d9b1bc64aa44f088dd031a17a42f78dd7067a36e2155c6330bda0aaa2dcc6d90d86578c1bf83cf12060df41b983c90872222c40288190b7219c663f81e71b1116e60a4836102ce16e46cd8de3191a4aa44f089e511ba1cfcbb380d1025e01b4022866b031a0cf42f48dd68b73181431985ed03ce19c44168c930fd648fc2dc89db01ea5b22338c1e702ce2c4451f8cab0e1e1a946518af9194a19c4a0392be8e1f05241b0866b194204bc03986e70aaa237cb7846d986fe0dcc60586c306fa578c1e783c90c0a1b64b8281330a66164402283d312060dfc1fc8c190c6630344168c1f17ba1faca4a95d11822) (ReplayFast.packedGroup 6 0x6c918837f0c0605f4328868f0336068c4b3928f1046224c8df854585ae0f2c41d929685b319b416c4503804e4cf216bd0bf01ed0a9e15382d701ed11760be85610ef64c7a212c425002d10ae00d802b0d2e12549ab42d993f62a2c0f48a388163074c05842c38c4e18642b8850481f30b6415480f781f203dc32b8d4b0586612c5fc81f130b22dc2161c0f91a960b0c69d8a6314c24cea1f7c3772da50fb60e79800872f06bca10817d307503e61cb80f70e8203e21cbc0f701f2079c16187371a7503e65fc82c31a7603e46a180f72c3a0e5c0f58c6a872f0b0c69d80f91a8651c494183971a9a2dc41618d3b01f2350c0ad8a7d14e6427466e921314c20fa60ad8a7d088a56542fb8643270a59acc00967523de073c218842d102256da1cbc0f91a860b0c69d961d18d50b0e5c080f681f303e469d80f703e62fe439580f91a7607b407b40f9872e34f41f480f91d6e1c5416143e997f2198c161c0f9249a31aa07cca7301f20f2c69b87eb0586262c4b983ed07d23524933935f264a0f4c3ad842b08ba1d741f7955d18f11176aae8c74885703d4b2243e98586262c4b98d3714e60fa421582c3131625cc69b80f9079603dc5398b4b1a924d7c1e981f12aea2f6a215cd4901f248d4161898b12e634dc3f583cb14e64c943ad842b28d2300c3ae8b29180d10ae69b87eb14e60b0c4c58973264a03e41e5875b01ee51a40f88b7b16521d745be43ed81f20e5c07b83ed16ee07ac638923503e22ffa1f6c2c3131625cc69b839714e6557463883e9a4ce3522161c0f9072e03dc32b8a732a860fa40f381f12d560fb46388b77058635ba1f6c0f714e60fa40f881e72a8617941f68b4b16f2153cb018b7d08562dea1f6ca7301ee0fa40f3954301f217941f6845d290a150c63982c31ac9117607b8a7318f235a4161855087db34dc07b83e903ce03e41e585e508ba0fb49a194b488bb03dc5398c732c065b9463a43e994e603dcaa180f9072e0fa422e85030a8a1552281ca7301ee550c2f294850a86140cb558d588a070f2c0da859d27a22de42818d648aab0f2c07b85e50b3a29cc6af8b7d2d56140c6b48551ac0635c22a2c45d01f214461e5985a8a075d74aa6445d872e03e453980f72a860fa42f28b3317fe5aac600854f2c06301cb728c0287d306d407b81eb0ab615442a283e9246a284c5088bff1802300c22e8c0687d306d463a8a3318e228d463c845d18e504d62ff858111261c0429e87bf0e3260da07cc0f907d234dc09a8d470fd60e5c07b85e50c5e16742c9864714e634e495483e313ca511421b8c6b296a144469e4135872e03dc2f2862f14e604d432d898b12e64aa46ab8d530b02140a09ac39701ee18bc2c9864714e614cc09a8d5f1aae35c4954847d13be03fca268c7881ff20bc3f580fe826b14cc1cb859d1a92140c09a8c6b296a1444a268d5a8a23502c3828099220e4b549ac413594e64aa44f2873f13be20ac29987eb01ee179431785930cae191c0b481e703524e44bb3897b08e20344262968d026a0eb46b780971805140e07b8d531aaa513463781e7287a2ff207cc0f701f22dd40f58c6f301607c45fe40f981ee18bc2f28d370fd629cc1f1944507d203e42a28b70886f1cfc0b481a903aa144445340f981f22dc207fc169035259a41d640f981ee07ac0f880f918ea19b460140f981ee18bc2f287eb14e60f8ca22855103e207ac1cb85030c8a10dc2b391d114ee29e463c8c0701fe03e43009788886f31c45348a67086e2ffa281ca6b14da31cc6008437a67e05b49cd870e87d334dc1cb80f70bca18bc53987eb07d2354c6a4882b086e2dd4aae8c6f07ce079c4ed8bfd0a664b9221bc82b07d203dc2f2862f14e6156c0f5865b18de262c0d78973284229046aa43e98fd60e5c07b85e50c5e29cc1f194450ab6153c2a18b711a7e35044a18d3c872f03dc3178a73072e49144c5897307d210dc69c92a91a6d10de21b80f70c5e29cc1cb9245131625cc4b187870916195c0da83cb1a920fac9a18cdd0aaa499c5188749246a5084052858d1806140c5bd455581ee0fa421b8b730aaa07ac6364555872e03dc1f483eb036a5d3ca1080d10a4235421f4c3e9249a15546354749861a2d2a2aac39701ee18bc53984370aaa122c2f2874903d6079cae88b330fce0fc4301837f079e5f923a4d53101ed10de07b862f072e352421b837324aa49344158a73248a2634484898b12e6545c1db88490e5a34e46359475285e2af46a044379a9203dc3178a73072e49144c589732aba34dc9338c6a872f03dc21b83970e8307c45b8455791260df4bfa43979a8e0e5c21b8741035e3d9c44980f70bca18bc5398b3317f6155c32d898b12e64aa4c208bfc8e8354e407b4437886e1cdeaae8c6a886f0e5c3318bf8872f0dfc6a387371a9220ac21b848b01ee1794317859d0b26195c53989b5107a0e5c19a83e70fd64e4421a89db08e629bc10c8d6e872f29cc4498603160e523c9d69079072e337239bc4370e2b610c07b4437886e19b4245859d01ee29cc5a58a33146a086463985490a361f4c44997ec843319142bd96971f4a01f44928218886f03dc2f2862f14e6155c32d898b12e6602c5848c6d0fd64aa463783cb11260dfc21b8d4907a61b62387c92511ad198e0f380f79a8a5f5438a87371a8a17ecbdf874126164bbc331856d01ee)))) (q (q (ReplayFast.packedGroup 6 0x1c407b8027216215a41be83011dc515a6858843121bd159e15b95b28ac301c456680f68aab01c407b9075057e56ca2a8cacb1d65151677598152c0115061be96fa89774ce42834451a41a0b8cbb181da8583006c7578ead2b9906de0db82c11511111616a80f685830b04222845088bb5ff407b445982f22b02228c1ed146d1116160866d03e62852215c8352975105631f802728d90b0654f8027040e080c302940901ed06de34881b70d0601c4215807101ee081c16041b7836e01c422280f6836f2aac20a8027153e06dc224c87f088f58cc05e4445840e080c150442b91261d42154c07101ee1a4410382030d060aa43328750882b01c407b82070406502207fd6dd06c6378205ec0ff191e02f43528dde81ff006c20a8de7017a377c0138aa5085636b431f80ff18365ee49d0887103d22e4c8f883ed0ada36ec6ec8de51ba2179c2c984732722362c354875881ff03fc215c0bd1206377a20ac0bd2e4a377a07fc1e51b5902f605e8dad01fe10521f4d5c901ed03fe05e8dad0cda07b464740bd803603fc05e8aa526765b7207fc85327c2557464740bd803619b464780bd1bce2a9499d40bd83da36b400d842b1b3a0f9403880f7154a37940f38c1b10a6180c1bf95a7084633bcb9f83e91bb2164c2f280ff1b161fcc9c487591d6e5e141f886092e2605244928dbb03862c54b1180bd26ea270c2858dc681ff18cc2158d9d07ca191c93387eb2722277c4f2944508e214cc21b80ff1ba110ae9f0842b1b5a0f2c1bf84508857104c0f68dac8847006c1c080950c064dac29d96df025d10560f98c1a87bf07cc5ee43dd8036081c9e143cda91a0a9a12ecf6b21d6097484c4335803601f419a43718036180cad3819b066b3d140e342fb8fd605a441781a911c224a449a89732ece5d2c1c9885b01a2089c17d42d980362aac0158daf0cda324416c8de503da378401394b32f724e84bdd930d0ada0fb46e488711bd236f46e98ddb07be1d749a3981d30e6363218bc01b004e140c0e2815923b10b660158daf0cda3244b5c81ed1bc105f61e680f6819f59b407b402b86fe00a600d80292f0a363455583ed0cda3244219843d107a0f4c1fc88711b3e37a401588951bc100ae95489e513c2277c3f5882f02d2376c2c9864d2b3e17944ed89590a6610dc23880ff1ba500a600d866d004e0f2c6f08c911556367c01480230056376cacf85e5019e363475b817106e20fc46de843b10e2180c99d9559291e26c43048de91bca01b44d5882f07ca1162067c01b004e37840148aab004600acacf8ddb079619b46488071019e054c0ac945d025e04cc0ca8197012e14cc6de84bb1b3e0f8419a85e51bd220bc3f589db062e5b7421a8dd2819f19b464883cb1b3e0f8419a80271bc200a455580230056567c6ed8071019e0fe42168de9270220bc3f58dbd062e52546e984351bc9033e00d866d19220f2c6cf83e1004e37840148aab004600acacf837f26764e04bc78de91b7a15f46f2402b803633c41e58d9f155619b4648807101ee4a0caca85f70c86056cb9e98011b1a41944e383e1085a20440978541162900a65ca866d1922009c2dc40238036427404a815302b25b8200dc2d91516033c2aa817d0ca2006c224802b0d2e111cac985cb0c8214c42e6875b0a66008c0bf956108562a8c2aa80291432151443e81ed0b3a28f42f587eb07ba268a014c0cf0b7e15547cd8b048047008c0148697019e172c2aa82d90aa23a541db85610832105455181f3143628bc06a8a2c882b033c2df85550acd00a601183cd01ee0c142b040238046033c2a885bf30d5008e067844508ba05f4224802903da07cc01185692ad247d45074029819e11142df85550aa22c6458287331639008e067844508ba16fc0f681f30b3a008c2b08a210e6628b2011c0cf082a07140a482db0b7e006c0158029004656f421191012bb6291c9ba8a488b3b033c0be8a452f36287a22ec2d9019e16fc2a88ae915ba1ccc576444588ba033c0e2814905b215540be8449084e2b942228ad90ad255a48fa8bac888b155406785bf05b22b7450c86890d2e1a4c340868f0aa22ba4aa88ae5248a4dd44c68ae11212111222ec0cf082a071416d801b00561a5c340962904e61c4a213c421084e44ea222c44515d9105616c80cf0b7e15542a8817d003611240158697088e11742e586410a6229ec44c8e9505ca45ec8359431231a10540e98a4288bb03dc00d868108b9159e9e58b048ac30b642aa855115d2475458c442385b215542a8868f0d261a5c34486812aa2005c2118ae88aab27a40674551819e111c4c4817c8a8b07b452941df8bd6520a067c54503be033c16c8a1d13d61a940fa8a288a8b077c06782d9231e28720efc5450c7e5ca42a2863f004e05f43288551035e51b40ef455185b257140f781e513d911160be8651088a112473187d3108620a44168ac5036a2a122a2c2d9019e15145038a028a8b0b640f78ab885b301c400d802b00521a0401182d90a8a549c1e5923105ad151603880f700361a049188acc88bb48c415442d980e21a3c340875708ba1d42067c68105b201c400d9231088a29f41bf860302fa1944347869300461f945868551019e15749478be9237e1514aac40cf80e203dc00d868f005600a4340802311261d4416b83cb019d15463408693088a29f43f28b0d00e2) (q (ReplayFast.packedGroup 6 0x1c41e580230c8a03fc07b80271dd615140e381a7035e02f46f08c8d1832366c6eb8de30c6e078c0b285ad07ca2e444e793fd25090bc60c280711386008c38f931111161c7c03886450796586441d85c91046174c2eb8f72830b006c07f80711386008c07b81b7030a4c44b7f85f50e321c6c38f84f105410b2676f82b71d810616038818501fe03dc150871f237e0f0a0c2c0ff00e2008c3919601128e3bac017804700e203dc26e8185225a41ec7a482c922450616152903120423f240c282c88477006c11d4185a00206147e442c992920d4207fc07110e22f0c0c580fe8437444c17940cd80e203dca04842d2a8a10bc56682a1004e0b24066821b026e1ec424f83588437006c03880f7159a502416480cd085a55142178bc3054206dc178857b2d1a1714177805b06b64b6c10d92d104320aca178c01b00da01c407b9409036e009c56687570e3a1c6422782f52a160344073812d0b8a609c1788e6306b2161c32c8db91bae37149528dce85e3006c34681b72dfe57340b940cd85d204bcb4680cd2a0d0b2600d807101ee5024217842d159a2f0c0db8703273e15049d7827d0132516c174968d29861d5c0b9868d0e3a5bfc05f95cc846315ec3df420b9d720adc76741dd877a30720c5c01b2d5e1d4434887192aed061e248849a82e71a34513414380e2568416f837a80eb050c12180710e46466c07b841302420a9401e912b05c60b9403a906b23660b748d7878f0c5a442a0a1c07101ee19a40b9902c8047008c058c57d01fe21c46bb402380e203dc05e9475005613d401383b700461f4c936940528060df4023830703363d3459a8c19183a304c097884501ea03444e789d9182a258c4c992ed0b6e5212011c4f5005602f40c38431016207740a180232ede04bc10581368047050c03880f7054a0c0421894750e4645348cb91270316008a105c07100561c8c013922b01ea4be42c241dd830e10c403894750e46407c81590272ede5c0c7e38f4d0336167c4958c16816302f403880f7060e0c0427a802b030e10bc21894750e46009c370879f0f1e07741059017204640a47fb82311f7602c47f49237025e54d2058c6c7016108c61189434841701c407b84f5005602f40c3843128ea07743c7879f0dc210bc3918027054a050c8929129041608c6293812d23ba1612105c12f246e0bc20eec0bd0f1e1b8403884f50056061c21894750416009c0ee814306ea45248a782e7025e4a6c8239237013208c487441dd850a10bc03880f728ea009c1db901720520b2439282e7122a244c1cf8fbb03ba25844eb81d3191a321c648947706d90dd605e878f0f3e01c407b830109ea00ac0c394750e46009c0a18023031646448cc82e7025e4a6c82e9237013208c4881402399ce009c6e2842f036e03f401182ab990e079c609418b828601c407b842f28ea009c27484df031637841e580fd1b3632342df85ad1e3a58fa0c5c42f00e203dc0db83b7079603f433480230b96062c0f38c1d192a22744e785b52725050e03880f7060e009c5c883cb0556050a118c5850a1e14ba0c3c07101ee51d481682a506ea44aa03ac6b52ede444cb8192311f5e442c844973b00ae061c8998075046222ca1bac07101ee0c041ba8a5d235e1ad4bb791132e0648ac9188faf221642241be973b0306454421d819b22660fc4770437580e21c9417282e7073e10ec0ee837d2536428a1b6c607109105469ec8c1c805700ac07f88710b3a35da015c5690b3a02f427a802a807f432415b8fd4805701c407b8acd050a436c2178027076e0f2c07e802b1b8a37846cd8c8d0c7206a441685ad1116273c6f18935174100ae1e3807101ee2b3486d842f01fa0f2c0db83b7005632046438c91290e227464285e52cd6322a015c07101ee51dc1e383cb159a0a141db81eb055600ac01f8d95035220b464a89cf13b224d44c98393248a0f846d98eb71b0500fe1e3807101ee0f2c0f582ab00560dd456683b7007e054412b85b882a305240ac815b02a636649ba8d93012e475c1ee812e807f006c0bf807101ee2b3414281b7082606a44168c95290e22740c089cf0bc6179449a95a707260f841b6893311a200fc2b3815b124a3734aa58db6807f00fc0a842ab803606dc1db8b9517162e14a43889d171217945c7864302b60aac0e343c780e203dc56690db085e03f40138477060e0f1c5c840fd879601c40d7974f0dc611440e180fc8b9b009c5c28c0d03e2366a0c5c3b7190e32445ee818b113911de1ba83cb00e203dc86d842f056e3f5423b85cb804e17321bac3cb00e203dc86d842f28ea009c7ee812106020dd40a185cb0b9b30346cd81e7286232022e5c07101ee0f2ca3a8fdd0242436c217830106ea050c86484778b7e11dc60e81e7286232422dfc42f004e50c464683e51116378a23bc30128ee32544ec8993248a11dc6d98ce7182602640c490e688ef153c0898bed08ee30420a1c027076e43645c88b8b170a050c59a4375a1920f2c33685bf16ba2e145a6837507c22e0a2dfc66d036e16e40ac81530c82008c81e81d318c116e603880f700560f2c0139381213a33946768ce7290e33822b4c59d017a13d42b440ff804e03fa2b4c07101ee51d42b482b71ffd167603880f709ea10c486d857d86fa01c407b80bd004e15f41808cec8afb0df403880f7017a21fc1808cf08ad3) (ReplayFast.packedGroup 6 0x1d0c07b43d18e9603da169c29f0ead0a7614f829c852b1d3407b428f85a603da11fc29f07a106b614780f683570a5407b414b9c2e4d0407b407b898e17a42c98639077620ac325953f0cea08fc4ef87d70faa11e423d86f1121201ec5cf81ab035a1cbc33c814b08a51556192921a85ab0e0c097827305a9031e0b896e706f21d6493c80c68aa3066c0e281b7004603fc32281c70c4e52e40c245419faa0afc01f452f8c0614ba1e7c02300e219141bf80ff1116225401485610a8248344d88711079e142c28484ad2ba9150683f81eb173114beb6285010e46197c37f96ea8a2306dc10c4257853e095a220d2630881143e00b917a83bb0774606435d8fe605d41ae40ebac0e378c6c483631bbe375c6cd92a90e6a18dca3d401b803603aa1f6c01b07d913d600d86d689e3006c9c544e9803659620a3c01b028d137e00d968681e7006c079434980360d2211cc01b0471135e00d886489ab006ca4444c38036218a24dc01b2aed122600d965488ef006ca6c445180364812227c01b28b110d600d9806879b006cc0043c980365c821e3c01b151d0e7e00d9290871b006c99d437b80365ef20dec01b03790dd600d92ac86b3006cb76435180365a3a0aec01b02b90d2e00d92728673006c9c243378036516a19ac01b26a10c9600d95cc82eb006c0ba40b5803602d2184c01b11450bc600d84c285b7006c91c42d980364d92154c01b25cd0a6e00d926e8433006c492420b8036226a0e1c01b24bd068e00d91fc830b006c8ec414380361a62016c01b005902e603881b71dd652345e5837d01fd010e0e296270e1900ae37885a480530dfc00d80710536054c0ac81b7005200ac8ec93d100861d5403881a301ed00a6014802b8c06569a014c01b0536009c0db936502b6082c015807101ee24940148023287a061426b80b92b42050a0c2c01b053606dc0148023124a07040ac8153030a190409980bf0f661ec44de83c2830b0a6c0db8159030a006c14d81b70052008ca1e802726ca05640ad8153041600ac03880f72d8a2b341ee81330ade050e16c8ced19c231846758ce519d2339c04894868053006c14d81b7124a056c2698029287a0862014c29b0386009c0ad820b005601c407b80ff157a31ec285922d159a050c0148ced19c233ac05e8ce90bca089214dc01b033601f4832829b004e0aa497f429b8036066c03e92c120ca4274015807101ee06dcb9f9273038a008c4498b092f1e5d4c0669545137a0d6486d420b87960a6c0e24043886610f4038820b2c0246f4b9f82a70086568214dc3cb087a054cbae96ab00e203dc44986030eaa569c0d1d0bf054e5cfc1ee95a0830b006c9b48153012a5b820a6c071065100ae1bf824300e25cfc0154043816e5e9a015c02b00e203dc85f807100861d54b57802b0866090c1f886032b4e09044fe91bf07921abc52887090d221c7c0d182f515260532015c01b053610bc0db824300e241e4021802b01ee5aac9c28645030a2b3490682e30a1604bca5382dd13f90a6e00d81b7048601c483c8043005603dc07f82db13fa5aac9c28645159a483416f850b18f604bc03e808924e611b40c7829b22825f2216dc04301fe06dc121807120f200ac00d807101ee5aac9c28645159a48342858c7b2f4205641b840439612010a14dc67b0cfa0a6a16bc01b0fea19ec33e87792bce0a6e14e801d0481095e33483cc843701c416b414d82d61902021c8932ae2144400d824306fe224c0b386032b4e4eb412089fd0e021bec76581b730b601c407b8f7f086a033424482e3025e04cc04486d10f62476402184d504ae0adc7f2404380e248341bf817f01ee282c2a88fcf0436556402195bb0aaa4a3c0a6813b128a233c3e1893f064a0ce47e582bf212d086e00d8603124a492ca55829b240a186a105c42f00e203dca0490bf0e3e1ecc96497a683ef0b6c16b41db89161c220bdc7611c5a390429f8e4e81ff0f2c03880ff237e1c7c38e871b030a10bc4e1802301ee1914c14817b1dd6070455a8b151fda076c19b81f7071a082c002986883ef009c6cd8c811afa079c28b8c0c82f701c44e1818500461914c1480ff237e1c7c38d8a51085e06dc01381c7035e05ec0fb8d9b1902079c0f58c0d06e22e120fbc07101ee2ad458a8fed066e071c0d781b7071a0bcc17b806504360d2c0fb421b8036071c0cd83352d164b6a0fbcbdd18160f943fd8c1e82f7294410d411383ce303207fc01b06f61654178807101ee044c55a8185085e2c544e180230c8a0f2cc148fed066e06dc07f93111016222c38d871d06125f242ec817b158a492c0fb91d88613006c0db8d7d1b1e0f94c1d8c7e81ff02f41bd82f100e203dc0898ab5030a10bc58a89c3004619141e598291fda0cdc1a880ff0b560dd46c68d7d1b0218cc184437b85e201c407b8113156a06142178b151386008c32283cb30523fb419b83512dfe02f41ba807101ee36346be8d870bca222c0cf8d8f17060f94a188c7e86eb58344e441518c06208a089c35100e206140118645079603fc39186bb1dd61514ab28751038e1c740d785050a6601c407b872d017a567c445815106ea27644c981132a86305a1bac3b72dfa32546d0435180e2008c1ba87231dd655941a8437580e20614178842f01ee2c541b6c88b06b70f2c0138d9b1bc60f941f18c8d249a36221a8c1851116))) (q (ReplayFast.packedGroup 6 0x5bf439a98310d3202f21cfc1f318390c1633682d583e6307a0f0c4070fde4cb4443830483430f2c3368da903e6305a0b8c3ff02bb06dc0138c8d03c20e7c06f83c702e2068411f81b50fe6180c1bc95f302ba1f4caca8c8b07be2d34b7395a724f226c43ac8c850112052410c937505a905760f083c702e21fcc06f81a1047e0de4af981b5073e009c646977d06f2180c0b881b702ba5b9cad3927913621d646458c850112086428d82d5990e0b5415c96ee8343037c013977d078e07841bc86030fe613ac649817101be0e7c6488027191a06dc1db815d24f226c43ac8c8b190a5c4c0a485e503424dd43e98c87299250dc44c44eb992205f4640882d03c20f1c0b8839f004e323431981b7076e0f7c5a6815d1916179427580bd113a321c284898d131e24244a9945710921f4c396860306f226c455e89c924f201b464486e125623212275caad03c10f7e06f8c83004e56921e3c0df1906009c1ef8c8c81bf324406f80270d6232440f08027191a0f2c6408071250600a46458b4d0bca067c58480bc873f32440f08027191a220c43a8c8329de324a0f0c027191a07845ee839f03e6320a1cfcc9103c2009c06f86b083c3009c64681e1073e324443f8875017a58cc649439f804e32346418883192107860138c8d076e0e7c0148c91169a18cc1e58c810aca324c1e384eb2b2a5a143e98c8528ae17ac0f044eb8aca324c275839f1922009c6468029169a0f2c6408c8b0bca067c2234565873e0f2c64084eb192231fc3f5923f25f6277c4f28909132657642b28c86873f31fc0138c8d036e320cbbe839f067259aca4b8c87078e32140da8631192617ac2a48c8112622a321cfcc8309d60e7c182c30501790e7e0138c8d191618bc6418c7f076e0e7c3e985a1192619d464845a1878e15ecb568c6119060bf4275439f990606dc2ec8c910b42324c3f78603110e4cb41ca839e8b4313ac63f953f1056277c484940d0b42321a2ecc23f09d731fc0138c8d076e01c4641817d19223204319888303e62f742758c870b42324c284898d1212515c3e995952b46176405e86050af650f4443922d0d1117660db830b08463182284c02700e206dc2848c8b06725df2284c071190619140138c8d1922220c0db95430a66568c2ec89f3259614249688c8909a6054c2a1829b2d2e02f22ecc0711906009cad18c8d1922220c31983d1269202f49228c848acb19144168027191a18cc1db86f11212515c42487d30e5a56542b28c8a8b4319140138c8d110618cc1db953f0cea277c4f287d30de224244c995952dfa322c39685658bca550c29989f30a0e5b640e344eb80e2320c6488027191a31fc0f98bdd09ba15941e3898b2ada324a1e3c027191a321c31881b7076e17640388c8302fa3244640888303e62f742b2898d1212515ca1287d3017a1fbc4438603103a0f1cba9877709d515960138c8d00e2320c6488883036e168464286492cd650f464585650179192601380712ef9176632485d9017a0c1464145d98bb25c2a324d6330045037e0138c8d00521a54649887517ba17b431983b700e20f2c640864918fe4aa43f5923f13be1b6448485332dfa325439680bd1126037c3e04649879632040138c8d00522f742f6807106e6523c3244695804e32340148bdd0bda01c41e58c812c663bec05e82251911192605e802301fe089455e8c8889b7079c60744d99b56111660781e719050e66392829c83731aec11940e581ca06e2160c4770a1506fe35d81be856719243cb869484db114443441b983725bba0ebc6b50f7504fe36f814281ef167428340bf8d3e124426d401b836e006c0d794970c861a64757935d0caa071c16085cf0bbe05e40eb86d101ee2b141cc80bf072e08fa05fc1b70036190c0d781c70582075c757832526ba1a64a4b85cf0bbe05e436880f7052202fa07bc581036e0c94321872909b204fc038812f056609b407b844504ee28ec41287ad05e909b63d487b30f620bd41368824827f1aa409f8acc8da306dc00d8643035e071c16081d702651aa6b5982d28d3303c4b4643b5804e60b46f0434d8af604dcb468507115a529c3dd834d05ce0ed411f844524ba5b5c916452f879601c405c863705410b5619c864502e226c41bc875924f201f47d2821881bf4aac06f40f785aa03da14fc29f0a5d0b5e14f82d6837f0a7c0df418b853e062a021c29f0085151614f8544826b0a7c09a4213842603da08ec11d01ed123614f848c8c2b185407b413f853e04fa156c2ad01ed16462c880f680e301c407b431b853e0c6a221c44301ed037e14f80de852f0a5c07b4697853e1b6a0d2c29f03490ca614f832889db0a7c2764693853e270a347c29f15f91a2675e80f688ef11dc07b4681853e443233cd45501ed19a6a3280f68ccb0a7c94d4663853e48ca32fc29f2479196e14f89f48cb30a7c8df4637853e586230dc29f0cd1182614f96c48c0f0a7c91546059a9e03da2fbc29f1e9517a614f926c8bb30a7cbd545d7abd203da2e5d6bb01ed172614f94028b8b1dcc07b45bf853e589a2dccdf101ed16d614f95c28b5b0a7ca9045aba9f603da2d2d4f901ed167614f948c8b0f0a7ca024501853e14022bec29f242515a614f920c8acf1d1407b4217842e03da23dc29f24610b3616680f685270a4c07b4291852203da23cc29f24d1088614f822088a7) (q (ReplayFast.packedGroup 6 0x17942c9882f03520744013977d07b6369cba38147b01a36ba063c62f0bca164c1f2882f0352191c7b7887903d6153c28c898b03ce2e1ca228da712fa303c3f584c51afe564c3ac8ab31b4502ce16a8015016636ba05dc8790a865bdc3d340b38c8a0b5400a811303a206dc013823f088a5df405980bd01730f44b4696970886488c02d8219038d02ce08981d1004e005406f862f05aa00946d8980d2efa111432285e50b260f9441786470f0e02ec0a388990896031c2d18d7f029205a449e87eb27224b444f286d908e2189c21b8533075a369a012c0150226074406f82d5004e0edc0128871110e02f46d78633017236a42c985e5113a369432281e7181e5df405d81470896168c05995e4828f0b541db85e5113a36943228593105a18cc8e58da70a86550c4c5898d272624242629367109102ee416863305aa0edc4b786f111864e4c4c689d5098a49144248da30e5a31ea059c7d50fae0b541db85e5113a36943228593105a18cc4388a87035206dc0a4859f0eb20dc4968936b1afe205c0d881b319c60f8414d89552d32368c922898b131e238449a939312a65d9c1c9871701660b3a05cc2d509b618cc16a81b7076e56543e9945713b2264c922966b1b4500963f7801505aa06dc01280b9181e36bc43f80bd017636a43f1864302b656543f0876b2b72552205dc015004a0b546d7887f017a08fc05c8c0f01be044c0e881b7004e5df4156943d1b4a368c0488da70eee0deca3c40b983ce044a012c025017a005408980df05aa36bc11f84db017256ec84387ef03520b541db95bb10ce0bbc3c18da703d606045c38da5025e4b44044807d2dc502e616a81b7076e07040a9815902b636a42f281eb113a2e1c6d2864109120a44b774025802a044c16a81b70ef25c2c1bd883103ce303c3dc83c92dfe056cadd4015804a58cc00a4025802a009444980710226037ca4780b90176051c0ec837d0e0610ec32f87b905d655aa0ecc0710c3617a43039121085a0f0a0a3c0bb002a009444990db00e102ee06f8113002a523c05c8025112601c439680bb0b3a051c0ec81e1044b433415b901a83c310b416e8f8483b3224c15080708177224c038837d273e02ec5e1843b095215142df865f02e655ac2fb82e92d1a4faa0a3c3b719e633c468495ef0c6651ea05dc89300e20df4381827d08760b7415040b987c20f946c74025802a044c0f581e72c6607640148c1d10ea307a00ac113017a0054012887f0d39009600a811327d6009400a80230c8a01c4013837f01fe02e414f90da804b0054011864500e2044c013842f086203fc01280b9053e15040ac83ce817355640b78550804b00549f58112802b008c32280bd00e2044c06f8029028e089400a843101fe2af40f080710a82079cb0b401580e2051cb6e8023005206dc1978693017214bc16482a1003a005401280bb09a61c9c1a58ac502c10cbe11281472dba00a403881130876436c1be8373152e079c8908c1f07ce302a112c071028e5b7401180290c8a02f408980df085a10bc07f8abd21b60786254850b098a079c60e8c1f182a18ccabe4147804600a403880df0226222ca77814707f2194c32280bd210e18a4b5081e7183a302c60a873507c208948c685e30d2e06820a3c029017a044c43f941882270574089955d047e07840a342c58eda219a0a3c2d500e205743368c0f0bda36bc0898eaf035e037c0db83b7017a21fc44e81471b4a4a4c1e3832483c301c416a815d1b5e029c162980d028d044e0ae82d503c205741f1866d02260cbc0f8844917290cbe2248c1c822707649f481f110ea307206fc2d51b22037c089815d2aba1732089c11301bf0b546c883ff065e47fc014839701bd0ffe16a8d9107c60e860f383a118190f8e0ae8171028d0e86014839783d62e1216dcd9f10fe111c19742d5872e0b540e8814711060e7a16ac2d5036e103c16d42d58cda0e8443e82d4874307440a386430742104c1cf823f0cda06bc0db8027076e07cc60f8c0d07b25dec757801b017a071c06a832518260f1e14880e4873f19b41cf43a18cda0e7c9d5866d05aa18cc0be81f307fe0f1a1cbc1ed02b90b160db8397003607863368c0f033f07cc25d4171836e0e5a0a3c15d02e219b40d081e1028e303c6068071183a557459a819f017a155c17f8bec828f051caae814703c219b40d08da91b2218bc162869926ba36946d396030a6e131c4c5898d12c624241d08db1258a0f8c8f280d106d213342ff8da287c736441db85cf2dea1f4c1f143a192e64aa427542c58c5e164c6c880bd30b236c422c8da5058a369c290957d0a2a0e84275d58b1afd11664179485131625cc13792a91b4e11646bf43e3a8ae36ba0a3c1e1097619b40d081470b9a01c40d781f1172e2e54a1080a7171a089405e414783c20f8c6cc8da9249a567c0a38d8687c707841f1944f249a12ee0f88b8687c718bc33685cd028f1fac0f0866d034206bc0db83b707c64aa4a2281f113be14cc5c3890900e22e54b7e95d90e5a2e2c32284bb028d07860f981e10cda068460b8c0b181a18bc27580f130b2307c41796c91eed13ae20980272ef50786209866d004e4b4c0f9977a834317942f68c1682e305740b8817d034207841efc3cb0cda1bac0f88c0e83c319b40f08305073e18bc0f983c78cda104c01383b7181654fcbbd89df1212) (ReplayFast.packedGroup 6 0x62e1258f6483030a9c2df940881ef51b47d2848d0afa03da0bec63b261105c602d83dc82d3473c2ea87f882274374089800e82cf07946304163816e081c1ee81750655057631b82cc82b70af481141358d76075a08cc05706465b0203bc1fd120e260c48288b90d8e015c34f84910dda0c1c03b4113a1ba046207fc535232903f645a84f90a3d03ae07587930f3646ca075d1a70f1a46a2072c38102a1028e24580a281bf43442488f5c81b3068c43740d7848627f44c38195070503363018160818f18442f040c3a9fa46d205cc54b1c5902ce0ac82192fb610d2058cf270f1e3c8a047c4ff13a501d60e1938c804b30bc59d81f51889008e5f281f31999006e0db8422802b005401380251832006c0118dab036e568c03a8027002a008c6d5801b011e568c0128c19047e06dc05880bd0166371432280b88167009c00a80231b56006c646808f1b360f5c0d495a3004a306405880bd287a36e40db83db1b9e11cc6f0882d0c9a18e42638535074601b404483cd1bae08bc2f3844d12a2125a058c027002a008c1858daa811f009c00a80231b5605f40128c19003606dcad182fd00eb108c676403fac9a36aa012c015004e006c64680232c8d006e0138015004636ac3368c19168203c40128027002a008c6d5801b2c9a02f200dc015004e4d746e7801b1bae1a646e2803f23ca177c01288710cda3064099812f0b020b2c6dc8617058900fe00a8023076a00960138015036e009434c801b26ba37146eb8dcf01e24794abf816302f23624c2c83491bc61a6c6dc4025804e00540118dab004a37840be8d9b017a06dc07898592862562c146957f1bc60f4c6c4935f0616277c6768909089e55ec14880e51b89009601192c7047d008e00a807100ea009421880ff085e008c1b685408047023c03a80230c8a0f2c012843100e203fc217803f004e00546f081b7076e12a4285862709a61ac40e386630c1252f44ee8325111603aa047c07500461914012843101fe10bc0db81af01fa50fcba781c70ac2012c24a40759126009600a80270796366c0598c8d004a0d6c1f08d8906e635da012c071004e00546f0808f017a1cd41e58075004a463407f837d016102ceaae8071011e008c322802700ea00fc01286b1035e03f4a1f81c702e2058402582a0811f0054047837d079601d40128071016258cc1ad40b1a2422a5c112408f887601d600a802700e2378405880750e6a023c05e40b1885a03fc047c3cb085a0f4c01f8015004e0fdc64686b107f2030c6f14075804a10b48a880710796436c03a902c807f009c00a807100522e4401f8307017900fe449837f0876009c00a803f1bc60d6c3368c8d079600a4059403f802a009c3368c8d0796366c0128071036e0fd44478d8907c20fe4aa2912106fa0b5a012c0b1004a05742ab8071004e0054aae80df172100961e58871004e00540388de1076e366c41681a9004a0d6c1b18de3007e00a460c8165291e36243f580c306c210b41be833f06360c746e782fb129e23644ad89cf018e5d9c47188e511d624dc49689e7011e5d2c957885a818f00540138ced005230640b2864d00e237840db83b701a20364b4686651b8a18e439c81ff018e03346dc85ff026a160429e85db0fda1efcb30876e819b131c2f7807308e65adc29a818d0c1e13cc0088ed6818f005401380cc81870054013948f1b1200a460c81651b3606a40388de1105a0edc0618ced07b60d9c6e780c703aa0344b4683411b8a253c4e781ff0fa60f0c066c6e10e0236e42f780730a6a4a82063c015004e00a460c8d8919da0d9cbc780711b360edc47188e5126e24b4047974b050a089c1b586070199030e3f581a9004e00540388de1105a0edc381939f26461f4c4c48dcf018e0e4418e831f01865d9c47188eb1212279c0ff885b1b8a1d6c11840c3804e00540388de115422a741db80d12d1a512c6e28db90c721ce40ff84c70a6a273c06180d70b75031e00a8027005230640b280711bc20edc49c89350e7e273c0ea81ff01a25a346e2403f804e00540128de31bc20d8c1ad81d110e200fc35880b3a91e009c00a8b911b3610b400a80271b1205a40d483b70166023c49c873f022e0752059c0b3002a009c0388285159a2f0c06380df85fe33b2063c6030e064df40ad855c816701c40b3865f12ce421201fc8712ae2009c0e886b0804b21c4a778015004e06dc0128b91071a4f8a012c071004e00546f08d892c6602f439a80231b360f84012807107f2421c01f84a9158d009601180290fde01c407f818b0d7610b4c0f84632f462c54a008398802b005416a802507be0572012c01505aa009c1db81d103ce0f2cbbe8c0f1b5e05f431980251b62603441580b3018e35fc1f3893d13be2424b7e872d0e721cd46d280bd2d2212a42a040c7836e06d4a4b80270eb2145ca88815302b20e6c44c86412b5902ce16a8daf301a00540da94970c6605f41ca83fd1b5e36c441583b71afe24f44ef89092dfa1cb439c87351b4a0d3405e402585aa00540e883cb004e5df40be81e7181e00940db9819110e02f4180842319c50096202801585aa06dc01380df0226074400a80251b620f940598da90c865df40f38c0f02b6565419c966b292e0dc43ac936b0fc23a6c8548daf0cfe20344088ce3301a56da059c01505aa037c08980251b6202cc6d280c7017a))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc05e93a10bfa009c327946d03961a940e283170c4606cc0b7853b23ae569c05983510fe6200c33f80410682042c19e86e716ba07a4630410b80822e1c67186e7202a042c82c43419b460cfe1858ce4867b009c8ab841f2285097e12f8b6c8673009c158432f803e121409c8588865720144b34323843205bc041975a863f09a4a83431d89e257c40164213aeba084a18dc1e519110c1600a81b70612007cb49863b23e2073cb0f86c30be2006c491814b0b660cdc389429d8cfa0a7214cc4f10ff106ee0dd8b5b0dd1097e0f48c68839b19fc0e64075880a06d414c80748317062c87f82491f29062e12f818a84ab095486342ff83d207d46334255a11e09547a942fd9ca607ac65d42fb8776364a156c2ad05761e22177c01527a10bae20980ce85af188c4df8184811b0b5c175884f2f7e0232175c90305af213c16b42db802a005a16bc01b08ad0b3e00a82cf0b2a4d6431193d085ab0b5475d82bd1d7d0b5615d8b24859f184c31182cf05a300540e642cf8406188430f85950b36174430985c70096058416784bf0d960d62167c59b0b2a012c0b085d32ede026c0ca880f02a1001600282a505463aea156c2ad0f110b3603882cb803616a2164c01500e20604162c01503890ab615a8eb2853f0eac88b429b903655541c142338e3e08ca14bc46f04410a3e4df809c851b07149e880450309084e32281d483bb1aec0258220837b1c7c35d82d2833f05bc18b40898c7a3faa00dd7bf003602241bf801b002a2aa2044c089051a006a0a3d4611b35024e2df81c481130224048c1070d61006e00d80912f7e36aa048c089020e033a044c01b033e077404488710122320c333886b028e36aa048c01b03ba0a3c6d58089033e06dc0488da70ade024c0a34091803607741478dab011221c40cf8015036e36bcc0681bd1b4a079c60783ed1b524734a1e8d910122368a0dec01b03ba0a3c6d58089301a005400b8871033e59f46c883bd0ef20a5a044c01b03ba0a3c6d5819f002a06dc0448d7f037a06d49638b1327a2320c6d88da503ce0f9c3f58c0f07da50f46d182d10a92084c6d741bd803607740448d7f051e36ac0cf8015036e36440de8c0f0bda0a6c64184f52e5a11d4c2c9431020614cc6d883d315190a6e00d81dd037a303c14796d4837b006c0ee8d91011235fc1478dab033e00540db866d07da0f6c6418da91b4e164c2f2862f037a36c43bc83c9110e5c2c1bd87c92dfe509a0dec3e10c8e1fac95495d1086e2792044c01b03ba0a3c6d5819f002a06dc55692d31b62320c0448d91105e06a40de83ed07b626c46d48da703ae164c2f286452e8e36920dec01b03ba067c969828f09b1022600d81dd033e4b4c641828f1b5600540db84db07fa26c43ac81d7011201f40a9861703790a3eb95819e83bb0054449843d06fa0774c1e801500e2095c7f141dd833e224cc1e801524ee005caae802900e2077414782db1b350a3e1de833c833f006c5c3819f169a0a3600a8b28833f006c5c3819f12062e420cfc01b170e00540f3985b1669029e6e983bb1b2d006e209801b019e029a08ec66d1921033e32b819f2ef9029e00d97bf00f72e4420998032ef9006e053807b00365efcb1e40a780360a7a03dc07b051d006e00a811d2d72006c0538ced05fa033a053c1ed014d033e30181b5036e033c2dc815902a61844309861703fe06ac14d8435043204bcb9881d9075d029e00a811d036a4f440db83ed2d7201ec0538c93191a322c643828d287a3212146c87d03be4dd44c5814912e61d6463f953f192104760db811d08460a32150c1e519250a3603d97bf051a0a7e03d81f3041707b45ee411daf7e082c0f68ced05fa047410581ed053e30646f083bb036e00541f68dd707ae19a4a1e81c51b8a58bc6dc815902a611348a986150b21082e14f811d041601ec00a81b718c22f74bdf83ed191a322c17e8669287a07146438ab319090a7e03d81f303ca0a3ebdf8c8c8417029c00a887125c6005c1dd86aa823b01ec64097bf01ef07b46cd407b814e4d7403d830501ee20ac00a81b709ea5cb4081866d034206bc08e81f3182a14dc7bb840918150476336811c81ef0e7c03dc0a700f65efc6f1407b81ee4b1c00a866d26ba5cb40db84f5035e5efc6cd8a9d154230646eb8dc51b9e378403d8e971b1103de053887125c64f9a053c0f7014e5efc6f040a7814e2c4c00a97bb084a19b4209977d01ee5c9c6768603110e1fbc0db96b11b36185c314883107765f840eb820b30be4f72053c0f7014e223460c81e530b23232053c0a708510a3660c823183ca323207bc41301ee08c40cfc66d033d08fe1df83b91b3d067e32b819f2ef508c607b86572b4504760f98c1281ef00540db985903da07cc5ee8231190e03dc08e4231802a195cc2c842503da06dc0f98bdd07da322c3bc943d190a146c3e983c881ef0fb4322857b0b825b1c07b422f8c52185c113c0150395068e00a842481271c8431288870eee1d94294809303450896bfc835c82e719f40b9421390ea1b620ffd77103c103ae46a80ea817f00dc05f41fd80e216aa07dc0fb0425072632181c883c3502414741d9868e4f520ebc08900fa07560c281ca81e70dd416c88a102da47042748343038a0e5407941c1832a19aa0d2c6370349068e26b84d481ff113407f418d836e06bcbf194010985) (q (ReplayFast.packedGroup 6 0x45e205cc68102cd015600a8167018a000c01e84dd2982458a018c01502ce00c47c680552276098c05c4055802a059c0188f8d01c200540b3816920a2402c08680311f1a01543ad80770cf61ad48b8833f293643dc28e8379063d01561218680806300540b4905120160434153824302ce01541308265049e00c489d917121ee1ad436a82dd288e11e400a9081048605a4828900b0156059c101875b00e206b4149814301b60d1412c40db802a456403b89f9225e080409d836f1196036c0e881bb0f8e47e20b4c01502d23e341a382a682d3059c00a82a705be43dc12880b8821705a45b3405980b22bca07ec05915ed038e00a984c80ef00540fb801501fa43dc03b824f04a23e3405cd76f22e101de00a80b920a2042c8bb94e324c6245c03b8791067e45ec80580e30b5a234c40b842680ef005405c9051021645dca719263122e1b240838985063201dc0bd8183069a3e320c1c015017241440859177020e1b241a5898482f702e42d6812e80ef005408591770d92041c05c9051130a066c00a80b920a2042c8bb810720161b244c2857d22c600f403b86811f1903f60bd81a5002a402c05c9051021645dc00d8793067e45ac13586b50516122c25b8f8d08f203f4bb2417b802a042c8bb801b048606943c98791067e45ac8bd828b102e12dc89d82611f1901e66c5849300f21bbc1b2838a8217005408590f705c20a9a085c01503ee02e4097976f002a0a9c00a9171002a02e482888a9120a233402c8107201602ac06d81d305ca4562071c12f0173005415382e7002a02e40968f8d201600c415381f7020e45dc0d2833f0d6a0b7c87b80570312060c89d94472101015e1278057045102e607180b9002a0ea419c81f6817300541ac814522d6006c08580bd0f3e45c440b842702f602e455e830282170054071916b0216006c2e0824d22e21e7c05e424da92604da071c01506b205148b581a50f261e7c8bb917125e2038cbfd8707102e0bb489d842721ee0934686854f1a25038e00a92f122d606943cf917122c60d6400d80e28607389c71b40e3802a051408597fb01c603bc1848817084e389c1814359802a5d54287419b833645c21a8c41922b10d361398426869700548b880bf0952458a1a4c0152e590d1e00a824f05be43da19dc24d0676446a15ac01529220ad415d8fd8868706dc0a1413f8ba604fa1a0c1670df61c0c23c4337802a11ba142c0450509077e4c881de81c309cc07043278156030a18dc79d0a990c1652e91b10f1a46ba061c03b01850a86076805b1d461d8a0d4c161064e01349a64167802a07da013c16703520d04182802682cf5c94ac582a10636562c1a0830502ce009e31f81b7004e0ddc0e582c9066e5b4a1a0d58b0653104c03584288637562c18d81e519210c6e96f85fb2b16104c0358429261a4bbc2b696cf034a1b9c0ce831a83534b7cb9285fb082601ac0d28bed183e30740d48b35261a4bbc608856d0dce067460a41a9882601acac58efc81ef03dc640414d802a00d203dc413019e01ea01fc1a9110a00fa07cc329029a009c07c414d829a0ca634782c99206009c035863f08de0af60e2854703950536481802700d618fcbdf82bd059216a40e2946d2eda0532164c02703ed0af60fb86b704650a162fa8826835336bc43f8daa830336441de8dae829b50042464145828a00540c0814d03ed05161be801508660b2417282e3028a06a413480710b5a06042098284852f011c2e44285852e0afc15e90091fce3ed43cb8284852f0a5c09082bb067e43dc8b8862d20a10a5e7dd8fe92052409c08b878f0c590a1608b862c835300540c081f6828b00540c081f700e200540a2837d0651066e35a8296828b00540a284332a4a0b220a2c01508660b24171835300e2060498781450d6a06a4142819b16690a160c482bd05763ce20d4c145002a10cc03882c905c60d4c0c0930f0d6a066c59a81890cdd066e280819a828b0d0400a843307a60b24142807110e20a044ff83f905c60fc41fb83eb06a62d845b68b4916de2d7c1de81a9028a4aa21a0c2c9002a0b7421942b385661eec05e433fa2e21e3c8bb4181802a0b3403881c527a219140da86230c3a18a432d8180867b19140e5946d0366057219cd359256648b2197c047149504fe2e88599027d0cb60fa8cd28173153c05c4317812a0cac0724023804632ca124c2491f05097e2cf8b8e84ab1acc28641c7830a071a10fc6450a15069600d80bc833f067c15f82bb002a45ea0cfd02d057a0054808419d90561ccc338418b802a0a9a09cc17506bd042e101820701f101ae9d097b90bfa5eec31f80270c9e47ac0db86c302160e041bc8817100a203419c8a9100d6105419680410822072c0e28807062e188c31481b3036205640c887d10912178410f8139090e0cbc0ce81a508ee142c92e818b04be345a0c5c18b04a9067601381fe80d718fc013946d00d606cc281406b836e067c085837915225eec208804100d606dc19c85fd033a05640a9848906662e1a035c10b06f25eec035867f0a0501ae281810b036e4e844028339101a205c1bc83812f7618fc8f580bd036a010418b81b1036606d431181b70d8617f4bdd80270c9e004c0b785e1090a01ac09c833f0a460cf40c586e7218e455c8c3928b1082460a19eccf319be33ac67083fb19d1042ebdd863f23d6) (ReplayFast.packedGroup 6 0xdbe0ac82c481e736e40f682eb036e180c0798c8486db07cc6dc436b83e631221b3ce1303e6309a1b2c3651cc20d9c3528cbc86cf005c71483651cc201ac0f28c4086cb005c7148365197a2bd40f98c4103ea180c0798bbc86cb005c0f68e2880531ebc3d8802886c7011c0b3435d852201e2014c2130052123c038435b83fe0cdc03c435984fa0d461708078869b26fc30e8226869735b41624347802e35fa06bc01701ad0d167768132867f340400b833f19fe01ac5f78cf5068a0cfc67f97251a0617ec1a38d8b261a4c2c9778cf719f215b467d875d097226dc67e4347867e5efc67f433f802e33d419f81ed18c50d160f78b5e867f005c67a8a5903ea07cc5af8bef01b7180c07940c981b60324000433d842e0af20d4c13d03510cee00b94e8828b005ca9740b98c86099a01fc017007e069200bc1450172240c1f5801681a719f4bce4015802a034a18dc01506790af600a82bc839f00540e741cd802a0732156c01505590a7e00a829e83ab00540ea4075802a01d2146c01505190ac600a82b083af00540eb4319802a2aea049c0150125010e00a804281bb005406e4315802a571a189c0150b950c2600a842a805700540154305802a0fb2181c01509e90ba600a880685ab005424642d3802a5852166c0150b810b1e00a85908573005426542af802a1e220e0c01503810a9e00a8454852f00541ce428b802a3fe2134c0150cf1052e00a814a84cf0054a3641ff802a07fa131c0151621098600a97fa84bf0054b9c4259802a4ef212bc0150b89094600a962e849f005489a424d802a3ad20fec01503f908b600a830884530054491421d802a3f9a10dc0152009084e00a9166840300548af41f7802a41320f0c01522c9074600a8f10839700548b641c9802a45ca0e2c015201906ee00a917c83730054829419b802a43020cac0152171060e00a90b682f700547a8416b802a3c2a0b4c01522a9056e00a83b0828f00548b4413b802a43ca09ac015200d04ae00a8f30824700547c4411d802a410208cc015206d043600a8fb4821700541d940fd802a445a070c0151ee102ae00a8f4080e300548b74035802a45d2014c0151f21005e00a80710052051c00b8035002a01c40a28fe2806b02ac12b4029828a0054014807101c20ef401a40e1874232043368c0d03e255745c2402981c200a408e8c1c8053038434e8029183903860f380e08183005406040e1802a01c4070814508de2c0c10e40e181c2005410d40e1859a0054b968c90800b00540dc89470e361c7456a80050c550306060863681b7005406d82bf200d036e163815a81930aec81140c5802a0b5205fc31b060902e600a843881570514581408d82d600b203cc01503c101de0db8059802a084a02bc0151fc5015638f82d2807340841579122806f00540e281cb0c2650aa019c015045900be00a97d08003005403b8033005e240c000915908322e1a000c015000245dc17282a6806700542878145002a00048bb850f006610648ac886100362262019c02f00ee2e1a017c015005e0054000917700630b9c0c5402f822e4142000c037007200540178001006645ac01881670eb601dc3dd87bd0b5a09ac7c6857d20165c3c273916280730054019916b0f2600bc018816700ee2dac134826704d608d47c6913b00f245c2017c015006645ac01890f70f2600dc0178f8d0fba0d4402a801521ee00dc019916b0062414407e80ab201500be00a90f7006e00bc019916b0f2600040b380470b5a09cc8b8913b0072456402a80c520a1015600a82e3054d00e620b833a806f0054019812a805f0054019916b005e0494805402f802a059c000857d22c600cc8b5879300621d6c03b8b6b0f7604d42d682211f1a00bc247811880030054019916b2016048c00a8001006e43da000c015201600cc8b580310f260c5448d8919241213e4a6e80011f9900de00a803705be0a9a01bc015201600cc8b5803102ce1d6c03b90510156144c087805921ee00dc7c6879301924cbc01c40378406011c134810a8067005404680551f1a14cc0188077024e02fc00b80b916c62da420c81ed03e645645a48b3526ae07241748b8f21ee1794317954300ae26340198037115502e600a803100aa023406d8f8d024e02e206dc0151f1a049c03b8427170d02fe00a80551f1a049c0468077017e44ec0c4806b166902fe00a80551f1a049c01881670eb601dc05f846f2f7e1b2c19f8b6a817f005402a8f8d024e00c405cc1670eb609d41339171067e43dcb6080bf24c6458c48b804f0d8211ec18a408d802a01547c6803100ee0514093850f22f610f4b92808d06fa2dba02ac015054e005401881670172402c07090f70d92036c09d90511fae0434055890109f2015209dc015008e09ccafb917900ee0ae4b0484b5095a06548b190810b62048412f40e1802a059c805804700621d6c03b82692baa2c8424584ad22e20cfc8b1869f29ca260c4908d1b05be414206dc0150172402c06d890109f20384828810d01560152070c01502ce02e406d9263122e44ec02380310eb601dc02d82e322b2105c189833f04ee546206dc0150d9244ec01894eb29c645641719050817300540b380470b5a45c436280b904e609a489d90f7018a414406d91790d9a267c93194eb05c6456206dc29702cd031600a81671152241c4c186cd0b92))) (q (ReplayFast.packedGroup 6 0xb8c17382df0fe6514c1128167066e425409c4225819e088e3d9837a83bb0b14133864506b606b430482cb02cd035e05281b7092a077200ec01d014a0b8c1ad401d814a009c0db82c500360d6c05b80d702ce0cdcb5e8223047600741928219057a185c1e182e702c1035e1ad8027003600fc12780a5058a251c112815902be035c177862905ce108ca29837b048a0d2411f40d78e3e251c2d496050e9e207cb7f8bc306f61fbc41180d7035a588a06bd60d07560b7c06b422586b61c7c05280b70036009c0db82c5047600741928219030a0af417786170e9e0b9c5e18161a8a60dea00ec0a500c647240b08013014a019400e8225003e004c162825f132d058600982c5014a018c0338065003e0c641aa825700f60ccc1f2804123921fbc434816084af02940db8013003e1902110c1b703bb1c4c358412f86fe0e2c0f3836c814b04bc20f40278a060a740b380270c7e01ac0db82c5008a061402d81dd014a095c1108328814b01ac27e82c32616029212bc06b256a160c05241dd826619842fc80a4804f140c0ee829d00f206cc35282c5083a095c01382c7026e4c2c2c18328858f01e403d8353020a0b9c2b5958d0651095e16382e3083d009e14e81670d5e01e428181dd0846261c174825700d60eac1278383004e339a211cee905be107e1a9807a883b18fc14e816700d6004c20e82218d6e1ae4110441d836e140c0d880130e260a7431186a5036601ec03c864f06a604040b3871f036e11442fd846a88370a4c228429d858a0cdcb5e9289066e01ac31f86c1044329c415e41dd836a06cc16282d5066e0774110829d0315092e363824b0ced105e3f7837a87f7173c0ba979887f30e84399839e85ff106c1e7423f849e0fea06dc2ff07f100a601480da802b12f400a8024802f08fc00b4415873e0ef41cb41e183c213940e2433987520ce2209c285051d0e4e0f183708653059cb08807885d7021c012407b872601ec19482eb1721104644081a485d70bac1c9407b87261a9403d440f8c86089a206c47d0049102617d83d081ff1cd407f43ff8bf200921fec2e700f106068a38247220900c601887ba802f005c0c043fb802e54b2011c0170045073600b81cc87f3005c45742fd802e0bf2035c01700d50fde00b96f287eb005c4d7434f802e0d3a020c01700810fce00b870a87e3005c76343ed802e49621f5c0172ef90f9e00b952287cb005ca7f43e3802e4ea21efc01715d50f6e00b8d128707005c1c143d9802e36921ebc017195d0f3e00b8e36879b005c71f43cb802e369a1e4c01719610f1e00b8e40877f005c72643b7802e30d21dac0171c910ece00b8e448763005c72843af802e392a1d6c0171c750eae00b8ce2874b005c63243a3802e34421d0c01718610e7e00b8c3a873b005c61e439b802e36421cbc01718490e5600b8e0a8727005c5c34391802e36ba1c6c0171b510e2e00b8daa86ff005c607437b802e22621bcc0171cb10dd600b8cb486e7005c6594371802e327a1b7c01719710db600b8c8286d7005c5f04367802e10421b2c0171b610c0e00b8e5284b309648d542fb85de1864311861d0c520b3c254807905b306d432d42cf8952059a14dc5ff2fa509462ca82cf2459037616d80dc8343025c01241038bca4c1207fc3bf0001033e05d890b0842053205dc0170036242c01f81a5036e36ac06780bb19060d24181866d1b4a040c6d481a1290a263437882d91b4e03fc16281490b464fcc22587d3002e06bc0d28da51b5e2be46d8840d04c619542ff87ef04a2207494e8707094a0a6a128c0171b4a006c0d284e31b5e546c57c8db081ff00fc012858504a203fa16cc2e9058a47d40a493db004902ee00b890b1b56033c01f81b703ce303c182836f1b520b646d280bb1b4e553401280e326e902ee00b890b1b56033c0db81e7181e0c146d485e5007e069416c8da5290a262c3178593098e02ec6d895731b5e4e4c6c842d9802e242c6d581e7181e06dc067836f05de06cc0d88488834718441134111897a009204dc09b0049036e06e87b3002903560c586ad00f1009600d80bd06e20bec0d186a5002e04440d180d501b6101c97480248347044406a82d906e22d4c5f197bb06e5044606a82d930b2321206dc0db05b20354650985901b60444613837103de2e92088c2d901b63284bee80d481b703540d183710222036c0f981f507e62cea088c0db06e20b645a9837301b60b6406a97bb02222f8a06dc2d9190a06dc1b880db05f70db4b9280d481b7036c3528db881b70c0c1a480db06e230fc6218c470bca0eec44e42d986e207b406a81a3ae4a36e206ac01701aa0dc416c81a31b710b6606a8371074a0354580837106f6330c16282d906d5068e0358c4903ca1a9466140f38e66000206ac0f30346105406a40f381e636e41b881f31821068e1b88877034621ecbdf8e6a81ab035431f8feb05f60d9c1c5837f06c904461b8837502210d9600b806b06e20de46138be3187e0eec3db81e906ca15b459d438b802e01ac1b8930b190a10741bfd6cf06e10d9e35280d485f7005c06a806b06e2311c0f286a5198103561bf837105f603cc1b88db9003607b40f98c4706ce2f8c05e83d901aa0d2461f437f9b720dc40f98c4701e703cc1b8437d89061d1a1bdc1ed06e10de6bdf80bc86eb07941b8437383ea36e21b8c0171b45) (q (ReplayFast.packedGroup 6 0x6b407b412b82de0c5a087c29d00f502ae095810f01550d7e796810f1e7d045602682bc82130454084435b933a04121aac6cf03b50d4e04c807a85a70f4c1c482d301ed0d363d7857703810d2e31f83ff0cc105ae4df80a281ef05ac07b8d9a82d70d2c0b592f105865efc05e832d2e4a36646ca8d971b3e12e46d0434b869605ac97882c32f7e02f419697251b2a365c6cf8a251b410d2e0b580f71b360cce31f822481ef03dc0f9833282d703dc0f7816b01ee1a941c9433381ee07c4199434583e203c219dc1ef01e105ae07b8d9b03e205aa080c1c3020103de60680f700d6366a19ac577017903de07b8c0c814326fc2f080a1051d03de07b81f507350cce07881e706e10cb631f85fb057619820b5c0f7072e03c40b5432b87a202f207bc32b01e201ac07b8370865701ac6cd81ed07350c6607680a4862f09242f04305852e0a9c0338525020903de6cd80f705ff07d407842db808a01fc01642d78b2a031a167d33f0a2102764df809c820f041cc1040a1820e0282115c10704550b36083858e856f041c15b409d820e0272104c1070b1504160838104826f041c104407b826e01ea14ec29d00f5026604c807a8103020403d41a1834201ea163c57b00f50b0e2bc807a857f158c03d42bb8ada01ea096c12d00f5022e045807a81eb03d403d407f80fe01ea076c0ed00f503be077807a81d303a403d40e781ce01ea078c0f100f5084e30e82d6807300e410940a7814e0f2a081c62f02050676439819c80eb0c2403a40a18916028215bc48b0b190abe24584668557122c23642a9891611a2012c4c100490a962558024854712b401242a188b6009214fc45f00490a762ba8024851f128c01242858942009213ac7010049026604c802484c71be4012425f8dea009212ec4b30049095e25b802484a712c4012408181020092042c085004909362f9802484931204012424788fe009211fc5ff004908ee0d7822882c71fdc0b14101840a040211cc30500f5042e169810b080246da0dec1bd1f4d089601291f100f507de383802483bb00942bf807a83b309740ec8f5d04a642ca0ecc2470491025604a807a823f15c40124115822a3ccc0878f42822b045408f8fb68213415c80981091f2504c6098807a83af062c1ee80a48303060486941d5853e0aec1518ff483a30cdc18e41c1807e015a011c02307c631440f283b48107020c02c41bda34212448ca41bb877200520c6c29300f104ce7ed8fb111523f2a05fc0bf034903c60788133014a06bc1138643058a0114096818c83530cec0f4832c819b17d406641a38c060cd4b1082a882f718040124087804a021c116416b86e2079c1ca415187c60dca085c1b5021505367d4848f232d04e60d782c5008a08a2091c3d507c20e92080c2dd0471023e329808e81f3080c322833703a9038618d828a81bb0ba428240c78bea2674192407d824607dc08a8109026900de25f8024806305ac79a879303a100a61558138802b006c00a8029000209841f682c50062005416d819f02ce00dc2c3807d0c061824280832b062e09d437e407d80620054000802904c213b40f98c4c8063005407c4029859e005600a809300f1005606380290062005435c8232806300a44a38037005201f401880dd055e09341bd80c1011f20d40da808e81bb00a42d4407d805200dc0a680318af216a2014c0c7006e00c406e858100fa160c01282db00ae48bc01440dd82620b9c3df4031818e00dc3d9801505f600c2063c037018e04da069c0710f2606ea063c71f0f62196201bc07b024e0a9c0958037056e0a94000817b01c206f44a3807d89fa1ec43d9807c812f15cc012407d8ae615dc06e802480ab21741bd4037857e04aa018c13100621ae402a4027822a047c086401d806e0b1400e8045004e06dc080807d04c60a1400d837b0ca61fbc4df82d715f60a3411481a3027a1384411407d803600740db80c700fa0a3404b8101006e009c162837b0fde068c0a8834b01a6207c0b341a3ad7a063e0b386b70651031e080835b058a00740228027018e054c0c7817123ca0faa063c2c5008a098c14280c703331fbc0c8c01b06f504061ad8101006e0b1400e8045004e06dc69081670e3e2f0c228819103320fd41318412833301ec6908167178606dc38f8451008a054c0c7975329a605c4ba187ff1d3a3b020c8c037003a0b146908167178606dc1ad871f08a201140c8809700fa075c0a9818f032e534c1ee93f70689064601b801d058a34840b38bc3036e0d6c38f845104c60a140c88643069a08b20c8c037003a0b14690816717860d6c38f81b700364b3c166874e82730bfc6254101804e00fa01bc01d05620b1402281b706b60e0c13187f3050a07040638081006e0f7405b814105be0b8c09c40c7851e18740d140378562098c1628045036e04cc04084a7096e08b40d480c7057900760db82c5014a00dc00e81010706054c0ac849482030d6c01b80a505c65ed201bc037014a009c0db82c506b602dc07a810104321ac206dc2e300f100de00e80a5045e009c0db82c503ba054c0ac819903220d6c05b82df07ba019c17182e7091201ec19980db006e076411289b10fde0102112c86f06be01020ecc2df03b227c484a82a0806f0b1413381b5063218440ec803683bb077401386b1026e0074052822f036e0b141ad8383016e) (ReplayFast.packedGroup 6 0x118400140498dce0602007c00f071201f200fc1c9009e007c019805f00920cc44c3405f839200cc00f82a3009e0a6c06380610c9e194c7828ec5007e06dc02f8065101a0dec18989c106ba1552030c1c900660a8c027818d011a01840db813e80c30724027818d018e0284151829b137e0182050c2a3036e1142030c0a7003e072406382a30536090c03080a10bc21a2c12382ab0472028a053c04f0066007c04689fd018e0724151829b048606342ee85df00ba1b7c0538343050601e40b182f8814f064c1c1408d8392031c151801f009e0364343823d00f2090c14d808d00be58e410280a681b30724151801f04860a6c063804f031a081422880d900be050c12085990bc20d740ba40d98bba174436e8060818f0724019801f009e0c8c4c340a78b4a04f40e7408d809e166c2d2807880cb1a8c3df80bc80c31784050828f2b0207ec07a852c806701840e482a3009e06340db80330b2a166415583c0806700cc01f804f003e07241518061014e03b4032824510123a8c0c681b708a201e4148808d055629540638112811b07241518061014e06dc027818d00ca007c01980ed007e091412f827505420dec0a780d880cb0724151801f0066018405380ed009e06340db845100f20a4414d803f04860974a538595021e050c379806502d626fc04684ae80cb02f4765881700c9043e343831303b503b6027818d036e01e4148829b0486072436a82df0286044c02f825d294e00b405181550fc216ba053c06103920a8c14d8033007e007c121804f031a524c4e081fb0b2a097c13a80a7040a11440a187e101da02f440b84f700ca0952076c2050486013c75083b906ba0fea053c06103920a8c4e09493006600fc00f804f1d4609144018809036e29541ae82d702250186019803f003e07240278049009a0cc40b38339048a1ebc1544033803e0724151804f031a0184024833102ce01e401981ad014e0a7c00dc01b0e9d029e053824d02fa0aba053c5fb048615dcc3680bd03b6205c1be90ad0a7e029a030c1c90546018404481fa80c30724151806107522702030c2850bf6013c0c681c90546007c12181b708a2193c12f81430b32178400d80bd04ba01e4c368291102e0fec0ec87932159007e152806105e6072407682a31dba0be400e804f04fa09fc158804902e2119400f811481db013c0e482a3054a01841798edd05f20a4408d80ed02ce0b14026832527f6529c155810e839f11940e3411b854a01842eb811b0392097415380f703ee088208dc04f02ce0acc15280610bae03dc179829105f2072415181cf055e529c155834b07a201342ed86d3017a076cadd886f0ab20fbc1c380410235073e0e482a500c20be476e86430752073c017822d003e016c06b434b855e0aac979801302090ace030826d82720b12030c2a500c2053e027818d0672013c03c820703920a8c02494a705562704159813f04a60f441a582b300920a8c01f814f08a20dec109865310be0f12030c3390092190c027835d031a06dc00f802d00c201740e482a3036e103c30e826c8673013c03c81c905c6044a152c04f03920a94198c049064701e416f8112854b08140e482a3009e119403c82df054a071c02f8113822604c2152c04f03920a8c232835d040a007411b83250432045206cc1c301b10a8e35c86b30565072602781c905460a9418ec07905ef108c12840f3877603ca080c20702010aa6add81608513108c03c422184420eaa128c27f003909360b386b9065108ee27d8643055108d61ab83bb025d08861dd8cf083fb189c0d8831c8393055c35c84fd03f6073c1574115822a0b120abc04f02cd051e0a3879f0f2607220a7d71b0d4602f2043c14f0475019679087931e4d013e03283e100121cf4101804f0d8211949ac81fb064649741288157003e07f424a8087044107f6a57960505ea0bdc11b8235030a0cc40fe925082af0f84229800926b21b0402781fb049a119492e8251040608b411382eb0c3a08a4052406580124d64360804f03f6193c126846524ba080c18a822d058a0ce495182eb051202940328396803f007c0ab81c687c30fac027832303160fd41fb80a50c9e00249ac86c1009e07ec126825107c10fde00f80d687eb00249ac820304590fae00493590d82013c0fd925d0406021a004c009058908a6228899c801303e4360804f0646094496685a7001213f400f822907d618740c580a507c30f844ce43eb8406084c0c583e18406106a004c323009e03e400f8229259a0a842d383e1017a4974360820313e6159c1f18559024e00241f2c45104250f8e03f807a87c303e419182c5259a0a84360804f055603e400f832307c20f440c581710aee035a1f0c5a707a2062c07c801f0646013c36082030452029420d8212874b0e9407b43238d82013c232925d04060c5419182c487bb0f0c4d6837a87ab101c07b43c184be050a1dcc823050a17821cfc4990b6e127211dc39f03c60dba0bcc03d0ce505de0228212827304e403c804b238204f4974823a82730d248e0817702f204f4974974f07ba04e4025842302ce007438f827f04f60fdc40f43898712014a0a3c1470f1e072a1d2c37f077630721cdc2df03150e5e0db8595064a031c175880505010e560db85950fde031a131c24704c600da1c9c7ad0a4e0ada1b8d4070bc10c5e1e080f682df)))) (q (q (ReplayFast.packedGroup 6 0x146434051800a3712026c005034a038407f404982da4e6c167404383be0da2020c005157d00ce162831901ce0862013c3530039008604c801c801f00141d081e707ad002600281d5056a1cf40644005800a02240218005008200fc0048645001e0ba4282804f07fa0142004c09d001201dc007c043003e0172004c09d00421fbc02c80430066001402080490efe1e0c0048645058a021417482ef161e14143118295009e01341fe829b00aa009c08482f705a6003c029835e80ab0134021804f069200cc020807d2b0226fc1ac837706e101260218005003e528c4374009813a00840218005010a00241fe80050226027401081b70fde01541588351010602740208559069200140249635067e0884091816880930274020855900660014024409d8086057203ec13704a6027203bc861004101be0f581f106d5017600280dc804f01f401380aa806700cc4cc806f006601740028041007e06dc03b8ef300b60a3203bc30f061a00fc2ad8129024a1e4c1ed8f3b205e09dc1fe406f806600140208999007e547c002806f008100ce02e8155006501663278653004100ce002803300f2002600480dc80670164002864505d21414019807185ce044a02cc0050c8a0ba4282844b00b21cb4438805d0dc20104036825d0ab20e7c4a989bb0f461d6c00f4059800a043c02c8005031601dc587405d80b202840ad8335007e001408b80f706564c6407c828a80b30164002807100b2055c02e810082af012c19a81c102ae0cd401f819e82bb0014038415b866a00fc002819f00e103de07b832a82af16fc9684155860e010202cc041060e01620a7c249006d02f63c3860c80e301c405e40f7869a02f2076c78701d9028605080bc817302e407b414b8f0e0f720a1c78703b504fe3c382cc827b1e1ca8041218f0e08aa08fc7870411046e3c381608217042c07b4117881202f208ac787031d041e3c3832881ab1e1c06a4101868202f200bc385002d03e61c2815c81c31e1c2d440d9861203da06bd55b01ed03363c383f081971e1c1f640c78f0e5992062c7870295030613380f6816f1e1c92840a38f0e251a04fc787103d025e3c3960e81271e1ca09408f8f0e5812042c3e901ed01de1c2856880cf20d407b40638f0e1e1202ec7af0179015e0ad80f6809706d407b40218f0e0dea00cc40501ed005620180f6800b00140e48041002a047c035804b0032008402b856709a2087a010c00503920a541304019804200640834057802a17ec00a87e90096005432e845105de05dc16240518242045c7de404b803a01740db804b002a01ac352855f0c9e0014020816700f20a542b3845100a2015c05b82d7259a041202bc05701ed0146002804b02ce159c14a8451002a17ecb92855f0aee193c32281c91af601440e383ef046e592c4ce81cd252a0be202bc297018e078c1d2404b84060054035800503920bbc13082c5066e061414a8567014a018c03392cd08a247b200ac01500ae06dc162808500960bbc0d8801d00ee035a042c079036e005400281c904c20c6c00e807703ee0bda03bc2eb05190176002845c80b3117407b4057836e01640678005039200540bd8055049200dc322817b012e00140e4841706f6097c329812b0b32187c1604055810a01da00ac645000a07240208015056e133c28582950ace01540db82ef00b20b140098057032e0f9202bc0550c8a00140e48041002a0adc267850b036e016400982ef0362188c18a8567052a00fc02e822309e2015a02ec013056e19440e181a280af027c02040558082015400286450392005415b84cf0a16159c14a8651058a01140838021090a017422888690579015606780050c8a0c54162822f0392010400a82b7099e142c328822300aa0e4c1ca8161003a0cf406d40558c8a010414b82670692015200ac00503920f441304005800a059c0c5864505de189c0d981b5019616d2002c6450082031402b803f0c9e001403c82ad05de18a416c400580d61a9400281b5065e005202bc041018a19140db80570d4a01ac2818267002a06cc060828d05aa06fca854057818a015c111809300f20ab404780c080af015c35d80a2818b15dc3d9803f01c2015a00ac01501ee06ec1de836f03c6105203ac87100c3242c01f405f835201ac043404385de06cc322826700860b52020c01d036e033400e8041063203e4144827e80ab08d407b40418082015403a4041803a0364121805500c201e40d6816701e20b0c01f84dd018a088c1f7804106ce406c02f90cc81b306dc066c07f0519031602a816700f21bdc2cb82690d5e06dc22880cd0ca6126c08080c4819b01540b386af00c201e413481b7057e0b1c14e92951e6a537c35382e106aa070c062c817102a09ec4df828c80eb1ad41018061039200741778337058a098413b86230c3a06c40c28567014a0334114405580c20b0c01f82c7053a045435a864500ea06fc1aa80d9031603141f3805523e60e640da850105a101d62d680150d6a005c01f81b500ea00141bd819e822b04540b3407187a2043a01ac0350f3e01c208ac6af069a08cc03c410f82ae141a06ec64501b903b6367827703b503660cf81bf00ad031e1c297eb06d9029e0a3849f04fa0882051c233051502863d7970f02ce0bec027408d835603da03dc48501de14aa030c1b7003a01ec1f1828c80bf) (q (ReplayFast.packedGroup 6 0x5b40ce4051807617bc31c882b00a205941e5803b0c96131c0aa815b12ca16f44bd81a70a050166008817f00ba0f7c02c814480bb00ec044884f00a206dc02c819103c6000a02cd2f1024200e2028c03b079205a4080837502c605c41b9401186da0044427804f8322033a01dc0e7009e0cec01d80e6809f0374027806b00a1013e02c80f1009e039a02dc7ef0ca60b1430181b7045e030430980b3011a042c34680d480b307d407340398a060b1400e81b303620b6a016c82303320f0a010c021007200b40fa805583d207bcbec8c8c805b008401c80f1005a014e02981f30461014e1058c18809f07b40294045858a06dc11382bd02ee0cdc18e40398072033c035863f102e0b1416482bd008a0c7201dc1e500a500e606788190042001c0268e63009e190c0624021804200e41c5803b008307ac1b6403b871619b40f8837e807300841c580f106da00b40f3837e805b0e0400e4021819e0084352836c804321c4010834700d60dfcb92836501ce18fc0f18029065a05ac1e5402180d60dfc0b280e70c7e0d841bb83ab00420e3401482c500e60e9a014c1e304490086035837f2e4a0d940738171079600460f1832c801f4b5c01b400d8102053a003c00d100220444068813000e063c35b815700ca0724058800b8d6e006c04796ff2e8606dc0b9864302be02dc0d9821305ae0292003c167001a0b143af86bf101a2044409800b2d7a003c0038111010602ac0a6400f9216062c05f800f0a4e0292007c725027a098c353805c801b20340304007837a0442001c00d0006469c065800702ce1d7c027825909c60152001c01d001a001c139827900f2000c8d0400d81e204b40db801d058a090c04c8095011601fc0a481850a06089c11d8643001a00440108151089a003a010c1030045004603683b5019223fc22686351412000c830803909925354891400d832e05d40f380cd0761001e0049025000e059c07591a7009e03e48ca91a10d7a1ad407640079e4206dc078800720d2016c01382e9003a08bc1629755012a022c05a802900822b140d29194800f4094004800721ae5d5c01d820c800f4094004804f0146011c8ca8179118a247c469824303fd000e0c780210d42096c00183270252020c00381c5026a072410d821111e6498c45482e10439001e010818f04b61a8400640038042096c094818f00060724016812d000e417c0dc842123720842003c02104b61a840088003005a04b4010825b0d42063c086803b0186001c170824b0239003610788f512320032008c18f0022083a016c6e1003a028c211827e80071c7c3708003034604a4041802d00e23e8a016c71f033d000e010825b031e028c38f8083040e067c00e807f0132022c001802d026a40740088210805b008412d86e10ee200441738146802323d448c818f001b1084188400384b61a840c7872d1f72416c3b880c3022a23e447d80a9000e0034057906724fa23140168011000640cc31a81410fb61f14822402181be008438f819f0252063c051808300b243547ec90cf05c2424c07081ad2075038604180a300b204a417390d480b3016438f80df033e04a40c780a3025a0384868819b207e3f7c210818681c3037c09680590e3e067c051818f05c203840ca90912072108439d88a881c30164170811901be0074045807f025a081c09983d30832074c17880e1089a08b41b94133814604cc21082e5030504ce06f812d031e028c37081ab0e7604ca0d5c119031e061e0bc88c5123e234a08cc0a3031e037c09681191f6240d4210803d0622246c48c920909f23f34a6b40df8252063c05186e1030e06ac0e480df014a0bb412841ab830e028c38f80831eae12440cf90ce830f1c7c37081870347067c0884187831e028c37081c9034606ac1708bdf030e3cf47aa8f2b1e9e06b601e87d90ce5061e3708a4d035a3ec481a8187207106b66b088b3116a498c27c8673026506ae09490d11eba40fc7ef803d04ca0e3a0d1c0a3034506962268022834707e400e419f8d72006a0cec63f0181052e206811e80ef01dc0d240bd817a069201ac035034903b607681a4814f029c0d240f381e60692075c0eb0349050e0a581a4827f050c0d24005800a04fc0d2413d834a001409e4121834a00140904147828e069208fc1a5000a047a08dc11b034900c601881a4822b0694002811481a7034c0d24029800a00a2083c1a5000a041a0cbc00507f2069206ac00501aa06920c9c19d034902c605881a4831f0014165418184de06920bec271034905d600283f30349033600280cd0349032e0d280050195031e0d28005018d05c625c81a4818b069400280c482db50bc0d2416baf1606920b4caf9034902de0d28005016d058e4db81a482c310fc0d2415d800a4fea04fc005013e06920adc60b0349025e0d28005012d024e0d280050125023e002808f0349055e0d2800529b5028e05181a482ab27340d24137a48a0692005c005001504a63c781a4824b0c340d24123860e069208bc30f0349043e18581a482130c040d241018eba069207fc731034903e63cb81a481ef1ccc0d2401b800a006a073c00507b1038600283d681bb001460940c9800a0f3a055c79b034902863c981a4813b14e40d240898a960692041c79f034901f62a781a480c7154c0d2405d80c6069202cc6e70349015600283ac80a7) (ReplayFast.packedGroup 5 0x260038619001e06dc3f7800905ce044c00980470086084a009c03b000e002417382b905c2018c30c80bb001e1fbc0018115020e059c35786b9140a398c110835901ca206402240098076001c0318009052606bc314800f036e1fbcb92800328a60b8c16e8113057208d430182b104260d8c023809f014d001e0d881af0366189c3118619001e06dc3f786530006035403c818b0cfa1a14346877d031e001c26f8017024a0064020810506b6004c021c6030bea0af2020c07905ea0c7c0894019836e0a649f78217008e08841824017801e5c9406a877d036e01e40d881b30c4e074408f400f801e0d9200ac18f0196005c00040078d76024a001c0072e4a000c1c540078006003c0ce830280070064001818f0109000e162803b003200540a48657007e01f400780c10322190c001815d077e4dd411f8007006f07dc00e4015801e005432b82fc802b005409c40198cae003c0218019058a01040258049006d0106162804107aa04e2020c0410085012e00782fc803300ec0218657007e01f4025811f03d607c402c91a7032200ec0be80188087195c027865701e2010c09787ef0182184c30882c5047e06840a9812b02b2075a021c04300a300ec3188657007e04dc015898c8087010c02b80f100a202e402e81e7076e0ebc04a80210746042402d405d81e20db202bc03b0c62195c01f8137131a01f402581eb000a07c402c91a70056064402b83d504d9015e037949706e5010e01d865700fa010c002805680b300ec00780f702ea065c18b837880af00ec0928123024e0a9c7d08f5701ee03fc1904043807618c432b803f026e263437880f100a2036402b8043007603c406082e9058a04c4321807b029203a410c93db0045010e02b8131007618c432b803f026e263437880d100860304162864302924f6c1e6405781e201443f7865701ae04f2028c03b0c62195c01f8137131a003c01583bf069e00bc1ce403783e20e72014c2c5036e086404a8318804b00140a5401980ce05bc00c8056802305ec04d8010801f003c427806b009d003e007837e802300940e48036800f00dc96b80072645003e00786a507160d14007c07500220144007863f0666016402e80290791017601d8161066501660bf8086801f0144008817f06ae00ec00783c902d20dd2007c03b01ee213c0c880590a66047c02e8003001d01760f383c6801f00ec415863901ee08fc263819303021b844ad89cf09de210c22587d3001d016601d884f0322079c1e3809d0202469c8d480970179014601d801102fe213c044805900a2064409e81451f4e0624010914a80a300ec008805106de0ecc0aa896913c6))) (q (q (ReplayFast.packedGroup 4 0xc000811703b9002e2818000800b0674000c0030076001407b800f0002025c208804d022e043c0db800b0d5e027c01881570e361c7c0c6801f01a6046c0c88803102a102c00a90b5001a02840f0400d839603f41008135027602b401e844124c9002e0018411004200140078147006a01dc127400580060034004804d000a00740058090800b00340028036801b00ec00680f7001e0004009801b0e3e025c00b80a501ea04f401b401784ae01e413b813e802b194cb2d82f504d601a2006c015000600ec07b800f0002004c00d804d00421a440e4823f005a003411686e4802b000c01d82c5029203dc00780010026006c38e869102ae14cc2088009027a170c00a822d00461b940108142802b03bcaf84013800600ec29980f7001e000420880090d6e1abc0108143005a08fc2fa80230023038c2e1400f800601341dd80cf0322008402d800900a5002e012800500210026001800901e21a9402a400985fe000a003c1f50007003cb92838b0006003c0f581f106da5f741bf4003800e003cb9282270c86000c1c580510719000e001801d001e0e4401087ef2e4a194c11f802703ee02640e4802d014a0a04005839a800f003c00381af03665c9400e8029025d000e00a8002800f18a4313800f2e4a001c0048025023e1e0c29882e328a5) (ReplayFast.packedGroup 3 0x18c401d401b8002307200cc00118ad005e0008de0802b00046ed400383da000a009c001199d00460008cd2801f0004648400d81360012005c00100bd0016001800103ea0a1a000c03b000200140318089066500260f28002800b000c01d800901e60012004c00925e20002004c00d000600040048121036e00e40058319014a00840c2824f066e036a004c0030076003c02681c90002104407b82bb0026002400283bb00210026000806b0012000c0f482148027000c02680fb000218fc32785f128d6057c0db81fd018d003e04b800102ae1a0c35d86af001a003c05e82bb022e000a007c7830242000401c831c801b)) (q (ReplayFast.packedGroup 2 0x600380f100060002005c03f00160b1400a801702920082000c011003e00fc0058137131a000401780230025002e00683330d4a002a00ec0f10001003600280f1000200340028027025a06dc0194005804a19b4002400d803a02940068098800300041ab4025800206a2011c02b007500869ba803a803f) (ReplayFast.packedGroup 1 0x201ac00d800900021a940074001800205fc002801c8003000400c802f0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40475 : (runProg 6 (evenMask 217) (s40475,get4 s40475 0) p40475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [17, 30] [40] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h70 h78 h87 h88 h90 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3082 124),(R Z7000 u70 70),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4010,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1611,Z4958,Z1611,Z1611⟩,⟨(R u107 Z2277 107),(R Z5691 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z174,Z3279,Z7261,Z174⟩,⟨(R Z1040 u88 88),(R (R Z4424 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1819 107),(R (R Z5236 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),Z5843,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3500,Z7545,(R u87 Z345 87)⟩,⟨(R u24 Z1214 24),Z4618,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1986,(R Z5361 u126 126),Z1986,Z1986⟩,⟨(R u124 Z2671 124),Z6502,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3733,Z7800,(R u16 Z570 16)⟩,⟨(R u124 Z1459 124),Z4812,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2094,(R (R Z5589 u26 26) u90 90),Z2094,Z2094⟩,⟨(R u87 Z2832 87),Z6844,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3101 124),(R Z7021 u70 70),(R u65 Z26 65)⟩,⟨Z932,Z4092,Z932,Z932⟩,⟨(R u24 (R u16 Z1639 16) 24),Z4997,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u109 Z2323 109),Z5746,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z190,Z3320,Z7414,Z190⟩,⟨(R u24 Z1096 24),(R (R Z4451 u26 26) u90 90),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z5972,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3551,Z7611,(R u24 (R u16 Z367 16) 24)⟩,⟨(R Z1275 u26 26),Z4708,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2025,Z5393,Z2025,Z2025⟩,⟨(R u113 Z2718 113),Z6672,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z615,Z3794,Z7836,Z615⟩,⟨Z1501,Z4848,Z1501,Z1501⟩,⟨Z2176,(R (R Z5607 u26 26) u90 90),Z2176,Z2176⟩,⟨(R u24 Z2860 24),Z6870,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3176,Z7086,(R u1 Z44 1)⟩,⟨Z986,Z4214,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5022,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z5769,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z257,Z3375,Z7458,Z257⟩,⟨Z1112,Z4500,Z1112,Z1112⟩,⟨Z1888,(R Z5283 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z6100 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3613,Z7741,(R u65 Z440 65)⟩,⟨Z1385,Z4746,Z1385,Z1385⟩,⟨Z2056,(R (R Z5436 u26 26) u90 90),Z2056,Z2056⟩,⟨Z2763,Z6739,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z703 78),Z3845,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4875,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z5625 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u88 88),(R Z6904 u70 70),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3246,Z7157,(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),(R (R Z4318 u26 26) u90 90),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1772,(R (R Z5195 u26 26) u90 90),Z1772,Z1772⟩,⟨(R Z2483 u80 80),Z5797,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z324 u23 23),Z3460,Z7492,(R Z324 u23 23)⟩,⟨(R u87 Z1187 87),Z4568,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1953,(R (R Z5341 u26 26) u90 90),Z1953,Z1953⟩,⟨Z2628,Z6350,Z2628,Z2628⟩⟩,⟨⟨(R Z509 u90 90),Z3677,Z7777,(R Z509 u90 90)⟩,⟨Z1413,Z4788,Z1413,Z1413⟩,⟨Z2078,(R Z5479 u126 126),Z2078,Z2078⟩,⟨Z2804,Z6796,Z2804,Z2804⟩⟩,⟨⟨Z776,Z3883,Z776,Z776⟩,⟨Z1584,Z4927,Z1584,Z1584⟩,⟨(R u107 Z2241 107),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2975 124),(R Z6944 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3089 124),(R Z7004 u70 70),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4036,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1615 87),Z4965,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2306 45),Z5710,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z178,(R u124 Z3296 124),Z7289,Z178⟩,⟨(R Z1063 u23 23),(R (R Z4430 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1833,(R (R Z5240 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R Z5855 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3517,Z7560,Z354⟩,⟨(R u24 Z1218 24),(R Z4644 u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1993 u70 70),Z5372,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2677,Z6554,Z2677,Z2677⟩⟩,⟨⟨(R u16 Z582 16),Z3756,Z7811,(R u16 Z582 16)⟩,⟨Z1468,(R (R Z4829 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2098,(R (R Z5593 u26 26) u90 90),Z2098,Z2098⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3105,(R Z7031 u70 70),(R u65 Z30 65)⟩,⟨Z956,Z4104,Z956,Z956⟩,⟨(R u24 Z1643 24),Z5007,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u109 Z2327 109),Z5754,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3324,Z7440,Z194⟩,⟨Z1100,(R (R Z4456 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1873,(R Z5266 u126 126),Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3572,Z7627,(R u24 Z372 24)⟩,⟨Z1293,Z4720,Z1293,Z1293⟩,⟨Z2043,Z5403,Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z6713 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3810,Z7841,(R u45 Z634 45)⟩,⟨Z1509,Z4852,Z1509,Z1509⟩,⟨Z2201,(R (R Z5611 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2869,Z6874,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3182,Z7137,(R u65 Z65 65)⟩,⟨Z992,Z4232,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5028,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5774,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z270,Z3382,Z7464,Z270⟩,⟨Z1120,Z4520,Z1120,Z1120⟩,⟨(R u45 Z1898 45),Z5293,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2588 49),Z6202,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3637,Z7755,Z459⟩,⟨Z1391,Z4768,Z1391,Z1391⟩,⟨Z2060,(R (R (R Z5441 u26 26) u90 90) u126 126),Z2060,Z2060⟩,⟨Z2773,Z6751,Z2773,Z2773⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3861,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1547,Z4884,Z1547,Z1547⟩,⟨(R u107 Z2227 107),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),(R Z6916 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3260,Z7162,(R u65 Z128 65)⟩,⟨Z1018,Z4336,Z1018,Z1018⟩,⟨Z1779,(R Z5206 u126 126),Z1779,Z1779⟩,⟨(R u49 Z2490 49),Z5810,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3465,Z7527,Z330⟩,⟨(R u87 Z1191 87),Z4576,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1961,(R (R Z5345 u26 26) u90 90),Z1961,Z1961⟩,⟨(R Z2649 u60 60),Z6406,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),Z3684,Z7782,(R u43 Z531 43)⟩,⟨Z1430,Z4794,Z1430,Z1430⟩,⟨Z2082,Z5484,Z2082,Z2082⟩,⟨(R Z2812 u23 23),Z6801,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u16 Z785 16),Z3954,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1599,Z4933,Z1599,Z1599⟩,⟨(R u43 Z2246 43),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),(R Z6955 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3093 124),(R Z7008 u70 70),(R u1 Z18 1)⟩,⟨Z906,Z4062,Z906,Z906⟩,⟨Z1621,(R (R Z4982 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u109 Z2313 109),Z5716,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,(R u124 Z3307 124),Z7404,Z182⟩,⟨(R u87 Z1071 87),(R (R Z4438 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1853,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R Z5862 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3525,Z7589,(R u16 Z358 16)⟩,⟨(R u24 (R Z1222 u23 23) 24),Z4680,(R u24 (R Z1222 u23 23) 24),(R u24 (R Z1222 u23 23) 24)⟩,⟨Z2003,Z5376,Z2003,Z2003⟩,⟨(R u49 Z2688 49),Z6590,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z594,Z3761,Z7819,Z594⟩,⟨Z1489,(R (R Z4833 u26 26) u90 90),Z1489,Z1489⟩,⟨Z2102,(R (R Z5598 u26 26) u90 90),Z2102,Z2102⟩,⟨(R u24 Z2849 24),Z6855,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3143 109),(R Z7036 u70 70),(R u1 Z36 1)⟩,⟨Z960,Z4192,Z960,Z960⟩,⟨Z1664,Z5013,Z1664,Z1664⟩,⟨(R u45 Z2331 45),(R Z5759 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3337,Z7449,(R u1 Z206 1)⟩,⟨Z1104,(R (R Z4468 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1878,Z5270,Z1878,Z1878⟩,⟨(R u113 Z2550 113),Z6010,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3581,Z7704,(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1304 u90 90),Z4735,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2048,(R Z5413 u126 126),Z2048,Z2048⟩,⟨Z2746,(R Z6722 u70 70),Z2746,Z2746⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3817,Z7847,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1516,Z4860,Z1516,Z1516⟩,⟨Z2205,(R (R Z5616 u26 26) u90 90),Z2205,Z2205⟩,⟨Z2878,(R Z6886 u70 70),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3220,Z7141,(R Z87 u70 70)⟩,⟨(R u24 Z996 24),(R Z4248 u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1744,Z5042,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5781 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z300,Z3413,Z7471,Z300⟩,⟨Z1139,Z4536,Z1139,Z1139⟩,⟨(R u109 Z1924 109),Z5303,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z6312,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3653,Z7765,(R (R Z485 u14 14) u26 26)⟩,⟨Z1397,Z4774,Z1397,Z1397⟩,⟨Z2064,Z5447,Z2064,Z2064⟩,⟨(R Z2782 u126 126),Z6784,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z724,Z3874,Z724,Z724⟩,⟨(R (R Z1567 u90 90) u126 126),Z4897,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2232 107),(R (R Z5634 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z6936 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z159,Z3264,Z7193,Z159⟩,⟨Z1025,Z4344,Z1025,Z1025⟩,⟨Z1784,Z5213,Z1784,Z1784⟩,⟨(R u49 Z2496 49),Z5818,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3472,Z7532,(R u87 Z334 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4588,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1966,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1966,Z1966⟩,⟨(R Z2654 u60 60),Z6418,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),Z3708,Z7787,(R u107 Z548 107)⟩,⟨Z1445,(R (R Z4800 u26 26) u90 90),Z1445,Z1445⟩,⟨Z2086,Z5490,Z2086,Z2086⟩,⟨Z2818,Z6809,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z795 16),Z3990,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u87 Z1603 87),Z4941,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2269 107),Z5662,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6962 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3097 124),(R Z7013 u70 70),(R u65 Z22 65)⟩,⟨Z922,Z4076,Z922,Z922⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (R Z4986 u26 26) u90 90),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 Z2317 109),Z5731,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z186,(R Z3314 u126 126),Z7408,Z186⟩,⟨(R u87 Z1083 87),(R (R Z4446 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1860,Z5253,Z1860,Z1860⟩,⟨(R u113 Z2521 113),(R Z5871 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3546,Z7600,(R u24 Z363 24)⟩,⟨(R u24 (R Z1226 u23 23) 24),Z4696,(R u24 (R Z1226 u23 23) 24),(R u24 (R Z1226 u23 23) 24)⟩,⟨Z2017,Z5381,Z2017,Z2017⟩,⟨(R u113 Z2708 113),Z6600,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z607,Z3769,Z7827,Z607⟩,⟨Z1496,Z4838,Z1496,Z1496⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5602 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2855 24),Z6860,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3151 109),Z7075,(R u1 Z40 1)⟩,⟨(R u87 Z969 87),(R (R Z4204 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5017,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u45 Z2337 45),Z5764,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3357,Z7454,(R u65 Z233 65)⟩,⟨(R u24 Z1108 24),Z4492,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1884,(R Z5275 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z6052 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3595,Z7736,Z406⟩,⟨Z1362,Z4741,Z1362,Z1362⟩,⟨Z2052,(R (R Z5432 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2754,(R Z6727 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u109 Z659 109),Z3826,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1521,Z4867,Z1521,Z1521⟩,⟨(R u43 Z2213 43),(R (R Z5620 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u88 88),(R Z6895 u70 70),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3236,Z7147,(R u1 Z100 1)⟩,⟨(R u24 Z1001 24),Z4266,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1756,Z5050,Z1756,Z1756⟩,⟨(R u16 Z2455 16),(R Z5788 u126 126),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z318,Z3432,Z7479,Z318⟩,⟨(R Z1146 u70 70),Z4556,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1936 109),Z5309,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2614 113),Z6330,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3665,Z7772,(R u78 Z496 78)⟩,⟨Z1409,(R Z4782 u126 126),Z1409,Z1409⟩,⟨Z2068,Z5473,Z2068,Z2068⟩,⟨(R Z2786 u126 126),Z6788,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z3878,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1576,Z4921,Z1576,Z1576⟩,⟨(R u107 Z2237 107),(R (R Z5639 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6940 u70 70),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z166,Z3272,Z7217,Z166⟩,⟨Z1035,Z4356,Z1035,Z1035⟩,⟨(R u43 Z1801 43),Z5218,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2505 49),Z5831,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z341,Z3493,Z7536,Z341⟩,⟨(R (R u87 Z1199 87) u88 88),Z4600,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1975,Z5355,Z1975,Z1975⟩,⟨Z2664,Z6434,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z557 107),Z3716,Z7792,(R u107 Z557 107)⟩,⟨(R u124 Z1449 124),Z4805,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2090,Z5502,Z2090,Z2090⟩,⟨(R u87 Z2822 87),Z6839,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R Z3999 u26 26) u90 90),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨(R u87 Z1607 87),(R (R Z4953 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2273 107),Z5667,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R Z6970 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3083 124),(R Z7001 u70 70),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4012,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1612 87),Z4959,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5701,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z175,Z3280,Z7264,Z175⟩,⟨(R Z1041 u88 88),(R (R Z4426 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 Z1827 107),(R (R Z5237 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R Z5848 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3501,Z7548,(R u87 Z346 87)⟩,⟨(R u24 Z1215 24),Z4624,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1990,Z5362,Z1990,Z1990⟩,⟨(R u124 Z2672 124),Z6538,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3735,Z7808,(R u16 Z576 16)⟩,⟨(R Z1460 u90 90),(R (R Z4826 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2095,(R (R Z5590 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u87 Z2833 87),Z6845,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3102 124),(R Z7023 u70 70),(R u65 Z27 65)⟩,⟨(R Z933 u90 90),Z4096,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u24 Z1640 24),(R Z5000 u126 126),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨(R u109 Z2324 109),(R Z5748 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3321,Z7415,Z191⟩,⟨(R u24 Z1097 24),(R (R Z4452 u26 26) u90 90),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1867,Z5260,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z5976,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3553,Z7617,(R u16 Z368 16)⟩,⟨(R Z1276 u26 26),(R Z4714 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2028,(R Z5395 u126 126),Z2028,Z2028⟩,⟨(R u113 Z2719 113),Z6688,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3795,Z7837,(R Z616 u80 80)⟩,⟨Z1503,Z4849,Z1503,Z1503⟩,⟨Z2177,(R (R Z5608 u26 26) u90 90),Z2177,Z2177⟩,⟨Z2861,Z6871,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3179,Z7101,(R u1 Z45 1)⟩,⟨Z989,Z4216,Z989,Z989⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5023,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5770,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z263,Z3376,Z7459,Z263⟩,⟨Z1113,(R Z4508 u126 126),Z1113,Z1113⟩,⟨Z1889,Z5284,Z1889,Z1889⟩,⟨Z2574,Z6118,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3620,Z7743,(R u65 Z446 65)⟩,⟨Z1387,Z4747,Z1387,Z1387⟩,⟨Z2057,(R (R Z5437 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2764,Z6740,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z716 78),Z3847,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1541 u26 26),Z4876,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u43 Z2224 43),(R (R Z5626 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,(R Z6908 u70 70),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3252,Z7159,(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),(R (R Z4320 u26 26) u90 90),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1774,Z5196,Z1774,Z1774⟩,⟨(R Z2484 u80 80),Z5798,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z325 u23 23),Z3462,Z7522,(R Z325 u23 23)⟩,⟨(R u87 Z1188 87),Z4570,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1955,(R (R Z5342 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2634,Z6364,Z2634,Z2634⟩⟩,⟨⟨Z512,Z3680,Z7778,Z512⟩,⟨Z1418,Z4789,Z1418,Z1418⟩,⟨Z2079,Z5480,Z2079,Z2079⟩,⟨(R Z2809 u23 23),Z6797,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u16 Z782 16),Z3884,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1585,Z4928,Z1585,Z1585⟩,⟨Z2242,(R (R Z5646 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u124 Z2986 124),(R Z6945 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3090 124),(R Z7005 u70 70),(R u1 Z11 1)⟩,⟨Z883,(R Z4044 u126 126),Z883,Z883⟩,⟨(R u87 Z1616 87),(R (R Z4979 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2307 45),Z5712,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z179,(R u124 Z3297 124),Z7401,Z179⟩,⟨(R Z1064 u23 23),(R (R Z4432 u26 26) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1837,(R (R Z5241 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3519,Z7563,(R u16 Z355 16)⟩,⟨(R u24 Z1219 24),Z4656,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1994 u70 70),Z5373,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2681,Z6578,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z584 16),Z3758,Z7812,(R u16 Z584 16)⟩,⟨Z1471,(R (R Z4830 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2099,(R (R Z5594 u26 26) u90 90),Z2099,Z2099⟩,⟨Z2843,Z6851,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3108 45),(R Z7032 u70 70),(R u65 Z32 65)⟩,⟨(R Z957 u23 23),Z4108,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u24 (R u16 Z1645 16) 24),Z5008,(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u109 Z2328 109),Z5755,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3325,Z7445,(R u1 Z195 1)⟩,⟨Z1101,(R (R (R Z4462 u26 26) u90 90) u126 126),Z1101,Z1101⟩,⟨Z1875,Z5267,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z5996,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3574,Z7629,(R u24 (R u16 Z373 16) 24)⟩,⟨Z1296,(R Z4730 u126 126),Z1296,Z1296⟩,⟨Z2044,Z5408,Z2044,Z2044⟩,⟨Z2731,(R Z6716 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z637 45),Z3811,Z7842,(R u45 Z637 45)⟩,⟨Z1513,Z4854,Z1513,Z1513⟩,⟨Z2202,(R (R Z5612 u26 26) u90 90),Z2202,Z2202⟩,⟨Z2872,Z6875,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3183,Z7138,(R u65 Z69 65)⟩,⟨Z993,Z4236,Z993,Z993⟩,⟨Z1731,Z5031,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5777 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3384,Z7465,(R Z271 u14 14)⟩,⟨Z1126,Z4524,Z1126,Z1126⟩,⟨(R u45 Z1904 45),(R Z5296 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2590 49),Z6296,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z474,Z3639,Z7758,Z474⟩,⟨Z1392,Z4769,Z1392,Z1392⟩,⟨Z2061,(R (R Z5442 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2776,Z6758,Z2776,Z2776⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z3866,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u78 Z1548 78),Z4885,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2228 107),(R (R Z5631 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R Z6932 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3261,Z7169,(R u65 Z130 65)⟩,⟨Z1019,Z4338,Z1019,Z1019⟩,⟨Z1780,(R (R Z5209 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2491 49),(R Z5812 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z3467,Z7528,Z331⟩,⟨(R u87 Z1192 87),(R Z4582 u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1962,(R (R Z5346 u26 26) u90 90),Z1962,Z1962⟩,⟨(R Z2650 u60 60),Z6410,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),Z3686,Z7783,(R u107 Z542 107)⟩,⟨(R (R Z1435 u26 26) u60 60),Z4795,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2083,(R Z5486 u126 126),Z2083,Z2083⟩,⟨Z2815,Z6803,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z786 16),Z3976,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u87 Z1600 87),(R Z4935 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 Z2247 43),Z5653,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R Z6958 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3094 124),(R Z7010 u70 70),(R u65 Z19 65)⟩,⟨(R Z907 u26 26),Z4064,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,(R (R Z4983 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2314 109),Z5720,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z183,(R u124 Z3308 124),Z7405,Z183⟩,⟨(R u87 Z1072 87),(R (R Z4440 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1856,(R (R Z5246 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z5864 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3531,Z7593,(R u24 Z359 24)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R Z4688 u126 126),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2006,Z5377,Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z6597,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z599,Z3762,Z7820,Z599⟩,⟨Z1490,(R (R Z4834 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5599 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2850 24),Z6857,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3145 109),Z7047,(R u1 Z37 1)⟩,⟨(R Z962 u23 23),Z4194,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5014,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u45 Z2332 45),Z5760,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3351,Z7450,(R u1 Z207 1)⟩,⟨Z1105,Z4472,Z1105,Z1105⟩,⟨Z1879,Z5271,Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z6042 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3582,Z7729,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1305 u90 90),Z4736,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2049,Z5414,Z2049,Z2049⟩,⟨Z2748,(R Z6723 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3818,Z7850,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1517,Z4863,Z1517,Z1517⟩,⟨Z2206,(R (R Z5617 u26 26) u90 90),Z2206,Z2206⟩,⟨Z2880,(R Z6888 u70 70),Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z88,Z3232,Z7142,Z88⟩,⟨Z997,Z4252,Z997,Z997⟩,⟨Z1749,(R Z5045 u126 126),Z1749,Z1749⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5782,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z305,Z3415,Z7474,Z305⟩,⟨(R (R Z1142 u70 70) u88 88),Z4540,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z1925 109),(R Z5305 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),Z6314,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3654,Z7769,(R u78 Z486 78)⟩,⟨Z1403,Z4775,Z1403,Z1403⟩,⟨Z2065,Z5455,Z2065,Z2065⟩,⟨Z2783,Z6785,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z732 16),Z3875,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1572,(R Z4899 u126 126),Z1572,Z1572⟩,⟨(R u107 Z2233 107),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z6937 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z161,Z3266,Z7195,Z161⟩,⟨Z1029,Z4350,Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z5214,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2497 49),Z5819,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z335,Z3488,Z7533,Z335⟩,⟨(R (R u87 Z1196 87) u88 88),Z4592,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1967,(R (R Z5351 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u124 Z2659 124),Z6422,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3710,Z7788,(R u107 Z551 107)⟩,⟨(R u124 Z1446 124),Z4801,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2087,Z5494,Z2087,Z2087⟩,⟨Z2819,Z6812,Z2819,Z2819⟩⟩,⟨⟨(R u16 Z796 16),Z3992,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1604,Z4942,Z1604,Z1604⟩,⟨(R u107 Z2270 107),Z5664,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6963 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3098 124),(R Z7015 u70 70),(R u65 Z23 65)⟩,⟨Z925,Z4080,Z925,Z925⟩,⟨(R u24 Z1634 24),(R (R Z4987 u26 26) u90 90),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u109 Z2320 109),(R Z5736 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z187,Z3317,Z7410,Z187⟩,⟨(R u87 Z1084 87),(R (R Z4448 u26 26) u90 90),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1862,(R Z5256 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2523 49),Z5903,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3547,Z7601,(R u16 Z364 16)⟩,⟨(R u24 Z1227 24),(R Z4702 u126 126),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2018,Z5384,Z2018,Z2018⟩,⟨(R u113 Z2712 113),Z6602,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3773,Z7829,(R Z612 u80 80)⟩,⟨Z1497,Z4839,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5603 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2856 24),Z6862,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3153 u126 126),Z7076,(R u1 Z41 1)⟩,⟨(R u87 Z979 87),Z4206,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z5019 u126 126),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u109 Z2356 109),(R Z5766 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3359,Z7455,(R u65 Z237 65)⟩,⟨(R u24 Z1109 24),Z4494,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1885,Z5276,Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R Z6066 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3598,Z7737,(R u1 Z414 1)⟩,⟨Z1365,Z4742,Z1365,Z1365⟩,⟨Z2053,(R (R Z5433 u26 26) u90 90),Z2053,Z2053⟩,⟨Z2756,(R Z6730 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u109 Z660 109),Z3828,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1523,Z4868,Z1523,Z1523⟩,⟨(R u43 Z2216 43),(R (R Z5621 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),(R Z6897 u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3237,Z7152,(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),Z4274,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1768,(R Z5052 u126 126),Z1768,Z1768⟩,⟨Z2456,Z5789,Z2456,Z2456⟩⟩,⟨⟨(R Z321 u23 23),Z3433,Z7482,(R Z321 u23 23)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4558,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1939,(R Z5312 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z6332,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3671,Z7773,(R u78 Z498 78)⟩,⟨Z1410,Z4783,Z1410,Z1410⟩,⟨Z2069,Z5474,Z2069,Z2069⟩,⟨Z2787,Z6789,Z2787,Z2787⟩⟩,⟨⟨(R Z773 u80 80),Z3880,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1578,Z4922,Z1578,Z1578⟩,⟨(R u107 Z2238 107),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6941 u70 70),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z167,Z3273,Z7226,Z167⟩,⟨(R Z1036 u88 88),(R Z4364 u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z1802 43),(R Z5220 u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2506 113),(R Z5833 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3495,Z7537,(R u87 Z342 87)⟩,⟨(R u87 Z1200 87),Z4604,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1980,Z5356,Z1980,Z1980⟩,⟨(R u124 Z2665 124),Z6438,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3719,Z7793,(R u107 Z558 107)⟩,⟨Z1456,Z4806,Z1456,Z1456⟩,⟨Z2091,(R Z5504 u126 126),Z2091,Z2091⟩,⟨(R u87 Z2823 87),Z6840,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4000 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1608,Z4954,Z1608,Z1608⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5671,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3044 107),(R Z6992 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3085 124),(R Z7002 u70 70),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4020,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1613 87),Z4961,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2299 45),(R Z5707 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3284,Z7269,Z176⟩,⟨Z1042,(R (R Z4428 u26 26) u90 90),Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R (R Z5238 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),Z5849,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z348,Z3505,Z7552,Z348⟩,⟨(R u24 Z1216 24),Z4632,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1991 u70 70),Z5363,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2673,Z6552,Z2673,Z2673⟩⟩,⟨⟨(R u16 Z577 16),Z3737,Z7809,(R u16 Z577 16)⟩,⟨Z1466,(R (R Z4827 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2096,(R (R Z5591 u26 26) u90 90),Z2096,Z2096⟩,⟨Z2834,Z6847,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3103 124),(R Z7026 u70 70),(R u65 Z28 65)⟩,⟨(R Z934 u90 90),Z4100,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1641 16),Z5002,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 Z2325 109),Z5749,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z192,Z3322,Z7419,Z192⟩,⟨(R u24 Z1098 24),(R (R Z4454 u26 26) u90 90),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1869,Z5261,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z5978,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3555,Z7619,(R u24 Z369 24)⟩,⟨(R Z1278 u26 26),(R Z4716 u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2029,Z5396,Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z6697,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3799,Z7838,(R Z617 u80 80)⟩,⟨Z1506,Z4850,Z1506,Z1506⟩,⟨Z2178,(R (R Z5609 u26 26) u90 90),Z2178,Z2178⟩,⟨Z2867,Z6872,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3180,Z7122,(R u65 Z63 65)⟩,⟨(R u24 Z990 24),Z4220,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5024,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5772 u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3378,Z7460,(R Z268 u14 14)⟩,⟨Z1114,Z4512,Z1114,Z1114⟩,⟨Z1890,Z5287,Z1890,Z1890⟩,⟨(R u49 Z2576 49),Z6148,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3632,Z7744,(R u65 Z449 65)⟩,⟨Z1388,(R Z4749 u126 126),Z1388,Z1388⟩,⟨Z2058,(R (R Z5438 u26 26) u90 90),Z2058,Z2058⟩,⟨Z2770,Z6742,Z2770,Z2770⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z3848,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R Z1544 u14 14) u26 26),Z4878,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2225 43),(R (R Z5627 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z6910 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3255,Z7160,(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),Z4324,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1775,Z5198,Z1775,Z1775⟩,⟨(R Z2485 u80 80),Z5807,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z328,Z3463,Z7525,Z328⟩,⟨(R u87 Z1189 87),Z4572,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1956,(R (R Z5343 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2640,Z6368,Z2640,Z2640⟩⟩,⟨⟨(R u43 Z519 43),Z3682,Z7779,(R u43 Z519 43)⟩,⟨Z1419,Z4791,Z1419,Z1419⟩,⟨Z2080,Z5481,Z2080,Z2080⟩,⟨(R Z2810 u23 23),Z6798,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u16 Z783 16),Z3885,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1588,Z4931,Z1588,Z1588⟩,⟨(R u43 Z2243 43),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6949 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3091 124),(R Z7006 u70 70),(R u1 Z12 1)⟩,⟨(R Z904 u26 26),Z4048,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1617,(R (R Z4980 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u45 Z2309 45),Z5713,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z180,Z3298,Z7402,Z180⟩,⟨(R Z1065 u23 23),(R (R Z4434 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,(R (R Z5242 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z5858 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3521,Z7565,(R u24 Z356 24)⟩,⟨(R u24 Z1220 24),(R Z4668 u126 126),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R Z1995 u70 70),Z5374,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z589,Z3759,Z7814,Z589⟩,⟨Z1477,(R (R Z4831 u26 26) u90 90),Z1477,Z1477⟩,⟨Z2100,(R (R (R Z5596 u26 26) u90 90) u126 126),Z2100,Z2100⟩,⟨(R u24 Z2844 24),Z6852,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z3115 45),(R Z7033 u70 70),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),(R Z4116 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1652,(R Z5010 u126 126),Z1652,Z1652⟩,⟨Z2329,Z5756,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3326,Z7447,(R u1 Z200 1)⟩,⟨Z1102,(R (R (R Z4464 u26 26) u90 90) u126 126),Z1102,Z1102⟩,⟨Z1876,Z5268,Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6006,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,Z3575,Z7632,Z386⟩,⟨(R Z1301 u90 90),(R Z4732 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2046,(R Z5410 u126 126),Z2046,Z2046⟩,⟨Z2734,(R Z6718 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u45 Z638 45),Z3813,Z7843,(R u45 Z638 45)⟩,⟨Z1514,Z4858,Z1514,Z1514⟩,⟨Z2203,(R (R Z5613 u26 26) u90 90),Z2203,Z2203⟩,⟨Z2874,Z6878,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3184,Z7139,(R u65 Z70 65)⟩,⟨(R u24 Z994 24),Z4240,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1742,Z5032,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5778,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3388,Z7467,(R Z272 u14 14)⟩,⟨Z1128,Z4532,Z1128,Z1128⟩,⟨Z1913,Z5298,Z1913,Z1913⟩,⟨(R u49 Z2591 49),Z6298,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3641,Z7759,(R (R Z480 u14 14) u26 26)⟩,⟨Z1393,(R (R Z4771 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2062,Z5443,Z2062,Z2062⟩,⟨Z2779,Z6760,Z2779,Z2779⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z3868,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1553 78),Z4894,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2229 107),(R (R Z5632 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z6933 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z141,Z3262,Z7188,Z141⟩,⟨Z1023,Z4340,Z1023,Z1023⟩,⟨Z1781,Z5210,Z1781,Z1781⟩,⟨(R u49 Z2492 49),Z5813,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3470,Z7530,(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(R Z4584 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1963,(R (R Z5347 u26 26) u90 90),Z1963,Z1963⟩,⟨Z2651,Z6414,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z545 107),Z3688,Z7784,(R u107 Z545 107)⟩,⟨(R (R Z1436 u26 26) u60 60),(R Z4797 u126 126),(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨Z2084,Z5487,Z2084,Z2084⟩,⟨Z2816,Z6805,Z2816,Z2816⟩⟩,⟨⟨(R u16 Z787 16),Z3984,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1601,(R (R Z4939 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u43 Z2249 43),Z5658,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6960 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3095 124),(R Z7011 u70 70),(R u65 Z20 65)⟩,⟨(R Z908 u26 26),(R (R Z4070 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u24 Z1627 24),(R (R Z4984 u26 26) u90 90),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 Z2315 109),(R Z5723 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z184,(R u124 Z3309 124),Z7406,Z184⟩,⟨Z1076,(R (R Z4442 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1858,Z5247,Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z5865,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3533,Z7598,Z360⟩,⟨(R u24 (R Z1224 u23 23) 24),Z4692,(R u24 (R Z1224 u23 23) 24),(R u24 (R Z1224 u23 23) 24)⟩,⟨Z2009,Z5378,Z2009,Z2009⟩,⟨(R u49 Z2699 49),Z6598,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z605,Z3763,Z7822,Z605⟩,⟨Z1493,(R (R (R Z4836 u26 26) u90 90) u126 126),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5600 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z6858,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3147 109),Z7068,(R u1 Z38 1)⟩,⟨(R u87 Z967 87),Z4196,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1673 u88 88),Z5015,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u45 Z2334 45),Z5761,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3352,Z7452,(R u65 Z231 65)⟩,⟨(R u24 Z1106 24),Z4476,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1881,Z5272,Z1881,Z1881⟩,⟨(R u113 Z2552 113),(R Z6044 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3589,Z7733,(R (R Z404 u80 80) u88 88)⟩,⟨Z1360,(R (R Z4738 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2050,(R Z5417 u126 126),Z2050,Z2050⟩,⟨Z2749,(R Z6724 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3823,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1518,Z4864,Z1518,Z1518⟩,⟨(R u43 Z2210 43),(R (R Z5618 u26 26) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2883,(R Z6892 u70 70),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3234,Z7144,(R u1 Z89 1)⟩,⟨Z999,(R (R Z4262 u26 26) u90 90),Z999,Z999⟩,⟨Z1754,Z5047,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5784 u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z309,Z3417,Z7476,Z309⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4548 u126 126),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z1930 109),Z5306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z6316,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,Z3656,Z7770,Z489⟩,⟨Z1407,Z4779,Z1407,Z1407⟩,⟨Z2066,Z5457,Z2066,Z2066⟩,⟨(R Z2784 u126 126),Z6786,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z750,Z3876,Z750,Z750⟩,⟨Z1573,Z4900,Z1573,Z1573⟩,⟨(R u107 Z2234 107),(R (R Z5637 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2952,(R Z6938 u70 70),Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z162,Z3267,Z7198,Z162⟩,⟨Z1030,Z4352,Z1030,Z1030⟩,⟨(R u43 Z1792 43),Z5215,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2499 49),Z5828,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3489,Z7534,(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4594,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1969,Z5353,Z1969,Z1969⟩,⟨(R u124 Z2662 124),Z6426,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3712,Z7790,(R u107 Z554 107)⟩,⟨Z1447,Z4802,Z1447,Z1447⟩,⟨Z2088,Z5499,Z2088,Z2088⟩,⟨(R u87 Z2820 87),Z6814,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z3997 u26 26) u90 90),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1605,Z4944,Z1605,Z1605⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5665,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3037 107),(R Z6965 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3099 124),(R Z7016 u70 70),(R u65 Z24 65)⟩,⟨(R Z930 u90 90),Z4084,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u24 Z1636 24),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 Z2321 109),Z5737,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z188,Z3318,Z7412,Z188⟩,⟨Z1093,(R (R Z4449 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1863,Z5257,Z1863,Z1863⟩,⟨(R u49 Z2524 49),Z5960,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3548,Z7604,(R u24 Z365 24)⟩,⟨Z1266,(R Z4704 u126 126),Z1266,Z1266⟩,⟨Z2020,Z5385,Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z6613,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3774,Z7833,(R Z613 u80 80)⟩,⟨Z1498,Z4842,Z1498,Z1498⟩,⟨Z2155,(R (R Z5604 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u24 Z2858 24),Z6863,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3169,Z7078,(R u1 Z42 1)⟩,⟨(R u87 Z980 87),Z4208,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1677 u80 80) u88 88),Z5020,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u109 Z2357 109),Z5767,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3372,Z7456,(R u65 Z239 65)⟩,⟨(R u24 Z1110 24),Z4496,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1886,Z5278,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z6068 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3601,Z7738,(R u65 Z434 65)⟩,⟨Z1371,Z4743,Z1371,Z1371⟩,⟨Z2054,(R (R Z5434 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2757,Z6733,Z2757,Z2757⟩⟩,⟨⟨(R u109 Z663 109),Z3829,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1528,Z4869,Z1528,Z1528⟩,⟨(R u43 Z2217 43),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u88 88),(R Z6900 u70 70),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3239,Z7154,(R u65 Z116 65)⟩,⟨Z1003,Z4276,Z1003,Z1003⟩,⟨Z1769,Z5053,Z1769,Z1769⟩,⟨Z2478,Z5791,Z2478,Z2478⟩⟩,⟨⟨Z322,Z3434,Z7483,Z322⟩,⟨(R u87 Z1185 87),Z4560,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1943,(R (R Z5314 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z6334,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3672,Z7775,Z500⟩,⟨Z1411,(R (R Z4786 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2076,Z5476,Z2076,Z2076⟩,⟨Z2795,Z6790,Z2795,Z2795⟩⟩,⟨⟨(R Z774 u80 80),Z3881,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1579,(R (R Z4924 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u107 Z2239 107),(R (R Z5642 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),(R Z6942 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨Z172,Z3274,Z7249,Z172⟩,⟨(R Z1037 u88 88),Z4368,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z1815 107),Z5221,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),Z5834,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3496,Z7538,(R u87 Z343 87)⟩,⟨(R u24 Z1212 24),Z4608,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1981,Z5357,Z1981,Z1981⟩,⟨(R u124 Z2669 124),Z6442,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z559,Z3721,Z7795,Z559⟩,⟨(R u124 Z1457 124),Z4809,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2092,(R (R Z5587 u26 26) u90 90),Z2092,Z2092⟩,⟨(R u87 Z2828 87),Z6842,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4004,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1609 87),Z4955,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u107 Z2275 107),(R Z5678 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3079 124),(R Z6993 u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3087 124),(R Z7003 u70 70),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4032,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1614,Z4962,Z1614,Z1614⟩,⟨(R u45 Z2300 45),Z5709,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z177,(R u124 Z3295 124),Z7279,Z177⟩,⟨Z1062,(R (R Z4429 u26 26) u90 90),Z1062,Z1062⟩,⟨(R u107 Z1830 107),(R (R Z5239 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R Z5852 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3506,Z7557,Z353⟩,⟨(R u24 Z1217 24),Z4636,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z1992 u70 70),Z5368,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u124 Z2674 124),Z6553,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z579,Z3739,Z7810,Z579⟩,⟨Z1467,(R (R Z4828 u26 26) u90 90),Z1467,Z1467⟩,⟨Z2097,(R (R Z5592 u26 26) u90 90),Z2097,Z2097⟩,⟨Z2840,Z6849,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3104 124),(R Z7027 u70 70),(R u65 Z29 65)⟩,⟨Z936,Z4102,Z936,Z936⟩,⟨(R u24 (R u16 Z1642 16) 24),Z5003,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u109 Z2326 109),Z5753,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z193,Z3323,Z7422,Z193⟩,⟨(R u24 Z1099 24),(R (R Z4455 u26 26) u90 90),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1870,Z5263,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z5990,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3557,Z7623,(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1279 u26 26),Z4718,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2032,Z5399,Z2032,Z2032⟩,⟨(R u113 Z2725 113),Z6708,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,Z3800,Z7839,Z618⟩,⟨Z1507,Z4851,Z1507,Z1507⟩,⟨Z2196,(R (R Z5610 u26 26) u90 90),Z2196,Z2196⟩,⟨Z2868,Z6873,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3181,Z7133,(R u65 Z64 65)⟩,⟨Z991,Z4224,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5027 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5773,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3380,Z7463,(R Z269 u14 14)⟩,⟨Z1115,Z4516,Z1115,Z1115⟩,⟨(R u45 Z1892 45),(R Z5290 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3635,Z7754,Z455⟩,⟨Z1390,Z4750,Z1390,Z1390⟩,⟨Z2059,(R (R Z5439 u26 26) u90 90),Z2059,Z2059⟩,⟨Z2772,Z6747,Z2772,Z2772⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z3854,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1545 u14 14) u26 26),Z4879,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z5628 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),(R Z6913 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3258,Z7161,(R u65 Z127 65)⟩,⟨Z1017,Z4334,Z1017,Z1017⟩,⟨Z1778,Z5203,Z1778,Z1778⟩,⟨(R Z2486 u80 80),(R Z5809 u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u87 Z329 87),Z3464,Z7526,(R u87 Z329 87)⟩,⟨(R u87 Z1190 87),Z4574,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1959,(R (R Z5344 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2647,Z6384,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z522 43),Z3683,Z7781,(R u43 Z522 43)⟩,⟨Z1421,Z4792,Z1421,Z1421⟩,⟨Z2081,Z5483,Z2081,Z2081⟩,⟨(R Z2811 u23 23),Z6800,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u16 Z784 16),Z3886,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1591,Z4932,Z1591,Z1591⟩,⟨(R u43 Z2244 43),(R (R Z5649 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R Z6950 u70 70),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3092 124),(R Z7007 u70 70),(R u1 Z14 1)⟩,⟨(R Z905 u26 26),Z4056,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u87 Z1618 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2312 45),(R Z5715 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3299,Z7403,Z181⟩,⟨(R u87 Z1070 87),(R (R Z4436 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1850,(R (R Z5243 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z5859,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,Z3524,Z7588,Z357⟩,⟨(R u24 Z1221 24),Z4676,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z1996,Z5375,Z1996,Z1996⟩,⟨(R u49 Z2687 49),Z6586,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z593,Z3760,Z7816,Z593⟩,⟨Z1480,(R (R Z4832 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2101,(R (R Z5597 u26 26) u90 90),Z2101,Z2101⟩,⟨(R u24 Z2847 24),Z6853,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩⟩,⟨⟨⟨Z35,(R u45 Z3121 45),(R Z7035 u70 70),Z35⟩,⟨(R Z959 u23 23),Z4120,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1655,Z5012,Z1655,Z1655⟩,⟨(R u45 Z2330 45),Z5757,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3328,Z7448,(R u1 Z201 1)⟩,⟨Z1103,(R (R Z4466 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1877,Z5269,Z1877,Z1877⟩,⟨(R u113 Z2549 113),Z6008,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3579,Z7701,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R Z1302 u90 90),Z4734,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2047,Z5411,Z2047,Z2047⟩,⟨Z2742,(R Z6721 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3816,Z7845,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1515,Z4859,Z1515,Z1515⟩,⟨Z2204,(R (R (R Z5615 u26 26) u90 90) u126 126),Z2204,Z2204⟩,⟨Z2877,Z6880,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,Z7140,(R u65 Z71 65)⟩,⟨(R u24 Z995 24),(R Z4246 u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1743,(R Z5034 u126 126),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5779,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3412,Z7468,(R Z273 u14 14)⟩,⟨Z1130,Z4534,Z1130,Z1130⟩,⟨(R u109 Z1918 109),(R Z5301 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z6300,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3652,Z7763,(R (R Z484 u14 14) u26 26)⟩,⟨Z1394,Z4773,Z1394,Z1394⟩,⟨Z2063,Z5445,Z2063,Z2063⟩,⟨(R Z2781 u126 126),Z6779,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z3873,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u78 Z1559 78),(R Z4896 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2230 107),(R (R Z5633 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R Z6935 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z158,Z3263,Z7189,Z158⟩,⟨Z1024,Z4342,Z1024,Z1024⟩,⟨Z1782,Z5211,Z1782,Z1782⟩,⟨(R u49 Z2495 49),(R Z5816 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z333,Z3471,Z7531,Z333⟩,⟨(R u87 Z1194 87),Z4586,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1964,(R (R Z5348 u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2653 u60 60),Z6416,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z3707,Z7786,(R u107 Z547 107)⟩,⟨Z1444,Z4798,Z1444,Z1444⟩,⟨Z2085,Z5489,Z2085,Z2085⟩,⟨(R u87 Z2817 87),Z6808,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u16 Z794 16),Z3988,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1602,Z4940,Z1602,Z1602⟩,⟨(R u43 Z2251 43),(R Z5661 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6961 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3096 124),(R Z7012 u70 70),(R u65 Z21 65)⟩,⟨Z921,(R (R Z4072 u26 26) u90 90),Z921,Z921⟩,⟨(R u24 Z1630 24),(R (R Z4985 u26 26) u90 90),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2316 109),(R Z5730 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z185,Z3310,Z7407,Z185⟩,⟨(R u87 Z1082 87),(R (R Z4444 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1859,Z5248,Z1859,Z1859⟩,⟨(R u113 Z2520 113),(R Z5868 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3545,Z7599,(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 (R Z1225 u23 23) 24),Z4694,(R u24 (R Z1225 u23 23) 24),(R u24 (R Z1225 u23 23) 24)⟩,⟨Z2012,(R Z5380 u126 126),Z2012,Z2012⟩,⟨(R u49 Z2700 49),Z6599,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z606,Z3765,Z7823,Z606⟩,⟨Z1494,(R (R Z4837 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5601 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2853 24),Z6859,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3150 109),Z7073,(R u1 Z39 1)⟩,⟨(R u87 Z968 87),(R (R Z4202 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1674 u80 80),Z5016,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u45 Z2335 45),Z5763,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3353,Z7453,(R u65 Z232 65)⟩,⟨(R u24 Z1107 24),Z4484,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1882,Z5273,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R Z6050 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3591,Z7734,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1361,Z4740,Z1361,Z1361⟩,⟨Z2051,(R (R Z5431 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2750,(R Z6725 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u109 Z657 109),Z3825,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,(R Z4866 u126 126),Z1519,Z1519⟩,⟨(R u43 Z2212 43),(R (R Z5619 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,(R Z6893 u70 70),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3235,Z7146,(R u1 Z91 1)⟩,⟨(R u24 Z1000 24),(R (R Z4264 u26 26) u90 90),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1755,(R Z5049 u126 126),Z1755,Z1755⟩,⟨Z2435,Z5785,Z2435,Z2435⟩⟩,⟨⟨Z315,Z3418,Z7478,Z315⟩,⟨(R (R Z1145 u70 70) u88 88),Z4552,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1931 109),(R Z5308 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6317,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3658,Z7771,(R u78 Z492 78)⟩,⟨Z1408,Z4780,Z1408,Z1408⟩,⟨Z2067,Z5460,Z2067,Z2067⟩,⟨(R Z2785 u126 126),Z6787,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z767,Z3877,Z767,Z767⟩,⟨Z1575,(R Z4903 u126 126),Z1575,Z1575⟩,⟨(R u107 Z2236 107),(R (R Z5638 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2963,(R Z6939 u70 70),Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z164,Z3268,Z7206,Z164⟩,⟨Z1031,Z4354,Z1031,Z1031⟩,⟨(R u43 Z1793 43),Z5217,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2500 49),(R Z5830 u126 126),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3491,Z7535,(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4596,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1972,Z5354,Z1972,Z1972⟩,⟨(R u124 Z2663 124),Z6430,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u107 Z556 107),Z3713,Z7791,(R u107 Z556 107)⟩,⟨(R u124 Z1448 124),Z4804,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2089,(R Z5501 u126 126),Z2089,Z2089⟩,⟨Z2821,Z6833,Z2821,Z2821⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z3998 u26 26) u90 90),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u87 Z1606 87),Z4947,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2272 107),Z5666,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),(R Z6967 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3100 124),(R Z7018 u70 70),(R u65 Z25 65)⟩,⟨(R Z931 u90 90),Z4088,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u16 Z1637 16),(R (R Z4990 u26 26) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 Z2322 109),Z5743,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3319,Z7413,Z189⟩,⟨Z1095,(R (R Z4450 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1864,Z5258,Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z5970,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3550,Z7609,Z366⟩,⟨Z1267,Z4706,Z1267,Z1267⟩,⟨Z2021,Z5392,Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z6622,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3793,Z7834,(R Z614 u80 80)⟩,⟨Z1500,Z4844,Z1500,Z1500⟩,⟨Z2175,(R (R (R Z5606 u26 26) u90 90) u126 126),Z2175,Z2175⟩,⟨(R u24 Z2859 24),Z6869,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3171,Z7079,(R u1 Z43 1)⟩,⟨(R u87 Z981 87),Z4212,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,Z5021,Z1678,Z1678⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5768,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3373,Z7457,(R Z244 u70 70)⟩,⟨(R u24 Z1111 24),Z4498,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1887,Z5280,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z6086 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3602,Z7740,(R u65 Z437 65)⟩,⟨Z1383,Z4744,Z1383,Z1383⟩,⟨Z2055,(R (R Z5435 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2759,Z6735,Z2759,Z2759⟩⟩,⟨⟨(R u109 Z664 109),Z3830,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1534,Z4872,Z1534,Z1534⟩,⟨(R u43 Z2218 43),(R (R Z5624 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2891 u88 88),(R Z6902 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3241,Z7155,(R u65 Z117 65)⟩,⟨Z1005,Z4292,Z1005,Z1005⟩,⟨Z1770,(R Z5056 u126 126),Z1770,Z1770⟩,⟨Z2482,Z5792,Z2482,Z2482⟩⟩,⟨⟨(R Z323 u23 23),Z3436,Z7485,(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),Z4562,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1950,(R (R Z5340 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2626,Z6348,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z503 78),Z3675,Z7776,(R u78 Z503 78)⟩,⟨Z1412,Z4787,Z1412,Z1412⟩,⟨Z2077,Z5477,Z2077,Z2077⟩,⟨Z2801,Z6792,Z2801,Z2801⟩⟩,⟨⟨(R Z775 u80 80),Z3882,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1582,Z4926,Z1582,Z1582⟩,⟨(R u107 Z2240 107),(R (R Z5643 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z6943 u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z173,Z3278,Z7253,Z173⟩,⟨(R Z1038 u88 88),(R (R Z4422 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1818 107),(R (R Z5235 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z5837 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z344,Z3498,Z7541,Z344⟩,⟨(R u24 Z1213 24),(R Z4616 u126 126),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1983,Z5358,Z1983,Z1983⟩,⟨Z2670,Z6446,Z2670,Z2670⟩⟩,⟨⟨Z565,Z3722,Z7796,Z565⟩,⟨(R u124 Z1458 124),(R Z4811 u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2093,(R (R Z5588 u26 26) u90 90),Z2093,Z2093⟩,⟨(R u87 Z2831 87),Z6843,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4008,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,Z4957,Z1610,Z1610⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5685 u126 126),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3080 124),(R Z6997 u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40475 ok40475)
