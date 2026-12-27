import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s20945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105558351282192) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 950352990869733412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 116561454579844) (lf 9003074054247129382960) (lf 116561454579844) (lf 116561454579844)) (lf 68727329366077)) (node (node (lf 83572078723204) (lf 98967321215016) (lf 83572078723204) (lf 83572078723204)) (node (lf 105015105904807) (lf 6494019600652427411464) (lf 105015105904807) (lf 105015105904807)) (lf 8120901657) (lf 3293461)) (node (node (lf 810731505810817156) (lf 116561118134336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148056213) (lf 1098955282677465100) (lf 12148056213) (lf 12148056213)) (lf 15369543845) (lf 3539285)) (node (node (lf 6641602578041397330052) (lf 810742495758942252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244511) (lf 8560081973902582349860) (lf 35738356244511) (lf 35738356244511)) (lf 17248919729) (lf 1597560))) (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1153037514895786032) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1099005860212703292) (lf 59928551661581) (lf 59928551661581)) (lf 70927023726655)) (node (node (lf 1155085) (lf 11543314476) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 8707908112678497615880) (lf 26941189365777) (lf 26941189365777)) (lf 1728667) (lf 3227943)) (node (node (lf 1253401) (lf 983118) (lf 1253401) (lf 1253401)) (node (lf 16577388711) (lf 8707601871202370748430) (lf 16577388711) (lf 16577388711)) (lf 13282196222757368004648) (lf 3342703)) (node (node (lf 8486285992611741450374) (lf 9371900847131911159852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672799) (lf 8781695104366632828964) (lf 69823216672799) (lf 69823216672799)) (lf 68727597867061) (lf 774702701744422928))) (node (node (node (lf 13221568645) (lf 6420223625954293252120) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 6272523563778688778248) (lf 792728653582860428) (lf 792728653582860428)) (lf 64327135043605) (lf 70927023841345)) (node (node (lf 43433863667727) (lf 138550143057966) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460911) (lf 7231790286609372577804) (lf 12953460911) (lf 12953460911)) (lf 1892581) (lf 3522871)) (node (node (lf 86441664369572064459407374) (lf 774706005379743774) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565331456152) (lf 8781505941087655018510) (lf 105565331456152) (lf 105565331456152)) (lf 9224444023324234301610) (lf 3506557)) (node (node (lf 97318121824421) (lf 9371783759039157452854) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866543) (lf 8707718977986822127654) (lf 140200551866543) (lf 140200551866543)) (lf 8121147507) (lf 17046683664))) (node (node (node (lf 10134610055) (lf 92369580261406) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 9002677715489687502856) (lf 25841409253391) (lf 25841409253391)) (lf 581655) (lf 3227907)) (node (node (lf 26939175837705) (lf 12214452278) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 7231889365801174908940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7047258181) (lf 3457353)) (node (node (lf 1400995) (lf 7822284265248361283614) (lf 1400995) (lf 1400995)) (node (lf 1126004372998013082) (lf 1062930883168141332) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 17114718439) (lf 13087522846)) (node (node (lf 15637815465) (lf 950340894631034892) (lf 15637815465) (lf 15637815465)) (node (lf 8657575997) (lf 1153014971685634090) (lf 8657575997) (lf 8657575997)) (lf 8523849851) (lf 94562832187408)))) (node (node (node (node (lf 1106053) (lf 8053653520) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 950356289807319082) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 855781789896507442) (lf 5302198343) (lf 5302198343)) (lf 114852565098911132447113276)) (node (node (lf 1138699) (lf 11274879016) (lf 1138699) (lf 1138699)) (node (lf 131404458746027) (lf 7010555456314998652936) (lf 131404458746027) (lf 131404458746027)) (lf 778333) (lf 3522841)) (node (node (lf 954862087049461892) (lf 622664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 8560172032700990390284) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7449927719) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 9371756731943835041836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956087) (lf 801730897652367396) (lf 69823350956087) (lf 69823350956087)) (lf 1908913) (lf 878301994438541356))) (node (node (node (lf 1409359877) (lf 10201137176) (lf 1409359877) (lf 1409359877)) (node (lf 33538124849165) (lf 1098994319501459506) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285601103884) (lf 1153051255569743932) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 115457138711701987074490430)) (node (node (lf 9887797121270128132100) (lf 11543707692) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605737) (lf 9003074032256896827400) (lf 35737416605737) (lf 35737416605737)) (lf 6241820749) (lf 3162411)) (node (node (lf 10268893321) (lf 138552693194836) (lf 10268893321) (lf 10268893321)) (node (lf 12282405033) (lf 6494019603950962294798) (lf 12282405033) (lf 12282405033)) (lf 15638241449) (lf 3375481)) (node (node (lf 26940786663461) (lf 7084387489496965791790) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 9445795905419894161444) (lf 106115691405471) (lf 106115691405471)) (lf 139104664576213) (lf 11543085072))) (node (node (node (lf 11074183301) (lf 774702703623634968) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 8559919828922833928200) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 102762974708232082422267924) (lf 17249067261)) (node (node (lf 783713206178758790) (lf 105565196386356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 6493992581253686394892) (lf 864788446912544936) (lf 864788446912544936)) (lf 1876131) (lf 3350935)) (node (node (lf 104464276177038) (lf 7084333437505344225310) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638710399019) (lf 6567779561946705330196) (lf 34638710399019) (lf 34638710399019)) (lf 13429720636300764741676) (lf 3441023)) (node (node (lf 97318121824393) (lf 9371810782835944980538) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833759) (lf 7010555475006696325162) (lf 140200551833759) (lf 140200551833759)) (lf 17114783987) (lf 837756396002066448))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 738665109706276872) (lf 34637770711055) (lf 34637770711055)) (lf 1777863) (lf 3547567)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 792710504258076684) (lf 64325524299827) (lf 64325524299827)) (lf 7852564549) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 1144001175227007006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 747687702123823140) (lf 68723839311931) (lf 68723839311931)) (lf 140203773452463) (lf 12080930868)) (node (node (lf 32438747504683) (lf 950357387305697292) (lf 32438747504683) (lf 32438747504683)) (node (lf 17248559281) (lf 882802288551755824) (lf 17248559281) (lf 17248559281)) (lf 16980599027) (lf 1144008871808172048)))) (node (node (node (node (lf 1597573) (lf 116556286296080) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 950367284923760682) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259986953) (lf 8707718984583891894322) (lf 57729259986953) (lf 57729259986953)) (lf 139104664527069)) (node (node (lf 9597722763) (lf 11275272232) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 801715504489578504) (lf 131403384938639) (lf 131403384938639)) (lf 614427) (lf 3178789)) (node (node (lf 3691192343) (lf 16912449608) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 8707908114877520871436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15638257831) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 7822257251347178405932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 1044925280483246116) (lf 34638576148527) (lf 34638576148527)) (lf 16577896691) (lf 954870336271843392))) (node (node (node (lf 2483134469) (lf 10201530392) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 134154579509308) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879339945998) (lf 9003074061943710777406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140204578824383)) (node (node (lf 94567463469188) (lf 100067235512366) (lf 94567463469188) (lf 94567463469188)) (node (lf 91880723694654925561987088) (lf 6493893502061884063756) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 2072797) (lf 3522863)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (node (lf 12282306713) (lf 8781442890692871716878) (lf 12282306713) (lf 12282306713)) (lf 7449960491) (lf 3473785)) (node (node (lf 57727649128487) (lf 95665565319214) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 7010555472807673069606) (lf 140200686117047) (lf 140200686117047)) (lf 139104664330421) (lf 12482723856))) (node (node (node (lf 1105927) (lf 774702706844860440) (lf 1105927) (lf 1105927)) (node (lf 34637904994347) (lf 6493893499862860808200) (lf 34637904994347) (lf 34637904994347)) (lf 9003002018649834406036) (lf 17249067201)) (node (node (lf 95668115988614) (lf 116560312827956) (lf 95668115988614) (lf 95668115988614)) (node (lf 102816619602099) (lf 8560027917512914272268) (lf 102816619602099) (lf 102816619602099)) (lf 1892515) (lf 3547567)) (node (node (lf 4362330129) (lf 9297969747952281223198) (lf 4362330129) (lf 4362330129)) (node (lf 105015911276715) (lf 9445471637450629873684) (lf 105015911276715) (lf 105015911276715)) (lf 15906676909) (lf 1335312)) (node (node (lf 128104447402121) (lf 105561169952832) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588751548574) (lf 9002803834970951778346) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 70926621122665) (lf 1144001175226662928))) (node (node (node (lf 22541666230281) (lf 10603823134) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318524510375) (lf 9445471630853560107016) (lf 97318524510375) (lf 97318524510375)) (lf 1728663) (lf 3195149)) (node (node (lf 10182981044251920580612) (lf 12482887738) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 9002803818478277361676) (lf 33538661720085) (lf 33538661720085)) (lf 16443580645) (lf 3440975)) (node (node (lf 88255274414894044026257412) (lf 1144001175227400222) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221977645) (lf 9445480653445977653284) (lf 35738221977645) (lf 35738221977645)) (lf 17248936169) (lf 13087752250)) (node (node (lf 96218878664843) (lf 1098994316951322636) (lf 96218878664843) (lf 96218878664843)) (node (lf 1630403) (lf 1153018270220517424) (lf 1630403) (lf 1630403)) (lf 17114816747) (lf 95665565057040)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (node (lf 59927477723179) (lf 1098994318964588586) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532535098123534344) (lf 1062957271447273532) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1153060609606910172)) (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1152996279987961864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810635) (lf 3309861)) (node (node (lf 10268893319) (lf 983116) (lf 10268893319) (lf 10268893319)) (node (lf 16577388723) (lf 9445795892225754628108) (lf 16577388723) (lf 16577388723)) (lf 15503777959) (lf 3342697)) (node (node (lf 100617059360903) (lf 94566053691436) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705583) (lf 7231979450987862016036) (lf 69823216705583) (lf 69823216705583)) (lf 16846315699) (lf 1135023667417153620))) (node (node (node (lf 4630814725) (lf 6346391613663047041048) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1098994320709419076) (lf 130303739125901) (lf 130303739125901)) (lf 1728707) (lf 1153061708850118846)) (node (node (lf 1171471) (lf 11677564974) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 6051198665889813790732) (lf 97318524526761) (lf 97318524526761)) (lf 778271) (lf 3359031)) (node (node (lf 12550660251) (lf 774706002158518302) (lf 12550660251) (lf 12550660251)) (node (lf 12953395353) (lf 882783596854083598) (lf 12953395353) (lf 12953395353)) (lf 16040943819) (lf 3375485)) (node (node (lf 57727112224777) (lf 864790089333997620) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309487) (lf 1044926379994873894) (lf 105015911309487) (lf 105015911309487)) (lf 1103514964915290292) (lf 638992))) (node (node (node (lf 9597689991) (lf 819738703118647320) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 8707502788712033533960) (lf 26941189316623) (lf 26941189316623)) (lf 729159) (lf 17249050817)) (node (node (lf 1140973577) (lf 102266795671606) (lf 1140973577) (lf 1140973577)) (node (lf 6863008549520194945170) (lf 9445471633052583362572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8929278100447367282850) (lf 3260741)) (node (node (lf 352291) (lf 7084387480700872769566) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 8707655917696434176020) (lf 138001260109995) (lf 138001260109995)) (lf 69826438094895) (lf 13087473688)) (node (node (lf 11342749833) (lf 139646433083464) (lf 11342749833) (lf 11342749833)) (node (lf 35738356260913) (lf 882798990016872490) (lf 35738356260913) (lf 35738356260913)) (lf 13872496543863466164312) (lf 1134999473395925008))) (node (node (node (lf 79790579942186610048679940) (lf 138549069316126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015240155303) (lf 7010510420318724866056) (lf 105015240155303) (lf 105015240155303)) (lf 5973385289) (lf 3211535)) (node (node (lf 117108257235091) (lf 139650460008506) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170917) (lf 882782497342455820) (lf 12148170917) (lf 12148170917)) (lf 15906676933) (lf 3391829)) (node (node (lf 99517145063557) (lf 7822230227550390878248) (lf 99517145063557) (lf 99517145063557)) (node (lf 11658900736126696718380) (lf 9445498667844487168036) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 1958065) (lf 1597516)) (node (node (lf 102816082649227) (lf 1152999578523033614) (lf 102816082649227) (lf 102816082649227)) (node (lf 97926681079912863791333380) (lf 9002893910262034235440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2072701) (lf 1135006070465789968))))) (node (node (node (node (node (lf 90119) (lf 105561169854480) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 950356289404665892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125357547602052) (lf 9445795912016963928112) (lf 125357547602052) (lf 125357547602052)) (lf 114852675792889672658419804)) (node (node (lf 92368171745412) (lf 100066832859176) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218744414351) (lf 765686707470549000) (lf 96218744414351) (lf 96218744414351)) (lf 1777877) (lf 3375385)) (node (node (lf 954846693886673028) (lf 12885884992) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16443154597) (lf 1152998479011217420) (lf 16443154597) (lf 16443154597)) (lf 9003074085041038983332) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 810742496161595436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823350956091) (lf 8707655926492527198244) (lf 69823350956091) (lf 69823350956091)) (lf 1941681) (lf 16913031292))) (node (node (node (lf 7158066364012550996100) (lf 100065759117336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 116010422599730) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124504285601153092) (lf 1153049056546455612) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 115457138711704186634747998)) (node (node (lf 42334217707533) (lf 11543347244) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622121) (lf 8781695088973470040072) (lf 35737416622121) (lf 35737416622121)) (lf 2056347) (lf 3309863)) (node (node (lf 13745439023113) (lf 16912449614) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 6494001589552452780046) (lf 105015642742935) (lf 105015642742935)) (lf 13282128667113555558440) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 1135001672419835948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216607263) (lf 9445777891021384646692) (lf 69823216607263) (lf 69823216607263)) (lf 66528305913909) (lf 83570936971280))) (node (node (node (lf 10000375941) (lf 756688308335345688) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907620) (lf 6493884492663606050824) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 102762974726248130400632900) (lf 70927023808577)) (node (node (lf 81604190059559036492267526) (lf 139649654702126) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686313) (lf 8559955859918876213260) (lf 11879686313) (lf 11879686313)) (lf 1925349) (lf 3391803)) (node (node (lf 87421510402190) (lf 9297933719155262193694) (lf 87421510402190) (lf 87421510402190)) (node (lf 105565197238424) (lf 9002866869972572291086) (lf 105565197238424) (lf 105565197238424)) (lf 1941613) (lf 3359103)) (node (node (lf 11342766245) (lf 9371810780636921724982) (lf 11342766245) (lf 11342766245)) (node (lf 140200551866527) (lf 8781695105466144456742) (lf 140200551866527) (lf 140200551866527)) (lf 8523817079) (lf 774706000279355408))) (node (node (node (lf 11208351879) (lf 94568603549726) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 9445399573259522048008) (lf 61026049810471) (lf 61026049810471)) (lf 974871) (lf 3252619)) (node (node (lf 3288473613) (lf 116560447045686) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 8560054939110678544396) (lf 1482805) (lf 1482805)) (lf 7047258149) (lf 3375437)) (node (node (lf 1466531) (lf 864777997927317534) (lf 1466531) (lf 1466531)) (node (lf 1126002723126591642) (lf 1098959680723976212) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040911023) (lf 11275624488)) (node (node (lf 15637749897) (lf 950349690724188172) (lf 15637749897) (lf 15637749897)) (node (lf 11806492703664705601584) (lf 8707718980185845383210) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 8389615675) (lf 94563234840592)))) (node (node (node (node (lf 1138821) (lf 139646433034256) (lf 1138821) (lf 1138821)) (node (lf 33538393350187) (lf 950357389318963242) (lf 33538393350187) (lf 33538393350187)) (node (lf 126457193447558) (lf 882803388063383602) (lf 126457193447558) (lf 126457193447558)) (lf 141304224768237)) (node (node (lf 1006739467) (lf 11274911784) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 7231916385199915925512) (lf 131403384971407) (lf 131403384971407)) (lf 1007709) (lf 3440927)) (node (node (lf 954862087250813060) (lf 639048) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 8707745985290935238668) (lf 1499191) (lf 1499191)) (lf 16040927463) (lf 3359067)) (node (node (lf 1368103) (lf 819749698234925100) (lf 1368103) (lf 1368103)) (node (lf 35738356146207) (lf 9002812838871671652388) (lf 35738356146207) (lf 35738356146207)) (lf 2105521) (lf 837765192699297838))) (node (node (node (lf 2483101701) (lf 10201169944) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 116011630624828) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197556239) (lf 1153052355081388092) (lf 61028197556239) (lf 61028197556239)) (lf 115457101795695841518534718)) (node (node (lf 9887797121270329483268) (lf 138550008840236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055115281) (lf 9445795890026731372552) (lf 26941055115281) (lf 26941055115281)) (lf 8389369941) (lf 3244331)) (node (node (lf 10268876937) (lf 139652204838996) (lf 10268876937) (lf 10268876937)) (node (lf 12282405017) (lf 765690006005432334) (lf 12282405017) (lf 12282405017)) (lf 128108541542568) (lf 3408249)) (node (node (lf 22542605918217) (lf 9371783754641110941742) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117051) (lf 9445831934216913190948) (lf 140200686117051) (lf 140200686117051)) (lf 139104664576181) (lf 11677319184))) (node (node (node (lf 13221666949) (lf 774702703892070424) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 9002641686692668473352) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 134704470204565) (lf 17249067261)) (node (node (lf 86871016292486) (lf 12080185396) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466419) (lf 738667308729532428) (lf 1466419) (lf 1466419)) (lf 1925351) (lf 3375425)) (node (node (lf 855771350710796430) (lf 783713204634501150) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064487979) (lf 738671706776043540) (lf 33539064487979) (lf 33539064487979)) (lf 16980484331) (lf 3473791)) (node (node (lf 128104984289447) (lf 105558217130048) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551768223) (lf 7231916403891613597738) (lf 140200551768223) (lf 140200551768223)) (lf 17114783975) (lf 864777994168942608))) (node (node (node (lf 1122313) (lf 102265185058846) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 7010501413119470108680) (lf 61026049777679) (lf 61026049777679)) (lf 2023641) (lf 3178761)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 7231916387398939181068) (lf 29140480991253) (lf 29140480991253)) (lf 7852564517) (lf 3490125)) (node (node (lf 88255274414894044227608610) (lf 86869472296990) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504365) (lf 7010510435711887654948) (lf 33539064504365) (lf 33539064504365)) (lf 16040960233) (lf 13087703092)) (node (node (lf 90068884478223274941366282) (lf 116007872462860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140750441922736) (lf 1044931877553012784) (lf 140750441922736) (lf 140750441922736)) (lf 16980599019) (lf 819750793317302288)))) (node (node (node (node (lf 1138823) (lf 138546787581968) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1044951123436044330) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1062953972912341052) (lf 57729259970569) (lf 57729259970569)) (lf 9445872513900345131228)) (node (node (lf 10403029131) (lf 138549740404776) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 1044909887320457224) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1007643) (lf 3195173)) (node (node (lf 3691241495) (lf 17046683720) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 9003056020057410568204) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040911047) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 837764096744439852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 1062939679261163556) (lf 34638576148511) (lf 34638576148511)) (lf 16846332147) (lf 1135014321366990912))) (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 140746078969916) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879339913230) (lf 9445795923012080205892) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1153061709118619886)) (node (node (lf 11543879818) (lf 102266258800686) (lf 11543879818) (lf 11543879818)) (node (lf 11215908654132681343016) (lf 639588116927201292) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16980353237) (lf 3178801)) (node (node (lf 3959676955) (lf 7084306415907579953182) (lf 3959676955) (lf 3959676955)) (node (lf 12953493673) (lf 9002803819577788989454) (lf 12953493673) (lf 12953493673)) (lf 16040960235) (lf 3539321)) (node (node (lf 57727112241161) (lf 1135002771931119662) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691307167) (lf 8560081975002093977638) (lf 106115691307167) (lf 106115691307167)) (lf 1135041812513980628) (lf 12885426192))) (node (node (node (lf 1006706695) (lf 9297933715856727310360) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349391) (lf 639585917903945736) (lf 26941189349391) (lf 26941189349391)) (lf 9002984002601856041108) (lf 17249067201)) (node (node (lf 9346855575561) (lf 12080578612) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213615283) (lf 8707601870102859120652) (lf 133603213615283) (lf 133603213615283)) (lf 1990891) (lf 3178821)) (node (node (lf 4362280977) (lf 6863008537417445982238) (lf 4362280977) (lf 4362280977)) (node (lf 105015911211163) (lf 6494019607249497178132) (lf 105015911211163) (lf 105015911211163)) (lf 16980484269) (lf 548880)) (node (node (lf 11879653541) (lf 105561169969216) (lf 11879653541) (lf 11879653541)) (node (lf 9371810785588751483038) (lf 9445525692740786323498) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 113643749955258445950943320) (lf 783718697226534928))) (node (node (node (lf 40133852274697) (lf 10603839518) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015240155307) (lf 6272640657369000624136) (lf 105015240155307) (lf 105015240155307)) (lf 2023575) (lf 3244301)) (node (node (lf 83418980840614172431630340) (lf 116560715481146) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 9445525676248111906828) (lf 64325524299813) (lf 64325524299813)) (lf 15638241477) (lf 3457359)) (node (node (lf 99517413531813) (lf 7084333443002902364200) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311925) (lf 6494019616045590200356) (lf 68723839311925) (lf 68723839311925)) (lf 1958121) (lf 13087801408)) (node (node (lf 129204361732267) (lf 950352989393338382) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663171) (lf 8781505959779352690736) (lf 1663171) (lf 1663171)) (lf 17114816699) (lf 1135002771930857488)))) (node (node (node (node (lf 1335435) (lf 92369177608216) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 1153037514493132842) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098123517960) (lf 1098986069003108412) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1139548161054703836)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 8707718961494147710984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056413) (lf 3326245)) (node (node (lf 10671546515) (lf 16912449612) (lf 10671546515) (lf 10671546515)) (node (lf 12819292327) (lf 6493992582353198022670) (lf 12819292327) (lf 12819292327)) (lf 9076870068535266164902) (lf 3178861)) (node (node (lf 127005338427527) (lf 1135001672419491884) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823216705567) (lf 8560145024297365651492) (lf 69823216705567) (lf 69823216705567)) (lf 9224480056519836713138) (lf 1144052856904466556))) (node (node (node (lf 9463472261) (lf 6420178589958019465240) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1099008065611399276) (lf 97318390243469) (lf 97318390243469)) (lf 1990867) (lf 1148555360443678910)) (node (node (lf 25840603766799) (lf 11677581358) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783085) (lf 6272559594774731063308) (lf 106114751783085) (lf 106114751783085)) (lf 1810649) (lf 3408183)) (node (node (lf 12550627475) (lf 774706002426953758) (lf 12550627475) (lf 12550627475)) (node (lf 105565331554472) (lf 1044913185855340558) (lf 105565331554472) (lf 105565331554472)) (lf 16040943787) (lf 3391869)) (node (node (lf 57727649128457) (lf 1135006070465953844) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309471) (lf 1062940778772791334) (lf 105015911309471) (lf 105015911309471)) (lf 9298262528114529304756) (lf 14227767312))) (node (node (node (lf 10134560903) (lf 954846689523990552) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 9002650693891923230728) (lf 61026184060967) (lf 61026184060967)) (lf 974937) (lf 2105537)) (node (node (lf 26939175854089) (lf 105565330604086) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273753084066) (lf 6494019602851450667020) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1876069) (lf 3375433)) (node (node (lf 417827) (lf 9371783745845017919518) (lf 417827) (lf 417827)) (node (lf 855786745484361882) (lf 9445525680646158417940) (lf 855786745484361882) (lf 855786745484361882)) (lf 13503584176538450182190) (lf 774708756306296856)) (node (node (lf 15637749925) (lf 950352988990685192) (lf 15637749925) (lf 15637749925)) (node (lf 4362592317) (lf 1044928579018129450) (lf 4362592317) (lf 4362592317)) (lf 13872528070710259417176) (lf 1144006672784883728))) (node (node (node (lf 79791760605864921497911300) (lf 139648580960286) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 8560036922513145774088) (lf 97318524477583) (lf 97318524477583)) (lf 8120901717) (lf 3178773)) (node (node (lf 117108257235077) (lf 12885491776) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170901) (lf 1044912086343712780) (lf 12148170901) (lf 12148170901)) (lf 15906676901) (lf 3424597)) (node (node (lf 99517413499013) (lf 92367030386728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 792723698397610020) (lf 1564735) (lf 1564735)) (lf 1941737) (lf 1597518)) (node (node (lf 129205167022219) (lf 950352989795991572) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681115941660810297348) (lf 9445615768031868780592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 70926889558125) (lf 1144014369366392848))))) (node (node (node (node (node (lf 155659) (lf 1135012667535654928) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 116009483075620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1026937276495052932) (lf 9445804919216218685488) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 114852675792889672658288700)) (node (node (lf 92369178402950) (lf 102265856147496) (lf 92369178402950) (lf 92369178402950)) (node (lf 131403384971431) (lf 7010528434717234380808) (lf 131403384971431) (lf 131403384971431)) (lf 14564368537) (lf 3408153)) (node (node (lf 954862087250813074) (lf 138551351017536) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16443154581) (lf 8707718963693170966540) (lf 16443154581) (lf 16443154581)) (lf 7449944167) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 810742498980167724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211759) (lf 9002803831672416895012) (lf 35738356211759) (lf 35738356211759)) (lf 2105577) (lf 17047249022))) (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 950367285460631602) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249052438445024641036) (lf 1071986461069115452) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 115457138711704186634616894)) (node (node (lf 9887652990688889487364) (lf 11543363628) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189333009) (lf 9003056017858387312648) (lf 26941189333009) (lf 26941189333009)) (lf 1126020867216195738) (lf 3326247)) (node (node (lf 1677893641) (lf 17046683726) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 747675607495917582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 108807751456828358694338600) (lf 3309941)) (node (node (lf 8486322024707295297670) (lf 1144008871808794668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405495) (lf 8781713118765142343716) (lf 106115691405495) (lf 106115691405495)) (lf 68727329169461) (lf 10603446288))) (node (node (node (lf 11074117765) (lf 6641602569237720039448) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 630578718649188360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 102762089264516544363790356) (lf 70926889590849)) (node (node (lf 96217938911371) (lf 100067638165556) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460909) (lf 8707529812508821061644) (lf 12953460909) (lf 12953460909)) (lf 1990885) (lf 3440955)) (node (node (lf 104464276209814) (lf 9371720695450234617886) (lf 104464276209814) (lf 104464276209814)) (node (lf 1531963) (lf 9445588727742406836238) (lf 1531963) (lf 1531963)) (lf 68726792233005) (lf 3383707)) (node (node (lf 92919941079177) (lf 9372080996614564446262) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015642808479) (lf 9445831935316424818726) (lf 105015642808479) (lf 105015642808479)) (lf 8121147447) (lf 783713199668314128))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585067) (lf 6125057697579801018376) (lf 61027123585067) (lf 61027123585067)) (lf 103367511432038938879508502) (lf 3318163)) (node (node (lf 3288473609) (lf 12214796342) (lf 3288473609) (lf 3288473609)) (node (lf 33538661834789) (lf 8707628891700623392780) (lf 33538661834789) (lf 33538661834789)) (lf 7315693637) (lf 3391821)) (node (node (lf 1351717) (lf 9298023791147809767454) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 9003056024455457079316) (lf 35738222026805) (lf 35738222026805)) (lf 17114718383) (lf 13087604776)) (node (node (lf 8560081976655523119240) (lf 950352989259120652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953575601) (lf 801737494722134064) (lf 12953575601) (lf 12953575601)) (lf 8523833403) (lf 94566053412880)))) (node (node (node (node (lf 1204357) (lf 8053702672) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 116009885728810) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 1062947375842558002) (lf 57729259987013) (lf 57729259987013)) (lf 139105067245805)) (node (node (lf 2885787659) (lf 11274928168) (lf 2885787659) (lf 2885787659)) (node (lf 105015105872015) (lf 8560081958509419560968) (lf 105015105872015) (lf 105015105872015)) (lf 761883) (lf 3473695)) (node (node (lf 1237015) (lf 14227767368) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 9002893890470824935436) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16577798375) (lf 3391835)) (node (node (lf 30239724216359) (lf 9297978762848117375020) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956079) (lf 855774093315112996) (lf 69823350956079) (lf 69823350956079)) (lf 1153052362330144944) (lf 1135014320159031342))) (node (node (node (lf 4630585349) (lf 10201186328) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 127557509644348) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339946054) (lf 1153055653616320572) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 141304358985919)) (node (node (lf 94567463469188) (lf 139649520484396) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416605713) (lf 9445831918823750402056) (lf 35737416605713) (lf 35737416605713)) (lf 8389369933) (lf 3309867)) (node (node (lf 14563877001) (lf 16912449656) (lf 14563877001) (lf 14563877001)) (node (lf 12953510057) (lf 792711603769704462) (lf 12953510057) (lf 12953510057)) (lf 7449976939) (lf 3424633)) (node (node (lf 57727112241189) (lf 864786791201767470) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372719) (lf 765703200144965670) (lf 106115691372719) (lf 106115691372719)) (lf 139104664461525) (lf 12080021520))) (node (node (node (lf 13221798021) (lf 774702704026288152) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9445363544462503018504) (lf 1433647) (lf 1433647)) (lf 9003002018649834406084) (lf 141304359002305)) (node (node (lf 95667109314694) (lf 12080218164) (lf 95667109314694) (lf 95667109314694)) (node (lf 32439284441139) (lf 7010501415318493364236) (lf 32439284441139) (lf 32439284441139)) (lf 1990887) (lf 3440961)) (node (node (lf 2080579601) (lf 9297942726354516951070) (lf 2080579601) (lf 2080579601)) (node (lf 34638576115755) (lf 7231862348601457147924) (lf 34638576115755) (lf 34638576115755)) (lf 15906726061) (lf 3539327)) (node (node (lf 11342766217) (lf 105561169920064) (lf 11342766217) (lf 11342766217)) (node (lf 7084410014100092207262) (lf 8560081977201117233194) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17114783927) (lf 86869471903760))) (node (node (node (lf 22541129293831) (lf 105563719991326) (lf 22541129293831) (lf 22541129293831)) (node (lf 91277957943850287122169870) (lf 8560027915313891016712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1777815) (lf 3211529)) (node (node (lf 46732801155093) (lf 12482838586) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 8560081960708442816524) (lf 64324987412517) (lf 64324987412517)) (lf 6778560549) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 1134993975838097438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 8560036937906308562980) (lf 68723570860085) (lf 68723570860085)) (lf 1958125) (lf 12215148598)) (node (node (lf 90068884532267569981440010) (lf 950367282910494732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 1062946276330930224) (lf 565315) (lf 565315)) (lf 16980598971) (lf 837765192095219728)))) (node (node (node (node (lf 1204359) (lf 139646433427472) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 1062965521945559082) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101532535098123534404) (lf 1098982770468175932) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1153060609606975724)) (node (node (lf 11476770955) (lf 139649252048936) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1062924286098374664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 104576584825608356753915930) (lf 3227941)) (node (node (lf 10268893331) (lf 639052) (lf 10268893331) (lf 10268893331)) (node (lf 12819292339) (lf 8781713105571002810380) (lf 12819292339) (lf 12819292339)) (lf 16040911015) (lf 3195235)) (node (node (lf 100617059377319) (lf 94566053642284) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705591) (lf 1098968476816998436) (lf 69823216705591) (lf 69823216705591)) (lf 16443662515) (lf 1144021520621748288))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 140751649374268) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 9445831951809099235396) (lf 696403) (lf 696403)) (lf 1153061709118619838)) (node (node (lf 94567463469188) (lf 105564793733166) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215841098488869093392) (lf 8707502790911056789516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 778319) (lf 3211569)) (node (node (lf 10671579283) (lf 6641602572536254922782) (lf 10671579283) (lf 10671579283)) (node (lf 12953493657) (lf 9445525677347623534606) (lf 12953493657) (lf 12953493657)) (lf 15906726059) (lf 3187075)) (node (node (lf 26940786647049) (lf 1144009971320078382) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117039) (lf 9002803832771928522790) (lf 140200686117039) (lf 140200686117039)) (lf 1135041812513980596) (lf 589840))) (node (node (node (lf 2617319431) (lf 9371720692151699734552) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060971) (lf 7010402333927667777544) (lf 61026184060971) (lf 61026184060971)) (lf 9003002017000365523092) (lf 2105597)) (node (node (lf 1140973581) (lf 138550545711156) (lf 1140973581) (lf 1140973581)) (node (lf 102816619585683) (lf 8781388846397831544844) (lf 102816619585683) (lf 102816619585683)) (lf 1990851) (lf 3195205)) (node (node (lf 303139) (lf 7084369466302363254814) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 765693304540315668) (lf 138001528610987) (lf 138001528610987)) (lf 1135037413930598572) (lf 1597456)) (node (node (lf 97318121808009) (lf 954868682172563520) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371806279240076607646) (lf 8707664936990316838954) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13872528070710259515496) (lf 92363808899088))) (node (node (node (lf 40134926016521) (lf 116558836432926) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510351) (lf 6494001586253917896712) (lf 97318524510351) (lf 97318524510351)) (lf 1108004269683425430) (lf 3260685)) (node (node (lf 10182981059645083369476) (lf 12483231802) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325524299797) (lf 8560090967907697573900) (lf 64325524299797) (lf 64325524299797)) (lf 15638241445) (lf 3539279)) (node (node (lf 95119098552453) (lf 783718698971414568) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723839311917) (lf 765702100633337892) (lf 68723839311917) (lf 68723839311917)) (lf 16040927409) (lf 1335368)) (node (node (lf 102815948431499) (lf 116008006680590) (lf 102815948431499) (lf 102815948431499)) (node (lf 1613893) (lf 9445588746434104508464) (lf 1613893) (lf 1613893)) (lf 16846315707) (lf 1144009971319816208)))) (node (node (node (node (lf 1597579) (lf 94568200896536) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 116010288382000) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1153029265336860732) (lf 5302231115) (lf 5302231115)) (lf 1153060609204256988)) (node (node (lf 11476885643) (lf 102266124582956) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 9445588724443871952904) (lf 1450033) (lf 1450033)) (lf 1810587) (lf 3162407)) (node (node (lf 12282224791) (lf 17046683724) (lf 12282224791) (lf 12282224791)) (node (lf 16577454263) (lf 738668408241160206) (lf 16577454263) (lf 16577454263)) (lf 1908841) (lf 3342701)) (node (node (lf 6715398561535624495238) (lf 1144008871808450604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638307647519) (lf 8707718976887310499876) (lf 34638307647519) (lf 34638307647519)) (lf 2007157) (lf 10200743952))) (node (node (node (lf 10000343173) (lf 711652309242986520) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 5239505895649074839560) (lf 130304007577765) (lf 130304007577765)) (lf 1728659) (lf 2105473)) (node (node (lf 43432789811215) (lf 116559910174766) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 6493920523659648335884) (lf 11879702701) (lf 11879702701)) (lf 17181671640) (lf 3424567)) (node (node (lf 12550627467) (lf 774706002561171486) (lf 12550627467) (lf 12550627467)) (node (lf 105565331554456) (lf 1062927584633257998) (lf 105565331554456) (lf 105565331554456)) (lf 16846250155) (lf 3416479)) (node (node (lf 10920688686960707141640) (lf 9298113875234985246772) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 140200551866551) (lf 1098969576328626214) (lf 140200551866551) (lf 140200551866551)) (lf 1135041811574325428) (lf 983056))) (node (node (node (lf 11208302727) (lf 83570937364504) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 9445372551661757775880) (lf 61026184060943) (lf 61026184060943)) (lf 729111) (lf 3162371)) (node (node (lf 3288473615) (lf 12214403126) (lf 3288473615) (lf 3288473615)) (node (lf 8929043885775664726162) (lf 765688906493804556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7315726437) (lf 3408201)) (node (node (lf 1351843) (lf 864777994974527518) (lf 1351843) (lf 1351843)) (node (lf 1126004372998078634) (lf 801722101559345172) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 17114718443) (lf 878296495538143256)) (node (node (lf 128104447385737) (lf 116007604027400) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592305) (lf 1062942977796046890) (lf 4362592305) (lf 4362592305)) (lf 13872528070710125199448) (lf 783720896249823248))) (node (node (node (lf 79791760605869319544422404) (lf 94569274638376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403519221927) (lf 8781397851398063046664) (lf 131403519221927) (lf 131403519221927)) (lf 5973385241) (lf 3227925)) (node (node (lf 117110136316053) (lf 12885524544) (lf 117110136316053) (lf 117110136316053)) (node (lf 16443154611) (lf 1062926485121630220) (lf 16443154611) (lf 16443154611)) (lf 16443547845) (lf 3473749)) (node (node (lf 125906229502117) (lf 783720898397323308) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356244535) (lf 7010555471708161441828) (lf 35738356244535) (lf 35738356244535)) (lf 15906709681) (lf 14228414548)) (node (node (lf 6862972516324592599178) (lf 116008409333780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926681115943859833552900) (lf 8707908134668730171440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 70926889558077) (lf 864793387331960848))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144019866924613648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 950352991003951142) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 9445831940813982957616) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 114852675792889672121417788)) (node (node (lf 92369178402948) (lf 105564391079976) (lf 92369178402948) (lf 92369178402948)) (node (lf 105015105904783) (lf 792708305234821128) (lf 105015105904783) (lf 105015105904783)) (lf 1777817) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 139650862661696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 9002866868873060663308) (lf 134702322458773) (lf 134702322458773)) (lf 7047274535) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 9297969755648862617644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356211743) (lf 9445525689442251440164) (lf 35738356211743) (lf 35738356211743)) (lf 17248886961) (lf 819749701120606252))) (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1062965522482430002) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153036) (lf 1099008059235991612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 115457138711704186097745982)) (node (node (lf 9887797105876965343236) (lf 116559775957036) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622097) (lf 9445777875628221857800) (lf 35737416622097) (lf 35737416622097)) (lf 1810525) (lf 3457321)) (node (node (lf 10330573011789929414664) (lf 14228062292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953510069) (lf 8560036925811680657422) (lf 12953510069) (lf 12953510069)) (lf 15638257833) (lf 3252619)) (node (node (lf 1384489) (lf 9372080991117006307372) (lf 1384489) (lf 1384489)) (node (lf 106115691405487) (lf 9003074047650059616292) (lf 106115691405487) (lf 106115691405487)) (lf 112434676543674628493180980) (lf 11274616848))) (node (node (node (lf 13221601413) (lf 6862963498122637312024) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 7231754255613330292744) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 102762974726248130400632852) (lf 1729453183732744256)) (node (node (lf 96217938911367) (lf 102266661453876) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460905) (lf 6272631652368769122316) (lf 12953460905) (lf 12953460905)) (lf 1876163) (lf 3326269)) (node (node (lf 104464276209806) (lf 6862972508620426952734) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638710399027) (lf 9445831922122285285390) (lf 34638710399027) (lf 34638710399027)) (lf 13429788191944845590572) (lf 3408255)) (node (node (lf 11879653543) (lf 7822284280641524072506) (lf 11879653543) (lf 11879653543)) (node (lf 140200551833775) (lf 792726996932493354) (lf 140200551833775) (lf 140200551833775)) (lf 8523800631) (lf 819741997224149008))) (node (node (node (lf 11208417415) (lf 98966650126366) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810447) (lf 6493992579054663139336) (lf 61026049810447) (lf 61026049810447)) (lf 1777875) (lf 3350935)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 9002776796880513089548) (lf 33538661834773) (lf 33538661834773)) (lf 7315693605) (lf 3440973)) (node (node (lf 29140078370853) (lf 9371810767442782191646) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026797) (lf 6494001601647080685604) (lf 35738222026797) (lf 35738222026797)) (lf 140203773485231) (lf 13087653934)) (node (node (lf 1400875) (lf 950356287794053132) (lf 1400875) (lf 1400875)) (node (lf 17248559295) (lf 855780690384879664) (lf 17248559295) (lf 17248559295)) (lf 17114833147) (lf 1135001672419213328)))) (node (node (node (node (lf 1335429) (lf 138546787237904) (lf 1335429) (lf 1335429)) (node (lf 59926672416811) (lf 950363986388828202) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 1098976173398392882) (lf 40136939708425) (lf 40136939708425)) (lf 141304224719085)) (node (node (lf 2885804043) (lf 116559507521576) (lf 2885804043) (lf 2885804043)) (node (lf 131404458746023) (lf 9445525674049088651272) (lf 131404458746023) (lf 131404458746023)) (lf 679963) (lf 3522847)) (node (node (lf 2080579607) (lf 983112) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544503578662) (lf 9445615748240659480588) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15638257863) (lf 3440987)) (node (node (lf 88859811120685952419553314) (lf 9371765739143089799212) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956063) (lf 882795691481989156) (lf 69823350956063) (lf 69823350956063)) (lf 7852679219) (lf 1135014320695902262))) (node (node (node (lf 1409392645) (lf 116558433779736) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 129756532932668) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322848423038629232654) (lf 9002893917958615629886) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 141304358953199)) (node (node (lf 9463480452) (lf 98967723868206) (lf 9463480452) (lf 9463480452)) (node (lf 35737416572945) (lf 6051171644292049518604) (lf 35737416572945) (lf 35737416572945)) (lf 1810645) (lf 3457327)) (node (node (lf 972861642219094152) (lf 17046683768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953510041) (lf 7010555459613533536270) (lf 12953510041) (lf 12953510041)) (lf 7315742763) (lf 3449251)) (node (node (lf 26940786663433) (lf 864786794020339758) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 792724797909237798) (lf 106115691372703) (lf 106115691372703)) (lf 139104664461493) (lf 12214255632))) (node (node (node (lf 7231862348606289805445) (lf 7822194189957278826520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189349415) (lf 6124958618387998687240) (lf 26941189349415) (lf 26941189349415)) (lf 8117540287063797563540) (lf 2105599)) (node (node (lf 95668115988618) (lf 12080234548) (lf 95668115988618) (lf 95668115988618)) (node (lf 92484965266054652776169490) (lf 7231862344203410636812) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1892547) (lf 3522881)) (node (node (lf 4362330137) (lf 9371729702649489375262) (lf 4362330137) (lf 4362330137)) (node (lf 94905178124558541550665754) (lf 9002749779680795328532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980484325) (lf 3342721)) (node (node (lf 15637749927) (lf 1144019866924679232) (lf 15637749927) (lf 15637749927)) (node (lf 9371810785588751548590) (lf 8707655929791062081578) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1144050111280365750) (lf 1134993975837704208))) (node (node (node (lf 40134925950983) (lf 10603790366) (lf 40134925950983) (lf 40134925950983)) (node (lf 91277957943850287122137102) (lf 8781388844198808289288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 2023635) (lf 3293449)) (node (node (lf 10182836929063844724740) (lf 12482871354) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412501) (lf 8707655913298387664908) (lf 64324987412501) (lf 64324987412501)) (lf 15906709733) (lf 3408207)) (node (node (lf 88255274414891845003001860) (lf 1144001175227056158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860077) (lf 8781397866791225835556) (lf 68723570860077) (lf 68723570860077)) (lf 16040960177) (lf 13087719478)) (node (node (lf 102816082665643) (lf 1098955282677653516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1614019) (lf 1098975073886765104) (lf 1614019) (lf 1614019)) (lf 17114816755) (lf 864786790262095888)))) (node (node (node (node (lf 1597575) (lf 1144052852273938448) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 1071972721200316458) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101460469257547055112) (lf 1153025966801928252) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1153060609606975708)) (node (node (lf 13624254603) (lf 95669054717996) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1098953083654209544) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810643) (lf 3260709)) (node (node (lf 10671562903) (lf 14227767372) (lf 10671562903) (lf 10671562903)) (node (lf 12282388647) (lf 9003074034455920082956) (lf 12282388647) (lf 12282388647)) (lf 16577781927) (lf 3309929)) (node (node (lf 127005338443943) (lf 94566053675052) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576082975) (lf 1153011673150750756) (lf 34638576082975) (lf 34638576082975)) (lf 16577880243) (lf 138551552344136))) (node (node (node (lf 4630683653) (lf 6198817661073102192664) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1062965523690389572) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 9445831971600308535400) (lf 1745107) (lf 1745107)) (lf 1153061709118554302)) (node (node (lf 11543879812) (lf 11677532206) (lf 11543879812) (lf 11543879812)) (node (lf 11215908654132681310224) (lf 9445372553860781031436) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1040479) (lf 3162419)) (node (node (lf 10671579275) (lf 6862963501421172195358) (lf 10671579275) (lf 10671579275)) (node (lf 12148088985) (lf 855761998687207438) (lf 12148088985) (lf 12148088985)) (lf 16846282987) (lf 3219847)) (node (node (lf 57727649128485) (lf 837768491569725492) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117023) (lf 9445525690541763067942) (lf 140200686117023) (lf 140200686117023)) (lf 1135041812513849524) (lf 622608))) (node (node (node (lf 2617368583) (lf 783709902878392344) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994343) (lf 8559928836122088685576) (lf 34637904994343) (lf 34637904994343)) (lf 778329) (lf 17249050817)) (node (node (lf 26939175854093) (lf 139650057355316) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 9002749775282748817420) (lf 133603213631667) (lf 133603213631667)) (lf 1990819) (lf 3227973)) (node (node (lf 319523) (lf 9371765731446508404766) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 792714902304587796) (lf 102816351084699) (lf 102816351084699)) (lf 1957999) (lf 10939990040)) (node (node (lf 128104984289445) (lf 1144019866925072448) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581121) (lf 855777391849996330) (lf 1581121) (lf 1581121)) (lf 13872528070710259515480) (lf 92367030124560))) (node (node (node (lf 40134926082057) (lf 10604183582) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221931) (lf 747672308961034248) (lf 131403519221931) (lf 131403519221931)) (lf 1777753) (lf 3293453)) (node (node (lf 10182981059645284720644) (lf 138550948364346) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64324987297813) (lf 855760899175579660) (lf 64324987297813) (lf 64324987297813)) (lf 16443613413) (lf 3375445)) (node (node (lf 125905692598437) (lf 810740296735686696) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 8707628904894762926116) (lf 68723570810925) (lf 68723570810925)) (lf 17248936113) (lf 1597512)) (node (node (lf 129205167038635) (lf 1098956382189281294) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 8707746005082144538672) (lf 46734412161093) (lf 46734412161093)) (lf 16846250171) (lf 98964099989520)))) (node (node (node (node (lf 1335443) (lf 95667712540696) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1098975073886953520) (lf 26941055082509) (lf 26941055082509)) (node (lf 128656485138570) (lf 1062977062656868412) (lf 128656485138570) (lf 128656485138570)) (lf 2089087)) (node (node (lf 13624500363) (lf 105564659515436) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 9445615746041636225032) (lf 35737416622125) (lf 35737416622125)) (lf 2056403) (lf 3211559)) (node (node (lf 6715326495144419672198) (lf 14227767374) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282290327) (lf 7010501416418004992014) (lf 12282290327) (lf 12282290327)) (lf 66527500509225) (lf 3285391)) (node (node (lf 8486322024707362447522) (lf 954857687056285740) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216672815) (lf 8707908128071660404772) (lf 69823216672815) (lf 69823216672815)) (lf 68727597867093) (lf 756688302966505488))) (node (node (node (lf 11074084997) (lf 711652312061558808) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 6051162634893771505672) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 70927023841401)) (node (node (lf 43433863553039) (lf 11677925422) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 666609714691473420) (lf 11879702697) (lf 11879702697)) (lf 106994141370981130044981282) (lf 3506487)) (node (node (lf 1302559) (lf 7822194193255813709854) (lf 1302559) (lf 1302559)) (node (lf 100067639099544) (lf 1152999578522845198) (lf 100067639099544) (lf 100067639099544)) (lf 15772246187) (lf 3441021)) (node (node (lf 10920940892388331929608) (lf 7084387493895012302902) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 105015911243935) (lf 1153012772662378534) (lf 105015911243935) (lf 105015911243935)) (lf 2023543) (lf 16912449552))) (node (node (node (lf 13355786375) (lf 1143997876692516888) (lf 13355786375) (lf 13355786375)) (node (lf 34637770743847) (lf 666607515668217864) (lf 34637770743847) (lf 34637770743847)) (lf 974919) (lf 3195139)) (node (node (lf 1140957193) (lf 12214435894) (lf 1140957193) (lf 1140957193)) (node (lf 8929061900174174208146) (lf 7010528436916257636364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7852597349) (lf 3424585)) (node (node (lf 1368227) (lf 864777995108745246) (lf 1368227) (lf 1368227)) (node (lf 1126004372998078618) (lf 9002812830075578630164) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943791) (lf 1135014318682636312)) (node (node (lf 11879653513) (lf 1098953083654397960) (lf 11879653513) (lf 11879653513)) (node (lf 4362575921) (lf 1098971775351881770) (lf 4362575921) (lf 4362575921)) (lf 2056315) (lf 837764092583575568))) (node (node (node (lf 756688309476966532) (lf 95668786282536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 9445480638052814864392) (lf 105015240155279) (lf 105015240155279)) (lf 8120901705) (lf 3277077)) (node (node (lf 117110136283269) (lf 12885540928) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 1071933684510588940) (lf 134702322573477) (lf 134702322573477)) (lf 16443547813) (lf 3490133)) (node (node (lf 125906229436549) (lf 6862999537914772619308) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356244527) (lf 7231916400593078714404) (lf 35738356244527) (lf 35738356244527)) (lf 2105581) (lf 14228676692)) (node (node (lf 8633913991695816810658) (lf 1062965520469164052) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 125358554259650) (lf 9445777897618454413360) (lf 125358554259650) (lf 125358554259650)) (lf 70926889492541) (lf 1144016568389681168))))))
set_option maxRecDepth 524288 in
private def p20945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fa32ec7350cb912fe38a84be892b1c3c24a47098e161252383c70d0929119638384648e0b1c1423246618e121192003c661000d064e28381570325344e00c82de9a23045c0a24629896e18a2635c15918d531860b08c6098a3057c6284a6d82c229b22fbc1610bed0d760b0835c831305740c4418782ba061a1ffc3ef07fd166e21d859a830705740c1418582ba06120c0c15d0301068e0af81a2834b057c0d241fd82c207f20d0c15f0341067e0af819e833b057c0ce4455886e1152227c437089d114e21b8452883f0fcc20f440187de1002201c3ef0805102e1f8840a840b058410241ff82c207fa101c161040508060b0820085bf058c16f42e182c60b8216ec16305b90b660b182d885b7058c16d4c3d82c630f2670c3bb19c119361d8864c994717246514c6f82c231ba0e5c15f03951c6e0b0871a838308c40e04d0f823a0f140a54d0d883a108a685c139077e051a684ccc90bad0c4e08883128a17172c28545a98b5a16a464a47418bce33da2a5c54b198918762a785af0c391bae3a087130dd51bfe37f8740990b10242128417190a1b9237cc6f908c61cf434281269a0f33542ec4d058b8a175a681c73b0c091b3636683e2995f057465746cb8d960f8a680c3c5029133fe2f585e909b11b7e39786de99cf153c2a584d88e87179c1e58ce68bb7176c3948745096e1d0c3124cfd8bca12dc1ca85c70c4933ee3258cf299f317142ed4cf78792148267ac6ed0db5111621a844499e712c46774cf18bda0f0467346ff8e261bfa677c487097929f603280cc94df2a8c53781ad14f91bb63a286ec99db01c403a8848992305846484ceb873e3392658c4b1090e32c2674c51f08fe01d4204841899cf19245bec5650c6d2a261e18c7a8da32a245d881ab16f91ac636886b099cb063418946af8e461aba66ec5d70e77337439d4ce399aa175a670c11d19bf04e40a54c77874a194c63b4cdd8e7a1caa66dc5e30b420db4302464d8b9a19346604cd9893612741af4cd7877a31da66acc4b0e55334e0998cd186221aee1a786bb0d871cf43614ccf886a0fdc2214ccd8bc23232665c03b01611ae63a286b88acf159c66246638bae198c35c4cc9991e1ca2663c4090e071d143818464998b17242e584d88d9f1b443674cc38e961bce39186f29983179c31a4cbf8b42175a620c5c5188132f623981449977196465a4cb98786310a65bc64b196b12c425e4cb3896232c632a84bc995f13d40c14cad8752310a632c43718c91a3e368868e99570c4435ec72f0d791a1e3978686995317b430b46cb8d961d0a653c3b70c6a128c0a24ca58be217bc26c4ca3887617bc2cd4ca18be60f0c31d4451886e1142226c4370899327e1e580878aca18e2042c0850012021a64ec4b10c2d326e2b3856909b13266168835a992f178c1b48604992b15742b084d8992704740a246c18da21b02648c5350401323e3a28742991b12dc2e383a10c49322e2e3838918fd322639e873a8df71bec302872f0e7d321e37c8c858e7a1b72641c72f0df532061dd811d188531fe25b85e10c8231fc312873b0e7a1d1a285c50b0c651b2e3a286ca98ff190463ec5e10c0931ee08b8c4298f304dc0a2416d807205b234ec07b0a331a7439a866a8a2f146428b847498ef17cc290c5cd0c69137e26f85d10a4102d602180b498eb07cc26c4c73812a02b2638c4a3029531be29a80950472080a05bc09d094902ce059800b016d29ce28a853b14e60692636c4fd0b6931ae2988267011e07aa0e5c27b0a22072c6284c69811e09840f54c678cfe1c7c34b4c65895e1142630c09918c1318e0b182fd0b2a0b72630c2750401317e626869098bb010c0804c5b8c42156a0b5c15509d60bcc0b54c598116035c05242b38d261cdc35a82b298af153426c4c55827a04ec01146718e6e19c2331c7450e510346355866301a1197632e80068e4b0a0c031820109960692158c69d0e6a1acc158465f8cbe001a35bc3d706790ade53c82b68d131cd435b46698cd21a2207ac5a701ea199633287248c2b185424d861c98a7038c052454980ca11d2203c3ef080d01a603484748a5f14bc0ac808d08421522628c0630341313e0ce819f0026132c102471d89fe057418181828a9315240f546678cce1c72626c7350d391a860ae804d0a02061a331c6630d41144e1f880650a26102a542c2b314f31a7439a86b2838307040ae8271150a061426084c314f12a16004800b0342132c10042cf81ce0b3a340c3ef009a1404201440587de013428084048ccb199434046a98e6a1aa253cc1a114e7004c10046778e2219da36bc6730e4e1b5a408c15d009a14040c247f7808a02b234ac7270d291c6e29f809f040515262a486a90e6a1c6a068c15900ae09840c840cf819e004c068425f8fee20442d2881284af0154283819084a309445398a8104ae2a12128c25f14f2094453a425f84be093c5444a6d813214d410246cd8e5a1cbc36646e18e461b8241ec437090611d241dc1b1035229b22fbc53d040117d62fb85f509b114e612680bb107514de29c8537094920ee41d80bf1079312e39e86f8884b10742124c498bda311e0f78360988b17cc31b435d8a7608121adc35d09460d6a621c139028931061668310891312042eb4457886a115c2448446987f024c04b84a4987b03a416e4c3b82aa05b261cc043015d) (ReplayFast.packedGroup 6 0x1aee099836d0bc61aea4f7c3a9028d277e291807b0e2f19bc38b472b807602ba218c41d08611c061508ae88d7f154c30c468583de0d6a330c5ed06bd103632d840c8a1f166416e440d865a0ccc19c840d1062249c46988e5086a11f4088850f0b3a169449684b1195223d44878701059a24bc25b85c7072a0c4435f866108122482287c7bd0222249c46980ed08fa243c03981270d0a312c28789188d770b341c986bb18811b6e23d847f10b510462588ca8881b103436d8339065a20bc411843508f6168c2e282c70cb620a441584a907ee110c37b86fd18961ae464786e90e56175c2ec851d13be209420888190972044c381840910591046656841108da20d465d863f1065277e32d882b0b8a310440c8411106a0e542f2862b0aae16342a18d0d1059242e32984108e03179c30b46698222043c43444618b8a170c4744411882212f4235846d194d104624e849b076e32f41db8634881b0b1c36d833906660cb420688e30822127425885b71252168448684610812247a230c7bb122e247c4868073096a107423086f1085e02e405f80bd117a21d41d9814688c304442e284810e0a287c4ef80e301ba27bc4fb803b1a711046088865b121a245c25e846b08da1eec48f8409083a104421786f10d7a053443a8cad194e23cc6bd892a882302e405f80bd117a21d41d98148881b0b1c24086db065a168c076840d11ba24242e281110952143c68387010a3a19a4093865b1212143c37b86ed0f6a242c06c80df083a348c21885431689103636d80ed0b4612041968461082201cc09386851896143c20685c511bd104624087af0f72171425a841088c3118408888df0f5e0fdc287807318b51b6e19c8333065a367c21a847b119a231441088cb07ee171408888cb0f5a233c03984b508121c0c36d8416998f12d46634da18aca163220cc4b508121062683c47b1a0e111a6cfc33311a131060898c409b3b0304346c68d028110a625483f7085131061c98c409afb17146be4d9b8d2a19ca6ccc5450c0d27162e285c31389365e23684bc9af316846bc4d958aa6092a68bcd171b2e36545e3822915b5365e104821f043a2b726cac21104262ba268bcd1716f62b2410b8b729a2f345c563822316e9364e1048221043a2f726c8c211042a2fb268bc20d04162b2a5e8cbef15e2085c5e846838092115e27f8188882310d420686f70e02312c38186690e56049c20885d88893154c121440f8812345a206c43508ae112420781270d0619a438187330819103e20784130e061ca42ec450f8952111a286c50f0a1a11d26c7c4ff0b71348e25484271a46111a6b8c4f11ae13636108821d17a5362e27d823f03112d1e60380dd168d36062d184a91a8525466c089509b130fdc22246ff8dfe31f23fcc5a30ff1361e2d08d098bc234243124d8586be17dc1ad4d83801608026c0c14d0ff1356e1fb8d5a9aff0e9c62346c18d821d326bec47b0b3e12ac6a14d7b872a3102605cb5d0882302a6bcccdd19b532ae2e38caa9aef171467e8395059a32ae65587488b5f16bc30a4b458aae1632085c39d01762d12082c10b001a04126bac59f0bad35ce00580808e33026438c4d7189de1852346c68d086535be04a82009adb0eac6b5c5651889103620685d89ad311cc0a54d67994a18ca6b2c0450311358e00481a296b72fec2208b5a9ac313e42014d5f881611d26aec0bd1a4d10a62218d230851356e25484251a46110a384c5e30e1135660898ccd0b8e355e38287489aab1b6c20a4d53899a16d26a8c4fd07fd353e2f9863a8a97153c2a54d4d883a1c226a5c0470801352627e84069a8f102439b40c7818a031c0114cf98a3e33e268cc5c71a311d0632587409a8b0f240a24d4399c6111a6a0c047080534fe04880b09a7b12ac07685a5088d34ee2e683c90c7534e602c80809a6f0f0c6994d35810200540804d338be618d2346c6f30d1934c623185d68833119437084189a5f0d642524d2d807a0202695c019020134a626685b2990f321c22145378a6e107a693c409085d34960208400885b330c2164d238dd21bf2690c6b91881347e2198cc30c4d34762418cb69a37170c68cc5e10c49345e38287490c55345627e84028b7b335422145b78b7a13142db4ceb883a10ba634c4e31875316e6438416989f14540d2474f8c961d3a539c4f3080519ee32e867a9077013428081888e9f173466047458bce18ca39ec5a90c651cde20e842c8e6b012c201472f807a0104227472d80be11d2393c423085a1bb437147258b8e33aa391c50518b514be10d852e8e430534413416d89da05b238fc161189d1c660b087248e2b055c634471382c229ca388c1af10750b3e0ad82ce84af06cc12b419182ae06420c7c157031d07ae0ac81ea83db05640f643f987da0fe21fdc3ed07f50ff61f683fc889310d4224417182aa05c2217c4b5085d111e21a8446888710d42214625896e18920a0c4b90281189e25b86268c4712dc311462b896e18aa219c4b5086510b625a842c886312d4218416f82aa05ba0b4c15502d119863898660800f1c9c003467d8e4e19f225fc737097d197e39b865e8dab1cdc36a46938e6e1a4a374c7230dd11a9e39186a68e0b1cbc382470f8e5e1cb2383c73d0e0d1b9639e86e48e131d1438446c98d921d3a386c6c90e411c2e36487188cdf1c44337467f8e3e)) (q (ReplayFast.packedGroup 6 0x80a72dc15d02c2090271bc653075638dc25e4e5989f6061a5e1c5e11785395e32985218762148272ac4c309a616ca729c4ff047637fa728c5cd0c712f0e5e18d1a8b2b1654660470989721c22218c559017e10c2727c53503fd35b63288d6c9c9b0a9459a41f583ea0d82725c4ff030d361e2e18d869c9313dc2d9410b819e042a5bccbe117a608745bc4e478bce1862722c1ef0531390e0f782948b7b147c25483f70b7939061d58c449c7f178c1b78d989c7b0b041f54e3b875634ca71cc54b0c31109e2a280a3084d38de2358d329c6b0724719c05d0105330627f85b498230d6c18b829493831cbc0974957870e0e044e0495392a6255c4ad460586e616843024c0386ca0da41b3898697c7192c6604bd58a4e14a4652434d97061c845e7434986922f8c608834b18250d261a48bdd068e2f521a4c34d069230321f8c3f1087211d22dec47b0b792ff65fe8bff0af6300a5fec5850afe2ff2578caf108822af2718c4c3099614aa717cbe917de11045ab49578702255a643c0590efb00ec04147078bce159432486328d871d1c361834e8bbb10d425487068bab1df43bf8022882b321c20a445b8baa116c2ee4e2d8b8612b42d0837318fd31063148cc3086116f62de85dc8e1304cc38446638b8a198c6204e2387060da47114e2b877e310a714c147029212746cb4e278b860e3c63f4e258b3e11ec2e1838f1a11388e2e184a90b3e31fa710c4ad07ee14da6c0c48101da36026f3c38306fa23a2680c11d1a011e863d08151107136262548d8892af0df41c18956864706c41914cc98b8633220cdc15f033536461c48de68e4308246c8462582a21c8227ec6430c49112e27e844a834b019c0d247f7812a1fda6d8c03f1b611b6e24086da9a8b04746a24d3d88fa34f20b6c15502d91c4e14287129c3f045c6564e0d8906383270ec48719751a0e18386828c4b17941c18624907b144c41e46258b861892671c5cb0b92329464a86368a6f167c67184428137129404d853699bb170c66e8c7c8e4f107439346fb8272050a223c5a50df6111a5e1c7471912180a5b7c483095e1132551c7550efe1de43bb80a3085129be5518a6f036606e45b74ba187de13542638485089e113407e85b4970307540c24b6d89461862551caa3178606ac5d04a7b8eb205343aa471194ca2e043888b6d036a29ea70dc165042608ac108435386a6129270cc33f1c2f0eb41f54e1596ce090a709c5ed0c312c362f684a496132c342e88b089767154c30a4b8194ca2a345c081ab176538460eb8e009c1f0e9c1f54e0d895e113a225c44b080d382e0f7817d048125f605f87c28fbb1f744be80bb0fc51f7606080bd0fb929e604c853b14f1382600980ac9c0b011c2b1c4f9080d157e2b1855f09b1275e4eb855913a525b60fe81ff001638122cdc0bf12d9095e2cd84d882af055c12b4e07899608026e1c0451b85381626181849c0702540fe4e0189ea37fe02281849bfb0c6c288819e9bf713d40ee8df3807e06120e8c1d11be537e60a788629bef0c0c30b4df591c623cc1ca892a8a2b14540d1419b899e066c0114de38a22068a3ffc7d107021ffa4b3cde312cd26fe1cd89be8a5f13942974df38a2201740d14df18a2a067a4e4c063033926b61d189c88fdf26b405e87ee9bdf01740d04ded80ba06726f5c0d300a601e26f4cc5f1bb9254e1c783890706254a6cdcd9b0149379e1d0839512b1379602a8dda9bc70e4c4e44de1850e033a6efc5050a45377602b826b1bb5151e29685ff0a8d376e28481909bb302440654dd781320d726eac5230e161a9236bc05901950c3e28a8c50861b0c3c231830c814f00cc1fc86d7014d287e28284e3143e00c461d432380ae0c8a53cc28b04010c8e2838259056a29e40c8428f8ab2189a0d2c4730c6618d428a828f064606926d3c03b1b4d346e31f8d1a89e713cc0208406885311e42144dd3823a0ebc0a44dd18b8a147c2ec4dcf95d22dec1168bec96cf07fc102809504951fde11a87f68baf170c2eb4a7589f213f430a4a6594ea06dc0d881bb14c929d65b381b9035a29d25b3cb6714cd37365c3822915e5372e5c2822915e1372627f83030b71371e00680ae9b7f08545c88afb043e2faa10ac21515da087456842158452088c5c04213842636fc56e8215159536fe10d8dbe84272bf45c9821317b90846108821704522dda108cae504222b4a5ebc4fb0c292b7e5eb8adf17c6085c5824adf843208bc56f4bd798262f5c10d8af69b8b00fc6e1c4fb03092b0601a803900622b026e0c4ff030536fe1168b749b7b01140c04dbb881a0cfa6dccd9f067d36de4c282cd132536d600780ac9b6714ec0ff4b6783662d9a6d8c1d5030136be00c81089b5b13ec0c14dab80860422309c4af090612f22d6c4b30a9e16b43094da99602174457d4da7812202ba6d2c095015d368e024804d089d1cf630c873d0c2d367e2068d8b890612bc32d84bc987b120c25780e90b2a30f46c545998b2a13dc2da459785b616642cb86349b1716d427e844e81d3114422680e9009604026bdc49b093a0d82664c63f0bc2175e2eb8cc90c45348e00480ae9a1b010c023844e885b1564204841d085a18aa39ec5e70a961cf2653ccc50c71323e0228d8a98b7024406645678c6a159c31b4b45898a0b6a50fc5230e161a6a09ac139028d046e09a811b0289) (q (ReplayFast.packedGroup 6 0x4e42f983c306c1000e284853104c6000a6cec6430b8618a26a1cc2b17c2098c5df4d318ca2021a690c5f90b7932be2d18d428e371c6c29a80b7040503fe2d886591d5a2dbc30a80ff1ac1024e04980ae98cf0da41ba89928d8b10ec16f448d822e050a1a7c5e30b420dcc16685c5069e12343028d790e721174690434f8b8a0d3c6688d310d89315626982e09563319c77747f981b2035452140a78826029a396c1190e59107e20f84a484bf097c3fc87ba80bf017c2054a5194a2037c5584b2984c62ca23fcc59f0ff12dd666b8edb1b6618ca390cb751b261c845e34b7596f62e4c1078b7483af075c65741f5804631540fa45af8a9e16ba624c1cf1bc518762f384b11dba186430e85ab0a9639da607c54515f92e2e2048d9c971311ac25e4b5f876638f25aec49b19dd1b0e16686c319f92d2e09c8b4a969f33dc347c4a31a89123e25c86f10dea1c14347848e96970efc6244a7d890e04742e683c91a8a3b6463c84a114fa11d2397c4af0e5e398238ac201074e080a068c0d10e292d26141851118a12b1e1d3868482df37a40b745bd8c8a16f236cc0130016020a176cac70db20bb417982e516bd2b1e5638b49172a0bbc5c44b4985ce0bd45c54ac796922d2c1748b4e85db1b645ae82ed16c51b6617b82f105d6303a109c013001601fa108c213042208bc10c8ac68ccb04b404241eb89c605ba001c191000607aa313c6410c4d169e02c8c5a81e7039c220858f01e619942d343fd81e61b641fe4df9862a0b623d0cdf90f413bbe07380ee9ddb06ac0da8bb69dd7005400c80cc9dd3002c04c897a9dcf0f0c09c8d33188a11cc53c814a9cb3396412381809dcb1cfc3878d749dc700fc770c4f5030d399e04c81fc9383121407d89c0828304cc08983930281373e1838e6687f3014c01380d300f5055e270815707f21b5434f4d6980b20204346c00b01990886110868c8137026c6b4453d8a7a080a5a6c6530c252b4e1818e4a9593015c12c819095832b045648ab9006e2b3a564c02f00662d32110c2211592087410f8afc9593088457782291b9d0886115822d04422ba2346cad30d1a2b241178dce8d1b08943464ad397062b4c1118b929dbf145c6af4edd8bce12c432586169db714f40ff467b857a157c2c640f18cf603c22ddc437087616ea672c5c519c936e66dc833c891f123c0a04ed9822e052276bc5f30c650a3618d828c9dab0d441ae428d851a070c0ce4ed38c26196c768c153113d36ee2ab8e6e8a7f14fc10049579b760cf24a9c95712a5374623f8dd096fb0ed45be4d8988f236226acc4b71ab126c605e80bb1361353e1e08d4e92f7091c72c82408d1b089c56546278bc2181a249c7d700e625ea231c6270c52124c231845f0d192df63288b7c8db319fc36c4ecf855a0abc43e480f8182203a766c5a31d3d3b2e2e683b10c7116b630c86170a9e16e22d4c5e70c9216b42d48ca319293b26340845499c7338c31a4ec780920422225c04b08953b1647183f711bd3b0e38686a488a3113c68a84509c8b0ee472245db8b86176a760c04903013afe1c3838f11d1198e23d85a30cc5255e1c789569d5b16c474342d185a23ab265bccb708d62f8a75ec1af1bc93aee0b1816106b53ae620484169d6f0f046224ea58532018c0d14ce582260e746724e8d8c6a18cc2b283cc9c4b05cc0f78242888f12ac2234c6580b2008a2dec14f02a216f47528e8d0e921c3c3ce84871c4a1eec19580fd18ca1ebc2ce87b508fe341275ac337111d3a960a88eb50f821edc32786131d49388623f8e20992f11ec255859f1a0a1cec64b4cf988fe33e275ac5bd0656053c0a8879c936724a448883f712351fce4d980bd0fe53ace2cf8c969d63138c0b84d7588f635d2757c81d02e6206a756c3b90d09107e61f841e9d4b3a943dd4eab80c60322737c3f71cde351a754cd0d015d16f62de8ea782a21eda636c44f18da11422dec5bd1d4305443d645bd9d1612b42d083731c4e16f40a887c08b7b39fc2de487f90fe0abc3d54d3188ba34c2289c51308e93a2e0a887be8b7b3a2c2de85b711a212b42d083731d4230b2745c9290b7b05443d685b702a2053c3df8e250b3e0dcc61685bd0c9e3a2a2dec59f0616193c2de88349d1711ec4748e8b12253a9623d87b51d161eba751c64f11ad16f64748913066216f444a4ea19c4e193c4954e9d83de35ea4dfc3a1137d39be7378e9c9d3f0fdc74ec47b0952110a74dcaf3151e034c59a4e998b9a0ef46a74e9789f20ffa74ac3df1839366625683751b313a4e3a586f31ab93a462e683c71cf13a3e29f841e9d1b0e3c68d4d318e1e34c26aec41d1ab93a2e2e28e209ad70f043278d6a9d130f046b54e8789063192742c17306813a0e06582929d03195435f4e7f8c9e184a73ec4831a1a398273dc64f19ad021e2e683c7010d39e632780869cef325432786329ceb17343194e738b3a2dba223c0ed088d08261048b968bbb10742ee4e3f895a38fa34ec15700aa1a7271cc5e70c9238e43834e718bce192435f4e6f8de61bf22dac4c909ae16d2736c0451c95354e2608d52899f145c0d143f1899e13542e783f09a8711ec6a140b1801202c224ac705092939ae53a83fe9cd30c04733c049030d29b61438a6c9ccb02440644e638d022dba033c19d033e019c28b4e618906319468a8e0c9cbf05343f34e5d8a6a) (ReplayFast.packedGroup 6 0x207c46088bf0902211a420c84b108201cc4ba484b80e201d442b48498c7e361a423c8c3107222f2422c30317ae061241cc63f1a111fa65a281868fcf361410084d305b91f8e3a586f31a8d1cb665d846d195916a6455865511561f7c2d4810f19e61cb444f890b19761f8c450861308da11dc656881d114e2294456889d022210d425a84091aae33f2396c7a919e61cb23f1c5c70b8a26922d4c5a911351f7e45587df1c3a227c3d487e182a2218a3efc8630f421ea22d4c8ab0fbe32c445087a900e6043c0a9889f0cb20c9c30985a9020a298c19680848fbf32c440e47dd801606223e1c0fd08a51e860a6881c8f13171c1cf842c8f0f0f24728475d8e061bdc74f474f969a227a22bcda308ad1cb60a9881c834b0694034c0691dbd105623c83f708121052392c2751ccd165e08985968e0f1cb404146d182221c92326c03d1a6915062ae8540883315941e58c9f083218da130cbaf165a09845e345ad87ee3212025c04b080116a638388988b2f0b34099836d19a110662518cbc87c30b04707431d89e216cc128c4cd0a55043e128810f0c7a0c741eb834119de12c477e431d863a227a1c3c14d0f750c76128810f10fa18f4454889b063a3874454887d1142147c30988a708f610d444d85c5103a044403b841911490c7631e8613114e22ac2cf88a11146374466a8e9e861f36b46e0861484a30c3c197832704a21934454810f10fa18f44568899103a22842e1851f0c26229c38388a30b4612a4683430f9152094431e889f0c8622b4258874110c6053c677881c84a3094444f830f112e0eb431e8e3c861f094444f832f064e09341878851108a214c31f885518ee0ec4485884710720db41cb80cf0fba2cda187c8a9061e094444f831d127a05343f1431d9216267431f899a861f094444f832f064e043c454831d061e03044be431d849a21f431e890b075e04747148c7907d6033404285890012018c2bc818114de1564456430f849a0cbc193810f10fa033c18e830f07620e1c1f089350f8624dc038836d010a294a1f0c87d029a1f7c1cb80850fc201dc52a43878fce05344a1431d8c7a335c187c30f128a18fc4a1430f861e18fc72f430f829a1fa2128c5970b9a18f40438b7507ae043c43e88970546094418d83c907c20c3c16480cf0fba2c8c5948b30861f18f42cb8cd704a20f241f0810f10fa021c44b82a30b9a18c418e80c11dee033c3d0832b165a300c44e4251821e21f431e8597010e225c15183d704a20f841c5830e863b266c3228998861f033c16487dd165d09462e686350946394443e8087112e0a8c5ba8cd707ae04740a582c914fa35a41878343064a094417c8ced0da20dfc3ef410f8c7a043c18e832d06520cc444f83870b520f842cb811d19ee39442e68cd7010e128c2f7814b107a3bac2db810505be0c940e182ed130a19144c345a98e9e16a22cbc7870c82190c4d14387821e0c741968331070e227c4548645029e214a1c3c89f070e1d3c0a78854870f227c3218f06863b18f418e8339090e227c1c386410c8632d44d14387863a0ce444f8337021e165c63d875d0b5a0f841c38787934a19144d343e1928219144a143878c7a043c63d8e890672227c1c3810f019e1f741f08b368ebb3c0418e4597915a043c18e83370672227c31e85ad0b2e33cc455864518ce264c6db837d181116b631e878913161e1c4c78645131a12c439e8be30bce17242d6475b859a334a18ec8a9063a18f43ad8849134e190c3ae48498c7a19143aecefb113d1d6e3ad8b4d08191d6e454831d113e1914455431d8c7a0c7432ec61312ad0c76199889f063a16a6454864311590c7665b810f8c7a3bec0878337113e20740a987a8821f22a431e810f067a227c3228cf31155043e44f865d0c7a0cc418a831d132a1914321810f108a1d6c3ae885310aa1d14424884d0aae16a442785a31cde212a087c613113e043c4d083c9029e24fa087c89f021e03b40a789971e0a0f243a28557127a24e4779893a821f0dec4c38989077a0f243a2897f126a155c4c089830266043c5c54997934e0f244a14995913e26144288d2f133e03b477f89a5132e265277fc3c91dfd265e4cc89970ab23bca39ec4b30bce1cf23f2c49b09791c1e07688a68cbb225c32e863d1df6227c78183370e0e21440a987e48e0f227c31e86430e0e2154782c1530fd11c1e2588b890e0d3c0e31e8efb113e12c478186431e0a25046778f07829e2142782c3c519e60cf2781c3d71e020cf41e283c710aa053c4a24f01896218f4677465d912e197419c889f1dfb22ac32288a88cbb3bf432e8333113e19043228851134a0f2c77fc14f12813bf642989a31dfa227c32189a70796053c4a14efd8c7a3bea32ec63d0cba3bee309840c8cbb227c19e86410c8a0f1c4d244e582b2023c029865c87fb110427280e701e615141fe412980b604a403f4b81807e2e0277cc7bd0146246277bc6330aca18d41f282c88b1f134c2aa40f5888200dc073858f05de03d2755c27b1d553bce7798d888d7f195c35f4d3b9a8a128c69d4433881210ca68fc5591a3d109e20e8426837b06340de4d098b3e170c6844ef5877e31ea779c6f70dda351a697c63d0c250d5e1ab8d2e9de30efc66f4ead8076020473bc013015d37a625984a49ab711fc2cf8d5a8c570e642ac85e50c55373e27f8dce84c7)))) (q (q (ReplayFast.packedGroup 6 0xa4421b84f3142213b401c81e302d6081c17881710d2e19fc04281211dde03dc505844114320bf4172403d886e10f4095803d02050a464ed802b02ca0d5450481b502d21a6434d866f0e16151c50984e309ce26342b889f303ca199c1488ddf142d199e0b5820702ca2794122856d143e285a273c16b02ca136c27382448ae3276c1aa8a09036a03943ea45479412039450485470ae6285a2a3c02b036a05a434986b50d2231340b5820709d6281c0e78511056a093412e8c5113e513ae12d8ebc86ab0d544ed44e7886e104c74b8a1086ab00ac2c48a13037205a434d86670b16160c50a84e702d6081c50d8579142e151c506416982d6081c61d816909d6138c1718a1905ca284a0b5c3550b1605aa26dc437131d0d5624b84670979055e209815685cb10ec21b835482d705ac50441d1888227ea0b5c16b142606dc506821d086e21f420683df113d05ae506821d021e286c21d843703a2281c0d4887d03c6276c0158571142e096c75e869f0d2605a461d816b05c6136c2dc8a1883a3283410e84a1093e073c43e81b513b6074418d8317141e0d8450583d905ca0d1c44f832712fd263e2098d4b1421263602980db00f5262e01d8439087a0244632498988ce12924c3c20b15f924fe49f898715b608645744987845e086c5e3493f95de2f3c10b8bec90831a046e7844c902b05f41244813978a30dc0d98aac901f11e466747f381d636223efc8130c8220521e9c3cd1cea0f4a1aac4f10b710d4e1aa83528f872bc4575479b8fe602ec40747998b3e3a7a1fdc41307f50a46048806305210d3e322834e82af00b40ab479781223ba229bc4ab0a6d1e560138dea884f12b421340f589d203d220ac4a9082915062f8854087c3195c1f0472f89061cba3c9c5cd16e91e460f186648f1f073c6fe428985123b523c6c03f10811e1611d8e108f0708fc6e14781813e3a3a29fc09f0a7d0a8615382a1113d1dfe1dc8c108a6f11ec29b477b8c8a32fa3bcc63f1785181632286048eef12c47404773895e39f23b8c38f137d188e311876f998610ca3b5c03b1a7d1d86024830103011d7e1e783b707a91d765ad8c068bab060c0c0844f8986002c10141479cce07f409b814687e30a2c6eb43ef86160cfa040c881031a2312010c2b91c49005e04083f10f021dec2278a7b0ef21e0c0088021003a005c49f83ef0baa0cbc3b785c502261ddc2dec47b086a12d4204875c87df0fbc2ce85a10b3e1dac3e1877e889f1dcc04083f10f0216f43c14101957e2af410e8ab881030fc409f85f901021d643ef85ed0caa12c422787731c3a32a430c81010b3a150c551444f87e212c432a844e8eb312c42f68e80889f053c677875887e302043b08c8107e10fce2cf8cc887e31d8409c83f1003a005c3b989ef0cb60f8406643f18f02113c3b083f107de0f5c19e893d02720fcc3af87850022008400e80170db61dbc3c185d5071234221f8c76107e211cc1e1864f1a651d7e32286430f350fc63b08cb90ec204e41f9878107e211dc241875f195a310c3c987910f2a0dec41c475f8f021d841f8848308ee04e41f9844f0ef638ac621837b0ebe0dec3c286450022008400e80171a1217523afc4b50ebe1e643c7878d138a1e5c3cd84350222156420487050e923672227c761022e02042278487130d113e3b08a89010302043b84307889a0c1c227498799020fc2314c559071a18a23aac7551941251669b875588e632e21f9c3f3087212c458644c7857a391223ec13913dd10be2ac839f168102063c0842f0cb6020430987790efe10bc3098e1d090e0cbc2638761121611f2263c77b083a1ddc3c18945098d02063ac8011002e0204217877b09021de432d86130022007405783ef0042005c3bb85d50eaa0fdc0398a4701aa212a4c2c40d0a551d9e32d8cee8ecb076c73444d59dca3aca080c3ef002200847068b6f0b62040223ec11707e110be3b9877b0eee1024008801d002e1e043aa80af0ef2107423e87850c8617941c184fd0b8626143a4874b085a1e0c36f86f30ece1954674842f0eca02e415f8cf301021d6474d807301ae293223ec64f09aa33ec23e875889ab1de43aa878107de005c3c183690c8a131c706893f1a5a1d640398a98898f1e0c3c083ef09aa131c3bf85b307ee167c61a498589fa1d1c644864307de0044010801d002e0da471184ad18fa39cc2ea49838b8610b24bece0d0d062dba4bac3c919ee0474638429185220332108ce1b04212516256843507ee11e438489438dc61bdc21185fb088511f60a98754888f11f41b98446928318042114485890a113a49fc4af174124f6706830516dd1f0e24287c283bb0774771493b817a26d249cc49d16d9214e2f68cd90c3121462a88c56908f09ec628484183b22b4a301cee50c050ede32d8efb076621441f2861307520ebc1db837b108212742518137067e211c7408617112e02cc0fe83031a2d210632d8efb0766214430983b706f621040a1846d10a524de543893581ba294a42ac0911a46316a420c65b1df60ecc42883b706f602e4309884110aa11dc45b88b9117a212c45d4857916e22e41fb88bc90ab184c429ccbb108d210642087aa90a3196c309811719de121c19a849d02863bac426812f109f0424346c0090d19213602c86d9019902c604880b118b5212e20483f7083a3ae467a842e908f) (q (ReplayFast.packedGroup 6 0x286201ec005140201ec0548a09141a02ac50a8225092e127c181861b115605cc50c82f9141600f44fd40ab93f600d403d8005140210dc7028a1105f20c0c50580f5143102264fd807b000a280421b82f9060610345058a19007b283401a800514021e0c50a8601086e03da01ac07b141a001450084a1093e10dc04480ab006a0be418189fb14160d8c50c803d086e110407a88f30bfa0d1c50d83e7141d02ae0448437081a276c0028a0100f602a45048a0d13ca088c04480ab02fa091c07083d702ba05a4509856b020e285c50384eb04b606bc1584169941a27940028a0100f60c044fd8089066a02a45048223037604947574107887610e42888c56815702a45048005140221f40dd81af1426281c27a8511064e358c0c240898152282450689e5044601ec0028a01011200240bd803f02f221f444f89db037606bc1ec8a13140e283c18d8de2811310dc21e8089020628344fd84a100f60014500849f086e0be41818a0b06c6286401e844101ea23cc1b48900811302a45048a0d13ca088c03d82e3000a28042388467024202ac4fd802f05f2282c777867f0cea31644f9812f005e02a450480051402057421c843d00b2008c0448c52815701ec0028301140101ee250849f087610f403d836106c60c5416e407b887a001450084371d8e283421d843d05be282c03d8a0f068e27ec17388c680f710ec21e82df141628340548a09000a2804083830b01562794111831b140e01ec01f804913b627ec0d782e7113205d4440407b93ca02a45048005140239640e881d91426276c070802700f502ae50580ab13b600145008c8f142a011418580a91412074418d8a13140e06ec26e84db00aa141c6ea8192820f10ec21e82df141628340028a01086e05ac21d843d05be282c08389e50156276c0028a01191e011450680a91412127c21b849703a2284c0dd84db136e05a40b883691376372430d41d183b63b820b8c9db015228240028a01191e2854112849f092e284c26d89b913021afc0bb85bb1376180450c40ab941a00145008c8f0156285450680051402127c21b849703b21e3401a86a11432186c4fd8a110c0211044de40ab800a28040ec80aa820f02a40028a010142041c4ed803f03b23962083c43b087a0b7c5058a0d020e281c0b880051402070c0548a09141a088c0508899110225ec0dd80091bc6284a0b8c0051402070c0554107941a10ec21e82df141600145008437020e05ae1748dc91431041e0548a09035e28340028a01086e041c0b4840d080a284c0548a091422104c1ef89b882d3284c0028a010d4228442098976820f0014500843709ea041c0ed82e51cd228444bc81d11431041e0028a01086e101203dc0a9141206bc02a8005140210dc0c986a30cde01ec209803c8153001450081d3000a2804250849f087610f405482f905be0b74077c31506c102a60028a01015208f450a8a0d086e282c0778301060627ec50c860101ef03d401e40ef800a28040548a0d141602ac11e8a15047627943508a1108422332055c00514020b9c17489fb1b9e2862054c005140202a438e800503a62802054c0051402286405481d3000a1d8450040a9800a2804250849f086e27ec0e98811142211040548a1303ae0be45068a0b06c603d4479836f114d02a64fd80051402074c4088a11088202a42388467025e02a44ed8a11082610dc092885a81530014500803f03aa2b4c50c803513f602a45c08db1102213ec17c8a11142a2834505860101e902a60028a01006a27ec01f81d515a6286424f8437092e08f45068a150c3618044948441007b10145084035807e10dc21e83010256041a002c00513f600f4148400586aa284c148816b02ca10e421e8035000a27cc0558a09048206dc01d81690d2231340548a0702be073402e86d9004502ae2508471000a050c4f980f7143200d41aa8a1302d6127c21e82bd058a02ac50381ad0a0e015c0b486930d3e06440c982690616283c6318363079902ae0b582bd0522077c6f6831b141e00d41aa8a1309c605ac103830b062e282c17581710d221a241678347141902a62838ac8800b0a4407b8a1900b20d54509843b086e001405481a7036e06b403f8a09140e09ec4238ded09820cac2dc40a9852205ac0b280a903be369c12040a9806a05a434b867f000a0a4407b8a1900b201fc0908a0d05e2220477782fd141500161228a1102ca05ac148803b13ca00142108a150b060902002c03502d60a4400582f702d21a6433b86970cfe00ec4f28207015602a407180051412077c0428121141a0bc407742f786aa284c14884a108e2069c0db81ad1412281c13d8eab1bda0c6c0a24245852203dc50c84370082352207bc16b040e00d41aa8a1309c60bdc0b8869b0e161a44626829101ee28442738a07048a077c2a3424586aa284c28381ad052201043488c4d02d6059421b8a09159227cc20384c909f2262c122454786aa284c28381ad0a8e27cc6ee8ac9142e28242bb84df1435151e148804109e7016404144e78522010402e81cd010503de0b58207006a0d5450984e305ee05c434b867f0d2231341488165088213cc0d381df039a28245038507159227cc07b8d390076090207bc16b040e00d41aa8a1309c605c434b867f01ed0d56273835513f513ce04280f7824203da273c29103c604ac0424355941a) (ReplayFast.packedGroup 6 0xcd463b8d6d1c7625ec48688d10b6e247c06788e30b7e1bcc23f85a1017a10244fb811308c9042e23688e31252042c4958ccd0e961bcc4bdc7bb122e263c486410b88da238c3c487bb027e0eac6b68651021622f23c4c92712520ecc479832f066a238c35d88d08e5b3694121446d865e0ece48b897b121624ac32d890d076604e4396847d190232b449480b911c611b42f084bd09361eec48f841d0f12349c45e86ef1afe1b9421388a6876725ec486890b1256245c47985e5076622f41cc89271306247a1d9c97b121a196c48b83b31c52247c20680b9083a223c3dd8d270de21b7c6748926931f357448f497b92f621d24c5c0911a46032a4c3c0091ced1dbe32983ab07d514860bd85208c5718ac2ac80bf0edd26062f085da859f0b3c671497b92f61eea4bfc32708e125ee0a6882e92f30ecc1f5497787920b3c67b45d38c02174a04dc5f3013525a62b283cb0c6d026e09c83c31a6e026c622493f884e1bac6cc4841863e2102455c8ab127e2e441178ad0927f08ac1168afa91572c445cf8229183d0c863c08352863f1a04183406986420c7c03448419b4621047258ec8870f121c1c3487d82c2058c1d3835a90b705a4464484f808a3b8241bc16302ba0bb20b5c37302d505a60b488d4901f2c0c614821b17c1202e2f68ca90fbb12741b147d58faa1f7410e821f16011f766e58bee8fab2e545c2822315ad094626282508a0f015428389de8f3f2f34576821717d51cd65f48aeb042e2f2a390c20d04462f6a362c55f052908265bc86c504122fc2362cd8d04162e1a1a6c721069a1b14105822516ed1b165c1821916e50d363908d9304560d3235fc09518de1a8629e861887c308041f082028d3b0254101441591be2374470841511c51a66254880e8d2f05842af835c8d1f393c76d86188d131a246e6821d04462b62344cb03172e087c5f8467f8522002c6b084b28abf005c2af45dd896a177233acbd10cea2c041068bde8ceb088c1058ae68ccf199c59381bb149d199e0d881af14ad083e49f820f0cce08344c34667841e2f741118ae4841f0894113820f15b9096612c8bac8cbb10dc6f4463b836a2ffa316c00f003e04222f8c1fd1cce02740a144b38966115222bc1ff03fa130c3ee444d88ae11322ebc5e91a2614f22ddc50d0a5502b600c800d015915de0058dae8ae313fc6b24569807e06022a3c4c11a5114e62b485cb1a9d14662f785910c75145e28b8dee8a1f00646e344e78c26042226dc35b0a1e0d82245c4c5030d11c60bd8e5688cf344424e8cee889f119c227883688cf119c227879e88cf053440d444f90c205343d344478982132c6534439866a367c04243df817e347a1e6ceeb109d0ec624585d6870f045c09743818956178432085c30b3e340c6ba413d840214fc0ff813d0949026e237809a86ab2dbc39a8e86868f0a2c02c82f781320332178c63b0aee18d2174c80b13b202f44b442e780f214646f242e589c606e461d4289804e1a7212bc1610512095a16fc5ef0be2326c65342db952e2a642fd8a94859f17bc2f88c95194d05c60b88a76820b184c0824291801634aa11fccc11cc50746196881a82f705ec11f849b0ca633bc418823f0be605ec24d865319de2094410890b103207442f385a10d76208c1d88d31103e1e740678539072e2d0c5a685b682f7193c0bd823f16ba209a11fc17b047e23244858867029a1eb211fc23f121617cc148886b029a1ec2148c5e7052216dc0908105047e194c0e882cd0b420b3c43a80ed12ae103476588610ae621bc28f8b64859f16841b6838701da2d8a166c877029a1ef2148cb4d047f04840bd833d0d1e21b40a687b283a3179c11f817b120a0cb414881d10ca6184c449892d122220cc03b81050b6e24a407685a3010a2982158c0bf118108fe2f3829102f608fc4824291893633bc2f3817b0ca62412135c65319dd08fe5a6895683a3179c46a418f801a020a0bdc5e702f6235411f86b7094635140bd88d31a42219a0bdc17b0946351424d818f0d6d05ee0bd81d10c5a177c24d8cef0c2609ac690814f106109ae43b881910ea191422341d183a205ec1b9826b10ee19143278c1684d73484134c1510f7905c60b88bb883a3128c0e88d450b9a0dec0bd85f304d221ac1bf8e7910c909a61c08d2111e909162418c6c847f126c0c941d189361adc0c9c64f19dd063e08b8cef0c5a05120bdc5f30bce05ac2f7849b11ee05ec16d88e706fa0b34604862d19de19720bdc5e70be605ec460816b0946063c31e89230326351406741938bce17cc47b837f0946126c0c983c910f2053c677883283272cdc0608879023a052a0c7c5e70be623dc460837f0c9e17c42f98c17063618c45df8c2b1a8609ac1028099167d05ee1e385e709461efc0a88c9310f105c60dc8b6882d70d9447b416986d2231a083c43d0d8903de200844f07fd02ae1438e66806b096c01a40a984ba0ad2044c9310c8624b203dc9ff1476110451b403d9b8a277201ac509031d00160028a0100f60c0401a807b141a001450084a1093e10dc4fd803d01120dd41b482f906060d8c50c8601142a08fc702899108822842044c03d011227ec01a807b141a02a450480051402128424f8437015605cc44f822506de28547028a1105f20c0c1b18a190882271a055c03d000a280401a8045141a1e0c50a860115a6))) (q (ReplayFast.packedGroup 6 0xe2443447c9871e1f225b6c3a110911ff606a884a8dd738fc37584268b5b12a42d6477b87361ff239dc5e10b861cec3bd4a91895a322a52fc4ad122d275e1d18848935f0e3c432499b9a42206242ec15110ed210e3de81531061202645f892f0ab224823d1c9d7135d18d631a807100ea217231ac80900ee1e8a249c493108518c6255859f08f6337211bc535046e13ec4cd42eb94d2297c1758a9087f700b41fd435d887617bc31a863106b92d9601f81868e03028c380424f849e1eaa09ec535027a393a1d6c0131ae50e9600682d883ff0e941d681fe96c71b5c14d4a1d812a332a502ca05143a087c4f5413d8bda04f255fcabf15f21104580454b8a961d12389c22d160516462c88cc083431304261871303412d76181861496530024704455b9652156a15bc25b056e13aa49bc71507d524d61a88df886bb12941a9809d06b91e4649b893501b22cb2130c79102521432127c24f04c12cde59b8ab301b22912541c1830302130c6c1421b95062a5410d8a4480c7018c17b4b5b80c6316a59bc0d501be294a0b8cb3702e12c7659e8ab3045a2c725a2cb8d18262d0e1168af6968306740cf80131c0d111e3198ed71db509e66228edb0c6d068e1e38279088e068a59bcb37035a06cc534494d8f36253259bcb91152606ac5dc48178e0e02123efc483108119064498b371181022604486450c8224ba361c6c30fbe19143218816966f063447340a78116034c053455b8ab62ba2593c0e7000d21fe593887f054e0a8c3d34b318f7e18fc3e04b2b9122224c31f8894964f22d444382a50f6525ce5088904900b34843d248038c2616e23c9c20703fd0a8676782a1055625ca12bc0170ac215746628257059d1c4e009820084b31e4c38941a5802e15842ae875b198a329421d81a484a7033c69b83f0849f094c595824f1649094e12982588d87201c402863f100515264328a3b0f55064628481908a37032c593854888df11bc24f863288d7044c36143c7878e3942234c46908d6146c6b34b299652291406b8a529653036c0708ab2964f018406546a9946228ac22089fc80071aa40014b2389d6096c542493581ca24d2586c28107d52bc602e877c95df096c6ed4ae78d261ad406e82b48f1f0a043c744dd882613724c6c2331add1c5e0158d9b05c9137601684e1131a1c5c6ef40a981b602a21fcc3f90e2e148a053c4dd0842029a27cc4f91a812b960228e7718912b6e3da83f70f752b463d587b90ab21f0255ec7a7103601cc4444ab9912601d4488473b8e761812551c0df1531293e527882e952f037c4254a7b879638a2539ca731bce23e41c488d894e723ac483839511b5298e0a9883494c302fc47f480194c22004459837d1161298647588b50722236a50aca1513bf277c1bf838d11f1277e4598383118520061bf838511b11fbe60e89df16051cbe08b872e817729843f780bb01822002530c7cb12be02fc4a44a57912216544494a559236165448c4a4f906220d42ca8832948f28ec3dc80c10f5528ee05d80bd117528de1da83ea943f21c443783f710e9286e1fb88ec943324741fb8912942f1f04051891c942b22d44758399120d284e2d28c2c9423240c2cf8900941f3a9c47e4a0d829a20c23e4c3830f911896312886d0f4a054c40c46258c4a1ecc0a7879c94171efc43c814d106528261d783ea940f06bc5b8458f898a163a500c545163126e621b89b8927702ec49d49ff87320a3a4fdc559017e31024fbc65b07d527ce05f873c93df05cc16181e48ab72a1c0698b2c83230644761855a87fb00dc1fe49e5803636d2186c18d0619277e2108c2893b703ac1c3404b9a4a012c1c346c5832e1b124ecc64f128925ee3278b4e8d9b1b34682472f92f633ba326c64d0e5d0a4624184af1a1a02bc1488772938b0e0c7164845908a06022ebc047015d135625584d48b2f0e4c2cb44e98bca13a2079c03701e505a60b5816886b30d642eb43fb89c20fea41cc4ab1389165623d883885cb00ac17242ff85fe1652146c063051924060858900938f011c539475b8ac2157426cc01709b11b0e1c9875a89ab191426a45978bc6165a30ec6490c3913a61ca86c281e713a407949c58c8a3aca4dfc0ed195d0d3e1be834e937b12bc241824b048626ee04a8ea8937330fc75449b7857a390a247c48f0e7926d606b8a5c934f0c041818e8692d720ec4be494b8b923a3241ec3cb05bd1f8e4d8894b017e25aa314c5590fc618a20a5c11d0b9a0f243278cf70f0e128c41e814a88671564219473d883a349a2b3c6490e790b7e16f8566934b33fc3bb43bd83de0ef2147c5590fc60a3a425c47910951fce3f98386934712d46a6410d821a38aa4d0c139077e311a4cfc3c51925267620486ed19d50ef67528e4285e317342f983bd05e1266e100800b0309266631c863708e631c24cbcd37078611cc66f499580761b64057484f8486213c1234993802a04546af4991848639b4123498f831a2eda4c1c017193525ee24e8142928b0f2c23347898bf21d642d444b98c9e2512236c64f0831119624d8b88886702fc219442d822e3bc21d9cdf703c9042e1d98465124e0ecc08588751c3e23cc2f1846d11c617141d9810b10ea387c48b890b0cb624ac6fa8467121a0edc216891e88cb3874494410b87663874085863d0f121eec49484b9027e0ecc493863f1256) (q (ReplayFast.packedGroup 6 0x184c36d83ff0216167c1f982fb0b8a341429b8729143e215c35c8ce487e7033c59a8bfb076f291c50f4391834e004c1c8865b1c2e196c4bc833f0ece184c24d83eb021616dc5be837b130a11741db83f288bb23d447b859511f10fce49688e70cc621e21dbc36d14250ec61ca8d7708ba21221c8c65b07220cbc2388a09003b122c00e814d10f22194435886710ee21ec24083f28723196c1c8861305f60fac085831912160edc15284a68723069c19f848707622fc451082d30722019c4c743b187ce194c24a83b117ce0e6616688b1073223a21d8c1a705a60ec41c84495834e22cc46c83b1859a0ec2217c5ff15510fce1cc8848876306345d8871f1be227245e48bf304ce2cba1c8c8e711b20db446242bb8e3e37c44e482bb17a50c6618c82a51166230445788650d7622fa18cc7bf0f4a1ef43d886bb0f59045608a879c85f71ebc15288b085a722cc460836d115d0b361668391073e23e2166c8b3072a230a15dcc0504ce2cd2149c65907d5004e3ac801283eb07d40ce8eed140d09ae022872b0e210326569872c802703241d381ef06b60aec43e801305a60be4120824305f6196c4bc898a802709ac166801301920e9c0f7835b0576367c19f8c810efe0c6418b855705261e5c217810b07d618f44198931125a0ec44a842cd81920aec166865b12f10bee14c85510abd0b36135801301920e9c0f7835b0576367c17d83270efe0c6418b855705261e5c2178495059a042c1f98954892b042c41a883107e711ec1f9442f886e120c28d42fb81920e9c15d83eb0c7a09ac00981ef06b60b2c6cf833f085e0bec49788770da2239217dc3a703de0d6c17d8954885f367c19f83a705760fac31e81ef06b60b2c217883f10be1b4442c442f874e07bc1ad82fb106909ae06483a703de35ec3b3401381920e9c0f78d7b057621f46cf890b0be6194c63b826b1a6618dc009833f0b92260c3f38e0a81930b1406483a913ed03266cf80c9065e113c24a80c918ee0c9c00e8071029a21ec43c886710ee18fc37c810b058a10ba00ec7ad0f7a1f043d287bf003a1eaa24ac0c9064e0cbc63b848a885f0cbc6cf843709060214034842e8917208441888331032207c41a83a3109211fc414442f9b3e12bc42089bd075715ec38841f5833a29c40d48a7e833b2a3c7768b86830f0c0418184050eb904be40c882b105220b45238b8482571e943d787ab0f821ee4523842e8193367c245837b07560f9c309810b01920cd452787eb022a0466505814d10f6165443b41158f7e1ebc3d587bd03ea1f02064c48b07ce0eac6cf833f090e04ac0648e690092130426284e70b9e1252064cd9f09160eac19f848707ce33bc24b812b030e127424d861302160f940978119022a03240ce87f9094d067611a8045033a0d8a253c25f0f6a1edc56887bd1cde1ee20c3c33f007e061c26084c50b9e1c1a095cd9f067e121c24583e719de125c03384a70c2616dc08583e507560dec067812b132615dc61c87f90496097c2a1857b0e221f643eb87790fb5264e1bd87eb0b6e0dec388857b1326213a095c37b02562654120899386a20bb44c2c8d511a6165446b47eb94ae22523e3ccc51a65122e16289f681931e5c064419d89160b7200ac19f033a133400a82dc8c071fac1d187c685f70aec0f782fb05f2042c12184ab0a86170c2f0863f0b3e180a368c113074232ac66641f58da20e7c35e87491a35007624089d680270074009800b003207d23f3c9870a2a3a0a17dc2bb05f511564aa883485f70e9c0f78ac71d3a0bf417d82f908aa090c27c824083eb3aec0fa417d8496091c0be8c74831f00540c747df840e02ca396c72d04951a26251849d1b8236b430d420984121afc34447c98fce136a3bdce85061104d61e181348eab130c0be87058aa23852080c101043a110456741358eaa04d413144479dce111a365c7c90ef51a2e0d78b228a9719242a543fd839a2bc2177c2ef07f9141e25787de8543081c1504259850a096226ec1bb09b903ce17780f280c70a0c03144b784f62d6a24ac43d132510ae0d98506881f13c44c2428983660a22122c4af0489031e00b80c687371b2c27e413388f2044c2e38435096e04cc207414187060e6a099c113086a04cc23c84090e0a1254345842b02812e8647a8c8110ed2d665ac8bf7088230022f8c39311d511ce67c851f00ea1cc435381be888f36cc2f88473088d2e7e2e28b95822616f25c8c15310592e2e0a988209713054c41546ff87ee12a437f4b8580ea212a5c1c14d106926764ce86e2970320ac70e891a8e4f1c9c55e8075105116b623c85ac96f311e403a85ac96ef028c5264443895a110a4dac9b514992a7e54f8a4d08422aaa500c0a314011c9e090807115791bfe204872688870fdc23c85a50dfe110a318c63f0c612dd60a688628f331e646ad86f70dda035439e4b7382a221e24a9c13311d51dc64a9877094bf184c0854a5190f218fc43d462b8b8618aa506c4ab14bd1be624084ab01da34f437c89be876312042e189bf0b460ec24ffcd2110e9270e15783e292cf3bd43d549558f82053443d49498f7a283443b48078bca27fa3fcc8070ff22942403c0e501ba038c51e439b87360e644a447718ee2259c4e147cb900e1dee3bd87ca8ee31dc44aa413594f204d24aacd9112a90c4e2e2831290bb21743de4b71871e) (ReplayFast.packedGroup 6 0xb3a16fc01705bd112600b8850882b005c673440f802e159a1f9c0170c390fbe00b8e3887ab005c5ea43cd802e33fa1dbc01719890ec600b8ca4874b005c2fa4023802e008a189cd1b0d820c4a1cfc90f0b2a24420cec4ab0339068614081a0830f061c46b42cd80220b34059439b86ee0dc4482439990f21514438436586ca2e5c56c822f17510d961b2871318510d96115822916310a262098288864b154c05941638b9a057c0b183c9023a0c92064c583021d007e064801f0ed1042632183650735007e00f858b0c25007e0ae801f001e058c084839f05d903260b0815d02c61da412180c9074a0e6417643a58192007c007865509cd03260ae8161048603243168483095e0e92064c0c90ed10e962bf84bc8733183c1cc43a186e62a421a6c16102ba396c68b80b28487090c1a680b2873f135c26485b88733135c264880284d7171c13543959b5a0604022820e849317b476d424791ca23d467e892e84230ea46bd420f841e091c059410f84920844059410d821a251c4d5838f13510436086838b135904364ad838d12b102ce3d4810f113e1f8408780b3112e22941cc88a1113e16a432788ad11520e5408688a287332294450810f113e16a405988970832184c45688a7114622a4086c5c30b3e388c2de810d1139043e0598897021e0e4632d8b5e821f02cc44b88a50f52043c1da86531c79043e450840910c616a408788ad11520e5423f814d086a20746ac832f113502ce059881d073222b43d48b750f52242c76840b3873222b4126810f0b5202cc4858a8914fa22a444f889d1136325c1ca40b3873222b445287a9017e093443180cf02a21ea4087889f169a194c45083910166228c54b8ab6873322942d485e111421ea42ac80bf021e188c2e188a8872b229c3d4839510c60e7c2578cef0c9e0e7c1cc88a108fe12bc08b89c10b52120c45688a308a212b407e873b11310e7e769881c8733362c44f439587320e5444f832f0f410e661ca889f0b520e643d088a108fe226c4568b6d066a22621ccc74f072b34842d443918216227a1bcc36b06e223aa18cc8b5120e0e8c4364307860e2abc1178b20860f08ac1148ab485f7082c55d844115c10b4e111821716a611045e542cd8442380c1a642c5844231cc1a642bb90220c1a152c83b08990a6e1cc82cd11b104ce2a48a3b017e21ca097c12f02650a166d18d0d049509ae1cf89fa83eb3a6c4da80db01c22ada0e8c14d104106762cf8778830f23141d08866825f04bc3e2839f0c0504ce3fd87d1073a1fd2097c3a10c05047e26181770e09046654780dd14b904560c682a508e503262da8836803b36ec4464013874a1fa2008cd9f0022004c44280c9003a220c09081150cb2113c1628a08822b22444bf88950b861204193888111262cac6bc84ad111503260088013110a032408f8659022a0b145d9811911122af4181810b1b2a222c05085ad111904560088013022a221208fc01100262214064865b023e22541ca87eb14bd047e008890b089d04561f780c9866a3874440889111261aec430890b16560ec444a401d91060cbc0e84011803a1964258812f064e0cd417185f9034e004c10383d7058a154c3bb8081023216bc7388bb3093e177c2f585e90872042c064859d060610d4004800b001a00442248e150d2e26944bc867b0a22047c28e81f50a1a032c20a847705360dec22a85c702661e441bc86c70d92191c2ec8115029a1ca4334886f198e21ca099c7b10f4a1edc3da87b9095204ca097c2c5003a069c00986590aa61ddc30a89910bd617a408c8dc90b7203246ca8b671ae2002c13582850b1904662a98507137904562e1882908fe147c2ec87310dc233a441640818036003c0578e5a803b0b1408a863d003a0cd4040811912f2252208cc7bd066a20c403880130eaa22fc15286131232042c21c890f07fe0fdc5454081803a0cd404081150c7a2cc408c897914a22e0c31f8a0a823304540408b31003a0c9c19a863d00261d5430983eb02160dec3af843907fe293c1528071151626cc31f8a18803b020408a863d034e004c00e89791c320484197861307d6042c1bd845d130a0464472892d125e21dc2e38596823311842d1811911ce21e45c08923172a244208cc4610bc616541b688e908d621ea00ec081022a18f40d3801302320074504833e8233020408a863d034e004c197861307d60f543978797019a0f3402c83868103045431e8a37121604540098081066a2524009811501020cd4485863d14161d540978187064e0bec2e280cf066a069c3098a0d021610e42cf8119033a151c207819f0ccd067652d81bb024a341a0c3ca470a920a943d2412f92160cd45058327034e184c085843907fe167c09783030a8e103c0cf8710825f033c5fc83b716650466097879c8103242c31e81a70a420cfc2438cef0c26125c08585b700ce067408c88d311ea24b42d280808233061c08c859f0101067618c82fa81032ed45f782d306da02020c3c8f711b221ac47788f111da167c5cf411991aa19042d18bb4822b004c1c883350cb60fcc08a897907d60dec309810b149e252450581190b2a1f0208ac65b064e0cd40d3811507d61d7c30982a50872042c0c382bb03390fce32d8a371216196c1c8833500261d5423883f3141511c606788bf0f7a21dc4d88e4c87e7242c32d8327066a))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc47185c31a361784240811106261d1c3a485db0316322438786870d7a14746cc84890622167416586d101d6049c03581b30d12223a3bdc7690caa1de6419877782a61efa3b4c5fd0b2a210a2fec65507121da447388e50bfa238a3b4c383071e1dac3b48875190223ca3b5c65510f2320447b476987060e3c2fe8ba08703195430f8769122e246c48c8a0d0b8611ec39d88cd07021c7c26a8375071a0e2447788b905a2237a3b4c483095e195448d89190f6e2e246908871121211fc08b89c108a203f4466884906f60e0c63d88ee8ec3147c3d342b18562248a3afca6111691b1626684c1057e1b122cdc94d0f36166a2fec3db07010d0e1a08343085f0ee464c42db85b617f42178aac8bfb17f43008aaa8ebb08ac56b41018f86040455f4759833a15143db471d8e3a24323aac98511a11d3e2ca89fe87170e2c4d788c287170e2c1c6887a8e5b1fac44747258f6a1e9c3de87c10f7e11fc28f89808e3f295448e471d873e244a38dc879087f10fc43a463197822e740d58a9a89c31384480419d8f7e1ef43e0819d0f7512ae0ec8568887f10fc32284ab10d2171450f853689571e9432284ab10f6193c73d8e91019e04cc4358369167d12ae255847b0b8618c42ca873b09aa0dd41c6886710d60b44432437986f2231c1b388c88e330edc76b4015862e005238ac17b19ed0c6e18d82988e272e645358b9b16d62c7c06c83e686370c6c14b46ff8aae1bfa136c559017e09b2383c82102a61eb22f9c4f503ae17cc10742638b8e098a382c1d90d41198609c83bf0cc110ae21588eb06de2412270c903120a0674483442b86ea0d9c47b43e789c2104c2154207840e0f9a37cc2070e391a76103869c8493081c12441a1840e068209ac2070269163e103858e872b081c1ca42bb840e36f2142c207057502ce14280b2854b081c15242c5840e0b1208fc11f01651a1634280b28103020405946db8e5a02ca008c01101651b463bd80b28413081c10446c9840e1f22223c207088d1b1e1038a8284f3081c13c46c1840e279235fc207165104f6103813c8d77081c50e46a1840e37ca34bc2071bfd096610382588d1f081c760468993de02ca263c4c701650ef61de80b28d0726dc059467b937a02ca334c9a10165199e1038c908cc7213c0594569840e15a232cc2070d7d1946103868e87c3081c1f04359840e0d62323c20712f915c610385708c83081c3b540ad840e02b20a3c207028d18d6103871a81ef081c07b403d840e00f2316c2070e4902ae10380aa8c472054059461d840e39722eac2070ba9180e10387608893112405940b1840e02c2187c207061d17de103883a83af081c0eb45f5840e37022f9c2071ac9176610387148b9b2d2c05945c7840e3b9a29ec2070a7916d61038eda8b531e5c05945a5840e399a29fc2070a7d008601080b285a30b4405945978eee02ca2b3ce71016515561038e4e8aa7081c6394551976602ca2a6c2071bf5152e1038e008a93081c4b64521840e36ca28dc20714f114361038d3e8a0f081c6d644e7840e1a0a26bc2070e3113261038c60816b081c05a44b3840e2042253c2070bed08f611e80b282eb05d40594189840e062211ac235016508ee11d80b2847308e40594231846202ca119c233016507ce0f980b283ef07dc05941f183e202ca0b9c1730165060e1038182830b081c0c24181840e0602164c207059107f610381fc892b153405942c3858602ca15ec2bd0165124e10385548407081c1014201840e0802125c24b016505de0bb80b2891715440594241848202ca15cc2b9016507be0f780b288ef119c239c37b0b2911c62588e12802f005c059412387ee12a421a85ad084a1b8c3738cc71906048c6c4446b8076010c54a8125824a2d8222bc207178e380c72784570441117e4fd845f07bd114e32782ce87d30c04181845287571034149c20712d5084e58b8b110ba22c620ffc1ff002202cc1d582290446003470e83e9157a299a0ffc011016600340508d17044214d410981ff0525084e32c800d08d611c43888e1d002202cc00680a10442345c29a8213126d11c600680110166028468b8b0d168111ae00880b3001a02842bd8220875719641d580a1002202cc0068d1704422814258813d12f2387422743e99c3a02121d5c011016602840068a051a2e0884258813d002202cc0068d17044238741f58281010a0eaa1d3c3a70446082c52043e79cba1a821d3ca43042e2a0217dc63509250b4e085822588d60bec111822516162c5c2208ac481eb19d41698e2f157e08345aa844117b10036008871d00220f9c07a8011001a002c72e83a685f72d6411787c2801b0bec00682f919b21964654400d85f611c4008818303021a24262800d05ba19821f3c659108903d607a83a78cb2185207ac0110ec22044259810b05f617e40598dad0f060be41d383e901e90e9e2c183ea85f700443b088110bf202cc1f383e5061e211418182f900160114259861502160e9c72e80f58cea03d4169c2d305f61f0a1d3c011074e324440540f58cea38bc55f8c0b041a2d5407a8bd888e30c9c0088659061d000e62680028513034c144446b9c5e2afc1138b6118321104613417d8ca200447208d6d0aba080200bc01702f911a600b87c68347005c0d14461802e152a22ec01708d1115600b883c889b005c4bb42cf802e) (ReplayFast.packedGroup 6 0xaf41dc84c70d0606540cc85a9019509be30b826f0c2907a615283a482f7134c11040e1853e0d9c0f48456815702ac750886681570a4446283d70f5a038431e82cb119a235c0bd8969115e233c1c280bf0626098c3ef80a3118e0de45598af703d202ac56e431381c20b2c46b817b0b2e235432288d281c31eb40708319115e0a4446288cd0626235c13588ce86270e2414888c5115e0e141538313071605a41e18c450af22fd21c5c38905220f5c5f882c306750e2602f8ea286331eb407088af119a1f7c051831311aa0dd42a2870106322c0a189c65519e62e2a070c7ad01c20ab41eb8707090e3bd46598379119a1f7c46a854501460c4c58143198b022bf2070c31911ae0e2446385e500be233430980e1119d0e261488139077e07bc08d84da863305ec327896885230a4446b864f0e290a4618c82cb00be048c46588cd08ce2084125864d052201cc54e8a4d15320e3405183d9115e0af4547431991960f2446b83bb118e0f1445782cb119e235c40388cc84fb0e2c18c411f8586047a0afc27d02bd0e061f0801086bb2d9c12142a589a21b12016c02d07cd04261c18108850b0a14152416382c6113212bc5d90021090668b82408347058412b415f82be068a145c5c906b909860f1826084a70a2c12941a582be0692070c2cb0246017c07083890fbe0ab40518af31606160c0608367080a2c3c4d9847107010e2607082cb00be0af419483891d2a2fea1c4c24b090e017c65a89b281c3092c165812300be17e449f82bd06520e3c070890d071230741ec839e8713017c09182cb049624fc15e838f01c224341c488ed1c46243a1c7c32917e22fec1b4838107133bd40a88a1e8703286c47943299d2e10146a580b281f70fdc37186f712821a62070c123141a092c15780e1111e249c23f873b066e2342070c3f701f6038406d899d08490c7e1c683de851f1c9c0428a8f057a1f7c5bb424b82460c7c1258153105e20ac41487991061092e18f82cb0246017c1258329051e20ac414883310622094254847f07ee39ac31584fd183a207c3a3874906ce1b9436f82bd084a3ae40708bfa8497048c125832982a620ba125c2cb0246017c147882b105220cc2588e6b0bda0fdc125431f9722048a165c64300be187c044828f19e620c2147c153024508fe37e86e90dee1bb41fb84a9084a034c39e414f8e3e245a091c14f00be1edc3d287bd0b86190c147879d09020b2c3df87b505fe1eec7358d810f5a048c31487b88247017c3da87ab0f6e0fdc60e87b90246028418f822f044608fc619431f8aa20c9415e830301650bfe02f86128597017c32185c30f6e0a8e30987b51c421eea147ccf319de119c3df84af06f616543dd414f8f7a053c3ce84871a4232cc3df426f8bd21052125c5970c320ab411fc58317f5088620a8127879a186207dc84b01ae16b207cc5750a05030615e858306c902ce110824a80cb1f8c40687cd01821fc202fc05f0622019200bc449057a005a032c12701660d1432a8065125a170c1c0863d0f7e03e443c82cb1dea0ca446040f98caa019474540b38caa0194496892908f60e0447b84fd0e8e1d243a586e50dbe1bcc3df89290952248c48889b3083a349c75c80d30849019603280b2818f126c3ee40b390ba049c221805f0c3e02cc47a8369018e0cdc448863d048e1d3436789c30f7902ce09381170886017c31e861f1dea320437d88bf11ca02e468c874b0d5e0cdc448818d05462024137406580be049c30f80650166346c2ca87490e1e03e464088e31d6a195431e8cf90e3903e6093805f00ca02cc68d874d0d9e18f42ca88f306d20f8c19b888f055e1eea063c1270656017a059c61f07ae0dec63d832b14e501963a7838f087d017e09383810caa187c18f84ad018e0a3c02f806508f61cec46380b310ce0e3c4c240b388e631ea032c4ad11a223cc1b985a11c5a389c1bd8c7b10e9017e14780c707120c7c09384870702195421b84af1a4215fc2c580b301f6114407c867b16de08fc17f85911aa6164c1d089b9022e11d402f840b00ca1fe2228c293058902ce2578e0d0ee63984340822101650e8630f886710d638b41bd868507150a3e06385c307020c7c25685e1024e18f47118369070613f47168c7f0e8e23442ce8c891d0e2dbc6cc862701f6150c07cc58b0d021b6a063c38907020c7c2f0801f024e121c31e88d306e60e84257844302a221dc08b89c10afe162c2288921121e03e449f828f0db622fc34080c716de1e343c84443871e0e0c1c6887711ea3bd445f43a1863e234c1b983810c7a249c221890e87130e0418f81270f7a1eb425683730b4238b47138383071a1e944b387b0863f19543df865511aa0c7c460838d125a170c1c0863d065327ec491431f8caa248c32a81270f7e24b41c0831f11ee0e0c27e81090e960374379873d12210c7e77a8b72824f195418f877710860e04256831f09021cec0938706863f049c1c08655106620c441085e1095a0dcc2d08e2d07421cec3028e270706208c22c87391032209467086ed017233ac41641278622049a189cafd0b022ba2188c483095e15fc2c5831f048619ec4dd8220859719541c4876b11cd049e32a8127106619543bb41278ed2049c2fe86550c7a187c4938929105e178424085db06521cb428f890c824f17f41c086550c7a0f5c3bd89271252)) (q (ReplayFast.packedGroup 6 0x614261803d0f06127c24b8e530c36180c21b84050a1a0014517807b021610aa002c0250476074c022818509860aec17c803d0d3a00143018e530f0a10dc20282190d5228c451189fd145a27d40738a2b05de01bc090808513b901be1f6803707f61394369403d8942127c1b1835f04e62632012c025086e10f40378ec7007901be21d84371b1d00f621b840503a6009401e84a1093e10ec21e81d10342041c16e823101dd00f6283823c804b074c18082f90606074411e803d004a001201ec4fb047a061400584a1093e08dc30e827306bd009627d8185004a128421b8405093e05640f3836303fe28ac35489eb144627f401e83ed121a223c04680e700de01dc07841ff886e085c4f689e113e227a4220820a83a3125c2508437080a127c30d81a1046200141b18209041a07440ff8a3114520d2c477420d886e28bc513807b04170d2c4794209886e101449489b311ee1aa41a58a2483ff10dc0e886010d52245a0e8c1d1084228e43008a2a83a327ac30089f08343127c24b861b03a21aa403d81a1045e27c20e8c437122e24a4480854506ea28ba0d0c6a900f608bc4f0844113d903d607a8a0483331cd4106822317b1060639a820b15c10406571829115f503fe0c0891a81eb279c10e89e2813f196c07a85350022027c24983890b06184c03884ef09f600441f58dbf081a07440d086d914ca224204fc0f50a6a0e042a7800b0412066407a8257044a0cd407a85350702002c2a78209013e02741088019071200440ff87d501fe042c2b1810302010a6e10e8ace844b195c3098225028e03d429a83810016153c1048657002215dc17683591939089607a85350702002c2a782090331084619c8333081a19fc306865c81eb0e242c180f4841300440c483330309080618482ed028d03f607e848483f72b541158afe833f2e745828229182506762cd879b0f9d063e31c84650c6d060605187be82fb2c546128229174904be5d38b170452309a05bc437095e02da095c93b12de02fc4a740f989620c6207bc53f06a602da038c0711b16042c0cf840d0cb600443ef80f707d60dec09580f90ede0ed43df859f0faa152433a412b81ee00443ef819f1b16103432d84b10c2a32a400682090af61f542e88dbe81f300443ac87be81ef0604038819f1b16196c160821101ee03e42a1856f1c821eac3d287c10746067207ccd8b081a0b0407b819f04220f94008818100e2196c07c835b1af60e1417c87671c6e17cc2b4844f04be0054598881281f3362c20682c101ee0f94008818100e2033c07c86c7064e0be466c8e370af204aa07cc18101ee067c10883e500221f7c0388d8b081a196c1b280f912fe2cc207cc0110fbe0d94160818f1d7604bc0fd8b311c8203e4234412f802208040be8e31025e22ac2e88b07186208bc60a418f802212cc1ff8e970802130c1c2800b040103de0cf82111b161034008818f09663a5c07b83848423196c2c18614831f0f94160818100e2362c085819f0f561edc3d887bf0f4a0e5c56d859f185d06060cf865b00220e4448587df031e0f9403082110536196c0c040718cb601c40cf80110fbe063c1f280610422242c1c88225053704742c1829b15bd089632d80710303067c00887df031e0f9403082111c52242c1c88d8b081a31e406680090b060e1456f8181064e0a6a108c2111b2e32b2030c3910cb601820c7c3910cb60fac07a83a906260b32038c0110fbe362c085819f081a01c43b3832f1c3a0cd424e81470b46063c19487d50c06141c112418f828e00443ef8d8b081a196c16083e50b060c1c25586d9031e0e1436481fc860f033c59b837715720c1a038cd8b081a02141bc82c1089e0e2c03881330582033c00887df1b16042c0cf8a5b0b3e0c72038c07110510e2e00887df1b16042c0cf865b00ea147c18e859f05b615f455243799b16103404280110fbe196c1f580f51bc21fe218ec65b00220b040678b370b060c1e06786150b3629641178a3c85d3147c546419f9b163544163840d0cb600440cc85471caa0c742db832705fa0c1419a8379070a0e2456080b311560d9416083e509921e4c0cf80851c5233642278e370a3e15e4537838b025e188459b82e9060d0e2e3188713045a08ac57b43898fbe00421c2c0110fbe043a1bcc58f1c91066600887df03320d9e0648240833332cc258865b04ae1e040cc83eb03a2183404e8988862700441eb828512021014206800d0c06089429a84fb09250a160088483095e0a4c199828481eb090410784fb058e0d54120801107ae2404202840d0c0603d2163c01106060eac37c429184162bb212bc4b10582196c00886510b06384a05bc53f0b6a02dc0fe4147852200440a382c71b3e06040c182bb0016130c12b83e506250b1e14880110fbe0a440a387ad07ca09040598d9f03a2026436c87f883a314d412b41478522196c0a383ea830f0c1c58e41478522074432d8d8b028e38743b38467093615e431b81870ea9051e14881d1058e0cfa030c0111c52051c656806105ed0b36008855505990cb61148b1b01a6299a18cc2490c310c4e1ca824083a30a440e8811d075e004432d839119021f7c504832d1ba6051c63c80cd0b0600240c0810e83a30a44197886703a21eb2152c5890af602ca148c0ab119106660088e130cb202ca0bdc4cb02f506562af858c8197) (q (ReplayFast.packedGroup 6 0x5a60dd81b5183e152c5c9414f835e06ec5dd8b49183d050e00880710fbe3be457e41418aca1482097cd1d07e6255a082c1230f6e1f0432787bd0b8a041415187be820b048c3e0830b0ea20f5c1f9833c8177139c3ef82410a6a13dc24986110c1e0c14677810480cb02ec032819c821b216c0b480f080cf01a403341038fbe02da032c64500c902de059858b01fe02cc002806106ca02dc08685790b12311404481650206053c3d18afe821b02dc1b280ff016601840bf81e11156043407f80b3000a074406785d1030e04bc095ca47073104361b283c301120594081814f125a303c4e8410391560d946d485d10eba084a05bc0b3000a043c030852103fa16942da80b70016006408683d30e5e040c1008315042104360598005021e1e4c26181fd001602dc20385a5030e00641b280ff02c201840cf82cf0d86050c08681410255050e39789df0856040c0a1421186a231543c94061871202cc1f2810f00e201840e8420d821e01c40e883a900c107460598005019e0742077c0051b41024601d809101dd081e0ec8b64832723f44818ecd120103c6078890482cf007c0bf4127808e154a085c1d302fd007e0a3801102160ddc00f8e1d00e224b200fc01102160dac1bb865b1b3e081c19f8c81003e1044505410b8cb6184c08580110326049a00fc09f003d049e32d8613081a00441c480711122059c77c8aca803f196c309810b003e16dc2dc84cd024d064e2068182824f12c4093410b8cb6064c27f84fb0c2a00441498071028e00442fb840d0d1e0aec0858ef9157e0ddc4964193813e130c00883890166043c264818700e200143c9847d00c903a624184af03de1a1461e82d705aa03a4122859918ba064a080c1010e421e7a105c62f0a2508260ef817e83ff194c0ff420780e223d20fdc95310d9075e09187c08333048c44a41958ae2083a0c9c10f041e139c15c8dce830300140ca417f800a0b220bec57307aa39d20afc15d02c2090a063c0e5005903063258e46809306640c040058b06030402487f7000901260638005057e0af4060815f0baa0cac02480c682bf031c02480c706560bc415e80c1057e15a40eb85f5028e001413882750582093407f839b0b1612cc323822f183a2efc59f8a9918460a2458140c7818e08aa0a1c90102ca2afa07fc6550c29031e160800504ea340431240058af20af43ef80ff000a162c15f82bd01820b041268049010e203c2598647028613fc30a80c7011225ca0a1c32b030503fe00282bf057a021403b87df043501de393879d0f6a01dc55e40058b16030415e82bf01fe00140a1861506060c3a0a1c2bd05820e6c215842f028d04de36587ff0f9503262f6853c818308342c580c904ee09cc0c78137090e050c65a8089018104de1608625057a03240af827704e6063c002827105820afc08e8d0f19be127409b8207010a0894215858902e1050e15e82c10f6623f405180c904ee09cc0be8143120d05f615e858306ca067c31081fb02f905963d980a311f9057e13a80c881ff0af416083c71d6e03fc215414f925a0dd44814049800a0af416080ff1ad610ac3ef864f128a159402482bf049a160c2c4814309fe12cc323814f093618dc139880f018e0a444b9414f832600120a1c58304110016002822b028612740b24143822e050c13f8d10818b04dc0628142818f309c60d8b010a5e2f7a002c0c701fe012415e82c1057e160c2c4858b06760d043ef8005042e030445580890d860a3c10840058b160d043ef8487098213142e7833b0b12160c002860302fe205c0a740c785820afc1a0820d05820afc19d82c107a209cc0af82f9018e05962c58cee82bf09cc06440ff80920b0415f86550b5e0cea024c2bd057e160c2c5820b03062d7410582bd057e06140248009030612cc0ae81650b1616242bc820d0b060b041428eb708aa0b3c0af845d04e60c0c1f4829d0856203c07f8da9157e275207fc0ff0f66086447e429d8856203c148c29101fe191477c42919b522172142c20b057a0afc0c280490d42162c2c4820d0b0608ac160814f8966191c1c3822f050a053c48288fd14021eca0a7c14f1d7e2dc438d8970829f1c740a7872500ea2a7a142c861110e3afc396422f842202243618291050a01d428f8a49152608bc5504285922218fc4e7420b8b161624106858304560af416082bf021e22ac1b2820b04e609d40cf872f0ee20a14361808904220cec147c28f0c260a442e8851f025e24442a289ca85233be44e689d113a62de44ea428f85fa336467742858b060af410682c10b160d94105810f04e6067c11582750e5e1dc415f861510a60bf419d42578932126c285823d8762150411bc3b70c6508ae16082bf0681089616082bf053a0844445828f0f4d0866051854517261a5c57e4211910e0b2c44a419f833e0844117822b1599085e2158771168908465a18b8c841b1f7c15e420b8c7a08262b2810f04e6063a0abcc1f02ae30620ffc1ff00220824142840d0c061014163809f07120b4a104c09f03fe0e2405941ff87ca15e40c741d180ca061a053ca8715d22fb45f58b2d014e2fa207ac0f5140a088c1148a0283430d7429d85330485041e3d8836906de00443d940f186da23aa077c059004501ee256894280df009416587b2807b16c41aa402580e21ef2002c02503a608ec15d82f9008a) (ReplayFast.packedGroup 6 0x5c009845309ea262c0594017800a193c2b28001185614b40af808701de2cfc00a8017177e0a040c74017800a2fc42b28c2b049a28d430f80570322069c0d781a904a22a645cb89950a9a00fc0ee8261002d0056121820f15ca0a5a009c2871316083a000c00102861ecc00081230f82193c61487bd0c8a1efc003c4b10181000e0eb87b28003000c5f680070002004c6d38b3c8027000c06e8bec8003000c5f68001184a2bf410780d7068e2cf2003c0e51529000e0008579184900060098a9500062fb407280070f4e004c54a800317da0394003800103b6070c60f8bbb04b613ac0168c4d18321acc0268501080a0ad44d381888027050c00081d90056000c009820f038e2cf45f68bdd04aa14c400380010aae062c284829701a20764013401380062fb40038001002a08d457e8029177614240178b3d1592035c045869f0ce2004a017c03f03b213ca014c001007e071471940158002076400a402785421f4a00ac00317da005407180dd15fa190459e4015800e1e9a001c1430002000c08582308007000c5ee401380260002001c003152a00040e98143000e00040bf823b15fa037c3d34003800200fc0ea8143000605fc57e84f3167a02340008c6b01aa1ab433b8013814a00cc3408c18800f069c0038143002a2cf4000800315fa03540bf823117ba099c00287aa800f005459e81a700022fb40038013152a014c06d81bb02d21d4c60f82350cc613d43b28bdd05f22d840ac808f18d6303401480388027069c0428001000e1fdc09681a70002001c022812917da00542ab8a2f0026307c0d88bbb00ba145c18d84ce802704b40d38001000e01140948a2f09ea16ea003c00100262a5401f8015167a2fb457e81a7004e00c41038e6905c60be45b08c0d01ce056c01780d70ea6022c62c86730cfa001c7778051024201fa018c001002a2cf45f68afd01ae004c54a8027007e069c27a8c1f064638cc5dd402795fa2fb4154814302c9004e00a8b3d17da2bf406b820f04ba069c0008053037606bc0138c1f177613d4288878f0eca004c0c28183055200246f183270f65004e5b081a7002a2cf457e808b000205742ab80110f5607bc0f984d900620be418b80128063304c3a98c0d02b6039c32f8679018604fc09b8519194500560d3800100622a5401a801517da053c10740158b1200c454a8001006a2bf401381a7183e06cc5dd827b0382211c146801517ba13046098c0d06b60d240ac8531011a39a413287ed03da1e2c5b0806d00732c9c3554035834e00d45f6823b071205fa01ac1a7037606bc60f8bbb09ea14442954031834e00ae0008059007e020a001c14302fe08ea000cb93006200040018a9500b200ac05680b28057069c3be4003837206d40d580a88003000c12180310002018c5dd4001805600d40008a94806b000c0598bed172613ac62f80688003000c00080310b4e02ca000c02b000602cc1218bed02be00c45c9824d05060a1c0f78bbb18260f743458a950122046c5428bed07ba1a2c54a8011006a2bbc00085f11266078c60f82b318d100ae01880030166090c5f6802b05060a1c5dd8c1307ba190454a80e5056d00ae5c98031016603b460c803904862fb42d286bf1cca320426b850d0d762eec2358a9501ca0672001c031016a2a54015800315fa043c03c805501be18b457e858b1852033c0378135142d01e6284850500f1015609280b5152a2e4c172869b0e16138c0188003021e0264015858b0a4630a4066841309be002460c8d15184d000e01580b5152a00c45c980b100d208cc3488bdd000612dc5dd402b9726093405a8a95006209ec5dd8de50d3e1a4c13a810f00d203b4352870d0e161a8c3378bdd0a62142413f8c13005630a43918124805730641f686d50d26015401581550c7a161c60f84e303d6055c20983fb095212fc03e85250b8226fa076c0470a1902d601881df00b2321c056c10f04ea0bda054cbed00f3307c0e58bba80632cf40b38bed015a2a5406d8b93036a00ac0298031015204840ce8079177619b4349816d00d102a659e816717da02b454a80db172606d40158031048602543ce80a9024e3064276816d177605bc05a8b6101da38343dd416d82ce2fb459e80ad152a00c412181271832137460f8511039e040c278852a81532fb40da80690d261ad4054406985ca05b40348c1e815b2e4c0b38bed015a01745dd81a900a22bbc34f8693006200ec1218095033d02b6018803b02ce090c04a8b3d17da09740af8b930046072460f81b70bae306405681ac8393078c3be41ad95ce05b20cfc2c502da175c60c41678062059c54a819f0359071e1fe8bba835b0b0c4ca419f82ce2a540a1820882cf00c459e8b930fbe08cc5ee8c6b0d561a5417281258b12307a034c9c7183100c659e80b30b12043c0598b93145e307c01881a7037206b454a8069177500c60928c19183e14145c984e315fa00c454a841307f100c608780b3145e00c40e4806984e237b4332806880632e4c60f84e315fa00c40598bbb1bba05bc34f82e30d2631a400f8208824b307c0598afd1726049454a804103be38d45dd80d5035a1e9a092cb9315fa00c405981b9024a19ac3368c4d0d2637740f582e517760b8c0e38166824b2bf45c981b90f2a04942258b9315fa034c04581030e2d005617c8014833b06bc02a825b05cd)))) (q (q (ReplayFast.packedGroup 6 0x207a028c14900a2051202ac0190c921d040018cf300aa04bc0a9875680ab003400385431dba16742f385971a3a0594480842911f9014e25c805500a623dc3d884b10c9633bc02b405580a600fc006864f013612c44824053801a12e447584b90f62015408e83c900b6054c4128487128a34440298ed880b729f402bc1531049015625c88f50c8a006446c85c50c9e23bc3098e2111e500fe00688ea8077248401d8019007e23d41b485e308121ef432780131232150c20e80550dde1cdc4f9873d0aae22fc05c83cb1331015625686e51912108c30483f507ee16745b78926807f2a24421403b925a192c67988428033016c01f890f00760064488403b80b621bc01f805511da1dd402b85e70e8622dc1f985970076001a02dc05b007d015e02b891280730dd401c405580aa015c01f89130c9e098c437805b82a21ed202ac03f0f120154488405780ae12c401f805f0069016619b801c80af244401f8055921e348400c403f801a23ea01dc58301c10066322803f10de243423d859f003220a4243811700762a2447688390e7e1c3c68288dd14fa2d3c6808d4500a734ec028c4a1041500ee489803b08ed01361bd8466807f184c327803b80be244a01cc545000100ce2e18e20803b00cc32a8039112a00744484039801a221c01984b1006b33bc309824a803b222c01988890ec63b74003840f08c2167400e888e806700344438893112219144458035110600cc2e2888f1c42222201ac893112200d40a3800d1116221c6908861190225ec44289c5112900d60068893110e0cac40d8d2110c225ec0a981988067003419d80318622184a017c03b007e02ca016c0b30d3a090a015cda7039a0a5a014c00d0c49009e5d58b9705ea2d42012c3bf03de07a433440238c9e017c48e401f801a0d02008c0a10165003632d800d0022007c5af8071013e1f7c0e8401f80221f7c04f801f001a0834008401f803e0034008855500c1007e04f8385001b027c03882c71b3e196c00f800d066a10e449682fb05b500660a987b4802f17bc4a54003804a000c3278017000e1ed42a187b70ea21ee420784610dfe1eea00bc7bd00e2000c00b87bf0c8a00640838e7b0f5e041454488048033191400c87b11d1239ec3d7810515121e940678a47167d006600985430c8a28cc3db84ad0f7210742f186070e721cfc384870f0f4a00643dd84af029633bc01440198c8a11ec2cf8d05185a1ebc27b8162802f01c43d94015840a0edc650401383fe193c00b8007004e004c0158019002a02cc08780230585005600c802b002a004c0138007002e193c0ff87df10aa0b0c36d81a10076265c0328a52803300ac2b0855d002a004c0138007002e193c0ff815d005a0b0c0bb817302ea1d6c16783b10876006410788550a1e024c20f84af0b6e328c017806507860f2416c402f83b2294a00cc64f0f020a2c25785b70346328c00c8934805b00ac0098027000e005c32781ff00021f7c0e9820f0a3605042e380651566089c59640238a3605040c385c700c900560358013004e193c015857902be008c00a8259005a047c0bb8e7b0166261c627402d8f02193c3ad81a509760a2a00ac06b0056008c2bc815f002a004c013800703fe079434087f7005a146c2ad87ab0f660a7c053402d80d607943c0855d0c9e05dc0b9875b076e0a2c12984af0ff216dc12f8bbd18362fbc0638c20804715e40af85610026009c327820f04861f7c42a850f130e01140bb802301261d6c1d880970876129425d8791034a093a015c0150026009c00b864f0b1a0b0c3ef81d30c9e11bc00381ff021e02dc13c80f7095e395422384c900ca061a00ac027000e193c29485730b12057c1ea817d0c6617241db80150166090c3ef850f012a07dc33d82e1187216cc100401583b6009a009c0270c9e15940778005010e149c294815f05be11541d880130c6600541db81f30fbe076c1524027800e005c32781ff000200c401380ef000a021c016802b006629dc5d78077036a121c5b484f5005e14aa019c5111bc614ac4c384f5054900ae0ff802b150e06a453484f5068214ac243802f8fca142a016c085132a121c016402b80ee06bc0d5812116f60cec340830305f20c045f48bef17ca2d5c2fd80f2804f009c06781ff002e001c032802b14a627d40188077090e00bc59d81b300ce2c92018c88711221914449402f83fe009c0678017000e01942c4887f165900b6327856501de11bc152803f09ea020c02d85ba8057009c36c86d703fe193c00089951566184c6928b39143e108450740278c9e07fc013872f12ea0d02013c46d0c9e07fc42a802b02fe00b41a081630e2a009c311402d8c9e07fc6778a7d19e62a2424d84af139215e42c486330b7e21341c3833b060205c4443888f1122221426a8892805711b442a81ff041e02cc17b8059004e0d041c383010675009e3278e7b07e21e1a00bc64f03fe005c013802b01de00140438969128a057c1ea834080572154581802b005a00bc17b8059154500be107880f058500b642a8b0301be213454c402b8f6e1ef43f787b50d0202cc1b282a505861d846114027802e193c0ff8b3f0e5e25d41a080270f6600a608287ae804f009c5f882c30fbe2c0c1b280d303aa2a62013c0db01ae2a647568b02802f193c00b80cf167e291c09987a4802f193c077800502be) (q (ReplayFast.packedGroup 6 0x18542f585ed0d3a00b41818194807b003402e84b1041e00f41248056807b003402e820f0166057c25886550c3218542f480c909fe088400581850a4e0602006c7df0a9e003401e8e970032195402480b100060174258824100ca013c30b80c9013215ec10a841300d20cb4521404f80ba0d342588655001a01f420a804904821e0405380f50a9e00f474b80bb0c1a013c2528635013a04ec0cd857b00a50036058814706e21954309800c809302c4024814706e20a4c006c019000601e4037800d012a240411f85ac809319543ef857b0162017403f8179003202d403b8049020101de03f81790af60574258807d082a02d4001805d00ee02640fa801902ba0fcc00185f905f20c0c1808035015a2c240408a4b0ba22922040c41300e62c4c57a80f3158501de02e84b10cce032403b407f8af6000c02e8019003a00d4155807505d101f626685ab04dd01de0cb83b280d302c410e8223147d0196032808105362baa032caf9171e087c5f4405d80fe074c00284b100ba09242c585830c3101763ef836680b713ec382401380d21de4034800302a221e402d80131261016e0348065028e01dc47b800300b62304153805c80cb019403bc92300d2000c0a888791902239c54489310596016c460826b1235019619580690006054443c801300b601a4001815110f224c4032805f08cd016e034800302a221e477a88f700b6007400c801512620b2c03b832b11ce33f43a4870f19f200d203bc0690006054443c801512623bd447b805b003a0abc0a3805d821200d202dc0690006054443c8ef5066e02140a3833111ce23dc00c801512620b2c67e84e90e9604c424886f3091a02e4693892280b301cc0a6815300ba01f402c807700b61ff46ad4081844608a45bf402b81ca036459a40298812123a013c535040a199c2458718804b09044c380251dea376412180270ada0a5a013c2430ada09044c380251dea376404881471d12143c3ef824301860204001854301960a64041837b032e00ac1d280c11b5616dc3c88029168e0bcc01340918482261c121842f012215ac6248295052e0efc6ec4091885e3a241208987006a090c2a180251dea376419b801d0efa014c28a829906f6006427c80b7127a00a6044809e804b090412180810fbe030c04880250051030e3ef848a81031b0404040b78a3e02da060c483095e26e205bcaa70c762e8a058c7df018202dc05880c300020a94455801908262be41168b8e818303040e9807e816f03042c180c100fe000406880c081630304061800100fe1f7c06887df018201fc06180b1018e1f7c06080030186035c069863d01f214fc4f58001016a1a04004800b016e0bdc25381fd1aa22acc25784a5027204aa06bc275166d034e2c58b0281a3291411681d314d1031e06f80028187160c060c7df0006030c07280c10005030e5438a45055a028c03740a9950e02a45f540c181be2ba205ac6811ac2345408140b183a6043a056c0950596285a055c0b314da0902054c41317d1029e12080f50279007e00f81731b7102960b9814681432a842ff8aa6801b00340c9409f801a138204dc00d01e1025e00681fa812b00340b24093801a1d7a048c00d0685023e006842a811b003413e408b801a2002043c00d14290216006810c8107003419d407f801a05fa03ec00d12b901e600688fe80ef00344af4071801a236a037c00d11f901b6006882680d300344824067801a241a032c00d079d018e00688b480c30034436405d801a258a02dc00d12c10166006896480af195430c40538e22079400e4049874e104c024405189621e240bd8204806b2484028826910ee014c01a88bf002a1ef400c8433125d014e0288877006a22fc37a86b1002a1ef400c892f12320a9c204838d0596201c135831f04da23d447285df03ce04e41dd836080a300344814035801a240c42180350c9e251442e4035801a01442588655120600d44974051801a240c497805f00a2014c43b4051925a014447a83690f7a24bc1c18089182e0f14123874b0de6246400c805702a61cbc418405781721cf44904017801a0c942b280870e8a1d0c1f780ef002e172c24c8d7109b207cc11e4051801a014448140558a720f0474c83bc80a3014443b8d6b125e014e0a8812280a33bd4421404b8662007201dc0e317e10056006864f0026015400c890511fa23fc4bd88db0c26003448185c51422240434c85bd0dee044437688270e7a02e4397401380aa00ec009864500b6015401d80130c8a006431e80151066248c2e281110c26006420484b5123611fc49489b3086a16f438185d11aa90056491891b0e5e184c05c87bf1252212c035823f0fe5004e029805900ba0da400980510032193c309804b1d8a3072009c05300ba0da402c801310460f243278e9100ae305a009c00d00b225ec3b6805300ba0da400c864f0d6e0d0446f88e10f5e004c03986eb0ada125454c848b02e60eb47568455002a0d9a02ec05900aa016e4bd88e680a30f2408e848708ce014469d4059801a0154029834500ba043402d8e7f1252006432784191236000c49182b11096054c03a805880bb39fc02d80550c9e26cc60e8e970025016602c883280b70064029803b00b600741a780ab0b8a135432780030c26054c19b882e80b70da41be81a719f21ccc36783e308da003443f405786fe) (ReplayFast.packedGroup 6 0xc01e845e8013019c031855900c202342314005800201e4005806700de001c002805b1a02267c2f280b90262128c00c802d0e7a004c01a86ef095a32242ee8cdb120200c40a34005800201bc03c800300c200646ae86f10dbe0014036803519d2012a002c075000500060008007000a017c01e86130496121c65980190026002448a891f006600d2004c0070006102418f4005806a002c48e800302a620d42438cb3002612b40008925017e054443d8007001a006c00c800913e6001423f86ef0de224ac644870f095e03f45b781470b3a336c682805b11d10036005800302a620d42438cb30026054443d8001123a001c2c1803905860074006836900b623a408a8018801b001c00c858b0b12147c6114005923a12a4425847907ee01ac039823f088a276c41a4001800222e400188bb083a002c461805f000e054c0a88613103e219445e8cf30e5e006400980b90d1a1cf41fb84010dda005c60e40018016000c0a980010caa12c43098cef049620d2000c00302a2054c00280130036007c006800106e60f6c0a3804d001e011c010400f80060544005887b00be003c01a400d800a004c00d801f00ca000c0a8815300160abc1ee801d006a0084023833110f621c400a800d0149007e00280130036000c0a8815300160da400080e301ba039415783dd003a00d40108023003e21ec02f85950c2621d2011ca4515662bdc0ec80368043002c52782ff1069007e287811706620cdc0628021028e02bc395804500860baa000c0050016001c5f8805f004621ec41a8117003200242bf8585018a2fa400080a9084200bc0578ae88037001c00187df055a0dd45748bf10146008a00ac5f9000a017c012400d96e238b2005c015001a002c001864f009200ec09980350026184c007806f00c2018c03c807112020e7408985c508f600a400c400f8c26001c690887110d221d42e28e2100310036005864f0092004c30980030266001c0678b3f13f2178c1b48a0d00de01544808079083a268c00b80188017193c20c86130082001400580070006014c3ef800e8017006401a8565001a004c00180050036002c24a848b046e126c677805900d1002e2b2818f00160f1c002801b01de090c27a825719de007a005c005000e000c0f88287001600ac11c802f015d001e00c800700f201bc20e80030c7a013c0498076809f013c01a847f000e01bc03c863d0006010474880710b8a0174036894500c202f408983930051017602780070c7a000c0a6807f00c202e453d404f8032001c31e8081017201e400180bd00c21cbc036809300ce01bc01a807d0b86013c02e89390b3a343c03881110b7a01ea040c01900ff001c03c806f083a18f403bc73d00ee01ee3098900800f00d4322801300060b2c02780070c7a33cc53140778dde312c37683f708f21a6403d859d00ba004a03ac15300ed01a64cd806c806f0d140554025804a00da02bc0e9006d01561a2809680a70d1402b4051868a021a023cef5006d01067448036807739ec01b40279a1600da010c34505b100461df8036801f00ec581400b80162cd406a8af28017038c06e8ab68013006400484b10d02013c32a802114ea001420183ff0016003c241805100d1002634080030022009c010848b0af6100c004800b008e01041b380530ab60a0c06640278022000c2c5800500aa002400580470082033459b40118006004416185830b16162400e8075004e01563098400804f004c02080350a3e0282008c01100061a04010848b0ada100c004800b008e010406683670afe07d4013807c804302cc12180471b49004600180130d020fd40028055006a11fc008837306d2051c01b81ef004215fc0124011802601bc03c84ad0812004437186e70dda1b7c6ae873d00c202e420b807300da0cdc216808480ab0fd402a4011883a1094008842280ab000c00e8075000a004c01a847f0a3e106c36e86e10dca1cc402a807d00fe0abc22d860117f901fe037807900ce12b420e85c30ba6108a03ec035002618fc044806680ab00740028e910aca015401b836900de01e403884ad083a33e42ff842280ef0534030402b80560462034cda31a1a043a00dc01b001e02bc1a6406583de00da02dcc81006d00360028cf1009e057c006404d85a200da01fc05b006d0036324800c806f000c01b8153007d00de412800300ee004c02688f9006a01a4479847b0b3e00fc0a8864510d601f44598a7d01160a9c46c85c51a0a35f436685370e521cc4075803700ae021403286b90d4e0e1c19b806b003a06340de830d037e2ac4758407d904a013447c8003007e05444ec886a80d3013473f88f8809b013447980690c25013601f8825006a01dc009800302a2017c2ca804d10d501de658882480d3017c01f402782c2009a00bc4ad01f50036006801680cb05ac04d405d809e03fa02dc00d0b99015e006808e809f00341924049896200342b3403d8bbe1784009802d801a165a008c5430021003632a803d001a017430a84b10c3217ac2f6878d005900f6024803d0fbe003402e84b1009e182c31a805b01e9013e258800d007a012429a8203097a121c1d640498fbe017412084fb0e0a003201ec00d00b61f7c02e82410962029c0fc857b1b7e03d4006856d006a00643c083210a3e0d5c00e8661039a2d8a006c05d0962003401e86550c32))) (q (ReplayFast.packedGroup 2 0x1cf442586ef12021b943098311084e015a004c019000201e4037800b00ce0014038800719fa1d2c379873d0e8e322400180d501b216b448084830c2632cc18880350026051c2568cda800b000403780790016019c0038003000a018c04984310de61d2c004800d00a2016a006c00b0002019c03c806f000e) (q (ReplayFast.packedGroup 1 0x19c03c800500e200f400c800900c23a4c64640098032000c000806f0016019c0038079000a01c413580630012011c0368073007e004c00880270172) (ReplayFast.packedGroup 0 0xe000c005800100de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20945 : (runProg 6 (evenMask 217) (s20945,get4 s20945 0) p20945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 57] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 57] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h104 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2095 104) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4861 u72 72) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,Z6298,Z1091,Z1091⟩,⟨(R (R Z1779 u100 100) u102 102),Z7683,(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,Z3176⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5075 u14 14) u78 78),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1185,Z6806,Z1185,Z1185⟩,(R u43 Z2252 43),Z3418⟩,⟨⟨(R Z506 u78 78),(R (R Z5151 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1347 92),(R Z7007 u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u113 Z2558 113),Z3715⟩,⟨⟨Z930,(R Z5434 u100 100),Z930,Z930⟩,⟨Z1575,Z7429,Z1575,Z1575⟩,(R u120 Z2881 120),(R (R (R Z4180 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4908 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z6490,Z1108,Z1108⟩,⟨Z1962,(R Z7789 u94 94),Z1962,Z1962⟩,Z3220⟩,⟨⟨Z247,(R (R (R Z5093 u14 14) u78 78) u100 100),Z247,Z247⟩,⟨Z1204,Z6874,Z1204,Z1204⟩,(R u109 Z2324 109),Z3501⟩,⟨⟨Z565,(R (R (R (R Z5175 u14 14) u78 78) u103 103) u124 124),Z565,Z565⟩,⟨(R u92 Z1395 92),Z7078,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R Z2650 u56 56),Z3825⟩,⟨⟨Z985,Z5498,Z985,Z985⟩,⟨Z1591,Z7480,Z1591,Z1591⟩,Z2959,(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4938,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u94 94),Z6718,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2175,Z3268⟩,⟨⟨Z320,(R (R Z5113 u14 14) u78 78),Z320,Z320⟩,⟨(R u120 Z1236 120),Z6910,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u113 Z2506 113),Z3579⟩,⟨⟨Z750,(R Z5219 u124 124),Z750,Z750⟩,⟨(R (R u92 Z1464 92) u124 124),Z7149,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,Z2731,Z3878⟩,⟨⟨Z1016,Z5662,Z1016,Z1016⟩,⟨Z1613,Z7542,Z1613,Z1613⟩,(R u43 Z3002 43),(R (R (R Z4767 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5057 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,Z6762,Z1160,Z1160⟩,(R u43 Z2223 43),Z3321⟩,⟨⟨Z365,(R (R (R Z5131 u14 14) u78 78) u103 103),Z365,Z365⟩,⟨Z1306,Z6964,Z1306,Z1306⟩,(R u49 Z2525 49),Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5271,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1516 u94 94),(R Z7261 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u120 Z2818 120),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u92 Z1033 92),Z6034,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u16 Z1641 16),(R Z7604 u94 94),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u45 Z3108 45),(R (R Z4804 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4873 u72 72) u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,Z6402,Z1096,Z1096⟩,⟨(R u43 Z1789 43),(R Z7697 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3183⟩,⟨⟨Z194,(R (R (R Z5079 u14 14) u78 78) u100 100),Z194,Z194⟩,⟨Z1189,Z6821,Z1189,Z1189⟩,(R u45 Z2297 45),Z3439⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z5157 u14 14) u78 78) u100 100) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1358 u94 94),Z7017,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2588 49),Z3722⟩,⟨⟨Z934,Z5442,Z934,Z934⟩,⟨Z1579,(R Z7435 u94 94),Z1579,Z1579⟩,(R u120 (R u104 Z2885 104) 120),Z4324⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4912 u14 14) u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,Z6526,Z1112,Z1112⟩,⟨(R Z1969 u40 40),(R Z7793 u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z3236⟩,⟨⟨(R Z272 u14 14),(R (R (R Z5099 u14 14) u78 78) u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1212,Z6879,Z1212,Z1212⟩,(R u45 Z2334 45),Z3517⟩,⟨⟨(R u92 Z599 92),(R (R Z5181 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1441 92),Z7095,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u120 Z2667 120),Z3858⟩,⟨⟨Z990,Z5532,Z990,Z990⟩,⟨Z1601,Z7485,Z1601,Z1601⟩,Z2978,(R (R (R Z4753 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4957 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u94 94),Z6726,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2179,(R u120 Z3292 120)⟩,⟨⟨(R Z347 u72 72),(R (R Z5117 u14 14) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1248 u72 72),Z6934,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u113 Z2510 113),Z3613⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5225,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1468,Z7191,Z1468,Z1468⟩,(R Z2757 u56 56),Z3883⟩,⟨⟨Z1021,Z5716,Z1021,Z1021⟩,⟨Z1617,Z7570,Z1617,Z1617⟩,(R u107 Z3037 107),(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5061 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R Z6784 u94 94),Z1165,Z1165⟩,(R u107 Z2228 107),Z3339⟩,⟨⟨(R u65 Z440 65),(R (R Z5137 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,(R Z6973 u94 94),Z1314,Z1314⟩,(R u49 Z2530 49),Z3675⟩,⟨⟨Z904,(R Z5284 u100 100),Z904,Z904⟩,⟨Z1523,(R Z7402 u94 94),Z1523,Z1523⟩,Z2831,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z1044,Z6058,Z1044,Z1044⟩,⟨(R u92 Z1669 92),(R Z7653 u94 94),(R u92 Z1669 92),(R u92 Z1669 92)⟩,(R u109 Z3137 109),(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4891 u72 72) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z6422,Z1100,Z1100⟩,⟨Z1847,Z7708,Z1847,Z1847⟩,Z3201⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5085 u14 14) u78 78) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R Z6830 u94 94),Z1193,Z1193⟩,(R u45 Z2310 45),Z3488⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5163 u14 14) u78 78) u100 100),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1383 u28 28),Z7027,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2605 113),Z3756⟩,⟨⟨Z959,Z5458,Z959,Z959⟩,⟨Z1583,(R Z7456 u94 94),Z1583,Z1583⟩,(R u113 Z2921 113),Z4568⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,(R Z6594 u94 94),Z1122,Z1122⟩,⟨(R Z2020 u40 40),Z7813,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z3252⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5103 u14 14) u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1222,Z6889,Z1222,Z1222⟩,(R u112 (R u109 Z2358 109) 112),Z3543⟩,⟨⟨Z618,(R (R Z5192 u14 14) u78 78),Z618,Z618⟩,⟨(R u92 Z1447 92),Z7115,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u49 Z2694 49),Z3862⟩,⟨⟨Z996,(R (R Z5569 u103 103) u124 124),Z996,Z996⟩,⟨Z1605,Z7504,Z1605,Z1605⟩,Z2991,(R (R (R Z4757 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4963 u124 124),Z88,Z88⟩,⟨Z1150,Z6736,Z1150,Z1150⟩,Z2204,(R u120 Z3299 120)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5121 u14 14) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1281,Z6941,Z1281,Z1281⟩,(R u113 Z2514 113),Z3620⟩,⟨⟨(R u16 Z785 16),Z5245,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1503,Z7201,Z1503,Z1503⟩,(R u120 Z2773 120),(R (R (R Z3978 u14 14) u72 72) u78 78)⟩,⟨⟨Z1025,(R (R Z5765 u102 102) u124 124),Z1025,Z1025⟩,⟨Z1621,Z7576,Z1621,Z1621⟩,Z3063,(R Z4783 u72 72)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5065 u14 14) u78 78) u102 102),Z158,Z158⟩,⟨Z1175,Z6792,Z1175,Z1175⟩,(R u107 Z2234 107),Z3373⟩,⟨⟨(R Z481 u14 14),(R (R (R Z5141 u14 14) u78 78) u103 103),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1324,Z6980,Z1324,Z1324⟩,(R u113 Z2550 113),Z3683⟩,⟨⟨Z908,(R Z5311 u124 124),Z908,Z908⟩,⟨Z1530,Z7410,Z1530,Z1530⟩,(R u120 Z2871 120),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z1071,Z6094,Z1071,Z1071⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7659 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u109 Z3145 109),(R (R Z4823 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4904 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,Z6442,Z1104,Z1104⟩,⟨(R Z1862 u40 40),(R Z7778 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u65 Z232 65),(R (R Z5089 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,(R Z6855 u94 94),Z1198,Z1198⟩,(R u109 Z2315 109),Z3495⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z5169 u14 14) u78 78) u102 102) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1390 92),Z7033,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u113 Z2617 113),Z3800⟩,⟨⟨Z979,(R (R Z5491 u103 103) u124 124),Z979,Z979⟩,⟨Z1587,Z7461,Z1587,Z1587⟩,(R u113 Z2937 113),Z4688⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4922,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z6646,Z1131,Z1131⟩,(R u109 (R u107 Z2139 107) 109),(R Z3262 u111 111)⟩,⟨⟨Z300,(R (R (R Z5107 u14 14) u78 78) u102 102),Z300,Z300⟩,⟨Z1228,Z6902,Z1228,Z1228⟩,(R u45 (R u43 Z2395 43) 45),Z3572⟩,⟨⟨(R u109 Z660 109),(R Z5213 u100 100),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1456 92),(R Z7138 u94 94),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u113 Z2719 113),Z3873⟩,⟨⟨Z1005,(R Z5608 u100 100),Z1005,Z1005⟩,⟨Z1609,(R Z7534 u94 94),Z1609,Z1609⟩,(R Z2996 u124 124),(R (R (R (R Z4761 u14 14) u72 72) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4999 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6744,Z1154,Z1154⟩,(R u43 Z2212 43),(R u112 Z3306 112)⟩,⟨⟨(R u16 Z358 16),(R (R Z5127 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1301,Z6945,Z1301,Z1301⟩,(R u113 Z2521 113),Z3637⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z7234,Z1510,Z1510⟩,Z2807,(R (R Z4052 u14 14) u78 78)⟩,⟨⟨(R u92 Z1029 92),(R (R Z5801 u100 100) u103 103),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1627,(R Z7598 u94 94),Z1627,Z1627⟩,(R Z3076 u28 28),(R Z4797 u72 72)⟩⟩,⟨⟨⟨Z162,(R (R Z5071 u14 14) u78 78),Z162,Z162⟩,⟨Z1179,Z6798,Z1179,Z1179⟩,(R u43 Z2244 43),Z3384⟩,⟨⟨Z489,(R (R Z5147 u14 14) u78 78),Z489,Z489⟩,⟨(R u92 Z1335 92),(R Z7002 u94 94),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u113 Z2554 113),Z3708⟩,⟨⟨Z923,Z5346,Z923,Z923⟩,⟨(R Z1545 u14 14),Z7422,(R Z1545 u14 14),(R Z1545 u14 14)⟩,(R u120 (R u104 Z2876 104) 120),(R (R (R Z4160 u14 14) u78 78) u102 102)⟩,⟨⟨Z1082,Z6165,Z1082,Z1082⟩,⟨Z1754,Z7671,Z1754,Z1754⟩,Z3158,(R Z4836 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4865 u72 72) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,Z6302,Z1093,Z1093⟩,⟨(R (R Z1780 u100 100) u102 102),Z7684,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,Z3179⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5076 u14 14) u78 78),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1186,(R Z6809 u94 94),Z1186,Z1186⟩,(R u112 (R u107 Z2269 107) 112),Z3432⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5154 u14 14) u78 78) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1348 92),(R Z7008 u94 94),(R u92 Z1348 92),(R u92 Z1348 92)⟩,Z2574,Z3716⟩,⟨⟨Z931,(R Z5436 u103 103),Z931,Z931⟩,⟨Z1576,Z7430,Z1576,Z1576⟩,(R u120 (R u104 Z2882 104) 120),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4909 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R Z6498 u94 94),Z1109,Z1109⟩,⟨(R Z1964 u40 40),(R Z7790 u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z3232⟩,⟨⟨Z263,(R (R (R Z5094 u14 14) u78 78) u102 102),Z263,Z263⟩,⟨Z1206,Z6875,Z1206,Z1206⟩,(R u109 Z2327 109),Z3505⟩,⟨⟨Z567,(R (R (R Z5176 u14 14) u78 78) u103 103),Z567,Z567⟩,⟨Z1403,Z7083,Z1403,Z1403⟩,(R Z2651 u56 56),Z3830⟩,⟨⟨Z986,(R Z5506 u124 124),Z986,Z986⟩,⟨Z1592,Z7482,Z1592,Z1592⟩,Z2962,(R (R Z4748 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4949 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u94 94),Z6719,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2176,Z3271⟩,⟨⟨Z321,(R (R Z5114 u14 14) u78 78),Z321,Z321⟩,⟨(R u120 Z1240 120),Z6912,(R u120 Z1240 120),(R u120 Z1240 120)⟩,(R u113 Z2507 113),Z3591⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5220,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u92 Z1465 92) u124 124),Z7150,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,Z2734,Z3880⟩,⟨⟨(R u92 Z1017 92),Z5671,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1614,Z7558,Z1614,Z1614⟩,(R u43 Z3005 43),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5058 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,Z6763,Z1161,Z1161⟩,(R u43 Z2224 43),Z3322⟩,⟨⟨(R u16 Z367 16),(R (R Z5132 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1307,Z6966,Z1307,Z1307⟩,(R u49 Z2526 49),Z3671⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5274 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1517 u94 94),(R Z7263 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u120 Z2820 120),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R u92 Z1035 92),Z6042,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1647 u28 28),Z7608,(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u45 Z3115 45),(R (R Z4806 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4875 u72 72) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1097,Z6406,Z1097,Z1097⟩,⟨(R (R Z1833 u100 100) u103 103),(R Z7698 u94 94),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,Z3186⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5080 u14 14) u78 78) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z6822,Z1190,Z1190⟩,(R u45 Z2300 45),Z3463⟩,⟨⟨(R Z511 u78 78),(R (R (R (R Z5158 u14 14) u78 78) u100 100) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,Z7018,Z1360,Z1360⟩,(R u113 Z2602 113),Z3733⟩,⟨⟨Z936,(R Z5451 u124 124),Z936,Z936⟩,⟨Z1580,Z7442,Z1580,Z1580⟩,(R u120 (R u104 Z2886 104) 120),Z4379⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4913 u14 14) u78 78) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R Z6574 u94 94),Z1113,Z1113⟩,⟨Z2012,(R Z7795 u94 94),Z2012,Z2012⟩,Z3237⟩,⟨⟨(R Z273 u14 14),(R (R Z5100 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1213,Z6880,Z1213,Z1213⟩,(R u45 Z2335 45),Z3521⟩,⟨⟨(R u92 Z605 92),(R (R Z5182 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1442 92),(R Z7098 u94 94),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R (R Z2678 u100 100) u124 124),Z3859⟩,⟨⟨Z992,Z5541,Z992,Z992⟩,⟨Z1602,Z7488,Z1602,Z1602⟩,Z2979,(R (R (R Z4754 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4958 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u94 94),Z6729,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2201,(R u112 Z3293 112)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z5118 u14 14) u78 78) u100 100),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1254,(R Z6937 u94 94),Z1254,Z1254⟩,(R u113 Z2511 113),Z3614⟩,⟨⟨(R Z776 u111 111),(R Z5232 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1471,(R Z7193 u94 94),Z1471,Z1471⟩,(R u120 Z2762 120),Z3884⟩,⟨⟨Z1022,(R (R Z5753 u100 100) u102 102),Z1022,Z1022⟩,⟨Z1618,Z7571,Z1618,Z1618⟩,(R u107 Z3042 107),(R Z4774 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5062 u14 14) u78 78),Z141,Z141⟩,⟨Z1167,Z6785,Z1167,Z1167⟩,(R u107 Z2229 107),Z3351⟩,⟨⟨Z459,(R (R Z5138 u14 14) u78 78),Z459,Z459⟩,⟨Z1315,Z6975,Z1315,Z1315⟩,(R u49 Z2531 49),Z3677⟩,⟨⟨Z905,(R (R Z5295 u103 103) u124 124),Z905,Z905⟩,⟨Z1524,Z7403,Z1524,Z1524⟩,(R u120 Z2867 120),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨Z1065,(R Z6066 u94 94),Z1065,Z1065⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z7655 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u109 Z3139 109),(R Z4814 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4901 u72 72) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z6430,Z1101,Z1101⟩,⟨Z1853,(R Z7772 u94 94),Z1853,Z1853⟩,Z3205⟩,⟨⟨(R u65 Z225 65),(R (R Z5086 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1195,(R Z6851 u94 94),Z1195,Z1195⟩,(R u45 Z2311 45),Z3489⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5164 u14 14) u78 78) u100 100),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),Z7029,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2613 113),Z3763⟩,⟨⟨Z960,(R Z5461 u124 124),Z960,Z960⟩,⟨Z1584,(R Z7457 u94 94),Z1584,Z1584⟩,(R u113 Z2924 113),Z4584⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4919 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R Z6597 u94 94),Z1124,Z1124⟩,⟨(R Z2021 u40 40),Z7829,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R Z3258 u111 111)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z5104 u14 14) u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1223 u56 56),(R Z6892 u94 94),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u109 Z2361 109),Z3545⟩,⟨⟨(R u45 Z634 45),Z5198,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1450 92),Z7116,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u113 Z2708 113),Z3864⟩,⟨⟨Z999,(R Z5570 u103 103),Z999,Z999⟩,⟨Z1606,Z7507,Z1606,Z1606⟩,(R Z2993 u124 124),(R (R (R Z4758 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4964,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1151,(R Z6739 u94 94),Z1151,Z1151⟩,Z2205,(R u112 Z3300 112)⟩,⟨⟨Z354,(R (R (R Z5124 u14 14) u78 78) u124 124),Z354,Z354⟩,⟨Z1287,Z6942,Z1287,Z1287⟩,(R u113 Z2515 113),Z3632⟩,⟨⟨(R u16 Z794 16),Z5247,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1506,Z7215,Z1506,Z1506⟩,(R u120 Z2775 120),(R (R (R Z3979 u14 14) u72 72) u78 78)⟩,⟨⟨(R u92 Z1026 92),(R (R Z5771 u103 103) u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1622,Z7577,Z1622,Z1622⟩,Z3073,(R Z4785 u72 72)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5066 u14 14) u78 78) u103 103),Z159,Z159⟩,⟨Z1176,Z6793,Z1176,Z1176⟩,(R u107 Z2240 107),Z3375⟩,⟨⟨Z483,(R (R Z5142 u14 14) u78 78),Z483,Z483⟩,⟨Z1325,Z6981,Z1325,Z1325⟩,(R u113 Z2551 113),Z3684⟩,⟨⟨Z920,Z5330,Z920,Z920⟩,⟨Z1532,Z7411,Z1532,Z1532⟩,(R u120 (R u104 Z2872 104) 120),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1072,Z6118,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7664,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u109 Z3147 109),(R Z4824 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4905 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z6446,Z1105,Z1105⟩,⟨(R Z1863 u40 40),(R Z7780 u94 94),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u65 Z233 65),(R (R Z5090 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,Z6859,Z1199,Z1199⟩,(R u109 Z2316 109),Z3496⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5170 u14 14) u78 78) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1391 92),Z7070,(R u92 Z1391 92),(R u92 Z1391 92)⟩,Z2626,Z3810⟩,⟨⟨Z981,(R Z5492 u103 103),Z981,Z981⟩,⟨Z1588,Z7463,Z1588,Z1588⟩,Z2942,Z4732⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4923,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z6694,Z1133,Z1133⟩,(R u109 (R u107 Z2140 107) 109),(R Z3263 u111 111)⟩,⟨⟨Z308,(R (R (R Z5108 u14 14) u78 78) u103 103),Z308,Z308⟩,⟨Z1229,Z6904,Z1229,Z1229⟩,(R u112 (R u104 Z2472 104) 112),Z3574⟩,⟨⟨(R u109 Z663 109),(R Z5214 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z7140 u94 94),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u113 Z2720 113),Z3874⟩,⟨⟨Z1008,(R Z5623 u100 100),Z1008,Z1008⟩,⟨Z1610,(R Z7535 u94 94),Z1610,Z1610⟩,Z2997,(R (R (R Z4762 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5023 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z6746,Z1155,Z1155⟩,(R u43 Z2213 43),(R u120 (R u112 Z3310 112) 120)⟩,⟨⟨Z359,(R (R Z5128 u14 14) u78 78),Z359,Z359⟩,⟨Z1302,Z6959,Z1302,Z1302⟩,Z2522,Z3652⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5267,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u94 94),Z7237,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R Z2809 u56 56),Z4062⟩,⟨⟨(R u92 Z1030 92),Z5978,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u16 Z1628 16),(R Z7600 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R Z3077 u28 28),(R Z4798 u72 72)⟩⟩,⟨⟨⟨Z164,(R (R Z5072 u14 14) u78 78),Z164,Z164⟩,⟨Z1180,Z6801,Z1180,Z1180⟩,(R u43 Z2245 43),Z3412⟩,⟨⟨Z500,(R (R (R Z5148 u14 14) u78 78) u100 100),Z500,Z500⟩,⟨(R u92 Z1336 92),(R Z7004 u94 94),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u113 Z2555 113),Z3710⟩,⟨⟨Z926,(R (R Z5387 u100 100) u124 124),Z926,Z926⟩,⟨Z1572,(R Z7425 u94 94),Z1572,Z1572⟩,(R u120 (R u104 Z2878 104) 120),(R (R (R Z4164 u14 14) u78 78) u103 103)⟩,⟨⟨Z1088,Z6182,Z1088,Z1088⟩,⟨Z1755,Z7672,Z1755,Z1755⟩,Z3169,(R Z4848 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4866 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1094,(R Z6314 u94 94),Z1094,Z1094⟩,⟨(R Z1781 u100 100),Z7686,(R Z1781 u100 100),(R Z1781 u100 100)⟩,Z3181⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z5077 u14 14) u78 78),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1187,Z6810,Z1187,Z1187⟩,(R u107 Z2272 107),Z3433⟩,⟨⟨(R Z508 u78 78),(R (R Z5155 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1349 92),Z7012,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨Z932,(R Z5440 u124 124),Z932,Z932⟩,⟨Z1577,Z7432,Z1577,Z1577⟩,(R u120 (R u104 Z2883 104) 120),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4910 u14 14) u78 78),Z35,Z35⟩,⟨Z1110,Z6506,Z1110,Z1110⟩,⟨(R Z1965 u40 40),(R Z7791 u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z3234⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5095 u14 14) u78 78) u103 103),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1207,Z6876,Z1207,Z1207⟩,(R (R u109 Z2328 109) u111 111),Z3506⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5177 u14 14) u78 78) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1412,(R Z7086 u94 94),Z1412,Z1412⟩,Z2652,Z3848⟩,⟨⟨Z988,(R Z5507 u124 124),Z988,Z988⟩,⟨Z1599,Z7483,Z1599,Z1599⟩,Z2965,(R (R (R Z4751 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4953,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1144,(R Z6722 u94 94),Z1144,Z1144⟩,Z2177,Z3277⟩,⟨⟨Z340,(R (R Z5115 u14 14) u78 78),Z340,Z340⟩,⟨(R u120 Z1242 120),Z6913,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u113 Z2508 113),Z3593⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5221,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1466,Z7151,Z1466,Z1466⟩,Z2754,Z3881⟩,⟨⟨Z1018,Z5707,Z1018,Z1018⟩,⟨Z1615,Z7566,Z1615,Z1615⟩,(R u43 Z3009 43),(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5059 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1163,Z6779,Z1163,Z1163⟩,(R u43 Z2225 43),Z3326⟩,⟨⟨(R u16 Z370 16),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1312,Z6967,Z1312,Z1312⟩,(R u49 Z2528 49),Z3672⟩,⟨⟨Z883,Z5275,Z883,Z883⟩,⟨Z1520,Z7285,Z1520,Z1520⟩,(R u120 Z2822 120),(R (R Z4128 u14 14) u78 78)⟩,⟨⟨Z1038,Z6050,Z1038,Z1038⟩,⟨(R u92 Z1656 92),(R Z7634 u94 94),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u45 Z3121 45),(R (R Z4810 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4886 u72 72) u103 103) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z6414 u94 94),Z1098,Z1098⟩,⟨Z1840,(R Z7701 u94 94),Z1840,Z1840⟩,Z3189⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5081 u14 14) u78 78) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,Z6824,Z1191,Z1191⟩,(R u45 Z2301 45),Z3464⟩,⟨⟨Z512,(R (R (R Z5159 u14 14) u78 78) u100 100),Z512,Z512⟩,⟨(R Z1381 u28 28),Z7020,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2603 113),Z3735⟩,⟨⟨Z941,Z5452,Z941,Z941⟩,⟨Z1581,(R Z7453 u94 94),Z1581,Z1581⟩,(R u120 Z2888 120),Z4416⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4914 u14 14) u78 78) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z6582 u94 94),Z1114,Z1114⟩,⟨(R Z2017 u40 40),(R Z7796 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z3241⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5101 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1215,Z6883,Z1215,Z1215⟩,(R u45 Z2337 45),Z3524⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1444 92),(R Z7109 u94 94),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u49 Z2682 49),Z3860⟩,⟨⟨Z993,(R Z5544 u103 103),Z993,Z993⟩,⟨Z1603,(R Z7492 u94 94),Z1603,Z1603⟩,Z2989,(R (R (R Z4755 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4959 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z6730,Z1148,Z1148⟩,Z2202,Z3294⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5119 u14 14) u78 78) u102 102),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1255,Z6938,Z1255,Z1255⟩,(R u113 Z2512 113),Z3616⟩,⟨⟨(R u16 Z782 16),Z5233,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1477,Z7195,Z1477,Z1477⟩,(R u120 Z2764 120),Z3886⟩,⟨⟨(R u92 Z1023 92),(R (R Z5758 u100 100) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1619,Z7573,Z1619,Z1619⟩,(R u107 Z3044 107),(R (R Z4781 u72 72) u124 124)⟩⟩,⟨⟨⟨Z147,(R (R Z5063 u14 14) u78 78),Z147,Z147⟩,⟨Z1172,Z6788,Z1172,Z1172⟩,(R u107 Z2230 107),Z3352⟩,⟨⟨Z475,(R (R (R Z5139 u14 14) u78 78) u100 100),Z475,Z475⟩,⟨Z1316,Z6977,Z1316,Z1316⟩,(R u49 Z2532 49),Z3680⟩,⟨⟨Z906,(R Z5296 u103 103),Z906,Z906⟩,⟨Z1526,Z7406,Z1526,Z1526⟩,(R u120 (R u104 Z2869 104) 120),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z1068,Z6074,Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7656 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u109 Z3141 109),(R Z4815 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4902 u72 72) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,Z6434,Z1102,Z1102⟩,⟨(R Z1858 u40 40),(R Z7774 u94 94),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u65 Z226 65),(R (R Z5087 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1196,(R Z6852 u94 94),Z1196,Z1196⟩,(R u45 Z2312 45),Z3491⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z5165 u14 14) u78 78) u102 102) u103 103),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1387 92),Z7031,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u113 Z2614 113),Z3767⟩,⟨⟨Z967,(R (R Z5478 u100 100) u124 124),Z967,Z967⟩,⟨Z1585,(R Z7459 u94 94),Z1585,Z1585⟩,(R u113 Z2928 113),Z4588⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4920 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z6598 u94 94),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7832,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5105 u14 14) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1224 u56 56),Z6897,(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R u45 (R u43 Z2393 43) 45),Z3546⟩,⟨⟨(R u109 Z657 109),Z5209,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1451 92),Z7117,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u113 Z2714 113),Z3866⟩,⟨⟨Z1001,(R Z5571 u103 103),Z1001,Z1001⟩,⟨Z1607,Z7510,Z1607,Z1607⟩,(R Z2994 u124 124),(R (R (R (R Z4759 u14 14) u72 72) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4965,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1152,Z6740,Z1152,Z1152⟩,Z2206,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨(R u16 Z355 16),(R (R Z5125 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1292,Z6943,Z1292,Z1292⟩,(R u113 Z2518 113),Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5248,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,(R Z7218 u94 94),Z1507,Z1507⟩,(R Z2785 u102 102),(R (R (R Z3980 u14 14) u72 72) u78 78)⟩,⟨⟨Z1027,(R Z5776 u124 124),Z1027,Z1027⟩,⟨Z1624,Z7584,Z1624,Z1624⟩,(R Z3074 u28 28),(R (R Z4790 u72 72) u100 100)⟩⟩,⟨⟨⟨Z160,(R (R Z5067 u14 14) u78 78),Z160,Z160⟩,⟨Z1177,Z6794,Z1177,Z1177⟩,(R (R u107 Z2241 107) u111 111),Z3376⟩,⟨⟨(R Z484 u14 14),(R (R (R Z5145 u14 14) u78 78) u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1326,Z6987,Z1326,Z1326⟩,(R u113 Z2552 113),Z3688⟩,⟨⟨Z921,(R Z5331 u100 100),Z921,Z921⟩,⟨Z1534,(R Z7414 u94 94),Z1534,Z1534⟩,(R u120 Z2873 120),(R (R (R Z4154 u14 14) u78 78) u100 100)⟩,⟨⟨Z1076,(R Z6134 u94 94),Z1076,Z1076⟩,⟨Z1731,Z7666,Z1731,Z1731⟩,(R u109 Z3150 109),(R Z4825 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4906 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R Z6458 u94 94),Z1106,Z1106⟩,⟨(R u45 Z1892 45),(R Z7781 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u65 Z237 65),(R (R Z5091 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z6862,Z1201,Z1201⟩,(R u109 Z2317 109),Z3498⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5171 u14 14) u78 78) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1393 92),(R Z7073 u94 94),(R u92 Z1393 92),(R u92 Z1393 92)⟩,Z2628,Z3817⟩,⟨⟨Z983,(R Z5493 u103 103),Z983,Z983⟩,⟨Z1589,Z7464,Z1589,Z1589⟩,Z2946,(R (R (R Z4733 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4930 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,Z6713,Z1134,Z1134⟩,(R u109 (R u107 Z2141 107) 109),Z3264⟩,⟨⟨Z309,(R (R Z5109 u14 14) u78 78),Z309,Z309⟩,⟨(R u120 Z1231 120),Z6905,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u112 (R (R Z2484 u80 80) u111 111) 112),Z3575⟩,⟨⟨(R u109 Z664 109),(R Z5215 u103 103),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z7141 u94 94),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u113 Z2725 113),Z3875⟩,⟨⟨(R Z1010 u28 28),Z5641,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1611,(R Z7537 u94 94),Z1611,Z1611⟩,(R Z2998 u124 124),(R (R (R (R Z4765 u14 14) u72 72) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5026 u100 100) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z6747,Z1158,Z1158⟩,(R u43 Z2214 43),Z3317⟩,⟨⟨(R u16 Z361 16),(R (R (R Z5129 u14 14) u78 78) u100 100),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1304,(R Z6962 u94 94),Z1304,Z1304⟩,(R u49 Z2523 49),Z3653⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5269 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1514 u94 94),(R Z7239 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u120 Z2815 120),Z4064⟩,⟨⟨Z1031,(R Z5994 u94 94),Z1031,Z1031⟩,⟨(R u16 Z1633 16),(R Z7601 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R Z3078 u28 28),(R Z4799 u72 72)⟩⟩,⟨⟨⟨Z165,(R (R Z5073 u14 14) u78 78),Z165,Z165⟩,⟨Z1181,Z6803,Z1181,Z1181⟩,(R u43 Z2246 43),Z3415⟩,⟨⟨Z501,(R (R (R Z5149 u14 14) u78 78) u102 102),Z501,Z501⟩,⟨(R u92 Z1337 92),(R Z7005 u94 94),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u113 Z2556 113),Z3712⟩,⟨⟨Z927,(R Z5424 u103 103),Z927,Z927⟩,⟨Z1573,Z7426,Z1573,Z1573⟩,(R u120 Z2879 120),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z1089,(R Z6198 u94 94),Z1089,Z1089⟩,⟨Z1756,Z7678,Z1756,Z1756⟩,Z3171,(R Z4849 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4867 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z6350,Z1095,Z1095⟩,⟨(R Z1782 u102 102),Z7687,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z3182⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z5078 u14 14) u78 78),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1188,(R Z6820 u94 94),Z1188,Z1188⟩,(R u112 (R u107 Z2275 107) 112),Z3434⟩,⟨⟨Z509,(R (R Z5156 u14 14) u78 78),Z509,Z509⟩,⟨Z1353,Z7014,Z1353,Z1353⟩,(R u49 Z2579 49),Z3721⟩,⟨⟨Z933,Z5441,Z933,Z933⟩,⟨Z1578,Z7433,Z1578,Z1578⟩,(R u120 Z2884 120),Z4322⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4911 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z6518,Z1111,Z1111⟩,⟨(R Z1967 u40 40),(R Z7792 u94 94),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z3235⟩,⟨⟨(R Z269 u14 14),(R (R Z5096 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1209,Z6877,Z1209,Z1209⟩,Z2329,Z3512⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1440 92),Z7090,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u120 Z2661 120),Z3854⟩,⟨⟨Z989,Z5508,Z989,Z989⟩,⟨Z1600,Z7484,Z1600,Z1600⟩,Z2971,(R (R (R Z4752 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u94 94),Z6724,(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2178,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨Z343,(R (R Z5116 u14 14) u78 78),Z343,Z343⟩,⟨(R u120 Z1245 120),Z6933,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R u113 Z2509 113),Z3604⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5224,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1467,Z7172,Z1467,Z1467⟩,(R Z2756 u56 56),Z3882⟩,⟨⟨(R u92 Z1020 92),Z5711,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1616,(R Z7569 u94 94),Z1616,Z1616⟩,(R u43 Z3018 43),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5060 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1164,Z6781,Z1164,Z1164⟩,(R u107 Z2226 107),Z3328⟩,⟨⟨(R u1 Z414 1),(R (R Z5136 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1313,Z6969,Z1313,Z1313⟩,(R u49 Z2529 49),Z3674⟩,⟨⟨Z894,Z5276,Z894,Z894⟩,⟨Z1521,Z7399,Z1521,Z1521⟩,Z2828,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨Z1042,Z6054,Z1042,Z1042⟩,⟨(R u92 Z1658 92),(R Z7652 u94 94),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u109 Z3134 109),(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4887 u72 72) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1099,Z6418,Z1099,Z1099⟩,⟨Z1841,(R Z7703 u94 94),Z1841,Z1841⟩,Z3195⟩,⟨⟨(R u1 Z206 1),(R (R Z5082 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1192,Z6828,Z1192,Z1192⟩,(R u45 Z2308 45),Z3467⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z5162 u14 14) u78 78) u100 100) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1382 u28 28),Z7021,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2604 113),Z3737⟩,⟨⟨Z958,Z5453,Z958,Z958⟩,⟨Z1582,(R Z7454 u94 94),Z1582,Z1582⟩,(R u49 Z2902 49),Z4508⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4915 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R Z6586 u94 94),Z1115,Z1115⟩,⟨(R Z2018 u40 40),Z7801,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3242⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z5102 u14 14) u78 78),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1218,Z6886,Z1218,Z1218⟩,(R u112 (R u109 Z2356 109) 112),Z3540⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5191 u14 14) u78 78) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1445 92),Z7110,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u49 Z2688 49),Z3861⟩,⟨⟨Z995,(R Z5548 u124 124),Z995,Z995⟩,⟨Z1604,(R Z7503 u94 94),Z1604,Z1604⟩,Z2990,(R (R (R Z4756 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨Z87,Z4960,Z87,Z87⟩,⟨Z1149,Z6734,Z1149,Z1149⟩,Z2203,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z5120 u14 14) u78 78) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1275,Z6939,Z1275,Z1275⟩,(R u113 Z2513 113),Z3619⟩,⟨⟨(R u16 Z783 16),Z5234,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1489,Z7200,Z1489,Z1489⟩,(R u120 Z2771 120),Z3892⟩,⟨⟨(R u92 Z1024 92),(R Z5760 u100 100),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1620,Z7574,Z1620,Z1620⟩,(R Z3047 u124 124),(R Z4782 u72 72)⟩⟩,⟨⟨⟨Z151,(R (R (R Z5064 u14 14) u78 78) u100 100),Z151,Z151⟩,⟨Z1173,Z6790,Z1173,Z1173⟩,(R u107 Z2233 107),Z3357⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5140 u14 14) u78 78) u102 102),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1317,Z6978,Z1317,Z1317⟩,(R u113 Z2549 113),Z3682⟩,⟨⟨Z907,(R Z5297 u103 103),Z907,Z907⟩,⟨Z1528,Z7408,Z1528,Z1528⟩,(R u120 Z2870 120),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨Z1070,Z6093,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7658 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u109 Z3143 109),(R Z4816 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4903 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,Z6438,Z1103,Z1103⟩,⟨(R Z1859 u40 40),(R Z7775 u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u65 Z227 65),(R (R Z5088 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1197,(R Z6854 u94 94),Z1197,Z1197⟩,(R u109 Z2314 109),Z3493⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5166 u14 14) u78 78) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1388 92),Z7032,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u113 Z2616 113),Z3799⟩,⟨⟨Z969,(R (R Z5485 u102 102) u124 124),Z969,Z969⟩,⟨Z1586,(R Z7460 u94 94),Z1586,Z1586⟩,(R u113 Z2934 113),(R Z4616 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4921,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z6638,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7848,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z5106 u14 14) u78 78) u100 100),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1226 u56 56),Z6900,(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R u45 (R u43 Z2394 43) 45),Z3553⟩,⟨⟨(R u109 Z659 109),Z5211,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1453 92),(R Z7137 u94 94),(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u113 Z2718 113),Z3868⟩,⟨⟨Z1002,(R Z5599 u100 100),Z1002,Z1002⟩,⟨Z1608,Z7511,Z1608,Z1608⟩,(R Z2995 u124 124),(R (R (R (R Z4760 u14 14) u72 72) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4970 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1153,Z6743,Z1153,Z1153⟩,(R u43 Z2211 43),(R u120 Z3305 120)⟩,⟨⟨Z356,(R (R Z5126 u14 14) u78 78),Z356,Z356⟩,⟨Z1293,Z6944,Z1293,Z1293⟩,(R u113 Z2519 113),Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5257,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,(R Z7229 u94 94),Z1509,Z1509⟩,Z2787,(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z1028,(R Z5787 u124 124),Z1028,Z1028⟩,⟨Z1625,(R Z7597 u94 94),Z1625,Z1625⟩,(R Z3075 u28 28),(R (R Z4796 u72 72) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5070 u14 14) u78 78) u124 124),Z161,Z161⟩,⟨Z1178,(R Z6797 u94 94),Z1178,Z1178⟩,Z2242,Z3378⟩,⟨⟨(R Z485 u14 14),(R (R Z5146 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1327,(R Z7001 u94 94),Z1327,Z1327⟩,(R u113 Z2553 113),Z3707⟩,⟨⟨Z922,(R Z5343 u100 100),Z922,Z922⟩,⟨Z1537,Z7419,Z1537,Z1537⟩,(R u120 Z2875 120),(R (R (R Z4156 u14 14) u78 78) u100 100)⟩,⟨⟨Z1077,Z6161,Z1077,Z1077⟩,⟨Z1742,Z7669,Z1742,Z1742⟩,(R u109 Z3151 109),(R (R Z4835 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4907 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z6485,Z1107,Z1107⟩,⟨(R (R Z1939 u102 102) u103 103),(R Z7787 u94 94),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,Z3211⟩,⟨⟨(R u65 Z239 65),(R (R Z5092 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,Z6868,Z1203,Z1203⟩,(R u109 Z2323 109),Z3500⟩,⟨⟨Z559,(R (R (R Z5172 u14 14) u78 78) u103 103),Z559,Z559⟩,⟨(R u92 Z1394 92),Z7074,(R u92 Z1394 92),(R u92 Z1394 92)⟩,Z2648,Z3823⟩,⟨⟨Z984,(R Z5496 u124 124),Z984,Z984⟩,⟨Z1590,Z7479,Z1590,Z1590⟩,Z2958,(R Z4735 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4934 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z6716,Z1140,Z1140⟩,Z2155,Z3265⟩,⟨⟨Z310,(R (R (R Z5112 u14 14) u78 78) u124 124),Z310,Z310⟩,⟨(R u120 Z1234 120),(R Z6908 u94 94),(R u120 Z1234 120),(R u120 Z1234 120)⟩,(R u49 Z2505 49),Z3578⟩,⟨⟨Z724,Z5216,Z724,Z724⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z7144 u94 94),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u113 Z2726 113),Z3876⟩,⟨⟨(R Z1014 u28 28),Z5653,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1612,(R Z7538 u94 94),Z1612,Z1612⟩,Z2999,(R (R (R Z4766 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5055 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1159,(R Z6755 u94 94),Z1159,Z1159⟩,(R u43 Z2222 43),Z3319⟩,⟨⟨(R u16 Z364 16),(R (R (R Z5130 u14 14) u78 78) u102 102),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1305,Z6963,Z1305,Z1305⟩,(R u49 Z2524 49),Z3654⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5270 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1515 u94 94),Z7246,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u120 Z2817 120),Z4116⟩,⟨⟨(R u92 Z1032 92),Z6021,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u16 Z1639 16),(R Z7603 u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z3105,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5074 u14 14) u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,Z6805,Z1182,Z1182⟩,(R u43 Z2250 43),Z3417⟩,⟨⟨Z505,(R (R (R Z5150 u14 14) u78 78) u103 103),Z505,Z505⟩,⟨Z1342,(R Z7006 u94 94),Z1342,Z1342⟩,(R u113 Z2557 113),Z3713⟩,⟨⟨Z929,Z5432,Z929,Z929⟩,⟨Z1574,Z7427,Z1574,Z1574⟩,(R u120 (R u104 Z2880 104) 120),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z1090,Z6218,Z1090,Z1090⟩,⟨(R (R Z1778 u100 100) u102 102),Z7681,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,Z3173,(R Z4858 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20945 ok20945)
