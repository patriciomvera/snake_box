import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s36346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003925214478352) (lf 114361021399120) (lf 57349)) (node (lf 1269787) (lf 9371846792941266337816) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 9371873833230728282170) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353229) (lf 1062946278478807052) (lf 16980353229) (lf 16980353229))) (node (node (lf 79791760605864921497911300) (lf 1135001675037114412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 1144014369366392860) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 116009483894820) (lf 13490512007) (lf 13490512007)) (node (lf 7315742763) (lf 87970863284244) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648401546) (lf 756683904920027152) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915728511141) (lf 8265060166213724373022) (lf 103915728511141) (lf 103915728511141)) (node (lf 3468348217263261270030) (lf 116011631607876) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 68727329415221) (lf 130853696176238) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 9298167898639304491024) (lf 12013723795) (lf 12013723795)) (node (lf 12148170901) (lf 9371900847131911159852) (lf 12148170901) (lf 12148170901)) (node (lf 120960574963908) (lf 936845488643768328) (lf 120960574963908) (lf 120960574963908)) (node (lf 3350935) (lf 792727004045983782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 1144003925751349272) (lf 104466221957182) (lf 1335443)) (node (lf 414347110381682700) (lf 756691601501437980) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 8523341883) (lf 9372081006510169096264) (lf 8523341883) (lf 8523341883)) (node (lf 15101305041) (lf 8781713105571002810380) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261177481) (lf 1144014371850010678) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322021408760414342) (lf 1008918473160097820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 129756533358700) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 846774596413046804) (lf 7315693645) (lf 7315693645))) (node (node (lf 113809185431687) (lf 6862900443329807499280) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228210727) (lf 9297933724652820332584) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092016033906830) (lf 129756532932712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 104464342908990) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980732527781374738436) (lf 6198817661073102192664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388631) (lf 9371846808334429126708) (lf 12282388631) (lf 12282388631)) (node (lf 1827015) (lf 936823496263729160) (lf 1827015) (lf 1827015)) (node (lf 3195173) (lf 1071960076548161574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 113260637044764) (lf 129754989494380) (lf 11074084997)) (node (lf 105014031999119) (lf 900812289282998300) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 9298167936022699835476) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 846770197963816974) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 1008918473160097859) (lf 13624254603) (lf 13624254603)) (node (lf 11342749833) (lf 7822176178857304195102) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162629) (lf 1071947978162036774) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 103365100175396) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 43981606060040) (lf 9297933711458680799248) (lf 43981606060040) (lf 43981606060040)) (node (lf 97318323159184) (lf 9371864816135868874792) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436448785) (lf 720657313366704136) (lf 5436448785) (lf 5436448785)) (node (lf 68727664902236) (lf 7674593222366639472676) (lf 68727664902236) (lf 68727664902236))) (node (node (lf 2080579607) (lf 6715389545532692463640) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8264979114614571089974) (lf 1531963) (lf 1531963)) (node (lf 4501428942933141831706) (lf 747685508469276684) (lf 4501428942933141831706) (lf 4501428942933141831706)) (node (lf 3293515) (lf 936852087995236394) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134610055) (lf 878301993499017246) (lf 10134610055) (lf 10134610055)) (node (lf 303139) (lf 819754091852234780) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 122608164110348) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 7674701296663068655630) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 1144030866671910996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 116011228856382) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017630414) (lf 96768433061930) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 114910844559501) (lf 8264979093723850162192) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213598867) (lf 7527109346167288709164) (lf 133603213598867) (lf 133603213598867)) (node (lf 941365585509941392) (lf 7231862342004387381256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114718399) (lf 7010564478907416199204) (lf 17114718399) (lf 17114718399))) (node (node (lf 6715326495144419672198) (lf 6863008534118911098904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 9298113876334496874550) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 846767998806310924) (lf 1810525) (lf 1810525)) (node (lf 3342709) (lf 114361827197008) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1106053) (lf 878288798956634136) (lf 1071986465498316908) (lf 1106053)) (node (lf 3959660571) (lf 9298077831044803428376) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 9298167921729048674362) (lf 516155) (lf 516155)) (node (lf 1040479) (lf 882808890453426188) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432583) (lf 1144013269854748707) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 954865381221548060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 14161412256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 7674584206371291693076) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270727) (lf 837748699420655632) (lf 43431850270727) (lf 43431850270727)) (node (lf 130304812916909) (lf 8265096195010743402526) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967755) (lf 14161510504) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798452) (lf 936846589766008882) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944596496403) (lf 756688302966538264) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058197) (lf 6863008549512073887796) (lf 12685058197) (lf 12685058197)) (node (lf 729171) (lf 846774595607740424) (lf 729171) (lf 729171)) (node (lf 3178765) (lf 855780697364217894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 107212987154460) (lf 936856487249707076) (lf 872488965)) (node (lf 1302559) (lf 837756396002066460) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 8265096220299510841420) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 103364831592462) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 1008908577555300387) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 1008919572671741980) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514207752328) (lf 14966587508) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792233005) (lf 936852086518841364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 711647915559436422) (lf 7822131135164449013776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600043) (lf 7822230227550390878248) (lf 7449600043) (lf 7449600043)) (node (lf 5436465229) (lf 846753704886501384) (lf 5436465229) (lf 5436465229)) (node (lf 16980599027) (lf 936856485370658884) (lf 16980599027) (lf 16980599027))) (node (node (lf 117110136283283) (lf 6862900447727854010392) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 9371864822732938641460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 1062924286098735112) (lf 6510288981) (lf 6510288981)) (node (lf 3326245) (lf 1071947978162110502) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 123151745048604) (lf 8781587032269226901566) (lf 13221601413)) (node (lf 8191210140627843072142) (lf 1008898681950502940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 950352988990685192) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 103365905334286) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 954876383787122766) (lf 11476885643) (lf 11476885643)) (node (lf 3959791659) (lf 7379472335485979164702) (lf 3959791659) (lf 3959791659)) (node (lf 3984911095072614334532) (lf 122608164356138) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 8523735147) (lf 90170691747876) (lf 8523735147) (lf 8523735147))) (node (node (lf 114908697059469) (lf 8264952072126085890064) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225610018867) (lf 9372080988917983051816) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510223377) (lf 765699906710355976) (lf 6510223377) (lf 6510223377)) (node (lf 16980484317) (lf 7674611236765148987428) (lf 16980484317) (lf 16980484317))) (node (node (lf 2080563207) (lf 7600833261072361553944) (lf 2080563207) (lf 2080563207)) (node (lf 549473243359494170) (lf 8265042165009354391606) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 2056413) (lf 103364831576076) (lf 2056413) (lf 2056413)) (node (lf 3228003) (lf 103365502468138) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 954870333990141982) (lf 13356032135) (lf 13356032135)) (node (lf 1351843) (lf 927840484519739420) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 116007872921612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1062927584633618446) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136196747268) (lf 1144037459110920227) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 14161412200) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 882798996190953514) (lf 7449944145) (lf 7449944145))) (node (node (lf 114910844690577) (lf 7822320286348798918672) (lf 114910844690577) (lf 114910844690577)) (node (lf 8929061900174174208146) (lf 7600959372857044434988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 696403) (lf 792724803009429512) (lf 696403) (lf 696403)) (node (lf 17114833121) (lf 103365099716644) (lf 17114833121) (lf 17114833121))) (node (node (lf 48380189523976) (lf 9297978751853001097240) (lf 48380189523976) (lf 48380189523976)) (node (lf 9224227824150620029082) (lf 9372080996614564446262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 792727002301153292) (lf 6510321693) (lf 6510321693)) (node (lf 878285499884830736) (lf 12617908340) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1597573) (lf 927848735823216664) (lf 103366039240754) (lf 1597573)) (node (lf 3959644171) (lf 9298086838244058185752) (lf 3959644171) (lf 3959644171)) (node (lf 4228309023) (lf 7822338331533634011208) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 1071960074803331084) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 918834390481076278) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691323431) (lf 918844280247222300) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 122607493185586) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 801737500627714068) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080497675) (lf 954842291477118992) (lf 2080497675) (lf 2080497675)) (node (lf 130303739076749) (lf 9371954882630858309662) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717255) (lf 14161510516) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523800691) (lf 104466222415934) (lf 8523800691) (lf 8523800691))) (node (node (lf 15944596496389) (lf 837753097467166744) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 9297978767246163886132) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 882808890184990728) (lf 680007) (lf 680007)) (node (lf 3326221) (lf 1071953479478394918) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 100066497314844) (lf 107764756938820) (lf 1409392645)) (node (lf 88521357615255) (lf 954849988058529820) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551866527) (lf 9371954907919625748556) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 87970460532750) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 1144016568389681187) (lf 1138699) (lf 1138699)) (node (lf 97318121824421) (lf 1135023662652096540) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 950357388916310052) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 8781505944386189901844) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927828394254614662) (lf 6346436645261274316816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449403407) (lf 8264961092519480180776) (lf 7449403407) (lf 7449403407)) (node (lf 44535523123217) (lf 630578721601978376) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114816747) (lf 1071971071261786192) (lf 17114816747) (lf 17114816747))) (node (node (lf 810731505810817156) (lf 8264852997332330070040) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282306713) (lf 8265096207105371308084) (lf 12282306713) (lf 12282306713)) (node (lf 6510288921) (lf 846754804666581004) (lf 6510288921) (lf 6510288921)) (node (lf 3309875) (lf 882802295396925482) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7231862348606289805445) (lf 138546786885660) (lf 1071971067906293840) (lf 7231862348606289805445)) (node (lf 123705863954577) (lf 837764092583575580) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 122608164077576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1071953477867782158) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 1144027568137027662) (lf 15944059559947) (lf 15944059559947)) (node (lf 102815948431499) (lf 8264916051025648255006) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323595) (lf 116009886089258) (lf 130306155323595) (lf 130306155323595)) (node (lf 909391) (lf 96768164626470) (lf 909391) (lf 909391))) (node (node (lf 97317584773263) (lf 7527091316375616405520) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816619602099) (lf 9371756731943835041836) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573321) (lf 855771899257929736) (lf 123709085573321) (lf 123709085573321)) (node (lf 1139548160517701820) (lf 855780697230000164) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671562903) (lf 9371720692151699734552) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 8265060179407863906358) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826971) (lf 1062937482385784844) (lf 1826971) (lf 1826971)) (node (lf 3309929) (lf 1071950177185366058) (lf 3309929) (lf 3309929)))) (node (node (node (lf 22541666164743) (lf 1008913529518686238) (lf 22541666164743) (lf 22541666164743)) (node (lf 1351717) (lf 1144013269854748700) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 122606285127700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387475110) (lf 765699907515662356) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 112711552835723) (lf 1144052856904466556) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 8264979101420431556638) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 14161412212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7382859856) (lf 93469226729514) (lf 7382859856) (lf 7382859856))) (node (node (lf 7674638256168252850316) (lf 7822338300747308433424) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 7600977387255553949740) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 8707610875103090622472) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7674701308757696561188) (lf 3162371) (lf 3162371))) (node (node (lf 88520954929289) (lf 7822257240352062128152) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916399665325) (lf 9371846811632964010042) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369933) (lf 765688909446594572) (lf 8389369933) (lf 8389369933)) (node (lf 734173610343907344) (lf 1071961176730878014) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1597575) (lf 1008889885857701912) (lf 855781793520402482) (lf 1597575)) (node (lf 12550627475) (lf 9371900836136794882072) (lf 12550627475) (lf 12550627475)) (node (lf 8523341855) (lf 8265096218100487585864) (lf 8523341855) (lf 8523341855)) (node (lf 436900847076180048) (lf 8707800028486463782924) (lf 436900847076180048) (lf 436900847076180048))) (node (node (lf 110511187370117) (lf 1008906378532012067) (lf 110511187370117) (lf 110511187370117)) (node (lf 100616656707719) (lf 1135017065582231580) (lf 100616656707719) (lf 100616656707719)) (node (lf 3837319128084159971336) (lf 116011631378500) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 8389501035) (lf 96766956208148) (lf 8389501035) (lf 8389501035))) (node (node (lf 81605370651179753903570950) (lf 6198817656675055681552) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 7379472340983537303592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 116011228364862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056315) (lf 129754989854828) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 954846689523630104) (lf 46732801155093) (lf 46732801155093)) (node (lf 531458844581576726) (lf 9297996781644673400884) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 974871) (lf 1071960074534895624) (lf 974871) (lf 974871)) (node (lf 3277077) (lf 882808892198256678) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 112155286593564) (lf 129754989428840) (lf 4630683653)) (node (lf 105014166282383) (lf 774711497837576220) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019321196298398) (lf 9371900865823608832078) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892547) (lf 846766899428884494) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 1008916274136809539) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824393) (lf 1144052852273938460) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980235) (lf 116009483534372) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 747687708834709540) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 6862963493724590800912) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318323159184) (lf 7600959370658021179432) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436448841) (lf 7010402333927667777544) (lf 5436448841) (lf 5436448841)) (node (lf 9372081034555501134010) (lf 129753110446188) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 954862087049461892) (lf 7822176175558769311768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482921) (lf 9371954894725486215220) (lf 1482921) (lf 1482921)) (node (lf 761883) (lf 720657313635139596) (lf 761883) (lf 761883)) (node (lf 3227973) (lf 96768432701482) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 139648916504604) (lf 9597689991) (lf 9597689991)) (node (lf 123156108132504) (lf 954857684640038940) (lf 123156108132504) (lf 123156108132504)) (node (lf 125907840344261) (lf 950350790235832332) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 936852086116188174) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 1008922877850550356) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578930204834) (lf 7822230222052832739358) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871693) (lf 116010423550002) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983758) (lf 936839992696242214) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316510998665) (lf 9371765723749927010320) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213615283) (lf 8264961094718503436332) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912724066449) (lf 87970057977864) (lf 114912724066449) (lf 114912724066449)) (node (lf 572024230268092478) (lf 1062946280089419812) (lf 572024230268092478) (lf 572024230268092478))) (node (node (lf 12282159251) (lf 7822230218754297856024) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8265069186607118663734) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056395) (lf 7231862344203410636812) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 1062947380406353970) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 1144001175226966046) (lf 40133852274697) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 927841584031383580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302181895) (lf 122607358869524) (lf 5302181895) (lf 5302181895)) (node (lf 7047028777) (lf 882793497827508244) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835717) (lf 7822104113566684741648) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 8265042151815214858270) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 950363986925699122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679219) (lf 107763951992900) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 8265069165716397735952) (lf 3422724115) (lf 3422724115)) (node (lf 63775231590420) (lf 9298086849239174463532) (lf 63775231590420) (lf 63775231590420)) (node (lf 3394597273064513765396) (lf 7674611221371986198536) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 3252619) (lf 8781587017975575740452) (lf 3252619) (lf 3252619))) (node (node (lf 10805780629) (lf 7527172385566955733016) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 9371864826031473524794) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305037) (lf 855780695619387404) (lf 15101305037) (lf 15101305037)) (node (lf 1008885487811190800) (lf 1071964475265761348) (lf 1008885487811190800) (lf 1008885487811190800)))))) (node (node (node (node (node (lf 90117) (lf 1144021517400522768) (lf 129754184122472) (lf 90117)) (node (lf 2080612379) (lf 7600977376260437671960) (lf 2080612379) (lf 2080612379)) (node (lf 138551150149804) (lf 8265096210403906191418) (lf 138551150149804) (lf 138551150149804)) (node (lf 1135030266232471756) (lf 1071953477733564428) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 79791760605869319544422404) (lf 1144008874291871788) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 900822184887795740) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 122606553661476) (lf 15503843527) (lf 15503843527)) (node (lf 7449960523) (lf 792723704303091732) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828891447050372) (lf 774698303697944592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 4058707078566841499662) (lf 122608701374532) (lf 4058707078566841499662) (lf 4058707078566841499662)) (node (lf 68727329300565) (lf 11812470900) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 9371954874934276915216) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 9298167914032467279916) (lf 103915996995749) (lf 103915996995749)) (node (lf 990909030104334484) (lf 96766150901768) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211529) (lf 846770199574429734) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 1143997876692082712) (lf 1062953978281427006) (lf 1597587)) (node (lf 50579481247764) (lf 774706000279355420) (lf 50579481247764) (lf 50579481247764)) (node (lf 69823216705567) (lf 7822347340931912024140) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304993) (lf 738678309348737038) (lf 15101304993) (lf 15101304993))) (node (node (lf 110512261243017) (lf 1144021519950659638) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035927981061849222) (lf 1135019264605519900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 129757338665068) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 7010564470111323176980) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124972175) (lf 7379409277394614468624) (lf 113810124972175) (lf 113810124972175)) (node (lf 2886000655) (lf 9371720700947792756776) (lf 2886000655) (lf 2886000655)) (node (lf 1712209) (lf 129756532998252) (lf 1712209) (lf 1712209)) (node (lf 8523833403) (lf 1062953976402378814) (lf 8523833403) (lf 8523833403))) (node (node (lf 83418980840614172431630340) (lf 6346391613663047041048) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292327) (lf 7822338320538517733428) (lf 12819292327) (lf 12819292327)) (node (lf 1826967) (lf 8707800026287440527368) (lf 1826967) (lf 1826967)) (node (lf 3227941) (lf 103365234032678) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 113262784528412) (lf 130854501122158) (lf 13221568645)) (node (lf 8191075032088930599054) (lf 918826688060915740) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 614467) (lf 9371954912317672259668) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 7674611224670521081870) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 1008918479804039244) (lf 10403045515) (lf 10403045515)) (node (lf 11879653513) (lf 8264898036627138740254) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 116010289283114) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 855774099891798052) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 9371720687753653223440) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 7674512142180183867400) (lf 6510223433) (lf 6510223433)) (node (lf 68727262249052) (lf 8781397866791225835556) (lf 68727262249052) (lf 68727262249052))) (node (node (lf 1677910023) (lf 6862963498122637312024) (lf 1677910023) (lf 1677910023)) (node (lf 34638576115755) (lf 9297996782744185028662) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 765699906978791436) (lf 1827037) (lf 1827037)) (node (lf 3342667) (lf 103365502369834) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 837768490630152220) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 950363984375562252) (lf 117111747289221) (lf 117111747289221)) (node (lf 129757741613220) (lf 936826794798612494) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81000833945388945089052676) (lf 1135030259721961507) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 7379517371482252951582) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 122608298623038) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144045712696983758) (lf 801734202898137130) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97317584773257) (lf 9297996761853464100880) (lf 97317584773257) (lf 97317584773257)) (node (lf 6863008549520194945170) (lf 7822257251347178405932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322190992) (lf 7674584199774221926408) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204578824383) (lf 7674647265562168016932) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1253401) (lf 7527091320773662916632) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 9371900852629469298742) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 747674510937079820) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 12617908328) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 878301993096364056) (lf 129754184188012) (lf 1138821)) (node (lf 2080595987) (lf 9371864807339775852568) (lf 2080595987) (lf 2080595987)) (node (lf 4228341791) (lf 9371954898024021098554) (lf 4228341791) (lf 4228341791)) (node (lf 778271) (lf 936852085981970444) (lf 778271) (lf 778271))) (node (node (lf 92918464454791) (lf 1144013269854871604) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 1008908577555300380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 11812470879) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 846767999343181844) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080514063) (lf 900799095143366672) (lf 2080514063) (lf 2080514063)) (node (lf 130304007577741) (lf 9298113863140357341214) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 14966816872) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724904574675183108148) (lf 97867273142322) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46730922074131) (lf 774702701744455704) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148056213) (lf 7600878312461798129716) (lf 12148056213) (lf 12148056213)) (node (lf 729159) (lf 7674647250169005228040) (lf 729159) (lf 729159)) (node (lf 3195149) (lf 936845490657034278) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 94568939094044) (lf 107764756840516) (lf 1409359877)) (node (lf 423372451913875478) (lf 900806791724777500) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 8523341855) (lf 9298113888429124780108) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 855771899660582926) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 1008908577555374138) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 1135020364117164060) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362699792520) (lf 950352990869733412) (lf 114362699792520) (lf 114362699792520)) (node (lf 110016824868412175078228012) (lf 103364025974804) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927820697673220230) (lf 8264852992934283558928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449436175) (lf 8264952085320225423400) (lf 7449436175) (lf 7449436175)) (node (lf 44535523155985) (lf 7010393326728413020168) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599019) (lf 1062957274937262148) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108257235077) (lf 7379409281792660979736) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405033) (lf 7822347327737772490804) (lf 12282405033) (lf 12282405033)) (node (lf 5973385289) (lf 1071931485487693832) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 8781713119864653971494) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 123156241842204) (lf 936853183882985534) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 1134999473395925020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 116010289004552) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 936845489046421518) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 1008919579315667022) (lf 13624500363) (lf 13624500363)) (node (lf 3959775243) (lf 7527046288075924013086) (lf 3959775243) (lf 3959775243)) (node (lf 3394561239868911419404) (lf 950363986388828202) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 909415) (lf 1062939682751217700) (lf 909415) (lf 909415))) (node (node (lf 88520417992841) (lf 9297969740255699828752) (lf 88520417992841) (lf 88520417992841)) (node (lf 63225878470707) (lf 6715425585324827770924) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858317001) (lf 96767761776648) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980484285) (lf 765702103586127908) (lf 16980484285) (lf 16980484285))) (node (node (lf 3691241495) (lf 7822194189957278826520) (lf 3691241495) (lf 3691241495)) (node (lf 549473243359428634) (lf 9298059833138968330294) (lf 549473243359428634) (lf 549473243359428634)) (node (lf 1810587) (lf 882793497290637324) (lf 1810587) (lf 1810587)) (node (lf 3309923) (lf 7674701312056231444522) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 1008893184392323102) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368227) (lf 954862082686615580) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 950352989393338382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 1071934784022577166) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098436) (lf 1144037461594194016) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59376648093708) (lf 9297978755151535980574) (lf 59376648093708) (lf 59376648093708)) (node (lf 130305886822541) (lf 14966718568) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 936842191719497770) (lf 7315726417) (lf 7315726417))) (node (node (lf 6493974569610265067656) (lf 8265042144118633463824) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8929061901273685835922) (lf 7822320301741961707564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 6567788562548890320904) (lf 1745107) (lf 1745107)) (node (lf 2089185) (lf 1062952877159186468) (lf 2089185) (lf 2089185))) (node (node (lf 48380189507592) (lf 9371765728147973521432) (lf 48380189507592) (lf 48380189507592)) (node (lf 9224227824150619963546) (lf 7822320309438543102010) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 846770197829599244) (lf 6241820749) (lf 6241820749)) (node (lf 79167186239504) (lf 936853187909517374) (lf 79167186239504) (lf 79167186239504))))) (node (node (node (node (lf 1138823) (lf 954870333587488792) (lf 1071960077353467954) (lf 1138823)) (node (lf 10671579283) (lf 9371873814539030609944) (lf 10671579283) (lf 10671579283)) (node (lf 8523341879) (lf 8265060189303468556360) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 103363489202188) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 918841538581725238) (lf 84122371432581) (lf 84122371432581)) (node (lf 3691307015) (lf 927851479636181020) (lf 3691307015) (lf 3691307015)) (node (lf 57729796874249) (lf 14161510560) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 103365905383444) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080497671) (lf 1008885487810871312) (lf 2080497671) (lf 2080497671)) (node (lf 130304812884109) (lf 9372080983420424912926) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 14966816884) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800679) (lf 107764757299268) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004497941) (lf 900803493189877784) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 9371765743541136310324) (lf 34638307680295) (lf 34638307680295)) (node (lf 778263) (lf 936852085713534984) (lf 778263) (lf 778263)) (node (lf 3162383) (lf 846774597621006374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 107214597963804) (lf 114361826607184) (lf 2483134469)) (node (lf 88521357615247) (lf 1008893184392282140) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 9372081008709192351820) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 6125057700878335901710) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 1144016568389754938) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 1144030862041055260) (lf 11342766245) (lf 11342766245)) (node (lf 99740291179273090748661770) (lf 116011094540324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 855765300845985812) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 7822176171160722800656) (lf 1187857) (lf 1187857)) (node (lf 60477300621326) (lf 9371765736944066543656) (lf 60477300621326) (lf 60477300621326)) (node (lf 6510223439) (lf 8781280757807751200776) (lf 6510223439) (lf 6510223439)) (node (lf 17114816699) (lf 114359947657296) (lf 17114816699) (lf 17114816699))) (node (node (lf 954846693886673028) (lf 9297870665461944008728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499305) (lf 9298113875234985246772) (lf 1499305) (lf 1499305)) (node (lf 5973286937) (lf 7010402336126691033100) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 936845490925469738) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 138549404860444) (lf 8781713142954398154832) (lf 1105927)) (node (lf 123705863905425) (lf 900814488306286620) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115941660810297348) (lf 1062965519663857672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 846774596010393614) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 1008922871206674467) (lf 42333143932939) (lf 42333143932939)) (node (lf 129205167038635) (lf 9297933719155262193694) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 1062965521945559082) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 801732003874881574) (lf 8523735119) (lf 8523735119))) (node (node (lf 114909770817679) (lf 7822239221555506102288) (lf 114909770817679) (lf 114909770817679)) (node (lf 100617462112403) (lf 7379517379178834346028) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858284177) (lf 936836692550746120) (lf 114912858284177) (lf 114912858284177)) (node (lf 2089087) (lf 882802294994272292) (lf 2089087) (lf 2089087))) (node (node (lf 10268893319) (lf 6862999526919656341528) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 9298077847537477845046) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728715) (lf 87970326413324) (lf 1728715) (lf 1728715)) (node (lf 3342697) (lf 8781713122063677227050) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40134925950983) (lf 1134996726899245086) (lf 40134925950983) (lf 40134925950983)) (node (lf 88253503491431971867082756) (lf 837769590141796380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 950349691261059092) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 96767761874964) (lf 7047274537) (lf 7047274537))) (node (node (lf 95117487743109) (lf 684626310076760080) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 9297996769550045495326) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 14966718580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7382827088) (lf 97868347342898) (lf 7382827088) (lf 7382827088))) (node (node (lf 7674638256168252850312) (lf 8265060158517142978576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 9298077842039919706156) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 8781397851398063046664) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 855774096939008036) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 8264979098121896673304) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 7822338323837052616762) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241755165) (lf 8781415867995595816972) (lf 6241755165) (lf 6241755165)) (node (lf 878288798419763216) (lf 104465416749118) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1204363) (lf 1008913529116033048) (lf 936846586813218866) (lf 1204363)) (node (lf 12550627467) (lf 9298167903037351002136) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 9371900862525073948744) (lf 4228341815) (lf 4228341815)) (node (lf 53332622934104) (lf 8781587004781436207116) (lf 53332622934104) (lf 53332622934104))) (node (node (lf 110512261111941) (lf 1008906378532118582) (lf 110512261111941) (lf 110512261111941)) (node (lf 819747502366670982) (lf 1144024264971190300) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 3837319128084159954952) (lf 116012436684880) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 7315742797) (lf 1062946279015677972) (lf 7315742797) (lf 7315742797))) (node (node (lf 87420906365067) (lf 6346391609265000529936) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 7527046293573482151976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 950373883738456132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523849851) (lf 130854501482606) (lf 8523849851) (lf 8523849851))) (node (node (lf 29139004465157) (lf 1008889885857382424) (lf 29139004465157) (lf 29139004465157)) (node (lf 531458844581478422) (lf 7527172400960118521908) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 4353854988144442130454) (lf 103363220766728) (lf 4353854988144442130454) (lf 4353854988144442130454)) (node (lf 3293461) (lf 936852087726800934) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 112161125400604) (lf 130854501073000) (lf 4630814725)) (node (lf 87421577519247) (lf 810740295393411100) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044446) (lf 9298167932724164952142) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892515) (lf 8781388847497343172622) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 1144024264971190307) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 6346436652957855711262) (lf 11342766217) (lf 11342766217)) (node (lf 13893197963) (lf 950352991003951142) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930598604) (lf 765702107344224292) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361882121) (lf 7379472327789397770256) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879678120) (lf 7822320299542938452008) (lf 11879678120) (lf 11879678120)) (node (lf 44535388905489) (lf 7674485120582419595272) (lf 44535388905489) (lf 44535388905489)) (node (lf 2072701) (lf 6272640672762163413028) (lf 2072701) (lf 2072701))) (node (node (lf 954862087250813060) (lf 8264898033328603856920) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482905) (lf 9372080995515052818484) (lf 1482905) (lf 1482905)) (node (lf 1007691) (lf 792714907673067532) (lf 1007691) (lf 1007691)) (node (lf 3260741) (lf 846774597889441834) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 139651063988252) (lf 10134560903) (lf 10134560903)) (node (lf 123156108132496) (lf 1008900880973791260) (lf 123156108132496) (lf 123156108132496)) (node (lf 112713432342661) (lf 950352989259120652) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 103363623321614) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 1135023667417153620) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053936882281627786) (lf 8264952079822667284510) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301381) (lf 122607493316658) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663206) (lf 91270203375654) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114908697043081) (lf 7379535378184181071888) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602810945683) (lf 9297978762848117375020) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085556881) (lf 6272631650169745866760) (lf 123709085556881) (lf 123709085556881)) (node (lf 572022031244836926) (lf 1071953479344177188) (lf 572022031244836926) (lf 572022031244836926))) (node (node (lf 10671546503) (lf 8264952076524132401176) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 9298086854736732602422) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 7674584201973245181964) (lf 1663131) (lf 1663131)) (node (lf 3178869) (lf 97868346982450) (lf 3178869) (lf 3178869)))) (node (node (node (lf 40134926016521) (lf 1144021518340046878) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413531813) (lf 954863182198259740) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912794631) (lf 116011094409236) (lf 6912794631) (lf 6912794631)) (node (lf 13282128667113555558440) (lf 936836693356052500) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774698310208405636) (lf 8264825971336519286800) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059277) (lf 9371846796239801221150) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1062965522482430002) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 114361021759568) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 8265096187314162008080) (lf 10134659219) (lf 10134659219)) (node (lf 63775231475732) (lf 9371873825534146887724) (lf 63775231475732) (lf 63775231475732)) (node (lf 4280059004650550607892) (lf 765686710423339016) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 3293443) (lf 936838890231824420) (lf 3293443) (lf 3293443))) (node (node (lf 10268876937) (lf 7822320290746845429784) (lf 10268876937) (lf 10268876937)) (node (lf 1135011022429913260) (lf 7822347331036307374138) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980386013) (lf 882802293383659532) (lf 16980386013) (lf 16980386013)) (node (lf 1008913528579162128) (lf 114361021300816) (lf 1008913528579162128) (lf 1008913528579162128)))))) (node (node (node (node (node (lf 90119) (lf 89620398440472) (lf 130853695766632) (lf 90119)) (node (lf 1946378259) (lf 7822338305145354944536) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 9298113878533520130106) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 96766419435532) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209030) (lf 927848737702264884) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125906229436549) (lf 918836583665713180) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165191) (lf 116009618112550) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 846766899831537684) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 810727101253779472) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 8265069173412979130398) (lf 130304007577765) (lf 130304007577765)) (node (lf 4058707078566841466894) (lf 116012436914256) (lf 4058707078566841466894) (lf 4058707078566841466894)) (node (lf 68727329300533) (lf 103366039699506) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7748434236364146507923) (lf 9372080975723843518480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 9371954890327439704108) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960574963860) (lf 1062946278210371592) (lf 120960574963860) (lf 120960574963860)) (node (lf 3293449) (lf 765703203097755686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 1144021517937393688) (lf 1071961177536184382) (lf 7158066364012550996100)) (node (lf 50579481247756) (lf 810734797835190300) (lf 50579481247756) (lf 50579481247756)) (node (lf 4228309023) (lf 8265069198701746569292) (lf 4228309023) (lf 4228309023)) (node (lf 15101206689) (lf 747685508603494414) (lf 15101206689) (lf 15101206689))) (node (node (lf 6198790635083801870468) (lf 954865386523361338) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 1144026463994478620) (lf 1384489) (lf 1384489)) (node (lf 114362699792580) (lf 130856044986478) (lf 114362699792580) (lf 114362699792580)) (node (lf 8389500973) (lf 7674647256766074994708) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124955787) (lf 7526983229984559317008) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449436199) (lf 6862999535715749363752) (lf 7449436199) (lf 7449436199)) (node (lf 44535523156041) (lf 720652915320127496) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255332411) (lf 1071961175657136190) (lf 8255332411) (lf 8255332411))) (node (node (lf 99516071190675) (lf 6641539518842936737816) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282290327) (lf 8265060178308352278580) (lf 12282290327) (lf 12282290327)) (node (lf 1630359) (lf 8781587002582412951560) (lf 1630359) (lf 1630359)) (node (lf 3260709) (lf 936839988938145830) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 116559171977244) (lf 936853183077679166) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 927833887449874460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 9372081013107238862932) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 765690008958222350) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 1135019269370642508) (lf 11476787339) (lf 11476787339)) (node (lf 792726454291169416) (lf 9371702681051725103134) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928820162573) (lf 950357389318963242) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 882795697656070180) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 88520417992845) (lf 6715425569931664982032) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284441139) (lf 9298167911833444024360) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750363153) (lf 738678308946083848) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980599021) (lf 792727003911766052) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691192343) (lf 7379472332187444281368) (lf 3691192343) (lf 3691192343)) (node (lf 279255615845777434) (lf 9371783759039157452854) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 1810643) (lf 96767761809420) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 1062952877561839658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 918841536971112478) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 900818886352863260) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 1004407179904008204) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 8707800029585975410702) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 1135030259721961539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 7527091324072197799966) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 116011631509572) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 103365502828586) (lf 7449976937) (lf 7449976937))) (node (node (lf 114909770817673) (lf 9371783738148436525072) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061901273753084066) (lf 8264979109117012951084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229322158224) (lf 8781388844198808289288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1148555359906676926) (lf 855787294299766820) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 13745371906056) (lf 7822239225953552613400) (lf 13745371906056) (lf 13745371906056)) (node (lf 7010609527555859234970) (lf 9298167919530025418806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 8707610877302113878028) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 129754989985900) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 900827138058944536) (lf 855787295239290930) (lf 1204357)) (node (lf 2080595979) (lf 7822347312344609701912) (lf 2080595979) (lf 2080595979)) (node (lf 8523341883) (lf 9372080998813587701818) (lf 8523341883) (lf 8523341883)) (node (lf 1843423) (lf 103363489103884) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499207) (lf 878304194132918326) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 1135009369000722460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 14966718624) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 792727002838024212) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 918813493921284112) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 9371900839435329765406) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 129756533588076) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434676543674628493180980) (lf 1062947379332612146) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465171) (lf 810731499300290584) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 7822239241346715402292) (lf 103915996881045) (lf 103915996881045)) (node (lf 974937) (lf 801715507442368520) (lf 974937) (lf 974937)) (node (lf 3244301) (lf 96768164167718) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 107213926793244) (lf 1062957276816310340) (lf 2483101701)) (node (lf 423372451913875470) (lf 918821190502694940) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 105015911309471) (lf 9371900864724097204300) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 882793497424855054) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 1008913531397734458) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 1144027563506122780) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362699776136) (lf 116010289233956) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104127639757) (lf 1062952876085444628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394321764490) (lf 9297870661063897497616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228177935) (lf 9297969753449839362088) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412361) (lf 7231754255613330292744) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980598971) (lf 114359947558992) (lf 16980598971) (lf 16980598971))) (node (node (lf 117110136316053) (lf 7526983234382605828120) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405017) (lf 8265069185507607035956) (lf 12282405017) (lf 12282405017)) (node (lf 5973385241) (lf 8781713103371979554824) (lf 5973385241) (lf 5973385241)) (node (lf 3162411) (lf 801737502104109098) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 123151745310748) (lf 1071961172301643838) (lf 13221666949)) (node (lf 88521357598865) (lf 1144006672784883740) (lf 88521357598865) (lf 88521357598865)) (node (lf 46734412161093) (lf 122607358771208) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 96766553554958) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 1135020368882270286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181131819) (lf 7600833264370896437278) (lf 7181131819) (lf 7181131819)) (node (lf 3984911095072614334476) (lf 950367284923760682) (lf 3984911095072614334476) (lf 3984911095072614334476)) (node (lf 8523735119) (lf 90170691846180) (lf 8523735119) (lf 8523735119))) (node (node (lf 97316511015049) (lf 9371756716550672252944) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031301390908245950482) (lf 7822230229749414133804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573325) (lf 801728703729385480) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980353213) (lf 801737501701455908) (lf 16980353213) (lf 16980353213))) (node (node (lf 3691175943) (lf 8264916047727113371672) (lf 3691175943) (lf 3691175943)) (node (lf 4501284809600976371738) (lf 9371846809433940754486) (lf 4501284809600976371738) (lf 4501284809600976371738)) (node (lf 1827019) (lf 936836692819181580) (lf 1827019) (lf 1827019)) (node (lf 3342691) (lf 8707800044979138199594) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 1400995) (lf 1008905279020367900) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 116011094360078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 8781713106670514438158) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 1144037459110920259) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 9371765731446508404766) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 129756533489772) (lf 130306960629901) (lf 130306960629901)) (node (lf 60480388137040) (lf 93469226631210) (lf 60480388137040) (lf 60480388137040))) (node (node (lf 7674566190327676371080) (lf 9371846788543219826704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1482805) (lf 9298059827641410191404) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 846767998537875464) (lf 1728707) (lf 1728707)) (node (lf 2072801) (lf 1071960076413943844) (lf 2072801) (lf 2072801))) (node (node (lf 84122774184073) (lf 7379535382582227583000) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 8265042167208377647162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 7231889365801174908940) (lf 8389369941) (lf 8389369941)) (node (lf 79169333723152) (lf 104465416650814) (lf 79169333723152) (lf 79169333723152))))) (node (node (node (node (lf 1204359) (lf 1008889885857439768) (lf 103366039339058) (lf 1204359)) (node (lf 10671579275) (lf 8265096191712208519192) (lf 10671579275) (lf 10671579275)) (node (lf 516127) (lf 9371864833728054919240) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 7674701295563557027852) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 927848737836482614) (lf 92918464454789) (lf 92918464454789)) (node (lf 6912663591) (lf 954873077803057180) (lf 6912663591) (lf 6912663591)) (node (lf 3246987285079943315464) (lf 14966816928) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 15772246187) (lf 855780696156258324) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 1134986279256293392) (lf 5301723143) (lf 5301723143)) (node (lf 6936768500368374268044) (lf 6715389554328785485864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 950373883335802942) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523800631) (lf 114361827065936) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190542357) (lf 918817891967795224) (lf 46731190542357) (lf 46731190542357)) (node (lf 279253416822489110) (lf 7600896326860307644468) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 974919) (lf 103363220668424) (lf 974919) (lf 974919)) (node (lf 3178773) (lf 801732000116785190) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 102265520603164) (lf 1062963873886077008) (lf 4630618117)) (node (lf 105014166282395) (lf 1134993975837704220) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015844192414) (lf 8265096221399022469198) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925351) (lf 6272631653468280750094) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 1144021520219095098) (lf 2885787659) (lf 2885787659)) (node (lf 92919941079177) (lf 1135030259721961500) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214411) (lf 122608164306980) (lf 13893214411) (lf 13893214411)) (node (lf 139104127590573) (lf 8781587009179482718228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 8264898028930557345808) (lf 9346855575561) (lf 9346855575561)) (node (lf 60477300588558) (lf 7527109343968265453608) (lf 60477300588558) (lf 60477300588558)) (node (lf 53331750412305) (lf 720654014831771656) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315707) (lf 129753110380648) (lf 16846315707) (lf 16846315707))) (node (node (lf 954862087250813074) (lf 9371657641756916432920) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499289) (lf 9371900851529957670964) (lf 1499289) (lf 1499289)) (node (lf 761931) (lf 639588119879991308) (lf 761931) (lf 761931)) (node (lf 3178821) (lf 96768432603178) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 138546787147804) (lf 1006706695) (lf 1006706695)) (node (lf 88521290481808) (lf 918828887084204060) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115943859833552900) (lf 950340894631034892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 855787292823371790) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 1008922875703066708) (lf 15944059559941) (lf 15944059559941)) (node (lf 129204227498123) (lf 9371720695450234617886) (lf 129204227498123) (lf 129204227498123)) (node (lf 130305886871749) (lf 1071972721200316458) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 103365234393126) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559503) (lf 8264961079325340647440) (lf 114910844559503) (lf 114910844559503)) (node (lf 133602945179827) (lf 7527091331768779194412) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573265) (lf 87970057879560) (lf 123709085573265) (lf 123709085573265)) (node (lf 572024230805094494) (lf 936845490522816548) (lf 572024230805094494) (lf 572024230805094494))) (node (node (lf 12282175639) (lf 7527082313574408159256) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 9371864823832450269238) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056403) (lf 792723703766220812) (lf 2056403) (lf 2056403)) (node (lf 3178861) (lf 103366039830578) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 1135014319085289502) (lf 13745036271621) (lf 13745036271621)) (node (lf 88255274378863047984037892) (lf 900819985864507420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 7047258185) (lf 801728704534691860) (lf 7047258185) (lf 7047258185))) (node (node (lf 112709673787525) (lf 5829855753602429288464) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460059301) (lf 9371783745845017919518) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 116011094655026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7248609360) (lf 12617908384) (lf 7248609360) (lf 7248609360))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 792727002032717832) (lf 64327403610133) (lf 64327403610133)) (node (lf 3195139) (lf 936838889426518052) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 9297996766251510611992) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021037) (lf 8265060181606887161914) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369885) (lf 801737500090843148) (lf 8389369885) (lf 8389369885)) (node (lf 878301992559493136) (lf 107763951534148) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335435) (lf 1135014318682636312) (lf 882809993186279486) (lf 1335435)) (node (lf 837756402512576650) (lf 9371954879332323426328) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 9298167929425630068808) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332622934096) (lf 1062926485121990668) (lf 53332622934096) (lf 53332622934096))) (node (node (lf 92919001391241) (lf 1008913531129298998) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981128999074) (lf 927853678659469340) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614661) (lf 122609506451536) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 1071953478270435348) (lf 7315742765) (lf 7315742765))) (node (node (lf 113809185431691) (lf 6641539514444890226704) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709974640019669132) (lf 7822194198753371848744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1062965523690389572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389615731) (lf 12617777268) (lf 8389615731) (lf 8389615731))) (node (node (lf 46731190509573) (lf 1134990677302804504) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819292339) (lf 7822320306140008218676) (lf 12819292339) (lf 12819292339)) (node (lf 1728711) (lf 7674701293364533772296) (lf 1728711) (lf 1728711)) (node (lf 3326229) (lf 103365233934374) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 112155286855708) (lf 12617416808) (lf 9463472261)) (node (lf 105014032031895) (lf 819747494782369820) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650796011678) (lf 9371954909019137376334) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990891) (lf 846767998940528654) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 1144024264971190339) (lf 10403029131) (lf 10403029131)) (node (lf 11879653541) (lf 7379454321087469649950) (lf 11879653541) (lf 11879653541)) (node (lf 8634004080183119200394) (lf 855775195041349670) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930598572) (lf 96768030408740) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43981606076428) (lf 7527046280379342618640) (lf 43981606076428) (lf 43981606076428)) (node (lf 11879678096) (lf 9371846801737359360040) (lf 11879678096) (lf 11879678096)) (node (lf 6510223437) (lf 639585920856735752) (lf 6510223437) (lf 6510223437)) (node (lf 68727664967788) (lf 792724804888477732) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 1237015) (lf 9371702677753190219800) (lf 1237015) (lf 1237015)) (node (lf 1384601) (lf 7527109351664846848054) (lf 1384601) (lf 1384601)) (node (lf 614427) (lf 846758103201513484) (lf 614427) (lf 614427)) (node (lf 3293509) (lf 855787294702420010) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 878300893987373086) (lf 11208302727) (lf 11208302727)) (node (lf 1008894837821472912) (lf 1135001672419213340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377215173) (lf 950357387305697292) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1062952875682791438) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932933) (lf 1144030862041055267) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913990596238000266) (lf 9297969747952281223198) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 14161510576) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 1062940782262845478) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 97317584773261) (lf 7600896307069098344464) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816619585683) (lf 9371765739143089799212) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085524113) (lf 792723703497785352) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816751) (lf 96768030048292) (lf 17114816751) (lf 17114816751))) (node (node (lf 12282224791) (lf 9297969744653746339864) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 9371873831031705026614) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 8707601870102859120652) (lf 2056347) (lf 2056347)) (node (lf 3277173) (lf 104466222547006) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40134926082057) (lf 1144006675268616232) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119098552453) (lf 1008906378532012060) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 122608164175892) (lf 13893181639) (lf 13893181639)) (node (lf 7449976939) (lf 1062937482922655764) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 9371630615761105649680) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884139) (lf 7600977379558972555294) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 116011228954686) (lf 61028331806735) (lf 61028331806735)) (node (lf 137455262646450) (lf 11812470888) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 10403094675) (lf 9298113855443775946768) (lf 10403094675) (lf 10403094675)) (node (lf 12685058227) (lf 8265096202707324796972) (lf 12685058227) (lf 12685058227)) (node (lf 4280059003001081724948) (lf 103365905285128) (lf 4280059003001081724948) (lf 4280059003001081724948)) (node (lf 3318163) (lf 1062939679261524004) (lf 3318163) (lf 3318163))) (node (node (lf 10805780617) (lf 8265042148516679974936) (lf 10805780617) (lf 10805780617)) (node (lf 138551150198964) (lf 8265069188806141919290) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832804045) (lf 936845488912203788) (lf 14832804045) (lf 14832804045)) (node (lf 1135014318145765392) (lf 1062963873080770640) (lf 1135014318145765392) (lf 1135014318145765392)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212584484888) (lf 11812110440) (lf 77978150488493595035746308)) (node (lf 1946378251) (lf 8265060162915189489688) (lf 1946378251) (lf 1946378251)) (node (lf 4228341815) (lf 9371900854828492554298) (lf 4228341815) (lf 4228341815)) (node (lf 778319) (lf 855787292689154060) (lf 778319) (lf 778319))) (node (node (lf 79791760605869320014209028) (lf 1008913530995081268) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 927843783054671900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777927) (lf 116009886548010) (lf 15503777927) (lf 15503777927)) (node (lf 16846266603) (lf 7010501419716539875348) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 819734300642738192) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 9371873817837565493278) (lf 103915728511117) (lf 103915728511117)) (node (lf 4058707078016750108686) (lf 122609506680912) (lf 4058707078016750108686) (lf 4058707078016750108686)) (node (lf 68727329169461) (lf 855781796473192498) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 711652306021744664) (lf 1220629) (lf 1220629)) (node (lf 12685058213) (lf 9372080991117006307372) (lf 12685058213) (lf 12685058213)) (node (lf 117112082825364) (lf 1071953477465128968) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326217) (lf 103365905530918) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 89620801110044) (lf 104466222055486) (lf 1089541)) (node (lf 50579481198604) (lf 819741997224149020) (lf 50579481198604) (lf 50579481198604)) (node (lf 8523341879) (lf 9371873843126332932172) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714698912) (lf 96767761825806) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7379382255801213173892) (lf 954870335869190202) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 954876376337989660) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 14161281140) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 855787293226024980) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955783) (lf 7600770206279531741200) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228210703) (lf 7527082322370501181480) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412365) (lf 792710509358055432) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114833147) (lf 104464343007294) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108257235091) (lf 6715326495137909162008) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 9298077846437966217268) (lf 105015642841255) (lf 105015642841255)) (node (lf 122059885166742) (lf 936823497069035528) (lf 122059885166742) (lf 122059885166742)) (node (lf 3309861) (lf 1062940778773151782) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 8707800055974254477374) (lf 11074117765)) (node (lf 8191210140627843104910) (lf 954855485616750620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 9372081019704308629600) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8781415869095107444750) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 6641602572536254922782) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 116011094589482) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 936838893184614436) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 7822230214356251344912) (lf 97316511015053) (lf 97316511015053)) (node (lf 30240126951443) (lf 9371954888128416448552) (lf 30240126951443) (lf 30240126951443)) (node (lf 5436416017) (lf 747685508200841224) (lf 5436416017) (lf 5436416017)) (node (lf 16980598973) (lf 846770199440212004) (lf 16980598973) (lf 16980598973))) (node (node (lf 2080563219) (lf 7527046284777389129752) (lf 2080563219) (lf 2080563219)) (node (lf 549473243359494186) (lf 7822320307239519846454) (lf 549473243359494186) (lf 549473243359494186)) (node (lf 1810635) (lf 801728703997820940) (lf 1810635) (lf 1810635)) (node (lf 3162467) (lf 1071960076816597034) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 927848736225869854) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 918833285130780700) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 1062965519932293132) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 8781587005880947834894) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098442) (lf 1135030264486920288) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 7822239229252087496734) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 116012436815952) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 855777398426681386) (lf 7449976913) (lf 7449976913))) (node (node (lf 114910844559497) (lf 7527172381168909221904) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 6272640657369000624136) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089213) (lf 936852087592583204) (lf 2089213) (lf 2089213))) (node (node (lf 48380189523988) (lf 8264961083723387158552) (lf 48380189523988) (lf 48380189523988)) (node (lf 9224227824150620029098) (lf 9371954895824997842998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 8781397853597086302220) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 130854501613678) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 918841536568459288) (lf 936852088532107314) (lf 1335429)) (node (lf 3959676955) (lf 8265069170114444247064) (lf 3959676955) (lf 3959676955)) (node (lf 516151) (lf 7600977402648716738632) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 1062952875548573708) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370119) (lf 900827140072210486) (lf 110511187370119) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 1144016568389681180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 116010423418930) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 846770198366470164) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 927820693310242832) (lf 5301739535) (lf 5301739535)) (node (lf 130304812884133) (lf 9298167906335885885470) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 129757338894444) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724936101521842143284) (lf 97867273240626) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46731190509587) (lf 819738698689249304) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 8264961099116549947444) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 729111) (lf 855787292420718600) (lf 729111) (lf 729111)) (node (lf 3293453) (lf 1062946280223637542) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 98966985670684) (lf 1071964476071067716) (lf 4630585349)) (node (lf 423372451913842702) (lf 927828389891653660) (lf 423372451913842702) (lf 423372451913842702)) (node (lf 140200551866551) (lf 9298167931624653324364) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 936836692953399310) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 1135014320964337722) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57177356419108) (lf 1008922871206674460) (lf 57177356419108) (lf 57177356419108)) (node (lf 1663051) (lf 122607359000612) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 103364026073108) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394321764486) (lf 9371657637358869921808) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449600039) (lf 9371756729744811786280) (lf 7449600039) (lf 7449600039)) (node (lf 5436465225) (lf 7674476113383164837896) (lf 5436465225) (lf 5436465225)) (node (lf 17114816755) (lf 1062963872007028816) (lf 17114816755) (lf 17114816755))) (node (node (lf 117110136283269) (lf 7822131139562495524888) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499317) (lf 9371873829932193398836) (lf 1499317) (lf 1499317)) (node (lf 6510288969) (lf 792711609138135052) (lf 6510288969) (lf 6510288969)) (node (lf 3162419) (lf 103365905563690) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 123158389325852) (lf 8781713133058793504830) (lf 13221798021)) (node (lf 123705863954585) (lf 819749693805658140) (lf 123705863954585) (lf 123705863954585)) (node (lf 55530505183301) (lf 116011094310920) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 1062946278613024782) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 1144027565989544014) (lf 1155085) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 7822194193255813709854) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082885) (lf 950373881993625642) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040495) (lf 765703206855852070) (lf 1040495) (lf 1040495))) (node (node (lf 114908697059465) (lf 6863008529720864587792) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031319405306755432466) (lf 8264952087519248678956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858316945) (lf 103364831543304) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127525053) (lf 103365905514532) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893331) (lf 9297933715856727310360) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559987) (lf 7822338321638029361206) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056415) (lf 87970326315020) (lf 2056415) (lf 2056415)) (node (lf 3211625) (lf 1062942977796407338) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13745036271623) (lf 1008893184392585246) (lf 13745036271623) (lf 13745036271623)) (node (lf 1466531) (lf 1135006070465789980) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 116009215361044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 738678309751390228) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 1144037463741677664) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511147) (lf 7822257243650597011486) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 130856045117550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7382859880) (lf 1062942981286101034) (lf 7382859880) (lf 7382859880))) (node (node (lf 7674638247921714299016) (lf 7600977371862391160848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 9371846803936382615596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 7674593206973476683784) (lf 1990867) (lf 1990867)) (node (lf 17047716064) (lf 103365099814948) (lf 17047716064) (lf 17047716064))) (node (node (lf 10268893333) (lf 7527109335172172431384) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9298059835337991585850) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 7674611223571009454092) (lf 6241820701) (lf 6241820701)) (node (lf 107212047613968) (lf 1062953977476120638) (lf 107212047613968) (lf 107212047613968))))) (node (node (node (node (lf 1335431) (lf 1008895936929988632) (lf 7674701316454277955634) (lf 1335431)) (node (lf 12550660251) (lf 9298113859841822457880) (lf 12550660251) (lf 12550660251)) (node (lf 1040447) (lf 8265069196502723313736) (lf 1040447) (lf 1040447)) (node (lf 436900847076180048) (lf 936825695286984716) (lf 436900847076180048) (lf 436900847076180048))) (node (node (lf 110510650499205) (lf 954870335600754742) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 1008916274136809500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 3837283095438648967176) (lf 122608298491966) (lf 3837283095438648967176) (lf 3837283095438648967176)) (node (lf 1941613) (lf 936845489449074708) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 1143993478645252112) (lf 5301854223) (lf 5301854223)) (node (lf 8707709976289488486564) (lf 6862963506918730334248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1071979319612260414) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798647) (lf 12617777256) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074117) (lf 927825091356753944) (lf 46730922074117) (lf 46730922074117)) (node (lf 531458844581576742) (lf 8264979113515059462196) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 581655) (lf 1062952875280138248) (lf 581655) (lf 581655)) (node (lf 3227925) (lf 855787294433984550) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 109964249595932) (lf 1071971073140834384) (lf 2483200005)) (node (lf 88521357582479) (lf 1144001175226662940) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796044470) (lf 9298113889528636407886) (lf 139650796044470) (lf 139650796044470)) (node (lf 1990887) (lf 792723703900438542) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 1008916274136809507) (lf 5033271307) (lf 5033271307)) (node (lf 11879653543) (lf 1144037459110920220) (lf 11879653543) (lf 11879653543)) (node (lf 15772262603) (lf 950363985986175012) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 936830094138802196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 6715389541134645952528) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390276241) (lf 9371783751342576058408) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465169) (lf 792711608869699592) (lf 5436465169) (lf 5436465169)) (node (lf 16846250171) (lf 1071986464424575084) (lf 16846250171) (lf 16846250171))) (node (node (lf 7822230218758660702340) (lf 6346436649659320827928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148088985) (lf 9298167918430513791028) (lf 12148088985) (lf 12148088985)) (node (lf 1007709) (lf 8781289767206029213708) (lf 1007709) (lf 1007709)) (node (lf 3195205) (lf 1062946280492073002) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 138551552344092) (lf 2617319431) (lf 2617319431)) (node (lf 1008894837821472912) (lf 927836086473162780) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747322053) (lf 116009215295500) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 882808890587643918) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 1008922871206674499) (lf 24740957921293) (lf 24740957921293)) (node (lf 837764100167843978) (lf 7600869293167915466782) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 116009886187562) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452495) (lf 855775199403425830) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417976457) (lf 9297978747454954586128) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816485367955) (lf 7600878308063751618604) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556937) (lf 1071944681372106760) (lf 123709085556937) (lf 123709085556937)) (node (lf 572024230804963390) (lf 96768029949988) (lf 572024230804963390) (lf 572024230804963390))) (node (node (lf 10671546515) (lf 7600869289869380583448) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 7822347328837284118582) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728667) (lf 846766899294666764) (lf 1728667) (lf 1728667)) (node (lf 3244397) (lf 855781797546934322) (lf 3244397) (lf 3244397)))) (node (node (node (lf 22541666230281) (lf 1144001175226703902) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 918834384642424860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 116010289102868) (lf 6912860231) (lf 6912860231)) (node (lf 7047258153) (lf 103364831641620) (lf 7047258153) (lf 7047258153))) (node (node (lf 112711552868493) (lf 7526956208386795044880) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 7600959365160463040542) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 122608164421682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 104465417109566) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 7822347307946563190800) (lf 1204243) (lf 1204243)) (node (lf 29140413874196) (lf 8265069181109560524844) (lf 29140413874196) (lf 29140413874196)) (node (lf 64327135043605) (lf 846770197561163784) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227907) (lf 8707800041680603316260) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 9371783742546483036184) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100905971885) (lf 9298077849736501100602) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305045) (lf 103365905317900) (lf 15101305045) (lf 15101305045)) (node (lf 1008885487810928656) (lf 1062957276011003972) (lf 1008885487810928656) (lf 1008885487810928656))))) (node (node (node (node (lf 1597579) (lf 1143997876691820568) (lf 936853188714823742) (lf 1597579)) (node (lf 15944663597068) (lf 9372080980121890029592) (lf 15944663597068) (lf 15944663597068)) (node (lf 4228341791) (lf 9371954905720602493000) (lf 4228341791) (lf 4228341791)) (node (lf 53332622901328) (lf 1071933684510949388) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 110511187435657) (lf 1135014320695902262) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035920284480454790) (lf 954875276826345500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 14161281128) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 96766956306452) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365063) (lf 6715326490739862650896) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 8264916056523206393896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 1062965524495695952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389615723) (lf 936853186835775550) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801187861) (lf 1143997876691763224) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388647) (lf 8265042163909842763828) (lf 12282388647) (lf 12282388647)) (node (lf 1728663) (lf 7674728314962298044424) (lf 1728663) (lf 1728663)) (node (lf 3178789) (lf 1062952877293404198) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 112163272884252) (lf 1071986466303623276) (lf 10000343173)) (node (lf 105014032031887) (lf 837761893560287260) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196298398) (lf 9372081009808703979598) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925315) (lf 747675610448707598) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 1008918473160097827) (lf 11476770955) (lf 11476770955)) (node (lf 97318121808009) (lf 7527028273677414498334) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 1062965521677123622) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 801730904363253796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43981606076424) (lf 8264916043329066860560) (lf 43981606076424) (lf 43981606076424)) (node (lf 11879645328) (lf 8265060171711282511912) (lf 11879645328) (lf 11879645328)) (node (lf 53331750395921) (lf 8781289765007005958152) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727664967772) (lf 846768000416923684) (lf 68727664967772) (lf 68727664967772))) (node (node (lf 1677910035) (lf 6641602569237720039448) (lf 1677910035) (lf 1677910035)) (node (lf 100067639099544) (lf 7822257256844736544822) (lf 100067639099544) (lf 100067639099544)) (node (lf 1007643) (lf 738678309214519308) (lf 1007643) (lf 1007643)) (node (lf 3342661) (lf 882808892466692138) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 819744752982736926) (lf 13355786375) (lf 13355786375)) (node (lf 123156108083344) (lf 1144008871808172060) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111478853765) (lf 116011094343692) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1071960074937548814) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 1144030862041055299) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 9371756724247253647390) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724033677) (lf 14966816944) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663182) (lf 1071947981517602854) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 114909770817677) (lf 7822257235954015617040) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213631667) (lf 7379535393577343860780) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322191048) (lf 846766899026231304) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114816703) (lf 846774597486788644) (lf 17114816703) (lf 17114816703))) (node (node (lf 12282159239) (lf 9371756720948718764056) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610987) (lf 8265096208204882935862) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 792724803277864972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309941) (lf 107764757430340) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79790579942186610048679940) (lf 1008900880973979692) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 1135007169977434140) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 1062965520469164052) (lf 15503794375) (lf 15503794375)) (node (lf 7315742795) (lf 1071944682177413140) (lf 7315742795) (lf 7315742795))) (node (node (lf 7527046280383705464964) (lf 711647907975233552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 7822338308443889827870) (lf 130303739125901) (lf 130303739125901)) (node (lf 4058707078566841499718) (lf 122608298721342) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 68727329415253) (lf 129754184548460) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 9371900831738748370960) (lf 12013707411) (lf 12013707411)) (node (lf 12148170917) (lf 9298113870836938735660) (lf 12148170917) (lf 12148170917)) (node (lf 121510330671253) (lf 855780695350951944) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 1071946878650482724) (lf 3326211) (lf 3326211))) (node (node (lf 720660063086346376) (lf 9298059816646293913624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138551150198956) (lf 9298086856935755857978) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353237) (lf 96766419337228) (lf 16980353237) (lf 16980353237)) (node (lf 1143993478645309456) (lf 1071971072335528016) (lf 1143993478645309456) (lf 1143993478645309456)))))))
set_option maxRecDepth 524288 in
private def p36346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d47f18fe10dd61d0258ac931163e45345918b150eda2c844dbc71b224124c651c914d164624c48b389b6926317a48a68b23162e18240fc893120ba2c7458d511d845616e430d4b17a29a2c8c58b8abb0832182451c8b1984062c6489d89b696330ed48ad4b17a29a2c8c3098b19163e1db4590871b223a448458a81dd075e41942018b17081a3c4288ecb21147217d438d8609080a44743ac874107fe1b9478b4b199472453459186090bd22c628b4c6cf0eb5459e30491658bd2445a8b1c50f0db94586398872f0c89457e00d8102a2bb15bc39786fc8b0f15ac2c3515ba0d22c528acc32b1fcd2c768a88b1ca2af184439984310ec94556091851aa2a315ac8a8515388e6169a8a8c5fd0b09453e2b58584a29b1d9c590876b163e179c3028b19a0ba187458e853d0a8615ac58d8b190bfa452e22b8580a293153c25a84f0a28f3c0477083251da145160e59110a28715ac2c0514182fe0d8a89fc209044544f6101913b838208aa89cc1c1222144de2f391358c0a152430e513383b602be24085a6815b02b400480aea263182c085822ea25f163c30d512d8e421cfa895c345201944a61a883e8a24f07741225125842a046c12151238b5a15ee2b4857aa21b178c88651218c121c542098756a21b0664886511f842e184c83283e903ae07741b3511d8c12101421687570e2a2c52498c24d1262187288dc6090e2a10a43ab5119885a077483251178b62186a88ac6cf0eb1444e23e84aaa223182c205820f0455443e06c86a31ba144362b485a90af5442e1a88402926314fc49851098e361cfa883c1d120c91b0630686c0a20b17fc2c25103842a091213ac03b04e944062fe84570b0543fe05f87d4a1b31a4436d466f84d619bc86c4d7984d6169c3378d78a1fb18f4320818306d143ee0228102a1f31ebc3cf50f7828e03ea87ac66d0db5041606485de820304040058104a1db1a2c16c50e98252439e03085a69b4717dc2c24d7980d20a7a6b7c0c505b511c62388d928d5701340dc44718d560e7c6b7839d1b3a11c41ea90ec8d5711c46c0826f1b260f541e786aa9a77177c82b84d702051aae6bc8d9d064e0c843558d3b00c635ba3dec7c50f79367e3d5879e8fbb040c3ebc4d909da177a3d1c47f09551bde1548d6e8d570c846b782b7053511c66c0826f050a358c13090e721d243d41b283630c5e190c37b800d02fe369c6a18659006e0dd413c87a30f4a1f8c3ec87d70fba364c1fc83fd05de0c2439d8d791b461c3434085730aee1aac2388d9ea1eb439c6c0839d073e36746b78d9307f20bbc87650f382fe43c602281b0a1df135c2ef50ed864235e2875c6690cf543a687382e107f2364a873c37d1b2513a627485dea1cb1a043554471897e11c2871c4810049438605a80e8a1bf11042bb8452a1bb09bc31a863d054600541b550db84de004c00d82a30c6e0daa86cc06905411f8633785a68f031e043f050d78d0a1af286ac21b043200923c5c7e70f15434e31e86da8ee31dc400350d184320fa23bac775000d433e32f86bca19b090409450cb8d26177a864c44509d611c2863c4410cae15dc22a50c584d2012c1c6828e8f2f1e5c3f1878ca187139c26a85de8f5f1f943d747df8bb213d23bec77d0fbd43062228470a17f01a42d350bd8f7642ee3ec87dca17309a4023830d050d42de031829ea16b0a6c14e80130c6a0b7a859c5170b4d1eae3f287aaa16309a4027866105191f3631487810f990a161428d80a15f111c03285170cd61222856c6bb21571a1c34485dea1531a1436d477980360b441b442858ef20a1227cc2b104d2429c145862b0c5a13e2853c00900160a7c31a82da9a5f1a2c16d47b9888a013c330846c8f5b1114027866108dd1e6e0d1877d8efa1e6a3c7c68b0d7d13e614f801305b513ce27c85c709e51de61808d928ee71f143c744018f1a1f8c3dc4285857a09a48528d9f21520a148538288850b012c6a180471a5e009c005844104d218b4323865f050a368c6d384c70aee11543da87b90ee61de43d687d705b635e41328681016a0b9c16786ab07821cec2008d92a1530af41348287214f0e1c6c950a584d2013c330828aa1471f8c3d150a18d2a032c16e47c98ef21f24314509f818a1f5634882da8d8b1eb43f287d48d8317dc313412f8d8218b4362412d825a004c097509d9ed20dd4755509b8196177a84cc0c70bbd425e062868b05bd1b8e34286e2a12b18342ae8626a1271834848c56b0b4d423e306854d096a146a28fc60f0a3d13067ac84c11ea9319634886dc98c7318c63285a6a11b421436c508b8e6e1cd43225089a0de092c843c21500494216347868d0bbd420e10a80cca1031a8c5f24ec59d8a0af477c507f9b7e0af46e2507d8c22169a2c9c5990b261d5a83dc60f08fa12d42a5851aa0f318342a8851f88fa147a83bc72d0ea141d639986fb06d11b8634882de8dbf1b8431a86dea0e708241e450718d2a177a1f3c3d901920b721f2c3e70bba0f92837c1d70426092a836c6ad0d661912835c54101b204f2834c60b04064182833c6af0d6a1912832c2170489418e203834507314186208905aa0bf1ba43739038a0bb18142d485e30c35416e0e5822aa0b318142a485b10c3d415e05e80c10bbd4156320862d00960a3a6ecc17f06cd358613082749a5b3584019802d1a5935866ec80291ac1) (ReplayFast.packedGroup 6 0x1476307851c8a33183c28c45218c1e14823b2c6110ec9358e1428d629b1711c46c5436984de0da21b5c26f06d50d9e137836686c709bc1b1436584de0d926ecc26f1bb1092630982488487184c12150658c264192122c6130489091e3098246a30310b48c050a184da428227cc2ed09f141be309906ea3db073c0ff51eb80860292125c613049547a623f85a6a3cf11f42a984aaa3cb00540db51e3896a13d28f0d1250049477e01e80a4a24f10cc89345818ad616028eec60f08fa169a8edc2911da944963099124a3b312bc06784f4a3af15dc67851d58c1a17e42ab8626a3a7080c11151d18bea44fa8b4c70722d1473e08d811f004947363518efea2d317d48b451cb83a244128e4c4b50bf2153427751c7849e44628e2c60d049e441a115c767045544ee1c483be96cb182c89d4b618bde46fa115cb6104561db45c2422b96c208ac88a876d16c9470e2fd9094a37b1cac394864496c7153c2774b618bd208ac8e18b61237244fc82e818723792d862f4860520ba18745b1853d0bfe452c5b051c38bd2181411591c32372185c5b751c38bd2181430b8b5ea383172c2ee8750a37f065489f51bd96362e028ddc5b303d146e62068723236616348c251b783a2093404f81fea36b0e241fc51b38bd2186e302861aa22b1c8c21087578c12445220ec7230c12107438a8756a30f163c8c351b18e4610748a651af81b237328d6c5710b4d4556309847d0aa645528d5c6d105223e428d4c0f5004915e62b48578a34f0364112422b8eda08aa8cfc19303cd45962f781952245418623a8498937f094c84a422b937e41848b289cd0382080c305822b08321d9c5c25177830e2c6a8b2d061137e182c8b2858f0b1a16c43b389d1083245da8b2c9bf0bd2182c30d5061937e080c3059165076a41845ac5197a31a16648c8d0a7230945964df83b522c945a60cf857aa2cb44bc834876716b944be2f482032253182c20c8b16a22f067c111505b86e6088a3bdc0070f8a1dea6bfc60b222d1f5613687d49ae707040f34d65843612e42ef4d2f830e088a214c60b0852416a5bbc09f02ea05cc05d81030092011425385a503fd26fe3b689be96a736ac6b282a91ae52d4639683f322512d2e01e80fa83d709b469741e583d6163c0f249c1884e463a4dfc9bf15a21d9c8cb8ad4937f35fc1f989c1169e1d9c5a88b4b22ce26fa5a5c3f30bd22d2c3b382170c260744883824b076a45a25a5c60512621014218842d16a244bc5a549c1926227045a989cd23221d9c5c291652302446412f812302a22ddc8cac4170da61b7c7f85165926227343b38b8516b2104c8b25191880a10c42168b8516b2459638a81c5231d2d4e4e08767170a2d4c8539121076a2d62853c5bf0b6e088a5a9c187033e2c6c5be49c18c0a17a44e0842d230244641da825f0246459430e905d1392149c29689cb138e429c4e249c192622d4c3b389c1234d2d4e2f482170c2607445a98767220e092c8b4c24d0c0a186c2c69191082e45a25a9c5e90c0a24c410b840508620f441e7861b0b1e16345a9918f16b92d4e2f486051262101430d85af0b1a163c30e8523230a1d6c2df86c70446465411c8b52a32b061c302861b0b1a1d6c2c781d10c26090c0ff919506723bcc1b98f02a32b048c0a691951dc20c941cd519191062d748c8919ea333163c2c6839aa29715ac8a551018ad644026bfc7671afd160622e8580a13f427c8ab4d7f9afe2b545c29199234f27448d2c5e92343181488b5199876a46628cfc9310672103c8d1519992622d740e882170bd2181444182910676464c30e824d0a92250a6bfcd7f15a2465e30485e90c3a417430b853d159e2b2456590a78ad617fc8a54d7fa32e4664396821707d60fa4137918106ba429c0628351223224c41da825f02a2052c16d862d0512105c6bf8f89054e3d42853c0c500c6429c85b8639004946668cb919916b2104c8cf5199926246844e0c9c1082646624e0c609138146863099107049a0ce48d051a385223e228d0c4171fb9465e202842d232e467a8b5c5ad22d5467e5ac919d8e2a466e3049168a32f10b410b91968b0b15ac2ff8584a32f10143048931232e46644e0d165138146662f48609225d465e2f484050c1224c48cb91990472186c30e858f0b1a16bc291875b0d8e2d4e8c791950a3e2d4a8ccc3391de9465e0e885e90c2618241268243024644bc8cac60916ae1b4c3ad858d0c3544be38a8291225e0e6a8c9c61304863b448c8c0630535463e148839aa31b182c115518b8ad616128c4c60b021608b258ec5f51639427e399842f042e427c8c051878c1208aa8c2c6090ead460e0d781a90049460630981dd042e092a8bfc209163945f62ff8750a2f712d42ef51798bb613da8bbc22b0b7e1d5a8bac5c90b960fa288cc6132231449e2e585c3224d45ce0498089004945c601e80fea2df16fc88d516d80f207a28b5c19503cd456e06c8dd0a13f427c1f5514d868a41ca882c613086241922c2c1ad0b09368e304842b2229185e2d785430c2d2c8e091907a964315bc2ef4b1fa0ae009258ec19304452c6e2b591049633080c58a4b17a25e08aa58ac4190c121b3c11585990eb52aee2b58da2947317e42ad8626926345345918609147224c455d8419163124c651c8b17229a2c8c4988b1f04a22c541d786250eda2c8420183410e36)) (q (ReplayFast.packedGroup 6 0x4c9602480bb01f94c8e05f80fca643012c0278582a63f18e431f86dca63b18b436e531b854619b43b253198bce186298bc5bb09fd4c562fb9311a2864c448a75313a29e450c0bf9311809a06c2987c7e105454c36837930b04961f2c2ed84850a354c2e2d281db0a3612ec01253098bb6092a983c68909794c1602280490b05473e97991cea4b70fac92d83e4a39f473c843d2f30492091c0ed9086a60702540458024a57f011c95f5301817604aa97fc62f06c94bf63e187a8a5f7176427752f9842e091a97bc4850242146a97acf051cee0dbc76052f38426075c1225293a5261142909c21324254bc62f4917ea5df084c2ef52ed8a1e158a975c03d01f94ba629392e78962140a912c1db24494b9629c84b108ea47f26dcc0d91b714b8e3688c38a5c3157425552df814212aa96ec6a325b71c843a051238332448a96cc4bd0bbd4b5e3838eb2a5ab1cc43b252d385ae4b2a968d0a30f194b3e3548740a59b0c5484b831ea5973d3c7d782e31bed4b261728fe4a58f05ec0f051e580124792962c41b085610862108ae08837109420d842715e94b0e02690c0a58316dc30d4d139a263c7295fc65f06220a3a21fc6130c2210fa95ec1c503cd4aee2268578a573002c16d51238bda448a689cf0506e23b0267bcd13196a0dc467b52b785fe07aa169c2d30c894ad610485f504494ace20892a1839618120ddc1cb254106d60dd800d0369448e3839122a56310ac5b252af8016029a3e6c04701f501be0628024800f1f340378006a55b1a643bd46838d061b2c3e052ab8a1e1592954c3b31261433e34590cea54f02fc16d51df80ba477a952c4490bbd44c62159130a547178c30c52a1884a44c294fc69501960b6a5a8c21716a14a76023828ea5371f043de8450a5330d4494bc73307d14a563518a5493974a544e585b116f94a562d685a913994a4e3df87a8a5231b5c36a8644a51f1974236528d842a04941214429840610a2945c6a3025e3c6292fc6cd0e36497c3048107080a0922944c20323194a1e24485a6a50b1c842e05283897213da940c0bb01f549fe3998764a4fb05a428e527b88fa146293cc4b10b8149de024846aa4eb176c27a527388ea481a642cc81190a0aa464f527182420092937c46f0cba13d2936c063054549ae92a8750a4d31cb41f987508cff19fc2e0526786be1bf23bfc77f000d499633090c0a4c73cb476c82a91d8d498623e8562a4bf1c6c36687550b2a141292ec4330489496e37d8dd8a4b31c1c2bd52578b2e07a292ac5d909ed494e312825ea4a3010c053524f88661d92926c015036102be03080aea49746f42ef524989ca03fa265c043007a13ca110c5f3044216f42655247808a03ea1aac3550df949162dd8754a48716fc8c252418136117c253516fa2de10a291fc3e30bbd48f610b824a86a7006c0d841d983b20d4a91dc0c50fa948e634b86f0a46f1b4c3ad5235a10a145425e523388fa146a918c1350a0148be25c84f0a45b11d4280522b808611aa914c4b70bbd27060ef89c0a44f02848f3522583ae0092911c71b23094886124921f8486085c21b521da14e1cfa90dc6a30de148662d8861e9cf3113473c435386a6061290bc4b50a3148562de8500a427075c0c252118cda0a8a907d0850db91dee3bd87c0a41b17d4896520b8d461bb23cac7710f2948260278661051d481e25884fe835f450c8a781af08d9481626485bb0e81480e026846ca3f747ec0725201896a146a8ffc6cf084e1d6a268c4d10bbd47f636684fea3f71ddc3c6477581021dd43c151f988fa12928fbc05900be146a899c18722a143b68769132a27b17f48a15133815600fc0218586a23b00fc0218582a1db077c85ac05f0b4d42262309142962f061c2c349c183b200923f3c5290d4613223f2c6850d7d1f8e2f3873e8c0b181488e47d98c1644f23e9c605162d1f2e30990888f8f1c544e042758cb609d23e2c61322651ede13690b48ef309b48764759803a1de2116c60b0459187e302861e869b099c1a6434f84ce0d3a167c265059d1146220845088a7110422944558882115213cc26104f1140630385008afb15a42be461d8c0a1872117c60b045d182630487588eab18243aa45078c0e141a282c6070a0913fe30384fe8a07181c281427784c209da139c26104e51dde3f187768eeb1f9c3ba47b38fce1eda3d0c7e70f411dfe3d9877e8f871ecc3e947bf8f661efa259c7c509651e163e287848f331f643cc46298fca18a23b8c7e50ee11e4e3f287928c531f1c31447c18f9618a2259c7c109651dfe3e184b2800f1dfc00347778eee001a14bc66904c7098c14b46178c0a185a8fac1cb231918663028618a3e7006c1b4514b8bfa452a3adc6090eb547c62ff85809473183451c51038c26440a8a0c26f2281441e3099106a18f00e48634d6f84da35ba85bc26b216d43fe13690fea12f09b484b51ef8cda319283ac26f20e91b8613686e0851f09a4147428d84d20a32234c44508d111be222846e8dfb15bc37e43e784da0f9a0c2c57103090a261348288851709a4145428784d20a1a150c26b05410a8e13582a285af09b416b46278c1a189a14fc26b053d0a76135829c853709ac14d45838ad6160a25ec449097911ae222846a88db1114236451b8c1e146a244c44709110b7e13682de85b309b416c42dd84da0b7216dc26d05b5) (q (ReplayFast.packedGroup 6 0x42842ef546184d209b418a545f82fe0e041b3545d8cba1a2435d545b8cbe0a32a2cc53917d9515e34586baa8ab18d435d54538d160b7aa28c10d0a01513e02c80a4a89b0c2c097544b8c5e18f435d54498a823cba430c60b10c1511e32f828ea4e30474938544585a20faaa21c291137551062428520a87f183c23e9090a4c312a493084aca87b1974961543b88fa4f62a1cd3d9138150de9ad92d50d7550d6308873321360faaa19c08d095950c616483caa85f17948d0542d8b7e08b2a15d11d03fd211e36886f2883f104420f44218842211c57a5429841e4622973c6d125cd509e2a89112a84b105411754238832490c8c654219dfe18947fe541fa8323c62a0ec6a30e79506e77a86251fc150663129034a82f179430b541581da03cc01251ed834e47b2a09c4850abd50461ab8184a81f3d7480582e51f71502670285771b753ec67fb82e71f6106160e7818480d7074c03552859fbe3fa42bb8e92908f102ca0446a18a8214f42948978810f21144238024810b20cc4188024800302140008086889f14e4350844f09912186107928490bf217c430802490e721cc43a8024a467154c919540d8aa2189aa05c40d080e2a0295dc5550c4d17ae2f592baa813101c2068aeca80f17c496e54058be6469aa01c1c5233d48d62e392348fc71c1c3f15189882a46229edc68b27b54d76299935ca3ff1c548ff5299885e4a62a00c5e923a512ce22184b2a7ff18449f551df8572477a0f6c05b03d9049625d81249e7b02fc79e533580824cd29fec0c505ad49760ee925c96a310b45a8427584c209d29fdc2f30ef14fe631e86370dba1bec3b253f786b2457298bc6cd262e18229f6c19f27d94fd62ef9235818e48d23f3c4b10be21f9a9f9c2170c261cb430085dea7e3085c12153ef80f204fa9f6c5e323a54fae2b684470b4d4d36391934ca7d316c42d688d8a7cf17dc8a14f7f889218fc22386390aaa4f9a7a1c445089217e42ad84ee96a73dfc5a982ab055a3d0a9f3c6db0a314f9636d8520a7c70afc1454f7f9b563ea41538f7e9bd737ac7e0442388464f868c293df8b3246321eec3dd0bbd360e2228447013e129a6aecd5d1b063d5c1538f8ca7bb15b422381d583aa169a9edc2f30d7d39d60f085a69cdf39d41b88e6ea7b3047425d851aa7af17cc2d9844d0af306542bc521b8a82486a3a1c5f70b050f1e06b80d915950f161e385bf07891cf639e85b70e854f5635286f084af183430982569aff16dc6bf50c98092197486452c589ba1ee220dc6110c264b149ea841b083f107c5e253d58c22184c20d92c515d94eae1c283e899ff325467f93ab06754f4e137826d07d94ade05f92b6a7a3056419c51df82b2477a9e7c00f02054ce60239338a79b16a430d53cb808e0a2a9e4c15704b54f1e1dc833aa78b1d2c3b7537d82a204b21a7c6f9069d325e9be8c96a75300cc9d4537d8c1a184c9be53c380820a2a9e0c35108794efe04e8258a77b02049ddc7850f4d4e1631a86be992f32549dd8c9707e64e7264bd385192d4eee3088613273a0fcc21d53b9806602cc9d4d3a504f131366578c4d055a33aa9cfc6f902f20d329c8c05d054133fe9cf8cdf0ba2173c9d4939105e60fac9c28cfea76f19b414e53b580c60a6a9d9c05d053d4ec602a808080ff04d402a807e84e7428c13953af8266095a9d6c48b0abd4eae3068613076e09629d4c3af27414e9e8f782c48e13196437c8708884310642098420a74b4b4407053a38c1a184c12d53a18c22184c21e539f87ee4e76308860d0edd4e6e31682dea7330ae402e93978cda0a7a9cac417082a102457a539380ae098a9c8c5cf0c2218342e187510edd4e3e099812ca71b0164098538b826603f29c4c25919294e1e1d1843ca70b105420486110c264e0e20b8af4a58b184430992c4a7031ac4322537f818a1b829bec3bb04b14dee30e861f0b6a162c28053798a92187a951c5a925454dde30786110dbd4dd633690b684e700cc13953738c1e184c96bc0c500c604c21cbc19f25ad0e561cb8599072907b60f692c6a6e300d4228840101c54dbe0168d60a6db01a4031851aa6d71a2c1798d6ea2c71a143369162a6d300cc6b0536789461ee29b2c7bf0f0d4d8e1298a38a6c31b4c304535f8da214cc2814c0f8a7a303a9aec5290a5e304a607c5330a86303a9adc6850d754d662ff9142824b0494841524b8c02492a9abc5af0a5a18629aac17d018600929a9c5af0c3d4d462d7852d0c3d4d3e031931aa5330fc494c534d8a661b343aa934b8b1a18629a4c093035607fa9a3cdf71e9e0ba47f2534585b20b7c05f831e9f2b1a2c32f82f90d7d3cf617b80470205363616f83149ad317fc30090c09abb357415682a91ad1357679e8d5c9aab355476d82a71d9135ae6c682ad055235aa6c6cf95054e3632785c03f01553b4e75f8ed305523c2a7a3c1fb036937ae7b382e31c15375e9a28f471bd60b946eb4f4785ce3d1a9a2ce0f1ed60b8c7e25343828e058428d53418016006c0d9533f801200540d9533d85523d3a99dc0412673197c1454f4785d23d1a99bc047050d491e82b92469e7b0aac79e5335857e0a1a999cfad1fb20b947a65331803606e2997d057260a03ea996c1230db94cae32f8288a4db01140dc42278cda49b210fc21f0b72089a993c5a503ae076c993851aa653049c993c1250049) (ReplayFast.packedGroup 6 0xc041c382888f031e0438550158cde0a8403385a69edf487c21e4f5f81f602f41214eaf8026002c0544ea19d423a147b783731ebd3a8680a8ea106e23aba80ac37506de4052acec013001602920d1c17903450d3637c834cab3719641ba803704ed561601795850101566682486251e49565e0ee87650bba092aacac4190fb1564e08b81cb045d45b62d9916cab23016498052358426090a917c555246944060e9824d023e090a872c09f0bfa115c880855900a2129c0d390e301de48ba3bec2e521c91c360bc85770df2068c3be870c8f33068c3cc8454a4c349842b3558f88fe12a2ac6c015003604aaac5c17d043956263669244ab0f178c2f285e9153d56169dd8274ab070c5c3a890770e560b7aac0c5f30bea30baabfd46700d555f6326849100024d969b28450aaf7516c18d8286aaf32e3c1488b2aaaef15c42b581b8a85706aca1555758ec23c02ab9c055005204d40405571858655be0fe80a4aadb031416f45358a6a4cba2cbc00b025512662c7859709314eae10b873322ae48ec1f5534f871a4eaa98dd31b269e076c125556b8d260b7264ecc9b193a177aab4c71b0832080c9f05567a3a255960c38abaaac7146428e8485025155863f092868f2b1a4c16c41a18f2a06828fcc54b23f148e683d8107247114fe2f2853f0c3949e630385e524f114ae258852b021e140aaafc17d0361466e20b919aaab7093c0e8921f2ab54fbe2a393eea48b14142818595248948d6091923504a2171c2e5851b0b4a090aaaec22f045a165c2de8506aab707441278248aab3003400583d505ea0b7431e8368aaaf00a432484c72aab1244228555385f2511aaa8d22706763bfaaa7c68b1add519686a917aa8bb083c205822ca30f083c8c3861e9f4b08bc116858f1f494cbe2f3861ca577018496344218a524b9a20fc41f084148d612892baa1bb176c91a50db89aa51722f5c5ab0bd51a5634a9464874f0e9c1ed90db21ba0b7a985c56b265d44a62f39128a263075c985468388861a0a88fd4e7223d10ae21591308847083c3918422aa9b106436693deaa1f1844a875047a092411c3729044a47304f40679238a85b19b486c5131a262042ca1649778c3a41744bb554b8a8a4d4aaa4c5330c39551e8c685bf0e7d4f7e304875b0b7e4f7aaa2c4190c0a164e9608592aa870c6ca2d8314a26310ac2c99130926724cc03c8b3aaa83112422284f6aa7f1c6c3a05537885654daa9ec5710ade0d9aa9dc6110e664a9427a84f10cba2c82a9cc767142d4c5e3ad8595262d509608b9424aa6f1c6c9b055358b624acaa99c4830a35510625a9440aa6301dc0f44d7f88561b3c6bf8608aa4b52aca9247c18dfe1c0c3e0552f8032007c22381290a354856086822f045a165c90a552d838208baa95c5b129551c96392877aa877154ca1d552982d213caa54c1c1295125de2998976975714cc5d5552789720332952c56d2549549682e861f0a9225f2a91c66b0db9548627b84f3096a1592a8fc45909e154762a7951b896a14723ddc6b90ea11e663cc87baaa3315c42b7836aaa2f1a943a0517b8c1e45eaa8ac7b30f9d544e13e831ea47312d42a5951109ea1b1c91c5511896a152c93d550f896a1b5c590c64521162c827d2c5b90c313dd66d08f75054e3e9258fc59f03a62c7aa86c4830b4d542e29784feaa13003c01081b0aa0f415c08155058cba4302a81c2e51dc9540602581b8a9ff1b3c78054fd85d23bfaa7dc5430c3d53e630080f70d721ec2a7bc04b050d50460d29410a9eb104420c8a80a9e7072c208822e80a306ac02854f19a5e453aa77c26f04d60ea2877c5ff0ad61cb41eb90ef2285107e20c841ea9db0fdc78854eb8ec23c7aa74c10720f5539e137826d07c952d62ac94b4a9cb4bdc86a54e3885e49fc1d491ef07dd53868f68024a31f072c212918ea9bf19748a154dd8a5e211aa6dc54f2401536631a86bca9af190435e54d5a16213daa69c6d10665534623184f0a1cf019487354cf80b20092a66c1c1039627a2a65c02d04ed53265588a99089a2a8aa08c2192821531e0b3833ea4df49bc278527789be49daa62c41123e9530e2ad86c0a98318a43ed54bf8be6037c11247978f2e03923cdc1790f351ec625a854f09e91e6e3cd87b0a97b035c11254bb80c604a2028c45f223a4c149908050a4e717d48d345258a4a49caa5cc415022e08b2a5bc5ed225952d607b8174a96317e4a5854b3821a08b2a58c54d0c4d52be2ae86c0a95b11849f354ab8bce186aa54c4152319529e28585a6a40b17c490254a5a15e169aa51c203231152862948aaaa93f074ca31549d988616145dc549b885e49faa4cc65d08d14b3e2f892cea92f166411754958d2a12f2a49c3a10b4d524635186a71281523e23e8551094d438e22390e2a8430cf4a10548d8f161e0aa45c55525ed522622593e6a90f15543605485a31a520e2df8740a7830fb49e083eaa9031ad43a8547f8aa6147aa3ec529022e4b9a2c8c4b10b821644903547b8816106460554798546120c3368520a8ef1f8415054558c5651529f2c639088e18fc22493e4a8eb02eca38547385e604baa38c059025126e64dc807b11f149960279264879b0e2c025828c84cf099413383cca8df4504689546d82fe0da2a35cd13165551a631986410d7d519e14d829d00ce1f82a32c0cb05bd518e2409090a143)))) (q (q (ReplayFast.packedGroup 6 0x1244b198d4e84c73b945ce8ee917363cd475d82e104c60af477042639de20e1c329848b050e42e41448009001a012c0208dc30c5618bc7388d49098e3bb42bb90df0f6a1eac3d782631de22c9c1558ecf05420e441cf939f1dc52c9e593914b1651437e01c90de973b3cd475d804f05c21984b20828e97373cd475d8ee1057a2e6a3cec7b30f392e6e7768f351d760b845cd804b050e0e347724b9bac76352479a8ebb05c2429477484910d2e39c4b2190c51b86131caab87b50f5658f4006838705123bc431785771736098e1b98ee306ce0e441cf8ecf00ae19a4155826297372e745cd85fd2641590e02382872c830e1c772479d805e124422995550ae612fc0dc801b21f51e063c0879cac7758ec770563f82864a02b1ec387050d58ee79a8ebb05c2010434b9335057e58cc1c390c4ac670564b19563985860ce2b1bc05b03ea0292b1ac01301f558ce75780faac6312fc2284f358d2e3cd41728ee105d2370c17086eb1dd658be0b0833c869f05e41a750f7817643dab16c7bf0f0e020a862d0c51b913cae2bb8f2a9e6b3bb41728f34aa07540c78c53e380824f8ab14c043251d588e17096232c4e58a417382e32c4a3b2ab15c02909865552b14d6232c4e0b8475d82e92c4a3bbab13cee505c63b02b12c74b025d588e36282e1057a0ce2b10ca9f01b623e2b0fc2e10679431678c82e71dc91d3e170812e8d8b309c36282e11dc23bd4862874f025d585e1d98366a18b37141718ebd1dea0b8432f90c51ce6585c1c39446ac2f3c0c990804f1df215dc47c80d701b62a7a613c2e102011df624580a68d8b0b8432a81011b89195677f82e71dc10cd65528335186219545ea840f0d89195619a8c31234a0ed450543358eda30cc19a911917f20ed4b0b8a0a866b48bc5ea840f066a309c21b86df0da23c9219ac40f0d8a30c49178c270da21df450595af020e195419a477d838a45ac6168abb295e061cae18c148d8b17a48d28a0b0c36466432ac3bd05222d02167c2cf0caa1b143be561d8a02309a24cc49922d9464e1489192ac37080c2f487d2ac33094488c561796c2559c61656159e5e3cb43728f30ac2716340f4407580c604aa003c075000d584692e85dd249d583e12f825b03a248f2b06d2250b4d582e107918cac1311d42988504ac0f1b4cb02c7230c11251e2dd8946a32f080c8cb52cf8bd21872758c4310e663ac4123523fa97e16fc96743e187c248fab01c193043e04ec0f2445581a21dc43da8454ac0300f4053801301f952b62fb856b295a564c8bd908f0cd6422aaffd183229d57f62ff85dea253080c89455fb842e07441268244abf3074412693f0abef18543b755f585923b92af9c417246d1a3e34784bcabe3163ca5555ef8bb6172c2ac845b01ea13c2af6c6010d7249aaaf5c4b520f611f42788143094d4c9626f9324abd3143c36f55e7870a4502aaac64d2aa9579610b873308620faaaf1cfc31f3a0c8c72d4f41abc63d041558f74abc709c41568f74abc312c42804d2d805e34b28bbd3b70ec92b463688334959f158c8a58564934741a44db95e113462b3c82e876d15a1268e20989b72bc241a438a91210b7e45dc56385850eda268c8d28ad0a2ef445c8c89177159d5786569906914b9410e00b801d0255410682090430dca40f2aefc4b902555776137826d07dd576e2b78368abb3074412155d78e0e44b2aeac0c70255574e6e281351a95574620a840f08122b82ae7cfed1fe21b947f755cd880203a20eac61103a9572e0e990b4ab93131c9b84f4585ce3d12a6cc62b29b1548e250805f0911532e32c94ca963f169c8429522839f073c58f55c787fe3bd2ae2c1872b8716cc95e455f8cba13742af928f08d257060268abaab7f56fc82fd05f20661b9481a55bfa06e40ec375903eab7b05740a38242a5933d3c9648faeab7708541215445804a4354a2251178bde445aadcc24d23954df611c937cab6f00ac32584910aee114ca8ad5150cf507ce0f985a69b3f00b49c98d9f1ac1487e15e921eab6b0c0499a559fab3e519aad9c3d506d156c632a82e926d156be0e8824f27e156b62fa953e8eab1b3490d4595a40e16543aa55a78bea545aaa2c53d0c39530601f81b8a8630a447cb497f841250c24bdc72128612446390907291f323e43b3897f125225ec48885e90c3616348cd48f991f255144bf497d8b1a186a4b4d4c10e1523e6494897b12fa25a447c5525882a4a224bec5b12a49251e2ca850692531db44be876b12fe251c4949569122148a69148644ab271534a8d4eb1a7ea1d924afc3ab2535251e3b5897f2b26257cad68953085a471c47c8911075e251c0da81930d9e105cad38eb0ab5b1dac4bf876d136e25f2ad5c71508264642ac9c76b222a25fa4bbc40f2b2525c62038721229925a64b483b512a525a64b4876712f925a648885f520d224a40e8876b12f60ef430e89770c2e14f44b48971067e4774a88840f2b5155164be8757882e1c6c3ab5243aa8a1f4c2c69242a7bf1b3c9ef55a98ec23382ad3c6c70eb618242c685b70e36186c4be876d12f5569620c93deab47080ca5c55a181e203e4012529b8eca4dd41d450bd88824a6a4dcc7610dbd1c3e32b870e926726e4499807d00ee25a24dcc9b913f51afe17086be8e1f15dc86f90bd0e1d3b361b783731d990f0e78883c31dc9567e1d28d78a43f) (q (ReplayFast.packedGroup 6 0x2b2c56491d502020ef411590c506820f1c10b95c695971db48ea8ac9159a15443a98acb16df437c5bc4acb8e3627145658b7103a209145aec6cd080a1822566d1d51592040431385c70bf6250c38d89c51596074412284050c121b1c366927b16e1250e4a08acd16e50ce649d8929159224ec19c85fb0ed2503486f8b7a867324ec49491d516de2dd419c891b128625048e583ff25150ce68ea8b6f16ea04045bb8a5f11062b5406c81d11b920ffc20191c7042e0edc5ae89310672464a5bbd1d5025e2ddc5af8a5d07fe34d62a086a3283d2dde06c8dd10d462b4c6e491cb07fd2dd65ba8acb23963bb25b7c76b076a297c8348b5c96d31dac52f4b678832271a5afca232396471c52f8b55a3fe293a564d1d50aba2ddc1de833a927b1a8ca9f4939927224f4a0389409393074421b8244938f1b34086955c9277294c3b68b6d12761dac5b7915b138b1a8cad6493b8eda2db4494936316ce04bc3518f190776100a494c929138a271c5b385f9139224ec5af8ac90ed62dbc313854d16aa2da25afc9291a6a2da43688b5e9a6b24a44e394b116cd2d7e49489c716ce457c4e4893b09f614dc92f8b5f067a043c2048d34a4bf17e43068217220a1ccc218859f03b6177caef8246a2bf24a44e489c722b72d9c2fc86270a9a437c5b449c99252271c51c8b66938f24a43b68b6d0d46271c4e48ac9245e2da484ac5290da21bc24e4c9290ed62dbc20c8929138a1f6452949c792521db45b686a3097e04bc49d8541284124a649489c70bf61da4a06909521be27224e3d1d5138e262c2f989cf0d461daca9f89d0a25714a408392e6a1bf1b7c19e86d11e012d560e0810d083208ba49bd3f524fd24a68ea8929281a189c84a852302021db4097912b21be1dac49b910f16e22dd44db956916aa2b2c0ee925e926f04bc49e94911286507c4db8403075e24da895c12f14aa29743519420a1bf04045b98a5d128242e606c833d1b8924a68ea85fb217224a431090df0bee2dfc0ca8b730b8e44ac8ad8b790a5239ec022915f0365456e23e93d92686040c0228e72a25717ec85c89290ed6475431090df16e604bc2fb85c5225614a45bc92272aa20cec2628dc4a2572dfc0ca8b73025e3cbc6e68e7b098e3ca4961804d0c5618b40d9961502f6477436c50df96e604044a08acd8a8246ba494d0b923aa17ec09785f70bc21884566810121be1a8c8ad8f2f1ba224a426185798b5a15e286fc5fb0ed62dd44db959516aa2b2c88c8eed867a571a566d0b90bf64754566876b16ea26dcaca8b55159648bc88c86df07fe2d5e3678f1a959b188485c91d50bf604bc3518f191e5e0ffc294876b23aa04bcaa88b7b159a26dc88c8b56959b3bb420c8acca17347542fd812f0b8e297452a86a30c4242e45118f2f0ed614a452f8a5724f61b1cad250b9a3aa17ec0978a5514ba1a8c3109449120648bc85c8a56a18b0d046e250b98a523cba83fc6df20a541c60cc8d729e6b10543ec4ef1838245b2776c9c90fb22b32774d0bf2ac13b8e2b892ee9d9f41c41f74dcf8bda373a764c60f0b4d3b1601795549d7701e40878e718a6204fa6e7c5ab0af5372e03e91ba9b873e1c72483231f5d35260e295309a8f07bc2d3421d803e008c10e92a49a77101c895452b8da614aa692c3cf06fa0d925cec23f0186558c0964b29809234ea3ccc2a50675098e0b08b2881ff03fc13182e71e6a0b843cc8ec11e263bd415e90a48f331e645ce8dcb20fe42925cec387253a42e43308ec48f333af43cc8dbe9653137c0804799867a051c71183231d720a8615b833a81ff098c1738f35054203fc7648efd070e0af485c8dce8ee3099405c80550ee11c362bb865302f21c34354879881ff0a8413182e71e6a0b8407f8491091a2ca41c38b9d21720a1c0208d24973b0af41608d4a96533af46df8d452c7205640b08d5281ff0a8413182e71e6a03fc5ce8ebd1b8a42e41b6838d1e062ca47394b9d81fe2e6e170833a964f0e1c85c479d9db20c8c71742b587464eda07fc26305ce3cd417080ff004e00bc15a8d470f3a36fc6a2815925020c8c711479d856a351c17382bf06462e72362c7c30cf50ad61738ebd1a960ad46a483231da103fe79a80ff0cd21b1415e8f3501fe19a415b8eb88d8b3af41598ed081ff0a94150865304c60b9c79a82e10d8a03fc75e8dc51a92011c5ce8f032b6e19ec73987cf071a1e7207fc6c517360a94329826305ce0b8459382b11b82389433d80470176051c3e780ff0f6658c2593cf350d8a098c17382e11b7e388c0a3833c8d8b0a94329826305ce3cd41708323164e1f3c3e887b30f0a114425f86c51a8e015404081331b860ac40808dbe9b8704046e046c5854a3cd475e8ed10d8a0ad409993b11a952c9e1528b269a8f370c6a382b11a89370e15c82bf1d7135261708ebd1b8a389c020963e97370a9413182e71e6a0b84191832506422e6c5ce86eb1a6a0afc6df8159067934d67138f011dee3becaba95e8973b0b846a28d4b1a4a34d402390f697372c9c3e787b30d4e5552593c6530cf50a8632982631e6a1a5c1708ec1218a3bd402382a1054a0afc1588d4f1e2e3b5401784910cd20c8c71480bb028e03fc25f95152aa90a8634b8f351d8243140238ef505c20a1c78b8b271cee3c741b682e105422ca601c86a50e1d2c9e17080470f5f0e2c14342a18916) (ReplayFast.packedGroup 6 0x224a3fec76d17061fd43fe876b136e200a442ceb5043a07548af8887110a2e0c3b689a3113e23162f8893c910b236410e8eb522be184c4569119113a213c46288851035236675a915f04a2093440d884f17062274462c1c522d626dc4654887889215b44628251049a22b4461881b2252162442793f327d22364473819524b226dc44383af11392316224856d118a22b4461911927e622744db88e6918b1db451c8b83118a26dc449515f9d6a457c8c388ef0a6a231a8c3ceb5043a461a8afceb5043a457c8c3cf2d0ed622b28afc4bf1d6a08740ea863f0c7218c400c88ef116a228c1c886d90eda0a8c29488f10d761b44351840f20a64b9c7d5904f0c420c8c77683df1fa5456eaf985270bca4d2a434c1d1003e00644344d418c2644649ee825e90d304ac9f8486390c620a44348079032a3502830c67920c1233630a8589279a2332894c44522793ad675a81d4a21714cc92250df8e36105c9b04eb58c2a1624aa44b7f888a11242ad85f909e124a63128eb491b703dc35e4593881a164a464c251298521ce219959690bb097c124481d8bca4d32406c445030e06542c388e08b13162442785f50bde232a2c4c5e716fd14d61288a38843b14d410e81d5041e52e229ac53510ba20342c448138e0e4422406c40d080e228c84f880c8b1314d442e81d51192206c2c487e904a228e43b6880f280e20722c4c8071022204c2f78209044a033c06c8929101e20942fc87672a82207434b92da843b14d4438876d0a6a006400f8011004621cc438881110d20f0431f86430b12501c10e876b0e7116262f695d68a6b07542c488db0a6a111486f887526b2417443450df83aa162446d85352216437c9ff81bd2221442e20581d50a66461a86fd05d11a114d62f385351b07102c10787d28a6b179c9ab861d0a6a218c2918d830fe5236e0ea88db218b179caa448db90ba1624404840b103a236c8c387671049162642e81d5218a427c2c48767103920365c1880a8b13427c2c491b3100d162640385a9102616bc40685890e42082493c914b101d431642e88c9104a2e0c20e880a96ff17a42f188cc91b714cc0ea48959b0620da42ec89503aa44e442e885b10cf1034b03485d90ce21745b088d10e4642e48b388ca91a31114470935911e1232e22288d0914723bc45181dd1a69219e42e84450022008c00f8019105221cc9ac8b6110d1217642e886711b620a2433c7210c2642e45bf8867088a17d486288cb162e225a862c9b72a5623ba85cc81117062384890889690bb1c840088023003e00645b0882910b62e0c8908084843b21744328871192e17e410e48db888a2d848e88b1710d12346473935911b1233622280110046007c00c808726b2215a44ac76b112a2d8482e884e912b22543b3876b11b623649f494aa912b11142c3876b030e11149ac91430bc2225447391a510ad232e0088023003e006489f8084912b54ac89f884e90cf54ac4274811888a4f9a0eac1d510221dac468481183aa204486248438e5a3bb2408c843136e55a444a8b8310cd075646688d103aa204446591671085233646688ca9e5b4c7c8ab48cd83aa20443b3952b1199075642181d5112a42e44338f2d08522342862c76d119907560ea88cb0c1a4f7285cc1d511961834442509f83a24ffa796c1d50ed6232a0eac1d510ce2326309888583a24faa0eac1d5112a41a442141d5908611142b6844703aa4f745c188d1192e219c442912927da23349ac88c89ddb184c10b92a49a6b18349f54b87aa063b025c1c61316ff07749f54b7b8baa173c2d34b798812302a5bbc04b071a0a1a5bac23928e12dce17693e296e345340cf90a68b2f06e4004859696df4bfc1464b6da7f20d9a5b3c2430bae519a5afc60122f52d6e0aa8f3096ab297c5aa9119222a2942569ca5514b2452c52945938b62164c0f34acd8486176c8aa4acb838a45b2564c413125129760c981e4939f12ac256845b21c524e63b68880878f460410b949b0e660f1a48dc00b051d2206440891b170522064408939139d250622f85869103246c5c188811281268e38a95f29103297448d8b830bd2246c5c1888120ba186c30e8b7f0b5e2db4872853d16e5250652e8941128717a489a493b835a454249cd1a514b9246e49c891b1282094c4e78a5d04a23cd4569491b94ba04cc48d94a315a524e649d8939128124ee19c8a3916e614e4097876b170e4b945bc922f0aaa2b4c7978f2d0dca569249cca5d026624e248dc93b049e246c4e7493b928224e619c876b0a8e24e449d854d16dd24ee4a08b73020242e248dc93b12362b4a49dc76b2b2a2e1a48dc93b03ca01b44a18251128201e45b6942716f2246c3b58929170d250e49d81e5067216cc95e8b5b00fa4aa249dc187032a2aec5bf49399282189c2fc8b7314ba04048d749298d9a14dc98b491b8ed6105c5c343c7a13e48ec88583ee867324ec4948339078e246c49c876d2ad247540808941128650345b38b789287475431089429273246c1e38229137e17ecab483b513462d6a48dc3c723aa295448d89bf0aba17ec52e812f0d463cbcaa8852914ad246e48191d514aa10642a089c714ae154419e8efa878f475456483c714aa240c5af891b0bf60ffc52e812f1a69246e564890323aa2954a068a570eda1d5452e43c79592475456583c71236085c3b68938878f))) (q (ReplayFast.packedGroup 6 0x367c0408391081e124c6658ccf0c4a05549218c6b066233523deccc304c2272c62d87bd19a20ba46698cc7025e28e42ad816302a2100c6678c4918d60db4249925f2ae51ef61308cc30e7624e43de8c5b10fe272e2e2816102ba189a43fc33d19851e662b5925884c3330c3cc82b7197633441308c4919ae19640168709252e09dc3d3878500ae0cf40998081092649da130c70904c2330c16189310f7a4f4462d47bd85d2334c3a58cc68f330cec661469d8ada15c4135805d004a175c2e991df014a053406643fb8ad615c41c494c084c3334434e8cd304c21bac66742618d3a334c661962f18b600cc1748cc319a21dbc38482610542335c32c85d70baa15bc2b585711262358416182b707720ef41d9879f198e312465d83fb13960d9c3d59393198a0fbc959837108622b1a34eccc319a20a8466b8659252604bc38484bf0d3a33343cc8ccf091a5454228479999860a8466b865910fe1ef43d387d12b3619ec63a848b09221e64624487fa18e3b142288c751892122c3ccc2c302ce07ec056469d8f3204ba130ccd104c204bc34e87998cba137435e8ccf0d0a1be63748cd48d3b330c3848cd70ad6333434e86f916861c1c2bb8b2b18ea0e2466346f9999a334466b8cc30ade15c42ce82c307720ecc62484a906ce12445cf837119891a766668cd10b3a2d141618c490952124460e4261998633441508cd719a61a7466386f90d3209843cc42a18cd20a8465d46f98ad61c0437c86ff198a0df45d8426199ae196413086290d4a21fa3ccccc319a2335c3cf879905520ab465d8c4927321b9466a4799ab3656c463a8c5b008b0e2402247098f32330a34eccd319a2331c66b888105d2316c9528bb706fa331437c88e50cb209841dc8709168a1f6c34e86730c514a961b68375008a31d294bc56b06da0dc41ba8cc518ea54f41d881b4a52715ac01d8033199a432462d528b8d0a1b7293cc155067d49de667926782d2321a92fc7830f42532c66b5259891612442498ccd24ee333a922c6e519a501160229576a4871d847b751af860e0cf28c9c03d0ada15c405d94cea30f17f427a516b9fca37dc1738faea2bf188c12d4ec98f72450a5cec239173a054412a843d07620cfa5cec1510472096c312862326fa3b245ce4d1b898e346a5cec1510ec22e749be875f0a261d840a882390c4a1464764c5d31d91443e3518b02a1bb18ac31686da898b131468e50cf817652ea85cc2830639422605191129827304c2a0853d12d5304e4b3854918253dfe101822c8a27183c2ce85130bbd3d0e06281289d933b2425d81289d9301840328ec887bf54842b34083a776020a1eec3df07b93cb6014813b01013c960bf81b29ddb3bec77c8efd1d7a3714261848d11193ad6a048dfa9b730c2419e4da3842e4a5a6abc41927bd350607e844523f1114e248845280eb02ec0a4850f00e934d620c92428e1f00e43874d2d88624eaa692c02f2af9223601d888c80ff00a403f486985ea21a25bac0c516e91c261b88708978f058cab84b7f85f2433a1a7c373069d2b261849624938b0e74692495380da34b249ec14328e90e0e1c19558925317a4ac048c38892230a478d3e501f923be7bf80fc91cf174c86e48e186224ce246dc0cb292923662fe908891971b54a8746078e66538a2c8c6070b21231e10d9434918754bc07e48b58b5e53ea1c6c38d009606c2457c43f054622b603390be9147083c2f387d2913f07449a491ce912f00f4940488f93be065453847358e6a499a446c65b252609d23d7c04b0f5d221e3b095e888bf117c22d860290d30e1c43448859f163d541548ffa90f7184c2ef859f048921d6136800b003e0314843486985120a1c316800b05b9219679784c71e51218e780885f9dfe1b9477e47938b0e180a3c4c7930f11210e1978f00904b42c48a1480d9e463c943738f1e90171dac5ef880b177e20944a995b9101920963b38be10ed644dc5ef480d882a2b9a405ca7b10134694404894312a520264f282090bd22024573840b0fa520262f491b30b5e2f1c89f8187236d1fd631f8631101914ae2ff884283ab583c97c40fd81fa202c29581d50fea21ec41486cd104a20243b6887490131fcc30680110046007c00c871b138a1824432841310be4f744048255102247540d980a710c5209631f86310eda21d42fa893d10ca20367a188db16fd202e0ea852b1a6a06f4a1247f58ed614ae07e8eb503aa213cad18870843b1c6c6d140fd9d6a08740ea84490ada184c44287f5115a1fec07e881b213e4f74477889d136e239c9f9852b118503f675a88850fea087445681e31a82097c44e80fd136e3cb447747fd81fe3bfa07ec84f03c61fec00884490ada008c00f88cb11ce15cc0ca93f30366230c07e8db88feb1ff412788111706221475a81d50c7e18e43b586d9101a1b3440587f508261c543ad480b8d9a00441278023036614dc494880b159220cc0ca8896901b2044451885b11c2209440688038b5a4af23fec8851d6a08743b687fd10061dac45a88a310d220940e288871dda1c6442d916b2171221e47880110c7e007c31885f910b603f435d910f118d200e3b68b83043a200c45789b71119200e3a987fd0eda2e0c0ea863f0c7221a436c88031592227a401c01100321d5440191d5014e1b346ab888710172b24405488780f22b2444748039592) (q (ReplayFast.packedGroup 6 0x367c4d7840b13e1367e0c98e76935327841d989a8999f19ac24449a99a361014393873307fa1cc44d48ccf20ea006c0068cc520de1dac12f82df02a20514abd95432596347e2048a50999f346c4f0840513863312666ca89081628c24e1c5d503ba270a4d4c4151352333468d8cc4999b1dac20285dd13c207741258d1b0e4e1ccc1fe872f0baa097c0a889c328da3a4a4e1c611199926a668d89e1080a1c9c39983fd0e5e1cc42ee85d50c22064c4d481dd04961dac12f956d02a20514667957b2a864b2c20489c293531ccc20489a89a370ed44f0c40913c1335e0e8824f0489334e66980150545334e0d8800905453346031930e93c3103c3998405082a2b843b58733065229cc66889e1234a2f02668c7330bba1c642e481d1048a093c5e087e3177e07e48a74cab8bea1724a7847638ebe3c42194c763065232ac399872707fa1cbc66883b3077a334c10194cd2319334620a840915e51d8e65587330e4e334466b87631e6a27d23b1ccd7077e32ac66882030e661c9c1fe87190baa1844205822d222241cc1e581bd0ec5335e6558cd104060ca4399872707fa1c642ea8611076a10d4ae894671f2e08b48fa8bc306460f2a3b1c343199a1d8c1d18cd586460cac7d04cd1865232ac399872707fa1cbc66883b519a72bcc1b28aeb086a34ea668c7270e662bcc4d9876b03262c3c665c5e9227d331e7c383311fcd33163b5825899870ed41b243298e661c9c1fe872f0e6217742ea8611198633140ee843304960ca430a956d198e097c0a2815119960eccabd8ccf801a0da4666d59f0751332e18a92cb1101331e1da8cc48653331c66284330bba07741258cc319561ccc39383fd0e5e1cc42ea8611081255b4604824f13ea064c66583a92b3e0adc7d783290eba3f9a665d46d1d1e0c841cf8e8a998f33142198cc319561ccc39383fd0e5e17246638ccb28da3a9c0c9819f229e285a665c7270e660ff4662843303ba175430883a92b3e0adc7ee4cc7886607742ea8611049e331c1d483b12b3d331e393873318121c641a19072998b1d7c399872f06ca330c655872707fa331469d8cc713d21dac8d28be4998f093c39387330e5e0d9469d8be50bd2093489a8956998b1ccc6618cab0e4e3314127824d1812250c4b14cc599561c9c39989f50ed646946044cc399561ccc39383fd0bba17246618cc5048a4bcc2d281d113ea064c73b81b5036244740268f171a9e3c4c254849117dd33162ee925d0e621ccc3b18f1b198a090c71481d106620efc77a82b71da93316ab68ee5064a3b5477a82b72769330e399872f0bba49741b28cab0e4e0ff46618f05068a33143af8244998b074497889e899871ccc39785dd24ba0d9439383fd1e0a0d143b58be499770cc41928e532ada3eea655c7330e4e0ff43978a8d19560d9453f8407068a40343b19013197628d47828407068a403411c8e5306560f1265dc7270e662a341a284070e32083c1e44cab8e4e1ccc1fe8cab146a1c9c3998a8d041e10242ec875d0ebe462481289150da23c447ee8aab02a249f2655c7270e662a3420483fd0bba17240ee843304961d743b59025156a1b445558123122a552c29f8549153248e45514c8786620c9472a956d1f7931d61568f3e98d715c4aed497d8e4610344be9184898b131468d8d1e98b708e40a9825a9893131c6804b6b8782425a59cc1fd01592cae251922a958f31fc69185771a3921fe99d887e939715ac2ce89ca898b130c26249cbaa0a526402184aa926708e40a58254926308e412c487f870e313a3dec76108791e6602082c12add1c261de90b0806f00dc66143fb8296513a150c56b0ae2540201bc03719560a8401b8cab19ae0fec15e80370f5e32aa1fdccd118ea00dc65582bd214a33342bb83fb189200ac2b5859d0b3e12442548b6b0e12078c0ff879918b6011c470828719a60db41bf870d19891e662b58b6b0ba617140678799182213c40b483408f33037c54a47098b3a0fec2548c49199a12442e9856b0b8a24cc643815d02d2316c66784f1098630421fdc03719560fec99a8387198d0fee01b8cab05430c0466342618086541201bccc30542098401b42a1806e330c161833f198509860b18c8680ff122c056403784c231240168cd1055a0fec3d38785006e04cc150848b09261e6403c8ccf18b601fc3848c6b19a61b942b2850f19a90a866618cd1006e04cc624802d055a0fec3d487c30c9e0cfc15b90eb197500de624802d055a0fec3d387850ee6330c130803705c20a8466787bd19aa21fc040805500ae31ac65d82b726e921fe624848b0f32316c43f84bf01ca02cc6358155255521fe24592670acd1ef6624802d19860ab41fd87a70f0a0a8466787bd0e1249123dec2a1199e020402a805718d632ec0aa86f9856e0cfa150c4930102015402b8c6b19760adc9ba86f884c3330c624802d006e098415282b707f6334465d87a700ae1e141508ccf09261bac7968cd30616316a384c56b0916124466684dd29310986130833e87f700dc1708d610cb2335a130c2610543189464342619892174c2ce85c5199e189c128815118d6146c1308cd125c2124c59c8117157900de384803684c331241568cd0806f09840168037189231d41fd8cc684c3330c19e87bd0266330c1308cd10542335c32c859f1262358416182b70f4e312465d878500ae) (ReplayFast.packedGroup 6 0x70420c860492bf0d44399895e8933469424c49fb8da6442a24cc9370c2a06fc4f88499142e418c88c89fb04bd418e4d7905b882a586a24cc6150e76126488c9181085a097c0a8812320b654e450c505b941a1d4c8ca449989321b3cad289ae985b03bc8d44c2ba0d22c2a614c5a52479308ea5e85bf2b4d001e34c8006940b137c18f4937926e28142d88bcf182352ac5584bcfa34a281649b81bf1332279450b85e920d226bc89a88f913f74cbc45a853313f62c8c5064937926e281453d8a9f15ff1d9c5594a9f8b621152502d1a5126f27948ff84998ece286222ad2c1224106fe0df8c2908aa2f3c57f8a9e88ab2a7c0df8c29234a0ed450241c388621ccc10b85a50b3a24dc91e41bf8ed6416c616414180f212648b681e50282125433a81bf0386064422a4aff8c2a2bfa5d1d1b30b1e16348314aff985217a46088ba315fe270a608cc29182230b48b383bb14093046614876718564f445f9c94311f12bfe9e88c2b15fe1d9c6164aff953e30a495a8aff08261c548d8916723222fcc50281872bf246dc0918c1126a2308a9e8d3d1136e30b29e8cc29256a2bfc9e88ba3153e4694502824d239625c45f953d198520eeca958a04a79f027c8f352b5a56a30a420a961b153d4ad695a876b18594ad63b693cf1855416e3ab876d18550d3610489110bea48348e892b520b60d3233ec1c108321c6c3808705230a4634ad2858d0e26082c106952d2a7e07a46b9867d00aa00ac3bd53cfaad22a7a9ddc077276346142cc9612a7571c6c9cfc4170c11126603c8498a72740e47b482e91c194e1618f831529be515a9bec8db07b9446e38d911a8b2b1b3438d8594a0c316cc03e9060a6eb1b3c3688c3ea6af2a045e68bd527ae2f8a9a6c24f03a207fa9a5c5f922f5144e032859d0bbe144caea533b9fe208e47285305a5ee12d499d4fdb83f6453a65cc56b260a541a658c3751fb531ce6398cb106e632e299dc0090026040a99cc72d07d94cc60c081e0a643171c2e580cc8a33111c224851901f94c7e5198117155143461ab90d0a62f1cb43ca42dd817e0b7295cd2b905154c3e00d85ff26214c060c98bb0a5ff00749e752ef8ad657f2970c015001206e296dc0ff1ddd4b6675e94fd1b893d7e01e88971ebd4aae16b93fd243b032412151f3a4124d622c1c5ff0b0536ee0cf81931431246e6dd82e71d350b6616c82d70c5a246a1c1d1f307060a3a7a2d21d25560ba47a252ab9baa0b946f447dd801a060c3ee52a980164cc2952c1f7252f00fc0d851f38c5a18bc8f982dca5270104143527d85ca3a6a93bc3532abe4b62939c5f90c4d49be1638332a1a718dc86952678e5a1eee30087baa4bf176c2e5830329a94536203914c9147102c451525988da161a2cbd58d0b2d495e2ed85cb01ea153c09184f1008605b25b1c4b516c5482e29e920aa48b429c3a0467f8e3e19fc3a052438e660fba90ecf591f6e0b8c7005203843e088c0f28029040e081403b807123f547d62fa84cd8a82036435184cd2809428616d929f05b2086c2ef43e787a20f9c85046558caa3712463c2d9118e0b6a8f0c6b309ed477e2fa921ca19b4f9c9018aba892b16cc92b84949b4710c46d150758ca600d42285073818a04aa7e6c65f060a4f8c26e84ab0f593eee32782ad1ac13e8629e899a9eef1b444cb4f3f85c632ca796c00921813c1631593849d17180427a4e53828e4c021adc35b0df935b607f8dd11dde0b8c7654d1b8ec21dba668c5fd22f533362fe91e299870184866486590ca3732643cfcd1c320b8c7bb44cd8b7a13325cac20924e52e2e98881b487870f0c7824ad7a502002498049d9801249324e9c0f709e9270e89a88f8935326a46b6435380160d4a3cdd10123c11cbe0878aaa86531c9c19487330e5e0ff4537879b12961dac5db89c315ba1c9c3998b9908162edc2f482090fa5270e393873317321d7c2048f11049a46944ee479b86521c9c3978a6f12861dac5db47318dce1d02397c9c30e5e1ccc194872707fa1e6c39884351e221ccc194872707fa1cbc3cd89c30ed61cc421a875d1fba40942ec825b02d2054480f851d1caa13f45ca8b8b228a2b5a398c7330f361d7439885dd0baa18440e8875f204a092c6438cd11f2d270e39983290ed6270c2e489d3131a276c2fa913f20ba061c8a789d893a71ccc194876b138654ac5368b61041232ac5d849c394c6274c8d28b968f3710242078b88869b05e4018879b06991cbe3b5875d0e660ca43978405076a1c9c1fe87310bba17642e483b3198649740ee824b1386097cab69075262605440a98145001a56fcaa1812f0d7a547c9374cc384b23c6c78b8ccd0816274c6618b96999b269456d8cc38b621ba430f49e19fc63f843b1c6e91fcd1cbe393873307fa1d7c788876b0ebe1d741da87270e660ff412c825f10e605447ee43298e4e1ccc1fe872f0e62175430883290ec627843ae875f0ed6409412c902719860ecc439956d2b3e3ef41928f9699870d941df900d06e23d9415e8fdc98eb1f8445749e18ebe1cbc39981f91d4e409c1b98cc3201926a663a8f9c8fc745cc0ff476386521c9c39983fd0ec50ca6393873307fa1cbc2e489e113520ca43f1946d0766209468947e3865217248a743298bba27844d4925d1a360ca4393873307fa1c640da8ccd0ed639dc3f1819f1b3f06644cd4ccd999a))))) (q (q (q (ReplayFast.packedGroup 6 0x176c4f98a1b289e1c845ca95a7140e273430184090a1e4f447888ef701f236e427a433d93ce0cf44f9820911f6205412f85ef0ad21d9c95a8a1b01a20364390912d229a1d0438186ff13b61a643bb8761072e322c78085c10da212cc3414777880e3bdc1cbc3b9067d0cf64f3825f08621d9c50d840f1e223bdc19e83f1072d166e0e187770ece166ca0447778b3646943bb47c9a26a247a3bbcf352841166e12f86110b3645940ee84332c224974124910325e6175ca2790b30c0704ac36e80630c7a0ea41d783688b371d9c12f86110ae61ccc21891572232419497c91a3020e166c30186cba2ae143c6a082170e66167c8bd84b508625774993845f23f1180e8d2949517924fbc4aa459b886241940ed92f325f2446410b90732bca490c9fc837d06cd15d6299895c83871dac0e1447b97de17ac5fb42cd8c7a1b720e1d1b3134a22744eb81c3059a1d9c50d42cd93ce27cc40c88150266283c0c78602839b048ca8e418f833a063c2038bfb0e4208242f78569256a44b42ba86ff0e060f2c16682cb01ca1e343bb87c900a6073414986650e2e11ec36582a30b3632f43b08cc0941f1c842f793ea8c0751c44f941c3934a227440b881b0c2217bc2b984310ece286c7538603140e070c92293dd0a4614a429c8a0f13fa048c98680970955468e10b9065048e167c9fa43978ae606d41cb89da9d4f22744eb89e7081e10c4399821726361d9c50d8ea7033e276c9a783b913760cec8d1534f87e23f747cb833728853a9e21885ef0ae6429c10f91df0e82569c06787070d2e27344ed83f11b463a9c7ee8f111e4a0134a94489d93ae22748b2d1a5292a2d845e0489da34a1d9c0ca85ad13ae52649f484310e66275c9a785a5292a22745ac8bd0913b52542d69169171e455c0ca85ef214e22743a04b598246536a44ec195043e17bc11182071132226c44e84310e66085caee81330d4a1a645ac83f12bca0b4463292250cca009c07287730f8245929a7c5ad22d2085c0ca923d20ca05140a89495171e429ca5e86970d4a2d641f8831f269e3a4aa5ec5ef0e814fa63b381950b5a275c9f49499a57a2f92a4ac1951005275e8d989d6a89319e437949d7a892275c4f99471033e0ebc4ed54718bde44fa4ebd44908661d9c0ee94ef0ae60ebc10b923d20ca455c1e39475020e05140918151023e046c0a986c7033e03f430389d713b60d741af8533004a4b9c7f086f113aa56cc34b9470a89315cc0ca9475234a5122a48c52f20c151d6219876703ba53bc30883af042e1ccc91e906522ae0f1c0da81450246054408f811b02a603f4303835d004a31dc9fa944f0dba319434294718632013c279544f8cd6169a9fac60327e951262d6876716c230248b483af172d50d6083812308422ff24d2c7670ed650d42f789a528924f344d85449a0b64f9683489e6934b50d49f289b3136216a48b483af13494f969f291b38b5246ca9f2d3e5143550d63b58f3528124694a10c1950b5a4af457454099e6a16b41d791a5161e45a456d53ed8a7a1bc29f5c6a30e814fa60ca85ef248b1a8c92253e5882a41a494489e70b1e0ebc8b489daa7bf1a8c37753dd8d4650742bb9204a7a34a340938024a6a32f7c5a88bb09ce301e4738533b85260a543bd5323838a07a2971cf111dee2b2479152cf8406089295ac20904494aae21881d4a4cf14dcacc520d8bea08243908407229a24441e5920d0e820d2c340869f0e161f6c3148717052a0e6a611c5f5184547663688537021e1bc4281813d0d2e4762404cbbf10122f7a8dbd4eb1e6146c628985a68283151c0a051a9abde43528cad323062d442e36792e29b071b7c60d8c3925c62fae2ae85291e612d3631d86410db92bbe29e932e95b317642ed83e8926f043c72c434d880e0d141e4422b869a0ed456c834d0456202449b8ba317e607441e0824d25560eec1e083f92bea2d3249bc22b10122b641a68407174624dc5f9822b15b20d342f481bf049a1d9c1dd8aee8f2f0f243cb83ca95df0f0430a83fd15de3c4425a854f0246346c28e4bab8ec23c6a577cbab0c3924de4048ba3080e17a41e089c30c2a1dbc126843729da24da56cc34d076a08ac1a681e315de2b645f58b0b17f71c84ad34ad990122b641b6840717d617a458589c30e4208241e589110bd204cc3cbc2090596089489f80310f2e068a5f5c809080e586a56ccba3228a2b62577c76715dd2f3e2e485d909e12bbe2f48d8312fa2c32560c64100490d361158bcf158246941c88409069a54e2560d1a5222a28623fec7230e42311224ccbb525e22862115c1bf093208ac54483b514f61ff447c854915824cbc5584ac18ece47fc55947fd94f647fc55995b9146229ec95989770b5e2a9ca7994e9152910961269118845708ac0df905b15de4b3c2a485430a6623e45f58b2317f508ae24c81bf084a0ed411583bd2bee1ff4adc8bf28ffb17a45738ac10f8f103c14891990c3508ae5f990630ece17a41de833b0456186c2c787fd15ce2c343e38ac08ffb074412690651dea0f443a587fca0c70fd49334425884a1262608cb15188910961da8424971b17a4405c4150fa510965c6961b084a202a5c6d069225e2f8a49bcb8d23fe2ed224cc93709322a244cc85b1182218543b38ab320c644648c0825f020e05440918417154e1b7c369933aa0c72acc4cc85b11462) (ReplayFast.packedGroup 6 0x724ae5403b833a25740898111007615e444794a30776275a2bcc5790fff0ed412784372ab6335c2e586272bd20ef419f93b51dee210c76845798c1a17bc3ff83b30af244fc1d7847a8fff10dc3ff872112be52548a6840713be0ee419f889d1379257e5b089ea911f04442f7895f04aa0ecc2bc8209172a44fc0ca89b51416102ca5994b114251ffe4fb9495178915e64fb8b37032a25c201dc19d022604444b28b6111fa1ffc2f78579129a067c01d83b512b115e64b28b61077623f20cec19d0af225740898111134a223c4ee8b1913662b724eec9a52b5e471c12783bd067e4ed476889dd13662e424eecb7105222cb24d2c9a50ae60eec5dd819f13ba528c58949ddab5e093c083906b186652c436f93750b2e39fa4d2c985077626cc4a544b38a9a485a0cec7570af20ed42bc895d022604440ce888f134a275c83484b31725275e2598ade934b56bc1278107096647d45d491d529622e845d786d12c11223e1dd8578833b17bc3ff8959077606744a645798222044c2bc888f134a287c1d789dd1367067c5fd49a5822615e4088888f191606544c2897107662d22447c757111e0ebc25989de911f06542d69169111e25c41d783b3165d223e1d7894c8af315e4088888f134a47fc4f449a58af20444645888f943e52545f445798eae257408981110bde223c8fa89a513d62f540ca85790bf2429c10f844b0e82033c34b84f709e612d42ab8bdd1d762f324d2c88f0966308c306949513a2277c430c3f1077226f419f886092bf04444af89eb134a2bb24afd06912bd25c603b81e4911f23f4a4a895888f7067c4474113822226cc089895d12e20ed4129847b245e275c51c841d1593219c5ed4a3997fe268c5e1497182260ed44b8447b8872107c78883bb07f9044e08989b30eae11ec88a89f488f72d840ca89b312ba044c3ab811108f65654579447ba45e09443678bff14721b7c23d8beb17ed044e4d981110bde044c60691bf143d044e4d9895d02222b244fb8823103e2fbc08989b495932d8479a8af5245e094436f8c0114721b4419a8f011e361a8c5648f3697df094451c940706692d3e50e85a90c362872507ca39245e556c8e28107080a4dd4507875b0e2a10845ed4a0fa3fe2f4a4d9ca0f076a2d3c4ae8a0f2c3204445f78b19022225745079619169e2fbc4d98c8b832a2fee853894897df287c79a8b12979716b48384b4f941e0ed43ab8a0f022225745a78f35082a4a242c79169075e277a5a7d619169e26d25adc6a324052d3eb0c85ad22d20ebc56f4a0f92e204444ae8b4f141e2f2c3678b5b1aae2baa5add36317a6094c917955b0dbe2f6c780852916b52f2e4ae811112e247fc5a74b71833e56aa507c11112ba25c45a78b7113d21b3c507959515d5283e91782510dbe2f6c51c8bd327ae14a45078bca96e304444ae8bef08522dc25f7c715082648bc9ba875a96e352544d94b4f97d2525450f89d720d22c4a4ebc25317d248bcaad83bd0dbe4dd49da8b4905223b7a4b8c95d0eae04444b88229087a275c9b1825320d22f5420a8b4e93af044483489a513d525c64b8936313ae2bb45ea922f2ab644ac5ee49d792e2094c9b189d7087a2c0c2078b4f8d464b8a4ebc25326c648bcaad8335020e0eec2598421175d25c62b98971245e094436f8a3913ae27ac5ee8bd526ae1b445f54a0f8aba3cc24ebc5ef066a525450992450a524f724d2c1950b5a35ca4b8caed12bf52544da495d82221dba4a4c6cf273d2276670829128ce3e22430ccdd0522519c7c3481b8d6e4e02089c4090bde2feca03960b259e3dfca148112902f0804111477f83ba10cc1c083a88cff10cc33f47778bf21a0e2a691e28cff07744af91808c1714cc93145c1a0de0d9a2cdc123261245522b4c3f12bc9110e72491591f5d0dee6638e48867b10c410b83ee859b1b849bf921c83ab134c27185de82231dac08841c38c6e0b32088d1b30221063e204894e822304440e18443076a063c3b385690bde0cf4a518adb161e067c435803a831f0ed40ea85ef031e2f045c7819f227d063e0ea87670bde0ff41bd818f081e308c2cd82090e424ad43a083cb019e1a5c1638b71077a2d3c19f831a8b3717bc5cb88a9033915ee1de833e83ab074410b84310ece455c0ea86c7020e15ec92182c70afa2e3c2598be48afb103c199457b8c2254f42d385172b1a2db22b4c92b20d225521bdcc09176e0de61049116869325844a4897112a90cf64aa94a315d1099e3f090b6831f17bc4c089610ff21fdc390913f27d6063a088d1b3022107262eb8242838f172c12141118386110c088419d833e00ea088c7670b3617bc2b4833d0c16080c20a94b9231a08b40e381c90222445c1118bb7172e067433f8266867b0ed43b383fd0c2217bc19e83bd049a324cacf8f1d1daa55e40cf8707227e302219ec33d15d100ee383840f0e7a1a8c34f869906f20dec2bd8dcf0afa0d2401d9199052a42f22cdc59b040653141da8203222e2e3a2cdd5b915b612cc58744438776070a133c2030bde15a4390940710c2099c221877e8227474c0888113038e06748fd44b3833e1c1c8ef433d961e2bc44b88ada83871dac0e1859b067a12cc2e085ef2269170682d88f4896723eca5189b0867b166c0e191b304be184447d881b102e0cf40ee8433224e584492e91190492440c3b392f30bae)) (q (ReplayFast.packedGroup 6 0x16022b4d205214e112c58b4279ab7210c433f8733042e4c6c579856904f2279c207923f139a0ee41f89431137515a65f2840f07722b745a242798862455c363867f0e66085c98d8af306da24a401d83b904f2420444c889b16621cf43a093df0e3a1c7c325867312d109e691f892906da455c363843100761a8ca0e93df0e82192c38e90a70e16064485d87a504f22c942b483f11b460dfc7a794731ed52c96097833b081e3fba579cbd1081e0ee459f8add85223e5c7c48ad187e20cea450c299114125fe1da8a14914300ec45081bf12fe00ec620940718052286450897f837e24a4aa248a1ab7222840df89291762310450a895f83264912450c1bf1252551445048cf8d464fb2450c67f086231045ef86a3081e48fc5be856907e23f741799022853314d414c460b886e257c78845079dd24c4c1d44299897e00ec14c81d1077a0934283873b0ece26cc468856b0b0a2c6c9ac9349034e42c4305887d876a184c21b895f28ce473c76b88a1052221f2305c1d1049a44943098217084a06749f9910128ce133c01288eb119e182c43e45078ede09341de81d1097e184cadc83b50a0e15ac49d88d90bfa4d246bc83fd051a3b544bf85e915ba2b448a88187227d2b76a37914e95a32e241488b2492ff093476081d1077a184c2b58d791daa0ed4adc914f1e2e4504154946a8a0f0ed4adc822b13ea300c40483bb0e4245345d84299897e00ec14c8ad10a0e18a458d8767030e287466589f68a0f2b742b58b1b2296061c3b391a50c26302c5bc8c1f0b664af45f3913f214e07742da897f0b4e2e1423994f90a0d2b7625f876713652b4630084bf0c261d9c10b872d136615ac58d935922964fcc8bd90c3095e49a4988817b0b4e11cc28385e9234a186c2d78a008a0f307c61e86d12a150a66283876f097e277414c877f13db17a48a881872296332c30b89ec8eff27cc50d913323a10a668d284bf13ba44a414c85fd0efe084c98848b78d6236323bfc4bf13ba44a414c83290bfa15ac309917b0bbe12dc3bf81dd08661d94a2786dc8eff12fc4ee9151097e27740c388b9229622da14cc56b22a2452c568821515ba15ac30981dd086653bc3bf9183053235e2568cad115bb46940c388b711712b4630981dd08661dfc12581231dd122e65f291d1178122de95e85b317da22e460e88b713ad277601d822b11ae234c4fa8629180617d44eb913f1012064c1d78bb093af00ec0e2920c8a0f141c3b749bda1561af2283c217097e184c01d84310e66455caee86ef01fa141c314856b0bfa275c84287db137918a61158a148a0f00ec31489dd0a0d27d61158c4093bb10c43778217097e4a640ee860706ba27742fe931093bb08ac98094748a0f1f6c8ab850713ea277421886ef097e08ac6208bdf1832103c2ac8b1d176215a41f88c651e223f743358163095527d63ed850708621bbc25f89dd0456310461a8bdf163a14bc2078bb120c20fc45a183371fb91f6e07b811b09720b4484145078b7a1f6c07b84310dde085c39995dd22ae277428349bd8dba19ac4de85a68a0f16fc2de85b901fa1b1c25f86130456310461a8bdf1832103c2ac87410d2e13cc22d91cf244a092c08381510a0e56a48a947db88621bbc8ab86c70e66085c25f86130fb615ac2fe85df09722776309856b22ae10c437782170bfa421436e866b0b4e1ccc07e95dd137b489423191428fb708ac61a84752a151bbe0918c2916b118a68ab86c7097e00ec4eb822b11ae310446989bd0d4a569c39e85bf0e3a1c7c58e86ef1762192c38587db0c520ee43398b4293af1ccc10b86130ad617f42ef929f2bca0cf41be8402937b08ac5be49b38456310a0e3c1c70c4d269603e81e492bf103c2048bc492bb0ba46e445ef99c2169a0e4c1d10c264a349e881c9004911ee2e285d309ed04462eb824a807700ec3b6811086f3134c080419d824657e20cad119085a460412f81511d29044608885ef033a06541bc93cd1366355c56d43798bde4f345dc8b110406445a0cac19d022217bc0ca8379279a1b3c20b960517f6067c5cb4379a0ba2ee41bc8c0a832b06740ca85ef08f64f341da89b3082e46745c749478d9e105cafc8107024647fc5ec9237128e182223dc195033a00ec088905d17720ed45f3819f081e087c23d8983111f036406b8c3120c62e1223dc3bd2bf22d1c083812305222b4461e419d877606560888195033a41744ee8a1c833b065423d8111191641745dc8bcb1621065682e8195075e223c4f34195832a11ec0888bfb075e067223dc47b022217bc4af895d279a275a4aec111134a11ee4ae81110bde11ec4de93cd13bb26cc4ed49bd82222574645847b88f6417450e447b88f615cc0da949520ba2f9c8c0911904be048c0a886df187a1b4474e495d92ba04444af89bd20ba275e88a89f2937b04444ae89a59916257e4af85ef169d257e5b0905d1815257601d8b51111e17bc4ae93cd13cd2576088803b111e322c5a8905d17cd22761dc8b32911f04448ff85ef292a2d3a3ffc66b211906760ce87fe908718048a447ff936a41a44f5419d833a46945f3419da0d2469458841138832465a01dc19d12ba044c088803b1086223c88a888f130a08248c487ff1625223e6068bfb033e0eec5cc48438222210c88a8b61143d210e08889f5191630322bcc1dd048900ee3ab803a8393) (q (ReplayFast.packedGroup 6 0x4f9c319846710c6473c0b0937d077244ec85c833a8c0f1c542098abb030e46422ccd1ff0eae2f8208ac03b022a034a06ec56b01b914962e5820129e1045608a8499097b065458d44998ea61dba149c52b07e60a4a19ac193082e429c14c4293842e15ac309872d093217fc9ac90c320ed06560c38bfa822b04540ca8809052625fc8dc83b513e10a4e8d28292853346142cc858d03cd0a4e08a8225a22a300a0cac115044a06541c88753086e17a4209871505260744126912525e617a44be9191114a229c0c387e2852725f44f84225a34a065608a841d1805045611281bf23fe04540ca8293084a4604091915b14190a4e4f2819d22b62f5a0cacbdf084a285208ac225037e17cc8d0811503c606d48ff8bdf032a2ec208ac11506da47fc9a88b51077627942d88225037e17cc30d4115853204541498be1084a285a149c293084a460409190df14190a4e38d89e5049a06748838b5d17ad0456149871b066a459c8c0812302290cd6a958bde85330a644db8a17033a268c61b4299936e0a4e8b38c40844b12fc115822517620a4c5ef8425142a06d40cac41703260652149c4bf045608941c88293128e18a2149c4bf04562ec40c995aa844b12fc115822518820db48ff9350844b12fc115871b136e2f7c21686ef022b105c9b08c3481a70a64069876d245e09443b58115052608941fe84bd0dbe3c6cab38334897b094491786df26ea3c6a19ac6d11801089614c80d30ed6089408a429384a20cd42fb94af245e1db430982172c3208942c884bd0a4a181c1498a1e8c0f184c3b685f7042e164412886c1295e15ac91780fd03a24714ad79101224a4d24764937d0292053c0aa92d9063247b4441802485271b7c1498a128b2315aca6f90ac8a4b14946108bbb0b0316cca0145259576061c0c4422584a20cd42f986c10a4652bc917876d07762aec0c38225248a287a25ec6df17d22f74149c6a30da23cda112c189187e308483083b9169106262f99244822b034c01d82990ed606fc9178c3904a2360c885852481a70a6401d811503121cec46880d3052615ac2ff8b1b26b2013411283bd049a069c43e81d1049a449430982170e5a067488085df158212f2112c4c9044915a68d289ea899317a4aa244998e5a085c1f993d309910a4e2f489b305260eec24c819d1872149c30e4293a34a2862069c73b11a204cc62188eb18622c6c9ac85f3030e013406981d1049a069c8928025102e4402069cb1b030e30c42f980d3227e302a069ca1d1636061c2ff856b186223ac47688e90c261324988931302ee05ec0698be7085a03761d483b32b3d034e0e2840f257a16342d9839b043e0794148829301a603743ba44c98c2617fc10b856b0e5a177c58d9359009a0fcc93481a9251e1f1401280cb07024ce224ccc43176a301c24c8ba3076a2f8a14ad1a5227e27da112d1a5141506263b781158ece0a6449488a1044a04540c483b508660a54aa291a513aa27bc50491d1081244b41b98910852b24a40cd829513e64b7450d429583ba1324a038b97286a092c1008b1c8337281c5d28bf5185e064c8e841918b964c420c4c2250532228408a8929007606240c8954503362fdc5e98ba3174d066e1fe856b0336224c44889e3177a0934390889f0ec218743988f1a833704cc0cd8ba3068d066e30989ef077a0934a3391db166906461fe856b1252184c0cd83bd049a519c76a8191052a2f941488b44852b15a414a419197a20a4459f4189925206248d28191099330248bf8bb68323501c4af8b968313469413c4115875e24a401d8115031255141b6813303220d1c1dd8a08868f1024104897b0e421e5a0c8c3bb13dd062649483bb13e6286c96e8a06822b469413c8929068e302447188e5041244fc95a818703220624069914f0b0e171c22581151876048c9198c1d0a72125403e83b91689045625885290da2108442384c9240e164408a86490d3611dc392434792520d1c2b4c123280e49140c3914f0b8e0e649199458868f24a414ac399280e14a45fe427997a22fd461788c1117e275a112c8a1053224a4adc8279068e0a540cd954504490e6635185690e810896adc834713c61604207915d0c360d0c2c7858d0731066e49489db1436279c40c8815140e1a8c207924527d61cf40c6819b0b7e1c7438f870506e608941ca80d326750d1e3998217086257748ab95b90ad6184c0ee911923020f1ca2785a70236048c0a881450dba319485786070d0a579418c835d21c60e344a04295a34a56e41df870b066e1ccc218821726360a545f28bb7081e071452e919f1fba01b42c682c507320bd41a1833c852b0a5438583370e6610c410b931b22ae57744948899247a41bc40781db0c6e18f4321915d28961b74a0a834705a20f54a899224868f04941a34899820e048c210895f1759203e19b8733042e10c4aee95b9247a4be483785a526220d9c2e38da3067a0bd416882c5260605943d2c51b01f91c2e8ab84312b72100caf28da31a5a4a7c34882db20de002c1a983670b0e18bc9fc923308d90d1e18c827d24490a564948ba517a230bc46088bf032607142078a5d233e16348ef839b07322c7410f90a70e021c1414a8293068e081c01492ad0e8109e649493f704f24694aa285818e66085c21895dd22ae56e4407861b0b5e27e430e85331406048c91992910b8e) (ReplayFast.packedGroup 6 0x68e55d8187034617d4266897107722d020d1cabb030e452c4b892bd0b660ee459e41898ed6068c4c2876b11fa25340d78975032606220d7c76b129a23f440085f7102215ac10b861311b2452c4b6858112b2077421684790a0d068e55d876b11fa061c1d789850bea068c9228974834725648a595c312d904f63b58c45027a2ed46dd8a1911f2063eb0185f511ba237c26681bf028229742fc8c1b00da48e42ab84ab163a087c61c84730b7a48c209ec76b143223e43b583af17c617d446e88df099a06fc0a085f91836308c8ea855717020fc420791d9187241ec11c823719fa477205bc0d3007602dc0c7813d097a2fcc25e8224831f02dc069803b027a12f48ff818f11f206bc1da8bde831f1cb410b861304be063c8ff825f22322f7c8d289e4831f15ac29585ff16364d64149950906a60134282413d893202de069803b016e063c09e8767034609e414a85e91636061c89f83b517890a562c285e9226a25945d1894c84f304f43b381a31816527458d818704f20ed45f34279a14e45320d1c1a30bd21d9c58d81870529068e3b38c0b143a260c12f8b1b26b201342ff856b0c26068c5f381dd075e169c988955f1772090cac6847d14ba01e460f41a384122c6c0c392bd0b66307c8a594051861063e05b81a30ede034c01d8279068e0d244a183bb0bd20d2c1da8209031e255c4a2912d23a21c841b983c886970ed44a74347869207441dd81e3128617a41a58ba31296501c1a3434b8c3616bc4ad861d287e15d21a4c9430bd246944f6954511ed09e6069827906960ed41a4434b86960d2628a8bd1226622e213cc34901a6184c13c81d1077616ec6048bb7080e0d141ca8291077a2d122ddc3bb0b761c842fa84cd227e45340c39151174916ee2fa83bb06520ff42b585a7099a2fd42fe856b229614945f6917b0a26151c5fe8acf126d09e61a482791812286c10481c5280a45b4617914b183909e62fa8391007613342dd913f030e454413c8a068b7717d426688ab11522fd44f9814122962fb21a4c0d3069225541da834b8ad6184c0ee85a70866097cb08824925e6440ca2785170c050d2606989810722034c3fc87f712c2275c1a483bb11f5068e05b803b01a623e40d181af8a7e08aa0d1c03b1806068c40483b50076300c62080d311f22e544ee41a38076034c47c8c410bea08240d191a7035d068e01d80d311f2078c203803b188217d4390914d225a4ad406a8911227e1d041a581a30d3e1e020d7c03b0c5200ec620803b11a6235c4eb40b781a600ec05b81af0b7617a489a87670c3616bc4b6861d229614f44ba45bb9636061c3b38983111e087a282d22523624fc21c9c0650a2e41ca0d7c03b01a60e4c05b81af0edd11de2b588d90bfa119e8459228835f119c26484670bd2455c955856b0c2606bc0e885a70a2e42bc8a5913508ed06be955825f035e44644a8905913c5119e8ab92ab020e15ac30984670a2a077488c85a70a0a097a28ac5f312aa13345f24467a2ae4aac2b5861308ce07442d390af22960ed45e84467a556097c0d7911917a10e4e01d80d3016e119c1c984c90be6260c2668c468727132406992ab020e455c2b58613072607442d3850588e6145c28285f30a821334af08c3a8a0b15ac30981d10b4e145c08389790d424b9a1c9c0d3097e4aac8ab92ed04be0e4c06c85411df63c548d78dcc8727097c88285a508624bcc25f92ab22ae4bb430988e70722089c10b87332bba26043fd86a3247e24fc1c986a10a724c9c4b59241081e0cfc77b4393872253ac78a8ed91e5e0fc41c9944b06ce3c22233c0b708ce1dba281c56b0b7a12bc65585de88f345eca86908a88cf15ac30992ab22ae041c363846708f207442d384730a2e42bc8a58929226a309429b850488f3119c8ab92ab04be06bc49492ed226a0e448ab82270862281c579840f174a580ca7541af886241940ed82170e6657748ab9129035d119e8ab92ab0ad6184c23381d10b4e145c857914b125225cc23bd54912dd119e21882170e6657748ab92ab04be41940ed8467234a1fa40d788f688cf10c483281db042e1cccaee915712e61fec0d7c8d90bfa21ec46595de816f02dc09ec767136617cc4e18c42816f02dc47c813d223206361da825e827b2f845ef85f5022b133411540b791f202dc49481bf099a14fc62040b7822a085c30984bf045626cc31489f511aa4aac218915703a202dc61a85150a2e143c36a86d70b4e103c2e28cfd2b5246bca9d40b7a2ae1b1c955810711f217d446988d70a6e1bc434f869907762ec42818505027a16f42dd80b708ee11e406a82230e7e0634380877a822b078c12f88f9022a24a40d79135188506be30984310e66468c8ab411583c6097c47c82170c2612fc11589b311ae234c95591050e66455c0a081070b3e16943638c19022a1b2c61a41158a6e140c09f84af00da177c25484db0955034e01d80d30ea604543b6922f04a206bc3038467075e1b7c1fe8b5688cf48bc2334607a45e1db44db8391083a28e2233c75715922f0a0d7c53504a248bc3b687532c3206bc23394af0eae283c5088a0925ca27fa233c1af2c3209443b6875308ce1d5c50744678eae285a0d7d6190eda1d4c0f185990c0e06bcb0c8bfb1292064c38d8b90835f184c3b685f7042e14d42c882510d8252bc2b5922f0dbe586447781af1576)))) (q (q (ReplayFast.packedGroup 6 0x5de58d8187043e22d406f8afb22962c0a084c767021102de0a080b681a70ebc069876702ee063c2c2912f040617a42b484110fa5063e58d81870b0a06240c781950e2a46420cad1a5134d063e2c28417031346944da417781a605062f49545045504f68ff8b0c81a70ebc069411597f62c42069c76701a604260848d570411042658d818715d256ac58840d38ece2c245ef8429188501460288007027a00ec0c481090ede416c0698943099224941da891d0c2223d49788921085e081a084c03b000e04f40288109294600ec003813d00a204241da8f3511f50426084892b161e04541da89b0822b17d42668b0110d621bc0a0914b15f1042647c94a31611034e58585e9022a23e2068c18f123d014601d8007027a034408480d300a2416c0688007027a00ec08480d300a241a4a51895480a305dc2f480510f9217a489a818f925e26dc496405182ee17a43e481770bd244d4194861102ee17a448e84c91746249449085fd0fe21fcc2b5861d116a14cc4918927293e0144a32417792562c3c0d185f5099a0ca458085fd125615ac292917b159e4764582410981a604241018b8d031e042608485e9226a469447a4109835e2ba2068c3bb01a2416c0c740d1800e04f401d80d102ee096c0ca40d191f204248fa80d0841341a45f341a395d22c3c4db8b10833715ac876413d800e04f40c4819b0346416c104876e84f32bec4db8ae2844b2c0c4db8ae484130ed419483bd041217a4264822515ca1f1c55f42258ad617f4292917a8447435401282d1248508262f484c90412452c2f4861b0b5e552457b4209aa922bf20d1c007027a06240cd8209034508862fa91d284130ed410182090bea41a4a5c952517b2088c0de943f030e2f242fa915117a214e41cc4209a0d22f920d1c3b5161e21b456d8ae9081e0ef45618291072a068c58090e515f219e4157837106de477a0d1c5f5248a0dcca0e419b8ede001c09e81890336416c0cd85e9234a55144d6861b229616bc4d5419b834608240cd8a1b227230220cdc20304421c8420585f5044a4fac0cd42258fb21dfa110cb97163a27ca104c1a304123cd450d4209834609640c7949b0d8e10bc2fa82030c22081c10486a30de214e411181870b0e088422e9437082a3c8a110cb9f032627f2104cf35140d081e2fe9151040b4c44989817b01b9068e56d8b0f136217d40d1917f15e1068e0d78ae929362b6c4d88193161e17d4438886d0c2215ac39a8525214e1d043518b01034611dc0de944e835f2c3c56d89b1032607142fa81a3248a2c020d1c9b115b6452c57c85b3233d06261dd813d000e062482d8259032b0ebc2f48c970ad60ee4a3391a52a8a269c4d089ad052245441c48ed4831306241dd83af031f3cd49f24189877604f41d78177800e26c412c8b0f10d621bc64b856b15d2275c57883b91586519c1488ed115a23b5209ec03b000e04f406983b520b646944d7413d8076001c09e80d318820ed4584820317622c7450a413d8076001c1d780d282132c2c8348be081a703440698ae720b62f7a069d06918562bbc58440d1845602de584906917bd001e05b876d016e034c01d800701a2093c1dd876b07fa0ed421b860b082e3c42068c03b01a602dc00380d1027a1dac084818901aa1dac1d783b302ed06264c2911512c5042608480d503110426084898482ef287c5a48177177506266068a1f17d208240e2940522da30cc8a58c20827b02dc068803b01a61dac00381890eae559c09e89f683131dac3ab956712c905de0c98970827b22c445991f517f205048a58bf081a300ec06980b7000e0344602876b188a1ff44a440d18076034c47c80b701a21dac3ab8a19176a36ec0c740d1875e00ec06980b7000e03444db9115177d034601d876b180e286446f88dd13ae2f8a003c0d101aa001a084d1ff12ad0366ac6906e81ab065455d40d181a2471c2cc800681a3001c06880d523fe2f8206aca17075e0cd45d940d18eae001e3b580072b5e041c06880d52b5e471412786c10bee221c2b591c70c2603641de855128ce0cfc9be914681b356bc12786c103a21584286909281ab56bc8e2824f0d8217dc44381d10ad6085c30991d52962169c77480650a2641cc1e98ed51dca0c9478d40d191f231142fa824f099a06fc8ea94b1183630e48859608800f04f40c4876b0346001c50f876b042e184cab28811104217d42668a0b229628042a3856b0bee23644ef881f1046477c281821f214e088c3a086510e02035406882050d322aec988801502f6169c23c84730912284c280866502121dea003c13d034606243b580071776064c52e80791842087c8a580d91865001e10b876b0c26001c0bb8207032617d44b884cd16820ecc5ea41778c261dac10b8007229612fc0bb897103ca01e45e683b31679001e0038207032606bcb0181930bea17dc95e84cd14ba162c0368503043e509c09a961c840f17d42668ba8835f17d495e84cd0b663052003d14b097e001c0bbc193111622240a08ba0800f23642fb88110ad62aec9889509002a05dc0bd85a708f2122433285f5257a16cc8ef8ba1117622f458e90a70e821c1438081e5040e001a0d1c3af03121dac0d18a1f0ed60ebc4f58613184621844e841a39576061c0d189711139068e9f3844b1576061c0e281a3035e30cc06c8541044106be8a5916d1841) (q (ReplayFast.packedGroup 6 0xb8c7e148979eca3ef41718e069127589c6e4489182be090a447cf4f1afa0ab47f147898f1235f2436c86d1a9d222e26f902c91130024b1a42db85c20b6a441c15725d521f605f82f70f9921ee03c8d4e8f131e247f048798916159a43bc1511e3121c60b48f1890df057478c486d9b9204d4714486b80b642d207dc2e101f506160c2917290c3017c398484780ae0202411cd4f1b9204ec78a480fa53e1b7c86c923b101d1f7e2e487de9043172492a481f8b9649d240cc1d10495205e12f8246902b096c28044e989ae13a2346c68d0db5203e335851a90133e6c7e08325206d200639890e88ffb0c8c7e247fb8a8e304a3fcc4b526d91fde0318e528fe31fdc81584931b211f8e3f887e28fef12342478d948f931f2481c47f382b202b23f8c7f11c7a0c8472047f1865a0c9c7c147e982f607bc0db47e39caa3e5c1918fbc8f1f1e3c81a47d9a0763f0c1958e5a8f8b1f144d447c99ed20b947e147c58f8a0aa41558d5e8f8b3da46ca82a71f391e5e81a8f6705d2382a3c7cfc105ca3d9a1e3c3c71bed1e2609c8e488f0307c42d3477f8026002c055458191b64df42c0477585a24892398c6132c190f8e912824a81d70f8c37d836a81cf011c02784f68007039c00180ea810300a40404725818a330a38fcd111a0215dc63d469f80ba00f40ad869e844b408c1128f188e3b122c236470d826604a2385c6910e011c1638292d126d11c1601990e08e030bc495346ef83f63c2a071c029016655cca4680e28da707f412f46cb805a4e94149410182c20c2c08046538ca6572234fd637015212842d346658a92199234dc65f060a4f8a33ec0b3026e19f2341c0352b9a1142332c53d0cc919f624684c30c9a4dc2332c54312cd1926480898900f22902070c0b3026a0382321c67d221118a638a94228c17143c6324413a8162a3c2098a7286830b841a046078812105c54746038812103c53945f58d9e16622f9d35d182e14e461241198f1204622f4c53912e516ee36786d1187916663688aac8b2b1a2c34a8581820a0b7a2bad0fd0bbd15a648b80db154915862f893ea8a571b3c4cf45258a4a24e43538aa28a4b1a9494a45158d2a432a289cab50d462a82283d3e709ba1b02282ce8324fa3a32281c2e120ee1d44ab592c88a0303fc78c44cd9e322574760448985c21222264c54f096a53948bd44bd9b7e374c6b6837107aa371a24cc17f24d9125e7b68e1105c63f1a244d3472596537c3c7447786423eba0c7c8d90ab617dc2b5860d031e12d42ee908b09e211e42418463287111763838e9e88a7358c6d383711b150d268458348885305ec98843d38a5216521e4c9c1287d0f1e6be81351c910e6601c870c870f4d24a70437d820217f4985434fa51e0c7a1a5c56b28c6504c2d34051a37a01421a4c2d307d504f625a813d24950d1e30091e0867b051494043358c9a114a157c15525d90a56399833c852700b47dd4279898e41d2115c143112d08960a58b74844310b41e341cf8b46073a10fc06d1e8108262a995ea840f574c713420380da07920d7c21b09722c820d1c2171d61064e1ab9212831f156c2fb856b096a4d2ca458219185a534486a4189a426034a09ec60f2a19044e28685a681ab1b4c97440d383a2093489287e281a33f747c4838706fa0e241488ff31ea23f5c74a834f21f2566a028c3f720ce45f201dd15124b1001e06883b501aa00ec028800701a22aec0c3876b01a61db408982032952287a06ac5f50076014400380d1027a034e1da80d30eda1dac06a8b1281a71dac1d78abb030e2fec4da83b301a505de312903281a72b7c0c9887710f217d456290a70e82545c5ad40d180a200ec00380d301a241a40bb876b04061db458a8be882ef41a43b58177294655a44ac4177a0d21dac10181412ad252e45ee40d181a205dc3b68aea82ef1dac3ab8aec81a31dac068876d23fe2c4a0a0c253290d03463b585f7231617d439d85f70c1a2aec9f381870896050406884cd2b56089422b82790a4a087c8538503019e1d0434b81770d062c1a0bbc54708ea48b427f81350dca125a0a0cabb0356061c9f385f726c6094c4df90cd044a1ee4947862f0d4637647868ecb1e7256ac1b88ade827b080c6978aba81a700ec02880d31576061c3b6876b040641a41108be9256227a2069c0510eda034a084c0a10959034e003805100761dac55d818717f6061c57689b5162617d495e85b315f6452c853910f0e8100ee028876d007601440698007076a0424101876b082a3044ab4928903822862084cb0b0ed61d5c58640d380a2001c01d80d30ed641a45f0956917c5034e573876b027902de7938ec306e23c1a028c051000e00ec05b810901a60ed40c787671636061c5fd8188822b3bcc78183711d79034e08480d3076a2c6ca849359088a01341a989c12abe17fc9898259022a080c3b3818702ee0504a3d8b65232e28720a0cb1b26b201342ff856b0e6a05020bbcb1b030e05dc0898203143a2e140e0919f297e16cc618914b183d05de0898bb88283111483183f520ee4ce4947906705e632348f441159636061c3b38114821305043b38c4316322c2205bc00700a200ec06980b70212063c0bb4195a4e251fa0c7cb1b030e50020bbc7671636061c0bb818f199656ac570418f95be2bb45d18af482ef12f42f4876702ee2b5483195451605) (ReplayFast.packedGroup 6 0x16ae003875715662a04258c5ad2645126e003892e889f0434003899f0eae2672215c55b09e505062fb911d0ad6452c4548861014d00ae3b581410056050421580070452063c0368d5714e2448c559844f123e2152227c0070382452c8dd8a9a80571db4003802b157110ae0a0842b000e1db46ab8ab888570704003842b07e21d5c3f5442b800e355c89c8a8e8283001c0868d57133d04363b683bb07fa063c036810d013a027c3b59363000e10ac55c8aa314962a6429c867925ca2aac0a08ab1299216ac24d442ba6c6001c48e84b1085628ac2278a2c8963001c5528a9b089f14e4258442b84a64d8c20c842b0aaa050431385e1118a001c5338813037d10ae38d88c5000e4d8454e410d87760ff4086876b000e10ac227894111f9113e003844f157125060038757127f24dc552442b800e10ac48a88fd91fa245a215c007127e10ac55c493f800e24dc2158aa4926f1504258410d8ed60432497ca35125b1d5c51b410d831e07f42fc83bb07fa001c0c7806d2962189c29183b5126e24b451a8915021a2aaa496c92d125d24de8ea94b1031e56bc02c812b077a3aba497c0070e8628da496d4b1000e01b449689172a6e243a496c5f90c4e148ca588007021a1d5c556410d821a04fa495ca77083a2a1241dc007107524a60038a30924f001c5144925800e242247fc00711fd24860038a2a9217001c4854911985a13ca47dcecd1e1e0dd475f48d99a963bf41568ebc8fdb48ec97c43c9a8760f222cbc00714b2165c51846438822165e0e587128713452c515420d800e28b4a038a28831f083439d80070ed6190c1c488ef26c61d5c4cf859707fa100c53891231566063c540914b1536571455d418f800e4d8c3b5899f01ee14d451b81c110b2063ca128aac8b2f001c9b1899f0a6a28dc0e0859707e21fae52f873f882a1c4e35288fb2319165e0039111151d141e36689968713190c3b5820d0e76001c1c483fd0fda216442d8a71122e141c51b8597150253d4a6282010b7216fc38994f3155a1cfc0838707295a2aca2cbc76b0c861fb428383b5000e28dc48b899f04aa47547788a9a8a0f1fb4106873b07120ff432180070ed629c448b84791502085c2fc87eb133e093c9a68cd72b5e52c431383bd067e221c2cb850710c51fae0039123038a2acc8b6914b153511e610b800710b621642fc860d238e07748c0899f020e448c559856b11b2452c23c8a9b1ce22ab23a1c4170e36001c4db87430c12289c3639593020e525c91143898c861dac10680070fda1fac1f88a5f0d4a0e2451b83af1502531447dc5b929051fae0038917151e0e24a148a368713001c48b8389133e0ebc5408acb1536452c55985ad1a9223ea3a1c71b000e26dc30486cd14f1190e3b5820d0e76001c3a1891107fa24743f58a71146e2a9448f8921133d12c6258864292431a8c003873d0e0e2acca3e814115591fae00388c510aa26541da87ea923b001c9178251223223dc5528aad0b321a8c29486f091ef001c47b4911800e24743ab8a371222001c552891f838217c62f8841527d616fc8c6491d8e76001c9178757154a1a8c48e83f1025e166436f93c720112476003880291f70ee45264803a80e2a3a3a1c76b041a001c3a1880311f624461dd899e91fb231448648fb800e0ebc47bc8c50fd5200e3a1876b041a001c3f68aa5122e1a8c2a083af1502162c902941d156615dc40147ed8eae08323f5c9b714ed1d0e106876b0e86190c106876b0b161d0e00387571549190e00388c5283a29c43838ab28b17001c25888c50a82245a258c6a3291248120f3c00703c6095442a86a30fda1d0c47d81e722462aca0f3c6a30e8617c432188fb0382001c2fb86c10a461faca068aad03ce12c42c594508fdb001c4628a368fd71a8c00381c111f6079c2d98a9a8c87001c48b87ed0fd6190a3a1c00711f629c20f3c1e7030e23dc3a14855800e2a9441e8839145a215453348fb8e3610640e0918d0b721d0247bc44b2409215620c88548e7318d431b873890ab190c2dc8b64841b1db41064851800e181a389c5372429113e51a91c70d910836003876b157208341da86c8841b1db400388f70ed62ae46ab8a35041a001c3b58ab9089e2454388d6190d9347fc53f444f800e1dac55c91ff14fe4604083844f15564fbca138a98889f14dcac4420d800e082e55c9115151900ae20c81c1000e21544289423231a163438887130b7216f42df820b041a0a64aa695a52a5a2aac36386c903d2041c02a802b20f2564c3bd8a99089e2a8a47bc76d133923d69a5813091db352c77c84911df923ae09d8dae87130e249a648e991c636dc09d8e6691cf00b415688e589264ef414948e3827204d470d48bd85f24292080c4e502011fc63f888bc91bf1a1487a48dd874a169a46bc68b05f2197c95c41a983522c6a46ace4105c638e245cc8b91a51234e11a8258866b00bc19a48d1800e212a460c1432b2122fe7df8e8f0aee3f223bac26d210e3dbc3ba8436917b40cc6c98491205122ee8de86fd20cd17ce60785f2917335dc1718d5e915722ac6fb48b380820a32458c1d724691e9622384490f4922ae72481371fc1228634588a10ef122a600992ae914f00341b146ef807e493437748a5817e45c2450c72d2141227e18880bb249122766de8e090aee384a44dc0371e7e317a44ccf691c1a))) (q (ReplayFast.packedGroup 6 0x150c4c58a5514a6288c25a922724f60cecad4914b23ba26bc0de882b8b521812104c523120620b441585330a7a150c4c58a5714aa294c5118601096a49ec97b82090d8e46a422c95a51196297a4c5c9030a6614f42a18a5714aa2c8c52948819316297c99787671101262e3a989032432262c6ab8a23049a2d52481c9bb14b6240c2a489b293772da43ab8938936b132c4e749b3a546552c29f8ad2935f001c52c49ad8d4e26a2294c9a7135214a44d5c007155126a60038aa0934f14cc29e89a5800e2a724d0c4610cc526162ff9480905f001c41742d384da0b4a4c1c3eb073a4ce24c0c6e90dce3df47d382a71b5125fe88c836892fb25f479d832b1c6525f619883251c6925ee07784b91d1525e60038a2092eb0bec953496b91fa3fec80186e7200923f647e86eb0dd2402247ec8fd1ff91bde10f8f750dee358a1c6c17f071922de2d885af13251fee10d82d12671199645b831e832b065407e85530a3117a63fd86650bd225aa4b8c10b021e28ba4b6c00714e125a6003890c92cf001c4834203830e080a28ac51505bd24ee56c893b07c92596223844509490d2684590d5004a0fa41b0834892c729f455b841d1515229e4538b6e92c30a44540495f8bb6172c278831109dd25761488a2692b714f455249598a36147424190d892af0e2c8a7495589ba28124a8caa50d462ae24a7c62f06cd253614e829b0c6e00541b3494b812e02344e0802506ba0ea24a3c01f0026002c00d8940928b14cc2a4890e92871bac7f14941a9ce511249fc8f102a624b249dc4ef256e13c249bcb7b0ec924be03890d0925b18e431f86db0a311e6e0e8824d0f3524ae8ca831e923f09344e4491d82462b3247ec6e51ffd23de30993b516cd227e34a85de911315ac66840d981b22db243fc53d0a66280a430c60116b216748bd47ed8296097a1a7c7b9069d1a7e8ab87ed2bc9038e09a80e285770aec34f4177805605da1ccc37307312156015941e909f00aca0c484d8f4a44c2425c7a526191fee09987fa81c3052444f402980520382424d3051111204e2c291f2900701c48be47dd80e256ca1c7c071071d100e038840287f301c41fc43fd80e20ff23bdc7290df91cfe03895b48e6f01c467f4717aaee49da0d7c01d035d1c4600d87dc887f10fc63a470380e24f0237fc7371d9d1a7643f932a8347184c0d1467f8056506a321cfcd24c917b6182925e87e70ae434e43cb8a664122038c071000e00ac1e583f3151644542cbc767156d0fde2d485b113310f2e1e5807107ee001c1f98597236a2c6a2cbd05d1566445454443ff821e534a1f8c0ff1e450f2e3b38070831710640c5439b800e213a1c4c00714f90b2e0038a368443001c5474211800e2ada106c0071465065e2e59178831734d42dc85b727c103460038ab880e301c4015876e80e30834038802b093501c60cb80d1000e0834038818b0056266c51983ad0c8629f20cbc0d1000e0834038818b005628cc0e0873e81a3001c106807103160b84015884b151608843998431042e29f498d840f278e03420c5c02b15160fc452d407180e20834003802b0776266a038c20d00561c8400383b91492501c5508389155e17b4a5b87410dfe1c0c34c840900e20ebc53e40718b5a001c015884d1092071495e81e90316065c038829107361c5c3bd82cb04220f2a1c4c02b22a2452c0c389a5152d08361ff867f000e08341d68389146a29fc20881cb298a16e430285a90c3a2ac429e893b15450e261d68389082a179c003861b0b1e16a43e9871314b216fc49d93eb14a90e262f38007144e103c30d85a90b5e165c5778388841b001c1ff867f07e2083451a8a8d228a0ebc53f420d875e179c1f88007041a228c53981cb0c3617c42d48a8512762a22106c5e7041a24ec9e6892887ff001c33f83ff146a2674258c1c10b62105430243ff8e220ffc33f83af078254ac00389870962190c4c7467f877619fa3a1c5e3226919fe38883ff0cfe200c00387429007179c8ab86c70782001c015952b0962186c2d485af1332264c9ea914b0fd73e844ca471187e20b840038711151a54ac2584711875e001c3888743933a29fc2d88007257a4174a1781871562454455147118e42179c8d085e7000e4fac30d89950b5216bc4cc914b1325170674d8ff70aee402a2cccde91bf20c846ef458b84da01bc3e544b193160fc44c8449b800e2ad21c4c389145901de03b864900f6264a23cd1810b8101de0f180770c91113e0038aaa83cf001c51a418f881a58120a0c05f211d043663b8cd906e633c2015c76d0ed60434015818f02820ff425885351239063e0038ab9146a48bc55588670e222a320a0c007031e0504917853503ce0fc4b0c8525025e1b7c47b8aad154a1664294900902ce414a0f3c535000e079c4018aa483cf14d446283af000e24aa0a0c02b0961043624d876b0eda0ff4003802b021a063c036844f03ce11e44298857146a24545379181020e079409f81990a822ac40a08aa288f3063c086802b07fa113c0f3800709621d5c48b8a7108f224fa258c0071259079e00385ab000e079c3ab885b10b2245c5389123156624dc0a08aa483cf001c51b874303cd126e3b6876b000e00ac086818f0962126c1d7858b0b571b2455c458b9022001c3ab88590282162c55244b1889e001c0c7806d075e16ac55884b114fd) (q (ReplayFast.packedGroup 6 0x9ee13d812e85130b84144428b85c20a2a143c2e1050d0b5e17082d68d870b84361410385c2040a18fc31f025d0c6618c812e8d6f1adc09746b58d6a04ba13fc27f025d0a0e141812e862b0c5409746bd85c21af2201c2e108050fe617083f8866f0cdc09740ed81da04ba079c0f3025d0b46168812e8f771eec09746b98d7204ba244c489270a04ba07bc0f7025d1096927843303a2093421292f30492048c0e1836907624a6a4dfd0011d2e0dd47aa49bbab7600924d9c5fb0ea126be6cf8a6c931703d444a4589800e240213bd3bd04ed15b62c4856c85a7452c54b401180220b4a1a4c0110691062600881888f3700443cd4973802256824b7c0112651252e008894a928300444a0458b8022162a1e4c011079122ee00888ba90030044400477580221dd2264c01109911cc6008873087c700441f1438780220e1a233c01108cd088e0088222835f00440d7405180220142069c01101a504f6008813c839300440e4481b8022206a4b2c0112bfd24fe0088c2c92730044981492d802248920e7c011039d24460089414920700444e048f18022492a477c01126a9233600890d4912b00448e748658022421a42dc0112521216600891bc90af00448b948538022460a422c01122c120fe008908a8f9700443e54837802241b2419c01120cd19160088644804b00440124831800e299a417cd930dd23652416d4a1154520ae31994d6905300444884185802207ec0c24827836206d40269358901710d4405481180564f12405d5d1016d201e2fe944a8a131d9428493f88feb1f5418e47ef800e28b23d2c0070a25168e00885a30b3e018486a909900491bee00885a70e6208dc84146a1a5e644641b382948c7f33948eb8c768aeb31ac2ba422f8c7e3ee411785771d1918fe1738eb4870701c41c1458985d2402c1b88fd88adb38141b88df48ac31a842b085330a6e25ca2b0c6a112de1524612422f9f6237b2043c007106902162c480850c7e001c136826f106a021c41382950eae2162043c5e7000e10544058d570c3608042df88590b5208bc2b08733108a045c41d856b19a22102042c56d0782021c00386410042003c00e826b04de005c41786fb0c620ff40428d3b068a1d848098cbb1f251bee2c480872bed15b62c4856d114618fe0438639800e214a2b6c007104d021e0438767000e162442c818b104d021e3b3800704da09bc0438859106a085c39683ef085a47fc41840878ece15b400385890042003c00e801703622c6c82e80868adb15b400383b5083a20c22c4c58911a118c6135826f086607741d445eb87660cfa2c4c76b0ada23444178007005609a4010800f003a09bc00b8589010a0ed40d88ea08b13001c4db876d10a515b600388588a3309b41349461259604ba18bc317259204ba253d063025d1126315931c845f57c411744478b924bea037c01104da01ba222d32b050e011c18d439ba8da1bec3a840fd8eda029e0038a6c8047072c208882a803f131c0df40198a0a4ccc1b9940e8023004400c801f0eda1fd200fc39b002203f400c854f0a3218fc31c87a50db6111c5ac8445000e20a420a801f02a20534a7584a70a8620da00fc39b0a321d8477b8feb0a86225412c40198032007c3b38007002218fc31c885b127e1b6ca7f401f80321d9c496801102aa23c200cc0190ede007c9ff909f037a001c41f88570be220a200fc6310c7e1aec00c839b002203f42228449088e007c0538007004620fc9a1853d10c9029e00c8589002203f42a9839b000e185c41b40238c6218fc35d8007107e473442b401f8c6218fc35d80190736004407e84450892111c12c91550246001c29087a5106e20fc42b86c702ca05a4351920b1b0a12447fb401980221dac47740118ada0044003880680231fbc2f587ef014e001c0c3881100460064008801f010e15b441688cd04aa1db44198856919b20fc222863f0c621db442b86bb0d463cac79c483397061dac41989b710b520b607e854d0ed624b2408c4450b0d1fbe00387ee8bd70e6c2c485b10a921862053c56d01fa004400c85eb014e25942918551073616242d886188bd7001c2b680fd088a0044011801f003220b412f8811291e06cc043883700f2151c6a185eb0a9a20fa416c56d01fa11140088023003e006441688112962523c0d98087107e39e441b48cb8bc616b430d456d800e1fbc2b6882d8b1244d41cd456d905a001c42b80fd0ada18fc318802b296220fc35d86a3077a230e19f8fe4905b1db41cd873b000e23322b6c0fd0c1e15b4223882d110307442d3482d84b61894461431ba2d60c6c097433b9e9a3d741b98e82863b0c746eb812e867310549c142098822551a097c007025e082420a8a22841304bc104840f149d0826481820904a2296c19c9181020e048c52b898b26f50ce668f812e841304bc88c8d1e825f0cec52b820914b6240c097855b14aa2da41e98938825f082452d833b14ae24e4481812f0a6a288c3b5953714bd04be1048a5b0676295c09786cd16d104be1048a5b06760ce449c873b025e14943b5907e8677082452d8903245e288c3b58d5714bd0ce61048a5b0ed6297c19c8d5714450ce64818251245e0ce42978a56841322041048a510676262c511853d0a862954529907b020e517219dc53314ad082619d8881041257da19dc8810a46240c2998a570a7a) (ReplayFast.packedGroup 6 0x1954025827d001a0a041b486f101a613fc0ee83be89ff091494d85ed09fd1bc611b8151253613fa32ac11b0dc203dc08f87610c262254012892d02a215c418d944f103512be08d811f02121d843ae82690c2657945bf8c650cd612bc012892d235912be08f8269001a013c140882902a6447a123c1090ec211d40e1826920de19542ed84b90496091c1f181db03ba011c25786f102d20a0427f83671b451956084876104d2184c32a80090026076c1f1923d0bae1b8485f87e28cab04243b0906f08ea070c134893f0caa0094378828104fa4e5c4138da323020d9a413c6e10fc51bc63ea87e30cda4e5c36e82b10d0a0c6a32ac65504d204243b0906f127e1d7423a81c300160854a9388750f961a44632816903ba18ac27f8da3149e0d9c1dc8a148cab09a4084876120de24fc3ae8613095e1f2c43280250b3e16940ee82312a4e177c5bf85fd09e61eb425581630142270c3ed84ff800e180c7ee44af84d2013c52d88290cbe28c418244758212153c09184b516b24bdc2d2875d0ec2092c2e5821514a908be32f8a3083b313cc278865f096e1af2084c22f0eda209c1178109009e011c421804b001a180413480d30de21d2c00384f309ee148c257865515522a5c0ec847509fd195600386548de3001c1178109009e011c413804b04d2003406989d31582210c4b2897b133e265c36686f09587299433c8a3a9583013c023884312ca0ef432a46f18c021bc24e9c22f0212013c30080471086209c4b281d90de31bc434b926a92f7259432a8aa9152e5244524496591222aa42978a969123150c2998a92904f042402780410ab212b229ac533154d076655b86cd1551042611781d90ab214d408489650ab204241348ac30772197c145410993ea042414345358ab2180413486130d7203dc50389d312f61f7c2e984b7125a47a43dd86d9060225aa117c5350edd076641382690c02076411786b901ee281c56184f709e620842e985db09721d441fa8269125a148c3098891051a18ac560811f250d2b06003892d0486093432a8a8b156e219c5544a9d876610da448c3bd000e148c1d989630cab22dc30f422f904e07649ac860104d22a745b18ac3051e0a1c315862d0db22b043a3822f097203bc27b422f95820ef45618601125a224427b84f30ba6176c117815502a60b6c32a45c19f72402c1738e0487cf3eb47ec82e71be908be291892d000e184c1f1824307ce06d40b4822f155e48644cc422f845e1702448c3f9042e56f44b5814911212b063008ac0958718040388ac18ea2470422388210292057c0778abf925a090a54ec65f13ca0ee414545f5800e17d2478c4371129076630082510ab6189a0c9c19303b210da413c2690f5a23243b7915111e2006c10a879b0716209a478c7ad153a23c2555c48721212a768a885fd0cc22a741e6801504f60ef49884a9d93ea25961dc89c291e309a449687ad11921dbc2fe856b0cc2184c4b2802513ea0a3410986b9066e281c4789091199e2a74267896a953b23243b784a701ee1ae430992ef0e8e0b7c18d48f18c6a12dc4784a5f842a549a52ecab914fe2a7c4ce4a5b808e01040b74a598ce2191252bc9f509dd29563098ee304d2009449f804f09e1294e1c5837f24251b0ea6f86c294a305c49df816e949f10c44a042e180ca009216ec2e105b91fd617087f494730b8498b4a3585c258ba1c1c2e1070528c617090d690570b84415444585c211123fdc2e1266d04be3fd812e930b261409749d393a604ba516c2e125a50046008812e8ccb19940974349869204ba4afc95f025d28ae966812e92e725cc097492b925604ba4aac955025d251e4a3812e92832504097434f869e04ba34fc2e10d3d288e17094d8943f0b845a5480f85c2203a45dc8bb025d228617088a0914b0b844524a1d85c24f0a50dc2e127951dd63ba812e86f30b841bc4a1985c253da409c2e1102514961708524942f0b8465c437d85c20df2111c223025d0146028812e8fb71f6c097481b903604ba4dec2e1137907ae17081ea942b0b8495c4a1385c2541a508c2e12525283e17092fe90930b844244a0d85c23c12505c2e1248d1f3617087cc8bdb17b409742d985c20b62504c2e1214108ae170822a940f53e40974a0585c247ca388c2e10e210f9e17083e6918f0b844634a0385c23d7a34ec2e10d390cf6170833c94030b8456b47af85c21eba4ffc2e116ed27f6170954e93f30b8487b426385c2098a4fbc2e1165127d6170920893e757b409749f185c24a724f7c2e11a5927b6170956a8f2b0b843ca49ebab0604ba4f4c2e1253d279ea5a812e93cb0b84a23477985c21de24f1c2e128d12446488812e93bf0b8491d47d585c21f524eec2e12501276e170933493af0b8499549d585c24ff24e8c2e11add273e17090fa939b0b8487f49c385c242923acc759025d1f9617087e4906720cc09746b18d6204ba357c6af025d27061709054861f0c3c0974311862204ba182c305025d09f613e812e85030a04097428f85c20a3a184c309025d0c06180812e86270c4c097430d861a04ba1fac3f5025d0bde17b812e85f70bec0974303860604ba183c307025d0c2e185812e85ff0bfc09740f981f204ba17ec2fd025d0be617c812e85eb0bd409742ed85da04ba179c2f3025d0bc6178812e85df0bbc09742d585aa04ba078c0f1025d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31cc63b836f19b1102e408861108160ef4acf82d302e60c3c18480a7155a35740fe819085a7102c1de82d300e2204419486110e960ff4187831306120f3c1eb953d129a1d9434287930b4e19ac36e91dd149e145c28885df1036457c0fe858e903705c477d880780560824418820c8f270ef40fa8d5d1559102e169807110220ca4308874b07fa05cc18780a7005609640c883cf07ae54f420585a503020d9c0f0944b27f201842689200832323ec0c8440b80e20b4c1df82a50056096440883290c221d2c1fe830f06260c241e7953d0eca169c342866b0dba477452785170a2212145289479058a494477642d3902218443a583fd02e60c3c053802b076a0ecc2178259100e102c1eb82d30e960ff4408949b0d0a1cd403883290c2205cc042802b0b4e513c40d86dd0c8a144432e87930bbd102e05383a90816567a403c02b04b2029c1d083a503223b3400382091da628820c8ce6f1d0105ce17e830f06260c24038802b100e23640da89d9157209643a5881107fa1844194949b085e1a140b983a102f606441f74173876615acacf802b2122513c36e943f149e145c7858173040e357448c89349573201c03888d9036a15ac015861303ba1d2c40883fd22ae44648c08685289e4cb412f48d9876a201e1878309100e07ec0fc874b10220ff48e583bd11b22ab60038a6384122882403c74b00e20bf41878309014e00ac1fe880710220a5412c8114900f06d4a2f88072625246610489192a962af252ac7f905451e4601a90c70f7e1e44074c00701d1293e30794a689a313842684a158b3a15bc338881a830701c41eb818306c5281e01589d293e30dd473d49d383f209624c5c98b1ee60dcc7b0498b86ea0dbc80c49759d463a1c1b88eb292db22140a78d5c919f233c7bd8f6306e63a22467c8cf20360dbc75b49639d8e3c241b88f3292b7412c7b88371202d248e003802b12c5233e1b883751d4923162ea953d07dd219e1048a2e906315242a189228fa7001c4b2458f86120c4c0b7440b990231bc1b78c8e85a73204116cc6f06ea329a10ec071041f27c43168974841308741e083fd0ece08741e083fd07f20824107840b000e0b4c8c48917045a1f4c08b85e5155a281c55242d383160826104802b07120ed410e802b000e44e44cd421d843a0ed4169421d882a0824418800710ce29fc10e873300560e242f3905d218a186c3e98a7b14f2163c1008889290a1a8c53b421d8412001c10e8a8090cf08240158389000e1d9c0c58a80906320c43b383fc9063001c6ab8a8e85a70b4c418800710ce12c44cc4867a0ba20c64338767000e029c015899b155e448c55a447380560962169c473106208240158389005620c4114800704b2266c433842f0ece1054003802b156a07045b285b9076652145248f210f4a19e41694867800e00ac6ab8ab69087001c54048318962001c0c5899f0ece001c4ce85e7000e00ac30b8993229620a63f5932e88e7105400384728c53001c539447388e626442d881c10c0911ce003802b1515082600382090c52062c2398a4d10520ef44cf4829aa6a18a2239c6290412062c23981cb08220e440039111151e0fd455c94ab12c24662314c2090396001c0158629156d144e0d380248413072c2088007005646342dc876710522ad4a428513000e20a401580a70822072c3b38ab5231a16e41048707155e08040388329111225dc55448298822072c8c685b9040218744148071256616342d78329000e00ac89a853d106225944448a90906301c41948007005620c48a58528906322244869227231e290a414c41103964acc2d7918d0b72187482e94f3020e001c54a853d0a6606fc83d8aa688e711cc3cdc767080511ce239818b0396104400392b3231a41742d785b915662a6c8a5895b0c39165e003899e88e745bc20180070056165a053c071005611cc05345b593ea13da239c00700e211cc53788430b6a29943cd896d22962314533479b800e01c42da8a6510861e6c8a588308f3701c4003882908e60ff4537843124fe1b1c46745b580e2001c239847514dd11ce4148071000e1e6c2f18a6b0ece25b42da85e5106211cc53183f9229629944338a69140e552c4824473a2964d6458d804d0ad6021410b872d27e6222425c873114d2224423991fc8f3720a43098071010a262c10b83f50e5a210c2b585ff16364d6450292ef0e9601344fb89d3034e1e6cb0f89e91e89274e0388007234226324c5c071000e298c3b3911512d925ee5338a65229629aa414c071000e25ec538818b105125ee00380710ece29bc414897b0b1e16a42d78a6b14ca452c2f88a6692f701c4003889f8ece52ac5374843800e01c482e8a6a905301c40038a24904f10c43af889e8fb7001c53146ff9c9604d46fe46f1800e2a2a32ac65f0d7912be00383bd116d11d62f3861681a7042413480d300e20ca423a840307fa03dc18082f5061e085c21887db248612bc08f812303861a840a984f3009e00941ae931b0bda19543758f8d1f6a0c847f646559fd63e2c1908fb28bdb3fbc7c783211f6d13fe80590010dd6401a257d181247a41bc2d2836716b2070a23ac7670211091e37f8a0881a704243b381090ec2091c08d80d30faa08bc23a814502a20c6a23ac11f04d2262c44a92f3009e0c6c0aa882881a704243ae8761048e11d40e184af04d2) (ReplayFast.packedGroup 6 0x1aa606f856b24ca167425585590aae1aa485883bb15591aa606f856b24ca167425585570ab20af41de8a6e8d3716742ac92de845b001c55140df8f220e2c34d80df045a167418184a902b2309a34dc6a90f21037e2ce84a90f22037c34d86a980e23372262cd0d0ad61e6438f81be81bf1e44116807101be09ec2b586a9037e1e6463384c5298e33b23cccc4918bd1aa63c880710e3d037e2ea85c50ea2037c38f856b037e2ac43548d0c81bf15ac38f81bf01be317a3c8cab911d609a44ed8ab900821674252879905ea2b0c01b817300560a8456081fd02e61e42561c5d70ba615c4046814f019a0092560c25f0f211e6655c8ac1013e023c3cc8c929583167455c84a5192605949294ab98b3a12a2538cc5518d20dcc62e49e598fe348c1b98cfa8f23315c6508c99098e1e424edc59d13ca0c0c4ed84a893cb16744f284a894df097c64449e58b3a12940ad822d184e0c3466e422d8b3a29bc2ac8557157229c44f287fb0952028c12f822c93cb29c455c85d30b3a171427b89e5008212a255ec2bf06811e4662b8c99194e31bc05a879094e329bc2ab85590b3a0eec53884a89573174c2e28ab909ee0c140b98cdc957309a42b8859d12e62ae404784a895730c3453785570ab22ab612f8c9294e3097c0208a71155a0c0c6444aad8ba6171427b8173192529c62e985c5045a13dc649807113c929be2ce84a494db001c4cc4a6b88620422116c22d14d64afc0388c92845b320464980a7008a08b2535c87d01fe3282534ce8f05c63a12486c53d0a92243252bcdd31b7e0dc46e345078a0e267a4dec9e514ad1f5e53490ab137a1afc3a287d694d31d24276874e94cb12d4532451fa0f6251428f4a678a36147424186da94cb146ca8d866b215128967238e450dd2390a4f4d2f312de21924a2d0dd0fc900be2488ec5005e58b2482ca25128a14dc55443f187e23b7419092da8b6b27a448285b494c3419443a892c8e6f1cdc4504a25928a244a4c6c86b0149235646a8db092f7158464e40fb984e03ec27680bd20ae1e563a289bc85af197c025828a820b27a41ee89e90f2a041416b494f826603ea144c287051200344a7447788ee3f7248ec4e5184d24160f5800b2aa5227e48191ad0049149e2938415022e3e92212c007113e1094536489f800e417445a8ac512f510963b580fd800e29c407e8d57144903f600380fd131a247453685b10c3e14f42a485430a66299c44f8904879710c497c40fd800e0f2c482842514da03f4917936314de29a453386a32129109600383cb120a109429e85430a66299c44fca65164629a2212c00707962414212889f14d1109600383cb120a07441269125010a109404f92a314d615ac9a491ed21c61cc2212c6d10de60ef456143cb800e0f2c530842523fe29c2212c91d0ece001c2128a6c923b001c1e58a6123fe1dac538489f83a2001c126922f123a29b45568a64884b001c44f43cb800e2b045388ab9230210941e58905157a077430983b504be1b3c20b8ac9159a151c53291dd0bd63382566d5992bd2145c68a85a6959329c43678a690dbe499a560c42507961dac0c64ab995821dac5608007079624145368767113f44dc5374425a2321f6c2048abd014e3c421e5c007084a29c455c8007084a29c455e918122325864091815314da29a436786df082e0f2a212c007065210944c6889f0ed629b244fc0070b62227a562c5e52a892b060038ab914e12af6003843314e210b455cd1150fb52ab69468085000e552ca0b890514ce048c2a784b5048622c497b925700491fb68c087ed223116fe5578b1b156910660e08419231a16fcb0991848e0b0b8c38246a188621a824c1c72d13052a4e9a2831694a301c41df49a18d6626824d9c02b13650e0e1c182f4825f0fd409740e1808e03824f5cf4506310c569658314897b12f4053413d8c1e04f2281c50313d522ee35a88ba8e2315c43884a21881a1c8c0cc8298863f4d1c18f49bf887a496a4dac007152525d6005897492ff06cc1c74975801e00344da40778266001c03b4531954e14c454a430f80b201ba17ec2fd050a0c3c69b4309882a105c16542fd86120bf24a6c6b909e524d646683ec923333a467585de91f7085c1fc48eb8582284234fc4310d3d0f664f484f4848f0f6412348d993fa05ba0a0c059028120c60b181570631206e053802b000e08245198987221a24a2408c02b156a2adc4db8a7c8157122c05541f783ee097a37fc1ef0fc11b2e42287648b1f0a946ae81fb077d0d7e1de81b48677001c36543139ea63d5c6ea867d1c6d0c3e09b8d26861304e437f42fd91d6392a169c33b05a63a441b88e9e85a70dbc65841f3931625d20b9c07100560b4c30982fd02e61d2c40883fd239656e41da9157079e4aaca9e80d90a2e07ca17ec2d305fa1d2c1fe8295102105ce169861302e60c3c1848071014e1d2c40883fd065210c410b831306be15bca2584d1137d0d7e05380710056163c23c825f02a626fa189c74b07fa0b4c408843122ae01c401585230626163c12f84790296048c945866b09561f4a189c52305a61d2c1fe8217102210c403883290c260bf418783130612021401586370ade512c9fc835f06c2430c0928a55077e0b14152893904be3bb23c9d3a51ac1163e03889c525e625fc1b3440b873e2532169c40b05a605cc1878309014e)) (q (ReplayFast.packedGroup 6 0xde461380df12ea001c8bd8aaf0a624dec5534289814e083c143874b008a503c03880ff13d61d343a3801f048e14141ba83f9079e0f5c042802b04b2097c309815f028a415c4fb83e31ea6160c07a8577098206fa123c1f921e5036e65789f6808b03fc02281f900e227d49ac81b4808b01c43a6874b01fe0a1c107801f0e8e01143fd8047067a036c02383f900e2021430988fb20ae284c3e68a6b07c5036e07f802b05c9011603889f507f20f9c1e785c111d61dc42f685990ca20b9c7d88f811f6a35d415580da803f0fe40228271048e007c6764247808e0cf403887fb054215bc1fc80a7005631dc678837319b22714a9e847907620962022c0a713d6503c022850506ea32b2107c2870e96029c038820f07f20f541238045054215b4656424781fe083c3a3874d07f2091c3098a06841f01c414482d905120ba413882870e961d34053820f0706007c4f2438385120a1c17487470e9a0e0c67982468707029c1c1837319b6091a1c1cc79048d083e038820f05130a1c05383f907aa0b4a143c0ff00560a1c14482e5877a0962144c0ff05120934b0f428987f2184c114828705860af407f874b0e8e1d34015825f026605a40ae815123021d9c00382890ad64d6412383fb05ca14f42a1886123ce115c4d342e580560b92144c28905cb0e248ff8ab685130fdc45a861f20ba2a5429991e7154d0a1e07f834102a20fe4143824d23022942143c0ff0056274c58d821d841200ac106905d125103fe1fc821d05ca0a243a5874d01fe007c01b8c80803f174c2b58071195a27d427b82a1050e18fc00f8ce481ff0874144874b00e20e0c07f849925b227041f843e7814e17041f383730f310e0e1c182e50e8e1d34038849917360ef412381b5140a320a24cc38307aa1d1c3a680a70932091a25ec209124108761fc874d0e8e0a2417280ff043a32046418246843b0a2410e80fe89333244638837319510fc61f882da870703fc14442e987aa0e0a172c28905ca1d2c1fc849905120b943a592db05d20fe43a3874d04e2029c0c88045048e32a41b88c9089330f5496d42e987f20a2417482710e9612f21ebc3d707f10a26144874b0e8e1d3405380711e72328c6508ecb06ea0dc473e8f0d0f2235b482b8499139e43bc1fc479187aa0fe2144c74b05120af477f43f186a6204c954428987f201c43a5879107aa0a241e7839f07e11e463a580a713fe2e6c3c84835906a41745444835951e246c5478967121220d48728a830c2e16dc89049678a924de42c6919b265e2a3c3b38a8c92bb29cc547891b953e2642430c92112162a444b2821710c1144e0d5851281bf001c06f48e182fa49b246bc9f726b121a6106853d0fdd21760b782fd036d2056857885c8fe7001c104895c8fbb00ac524905d148d1f463b586de85c3484c1f182e10e611f3e00389048f6b1ccc3b7479992363a323c8d00b1d360dcc7ec4771873e0acc144473f879e49fa1fdcc870e7e0ba41fd40db8922036a39fcddb1c320b946f740bb818a02ec4f543d18192426a06fc0df122d09be0038a48848f0f441ea82468023513c00840218776003e137800f004225fa38fcfc905c6384a380c0052b091bfe6af8d8906e2366a041c02d01064dba1cdd07707351aa6134826d062d01ae37f806a8a4b001c292464981b20a5203bc077021a242c003807d0c911a7639689ec8d3721f440a466985563cea035c48700d5190e3218f85054e35ea321c2ad0552359a262c2ad055235c2220c2ab1d710de60158c2708060fe412d837927e50fee7a482e71bb50e661e0914086df04ccb0f40db8cd219ec24887cf0fa21ecc3c28ec501b6211a19aca9304cb1a44342831682f333d4659836f18f5043600388f281bf04340bc80df0056097c88c81b7841223fa06fc007120e037c0038179153e23ca0d0c3b5120d05e61da800723fe241a086c925021a10744b3410d924a0ff43918007081a043447c8b1b030e0ed414c88f2821b417406fc02b000e244a039c2b1067d00e60ae961e806f01cc15e8b270606011c47089f91a1a01cc18182bd008e0a2c3168b270ff60dfc06f82dd006e1ebc2b5805d0f5a1c7c6888cf518f6342463681791a020e6401c81e30fe6313a01cc44100720cd43b887b481bf175c2ea870107d901ce15e8073021a037c05383010e7e28640d08265036e0a1e053856f0ae216742cf8a710fba0f3c1b3839f006e318c1908c5884cb15ac02e87ad0ade15c468e89e518a62b1c6908367073e124465f82ab167506de06f82bd00e60c04143800b243e18b417382db006d068650c80a70ade15c41b4886913ca29c4173803681bf01cc2b585712a020af403980df021b275c1824073857a01c41c5837f01be0c1446b8037000e197c14580270ad601743d682651a021c7c62f8cf518f61a742208a95148e02d40bc807300fa068206fc5c50ad601743d685d309ee131202ec0df0ad6017403889f5060242c4053804f0ae20ecc1de953d036e043202ec0df0ad649942ce805d13ea270c1db82c10d3612ac649855704bd017606f86a90946190c16090b1077633a42b580df24ca0b0402784a30f220fec83d864304d2175c2b8859f0f32432417c9527004a01740468a1504aa26e4125479999ce1bac67646438ad649942e9859d0b8a190c18184f48f2315ac2ce8c9b193e1bac64486431941) (q (ReplayFast.packedGroup 6 0x24140c2c889121903fe003802b00321dbc3098045014e01c41fe821722ae441412f815102a6052c09180ff036a06140c6899d11962ac20c6c3f72955061655a899b155e066422e40ff80560064022856b163e52942f085fd095a112c0c28ab501fe2aa20c2c185105a18720c2d52b105103fe3f389a881bf046c1fe8071010a00ac2cf85a5046e24b4350809705de12a44f3845f03450116003804481b7175c46240b780561f4c8a589a6808b00640158209008a079c51985e7076a0ef489a8a6311fe0824513802b14661fcc20791990c2e186425e8533279e219a022c0450056006455a83fd076a0e2405b8431136e2ada05bc045005600641fe8ab5076a02dc5548389081e01c4afd8913102203641ff82c7052902de0158389081e085c0e8861300e206744db8ab7065210c49558765020e1b1c28b83330b4e0b1c462404580320ff402280b7042e07440388085049a440489295fb070e0f3c0c240b7808a0ed400c81d100561dbc309801907fa01c4015832908624aac3b290910726145c3244045877a0ed400c905d148e29ec55885e70f8d00663b38018803f10243784019803202dc06f80db076a091a00cc045016e07440038019003e0c1c18083f50e96029c12680ff0ece181c1da8437123e09240c181550246256c40f89a681ff02dc3b380da816f006405b83f50e761d9c14c40b7a0ba001c00c801f060e1d2c3a6802b016e16c41fb88b722962b144ca40b7800e186c30f85e50a4602dc0df91e30a6902de291854301fe333405b899481ff269c8a58964816f333454891130406453a022c019003e0c1c3a5874d0056001c1048a33008a261c2d8905d1252186c30f85e50a461fbc8a591e3097a14b443340458ece0ed4107401f8ece0114003801907ea1cec05b8209053228a44c38a37003e164a05bc04500320fd41da8288808b03fc3b381d1031a001c00c83f5016e104c022874b01b60a8406f824d059a573a07fc18d000e1d9c00c83f5016e104c02282f5058e03fc49183c5014e0d0c1a2898b1502164c4c7418d8ece00641fa80b7086d062649c82c4816f01140ee801907ea02dc166874b10c502de00c83f5008a02dc34a8613000e1d1c3a682350bbe4bbc1d1818907661f720c4c01907ea011417a807118d615c40538d5d254a0b4a05bc0b700321d343a383f5008a062403880a70ece001c30382f50c261d2c0ee818d0bb6085416f857503e60b9c06e81b4831b184c0538071049602ec303869505be177c2ba8cf91a320dc465b4189816e00ac0c68189016e001c12681dd0e9a01c41d983a926261f720c4c0b703ba184c0038019008a0bec17a874b014e01c40158d5d0da605940a5888520de092c95285d710d6162c021831309fe0dd474c86eb1d3502de0ee87670c26001c00c804505ea0fd43a3874d10ea09142ed80a700e2181c16f8575016d011600c83f50e76001c0c48767008a037c14c82d920b2267a16cc01907ea1d9c01580df04be214439d801907ea0a6400382d920b2264216cc74b0e46217c3044299800e029c01586f1156e266c391840d14420a640c385be808b01140c4876700320fd43a580f301ee0ddc42f82d905d208240038071010a0cf4202840d112a28a219ec00706790dde003815f12d6214436382d905d20cf630496050b6e46844c842e9800e267ca178aa485b3001c01586f1031e2ada123c00700320fd420982a083131d9c0228247076a00641fa800704120b2c06d841303120a8406f418980320fd403880850311091e06d8209000e006402283f500e202141238a29076a29cc41a8a850a7e0b62123c045076a091a173c1f907460e7c0f942478412001c123840d01b600641fa8071010a0a8416cc0df0313093407988f081b7001c00c83f500561bc455b83b505b1011600c83f50056036c0038767008a2adc0c483b500561bc416cc41d07110626003801900562adc1fa86f10e46103414c899a808b1d9c06d874b00320c64022801907ea01c413882d9039206d4003818905ce41745594189a0ba0622173c59320ba29b216cc007082603fc16c8a810e460a644c742d9814e0d141bb4045800e00641fa83b508260a8402280de8543001c05391350b7216dc9bc858d230a2a3c1a68a808513001c1048287945228dc123c41d144d01161da801900e20fd40428437041e0ef41268895114e012c022420f8412001c51b91ff144d07269ac819f876642c206dc74b00320c6406d80a700e200ac0038209033e26bc0cc85e3130e1d9c89a810d02121fac951419f800e061c0cf8b1b1331067e0c380070e7600ac3b38b1b003e16fc1fb93792342037c08495868313001c58d8a8881ff001c015895d1515036e0c38b1b00320fd43b383b501b6001c5448ab3083a29ea06dc3bd014e067c3b3801907ea104c038874b0632229c21b8ff306e63f5a022c07121621d9c3a5874d010a00ac30981d1242606240ff8041051a0724315862d0db225ac1ef952300ba169a00fc019030e0fd405387671636001c1048a37125228a451089868033083c14380ff0e961d1c3a680a700e2007c02289eb01b6006450381f90c2623ec46b81b481b71d343a3874b050e083c07f801f008a503c4f583f9014e01c41eb83cf048e14141ba82891636036c053837513d63d4c2bb82a1041224a2150c02b1032093408389dd0f36) (ReplayFast.packedGroup 6 0x43412f8913054212c447f42a18032001c95591192bca455c0838907058e1b1c2be4299803216843078d07095617ca14ac0191fc10a2600c8cdf19ba282a140c01919be4bba12ec0191e2d091e00c850084830064266423b87720d02111c94516be1b7a10ec1f904bd083eace8a1e8413430ca824205925a4fc2101c159068107ce16088b2806700cc3c941e584b2042412f41d790b647ba0dbc6370c5e21643dd402d805a23920cdc2bd1735066634586bc80570664015855d0aaa157a015c19900560c542fb94df0d82066c0a8874f1462564c3b5802b0339066e36085f729be00ac306876915764f9c026819b062a05440ce851f08da13543568a66833b1b7c2fa8496833713ac50b4199805618341be961f062906461b5836705a20a04012418d8dee058c9314189a3ba174c9194173902a169a096c357004904561608a1c82270aa47c740ff8c5a286a07dc9431fc10376023865f01f5036e0da914b0ddd03663a488a0816f49948ea87ac814f1bac7f2407180323bd2022c3751d2500ee39989ec803300ac02280b704b2006420180a705ea0c3406e827d04fe04b416082b30226036405b8045003201c4015876f076603fc8a3876101b6087408a86110b0e453c01d85cb033202bc9989242825b029c06e82c101b202dc0c4830d02ea217477d812d2226201a089c0a7008a0e3405380dd0566044a08ac16b040e06da089c0a70096011403880dd01b202dc00c808502260ecc08a840304fe2764aaf92c7228e05cc3de83ee82e720fc3358b7a822b100c17a411381ba036405b83b301ff574421a8ef681bf183c08940a781ba0ecc07f818901b202dc06f80a701b203fc0c481730632011403890f30229037e06f8071014e4504405418385be1b8496a40ff81fe03640538e7306ea3c0a07fc0d91d79037600c840300e2011452880d9016e0064053802b0ede184407f83fd04b210bc0c183a50816567c06e81910bae0bd492141838056096476840ff805600643b7804514a2036405b802b07fa09642178ef701be0c8477040df814e0bd41ea811481b3037c37c80d90312037c2e285c3066e567a06fc0ff008a02dc239818905de05cc7778edd064a3cdc06f83211e4503fe07f818d016e00ac022801907fa03642e1818905de0c1c19b814d0ede4c840ce8a510336060a0cec071010a2944217894a831b0b0c02285eb14a103fe06c80ff008a02dc239807106a627640da85fd0afe06340c4830102e6198c00c83fd0056061c2f08307010a1dbc3d28a510e6a526c42d833f0262067430e418d805602dc0c48307066e04a40c692611c5e37346a98135036d03fe05b80ff005603642f081b7041244d4106418d8056148c40391130ac103fe06c85c50b8606241808307016e011400c80a700560cdc3b780ff0bfa161c1fe82590f4a29440c8949b0742169c0cc816d031a145c4d341998b8a170c2d385fd0696293c24e8cce81ff02dc10e40d9805600640c480d90ede011419b8a51016e03fc0cc41a39aaa2d4c37284c51d950676015852302da082403681e510fe26c206ec61107520374acf91e50baa4e5c3b24199a29e060e0538209103624a438381e681ff0ff43088071085e08140da40d9808a01c407f8183033203fc02280b7031200ac12e8301060e029c038833f058606dc0da80d9159e258a0ccc19901fe0064015876f008a02dc12e818906020c1c0b980a7096a067427b804d034601c4399955f2aee45ea0ccc0ff0056011405b825d03120c04053819d0332159c2f48962833301140c4802b01fe0c0405b825d033201c40da8b8b02f650fa0d1c33f0766202a0cec071030506660538071005615842b18963030705fc5c540ff867e011401580b704ba00640538189060206443b78611060e05cc03882c3076654f40c183fd06520f3c39f85df01fe0d9c9fc850923c6444c2f4818d9e6627c476340ff8c22006c0c080ff22f62c7a0c4c019080503fe39986110ae206042ef868f0a22169a06fc0190056346a06cca57027635346a283711ab102ee2ce856f14b102de06c80bb016e00ac00c876f008a01c404283fd08060ca42189181247a41bc97c81db1222037c07f816514a210c491e85a50b3e4be40b991810c2601c40428189052a0c6423c827d0a121bea0c4c431042e0bd498d82c481ff0064201817307fa0114053807102de4a5c1df82c1119e0f5441840d98a4602ec05b802b00321dbc0228071010a0ff42018431230205cc91e906f25f2076c48880df02de03641df82c1125a0b4441840df866e294206cc09514a102ee05b802b00321dbc01592ab07f902de00c804500e2021405380ff046e07740eb83fd080605cc1df80b7252e0b04161819101760f54496803d063102de015804500321dbc00380ff046e07740eb80b707fa100c8ab80df0482076c113807103120bbc14a80d90a1e3c7c76c83211dd5062611380851df60b14287827d01b2088a06fc22700e2021408d812303861a8417782f512da062401589892432292205bc0ff000e00ac00c876f008a090411d82370b3e01c4042802b07fa100c194915702e602dc0c681230386037c4b2418d8a46244c48285410a8e27a44d48975152d02de20181730c2601c404280a70056152405b93f5031a23cc47c9123122906362918123112a25d444840b78056063409180b6831b)))) (q (q (ReplayFast.packedGroup 6 0x6e60038a3e836700640d986b9062e0c7407b83968367006425380510d720c7407b876d084a06e412f8019010a0ed40d98ea08373109400c808525ea0e740d9c1b706c904a65a989810ded02e63b6825e80ef1bac000405180321ae418e80b900a20064042897301f206e43dd40518eda0eec00c86b90f761ca409480b9063a03e407b825f03660a5c230845700a249441dc807680a3184c00b81db15560142094c01901721ae418e80f901ee1db412d812912e61eec25381b70b9e176439381b9077606cc14b846100a2137c243909103be4aec28d821c8373173c0dc90f11342074c555885885171ae4145831c8253006435c831d017204a426f82970776021214bc0f9227a06ca094c6b90eda006400b831d01ee096c078812911a20a5c2a187cf0a9241ec485429784d61e74775428b81ee0cfc18b402f855600ba05cc76d0171087621c841f0dbe203205cc767017101de00c80771a9d02e600c817d0e7612fc35c831d01ee03c400a817f267202e410e801902fe05f499c86b9063a03dc18b92f30bd610da05cc01904b604a421d83c306723b9c7618f231c561a0405c82ce844b193c15490ea8407056c4524037806e197c0cc87370b69029e0038602810700646e14075803211dc7c3406980324cf47f1403188620f8a016d15705bd00060008069006200b43b58007122e1db49d589148003006478c80191fca0a2c016825b000201a4016807503a225a400389130a7a00640168d0d206a159c8ee856280eb00b412f40018032029c041802d04be001c00082a51185000600c8069005a078c24584bf0b12028c6cb8d25000240b43c187a10f160a4c0018f6b1c1e137c1818074814f006481c408380d200b44858007116a244a03ac0a7206901ce00c804701f2277c18b406980323f9400c8075003200c481f80831cba01cc7078069005a3434687813b206a3c642878b9d2086080c062839320e6002440042038032408c7cf83211f89020e00c80731c1e04d403acd97005a0b0c19f407380320b4c018903f0e163f140348f9f0642408c5ce83231cb901a600c8031207e00b49cc8d97051601a403980751cba04d47078f19003200c481f93991b2e00b403980751cba01547b590390c9e0cfc152820304be078c041848b0922222c2b342038a46213a03ac0190cda01d4305831c80d30064018903f2732365c336802d1a1a343c81a813b0272383c72e8f190fee433c85b822703ba40e42498069284e5292034c019206a00b412f90890a92014e0038a9680630bec018805305160bb2029c01900623f1415a82b1059100c600c8f6b0062014c15280691b2e080c15a831e840700646868d0f20720aa415d8f9e80d30064156903880a700647f280690516014a034c0190cce40e2029c019207200640348203063a03141128d9700623dac0168d0d1a1e193c149879f0f521eac3e1867b0916124481682e70ace136c2678053052e177c28a93f30f690a5e00c82331e31014e00c80c5005a34346878f432976014c7cf8297065e0e4481183dd08690b9e1748030840700641128d97006201a47b5828b04061ea43e190390c9e199c173867a85d3148c42a42e7803200b424893252059089600c8069005a0cfc15c8f9f064a0cbc1128fc485930c947cf426380922772034c01900d23f92101c019052640e2034c019040639741648068840700641318d9700d2397410182b9060d098e00c80691cba3dac01682e70682309c15284bf05d2098c81c902d0c9e199c24895151d890ba600c8e5d0d8e00b481a951b027213f4003890e85cf0064164c2f105cd0a2e016961e80d3006472e803100320c7c0168069054a0cfa034c01900d240b481c8f6b1c1e0c7c016828b1b2e04d402a84912c3e5612145c019063e00b414582b9067d0ad6016833e851700641834069803240e418f802d00d2365c25182c316723c62034c019005a383c09a8f6b01660c7c1988f9f056e0d0419d40318032417a016c01905f60b4c0b495bf00320b246cb82d305f60a2c81c80311ed60bbc72e8055026605a481a802d173601a415b8f9e80d30064145903900623dac1778e5d0592365c02a813305f60b4c0b49035005a0c3418e8069101d0a2e00c903900623dac17d82ad0679039624784c326ca55ca034c761065a408a018c01900623ab417d903900d200641778e5d0592365c15a830d1c1e0bec330902d092255cc3c187b32c560c62034c0691f3e0ac41e6406985f60d1400c80311d5a012c17d8067857a0a2a018c01905f60d2c0188167273256fa018c01905f60d2c15884f920723f141868e0f00620ad41778e5d016604cc6878d9705a605a45cd90350656124c81f9573272e1e0c03380690f161ecc072962b097e0ba4816434b80323e7c17d834b068b0cdc1a2434b83360bea164c01905920bea1a2c01905f60bbc72e8b9b05da1ff215ac01905f60ad419ec2c91b2d0ad600c903900320a941778e5d05f60aac7cf84f9056a3f1218cc87120690c4e1bf840a861b006443782fa860f0cc47cf42b580320cac1918327207e3e7c15a902285f700647f242ef80320bbc00c903505f6029c81c4301818a04c403094a485f7006443b42f5800e2a42177c1531e310ba6848926485cf0cac7e242d98032056c9b3831e85a7006478c42c982c63c62163c01905923ebc3bc8fe48543) (q (ReplayFast.packedGroup 6 0x203c403840f091e001c137834d0ece292c40691570d66085c218861103a256e440c833f072617ba1a6c80f100e123c003826f0372202c4c487671496179c39091350b1209341dd8a3b069a08042de95d9020e048c9af8a449017123c003826f2a56202a407c0070ece292c247826f076a2036a95898890171d9c525448f800e1db43b5848e90131d5c525448f94961d5c526445d852a0c84247853480d301a41cb43a188e611741ba83a08b6f105c36786090b6e44d2403c0071479125e0b0815d056906ce0b481b285eb192424b86e90fcd015e29e854305e900be02b802e9003096c03847fd84b201c20c6c18d11091fee5ce851a8fef319418e47af93861ebc3a341b78dbe25aa00cc019036d0dee00c837a8feb00644f047f180321fc207dc01901f5067600c819c8d37006434d44978032125a354c0190d511d8e00c876282f300640bc46ff80321bfa3f9c01914d10cd600c8334873700641cd471f80321c7a132c01904c91f9e00c88988f1300643c447e3803222e23eec019137d1f6600c89348faf006445f47cf803227ca3ddc0190f751f2600c87f48f2f00643cb4445803211123e3c019105d1f1600c8baa8f87006443d4519803214623dec01913091ece00c8a2c8f5700644c14665803219921a4c01906911ea600c893a8f430064515479f803224aa3cec01912a91e6e00c88088f3300644a34793803225021a7c019069d1a7e00c869e8f230064455478f8032225a3c5c019111d1e0e00c87e2878f00641e3477180321f623a8c01910451d3600c886c8e97006444e474780324a1239fc01923811cde00c93928913006424447298032231a388c01919a90c6e00c831a8df700646d143c380320f0a37cc0192c4d1bbe00c90408d670064af246a18032578a347c0191d411a0600c95be8cf700644f745038032140a32ac01920ed0c7e00c831e8ca30064a734649803237aa18ac019062918fe00c8d128c3f006467b46198032447a305c01922e9181e00c909c8be700646f045ed803232d22f5c01918c117a600c8c5e8bcb006470645e38032342a2e0c0191a1116d600c8f688b3300647d14593803240822c1c019204d15f600c8d028adb006481845618032395a2afc019203914fe00c8fbe8a6b00647ef453180323c4a296c0192055147e00c8f988a230064680450980321d42282c0191cb1140600c902e89ff006481b44fd80323f9a27cc0191b31133600c903a898b006470844c18032397a25ec0192049126600c8f1a88f30064659447780323d9218ec019063911ce00c8ec0862f006418b4461803236f222fc01918f9117600c8e7688870064808442f8032332220ec0191d25104e00c900e8807006466f43ff80323f721fec0191a0d0fee00c8d0487f3006480f43f7803240321fac0191e210fc600c8ea887df006464943ed8032313a1f5c01919f90fa600c8c9487cf006462843e580320faa1efc01907d10f5e00c8fd487ab00646c743cf803240ca1e2c0191b290ede00c903c874b00647f443a38032366a1d0c0191e390e5e00c8f86871b00647a7438780323e6a1c1c0191c150df600c8dc886f300647b343778032364a1a5c0191d550d1600c8e3c867b006476a43398032353a197c0191bed0c8600c8d7c8633006472d430d803238e2183c0191b610bee00c83ec85df00641f242e980323f1a173c0191c810b7600c8ee485a700647e142cf80323f22164c0191f5d0aee00c8e2884770064724421d80321954343868919be33742ef420f8d4a000207fc0ff05b9077e00c8cdc81df0064703405180323f8a01cc0190885008602280390d6601443a28021043a03ba010c01900a2008418a804507722e6a077c019008a0ee40ef80508043011401c84eb26b2008401c84e50eda011402880ef0776083c11d829784be01c2107c019127e21243e98fe102ba3c52077c4eb09ca0eec25684a5077200f410780ef21c5087664b8571043a1f5a144c01911a9087664b817d0e220e3a01cc019062e0c74028803900320872111c4b52a65077e5cd831481fb00643e240458eda0064022805101fa0c540ef8deb02d2224a0efc01901fa014444c86e90032014424b87670a460c740428745048a0c5402281df051220dc33582970dbe2e6c1119377096a4bdc5ac83b3043239d214bc3bd17350a2600c8051092e1d9c86941df8032014418e8245084a1d9c8698019010a180441b866b03be33dc75085a71a8e05ec5c541df803202141b48365003600340c083b50e624e242d340fd803203f40288045062e05843c780770f9103f600c8045084a021402886b30e8a139427580fd19be33747f087d703be24fc42494330fa503f626c84e50e8a1acc0228425010a01440ac815d01fa183c97b9343127e16740ef87d681fb139407e87d3056903f627584e50959011621280510c020a5c3a280fd051200647a780451fd10ad600c8f14851300641448314852f006407e83168517006418a84e5062d091600c889a843b2e1c02841df80321c440be8ea08367006444940fdac3e01463b38050801f003c04240518032014414540b981ee0cfa028c0190f761ca435c81b3094e014418e80f701fa02e412a93951e2102e600c86b9063a03dc02884a7036603e407883b900321ae48e087bb0e5203f4042892d0172091207ec3b701fa006475083b106c9) (ReplayFast.packedGroup 6 0x1e3c18d80d700e2277c06286250ac6159c3b7803b0eca1c948ee40d7821a0f1c3c7831b13be04343b3832f09fa1b3c06b85688f1f04341e3878f03be1d3c08687290cbe148c1e38f9508061afc3a490ab065e588c33f82c98466200203ac075106a587c18140e18eba1dba03ac83501c21fac17b8311000220bc1cb82c9064608ec443807481c31fac42480e1000220bc44389df00e9212643e8082906f1c9c284483582c220c60af8070905f181427e482d867209742488530902b0c8440a80508e530c8414a813b065d0416082872890530c64248856090471d943b74207863e425c18a416b82d6081c086481b852a1b9c27e457783a216f21a5c34b0a5a15dc1db481785560e5a40ac4910a69204615a8531091a0972407c295101b014424685348c0b1b9402845bd916226ea05bc6c1016d16e61958db48b53175428a457b862a100c0ef88a0872712ac02942d5863e515c18a40918122014a150c30509e509be2b88730834311f4029418593aa060c16a956c821b001c0c28917021a1db43ab8914830b1dac086c10d000e245c1378912821b0e4c47f8185021a001c1509139124906160038913072623fc00381a1000e061449288a30ece24520c2c4110396001c3998117121e463430282010b7216a447c81850c390e4e3088007122615ec49282a125561ccc21886b303a21d941c9880c8af71d9c00389150b7a0ef406a81d1000e0f0400f8611101e47a48ee890f0af610cc3b088af120e0cfc8d5457b867e1024368857b1fe1203e19f81de901b417484888f89017001c5174809800e2652403c31702b20c723fdc24f0c4d1fae6ae82c501a91e6e1ac87d88f1f27f418a44419aaa0ab422046f38d5213ac28c46d593ea180c64b90c28cf7100c18f81df218518c61359467120635e2301c56b00ba1eb22f8c09f00a517be3f88527895a014a290c41f08720ffa25ec007150d10fe0518052822f105408b85331f490dee8ea8052839b12d40c8d27b00a505ce0da868e81a7206440b403980f6035200fc76b00721f4c2938053003e16bc98c401f807206440b9876b0a4e1cec003801f15521b440e6844901a612fc351935b0001034e0c8876b003e001c0b9803915521b440e6857b00a61f4c55080d306f6041c0aa81470de60ccc1bc83830cf219d4382437b807206443b58527003e15ec0038aa90fa605cc1bd81dd08660fe40b4824886f72344003805306f6266c0e883bd049a449406a88f71162215c07e437ba92203549ea8336839b1f4c27e84bd09fe05a43e24039832205cc3b58527000e014c01c837b039a11d421f8a8a86f7048c3b0906f0ed61b54003861106f60fac23a88d1151614841fc884b0a7200240058aa1127e0b7c5ac80d30f0616943c783371af114862a7843fa80e26a21bdc475003d00e60b98123032217bc43980070c060ffc01c86950a4216942ce843f06f517be0c885270e7605cc2f886d50bde048c0ee84330496092410a82df052a057c2a7831b062a186e32f86ba8be305cc09181910a4e1cec29185f103ba18c421988730496212c36a821514b60b7c19a831501ea1d3c07945f18322148c0b981230be2147434a80388be306442f7c0070c0615ee3b083fe832305cc3b5800700a610c435986512b7249fc0c8906f247a06f42d2857b0a461f4c9ec884b16b21f5407987eb0be205bc49c85ee8be30cdc2f7cdcb01a915ee0c8857b02e610c497c82170e664c6c2f7823b07fe0cb41cb45ef82d214141fc832d070d06462bd843124fe05cc3b58123215e1f4c218927f0d66048c37d93f9044e047c33d86510e6618442f792f30c3206441dc80d501fa05344b645ef846e054c1fd85a68af710c493f86b302e61dac30881dd22324604091815318ca1f4c1fd944e82e715ec21981dd0ed618441da825f2c220fbc0b9457b8af61dac29380071226179c30b80528b7b1dac00389132a5604322bdc76b000e014c2c68a7d0af610c42a3840f159616f44cd457b8ed6001c2c68a7d00a61bc45658407133607442a385bd0bde15ec2b245ef87f60a543b0843f0f364fec340457b8ed607442b387610af608e41f780de8af712d4a2094790af60dea2dec1d10ed60fac1fc8565149e037c3b285dd10311636aa580528a4f12bc003876b0ece2ad2257c8b500a5123e1dc80d483731a8c0004053895e242c0dc8053000e123c89b8a98837306e4003876b153512be0dc8007153612bc29395b91242163453a81cb0e66123c54c876b00a64acca6289770be216a410089b51522222454a458d876a149e0dc80071536123c54c876b0a4e014a257c007091e2a640dc8a9b0ed6014c2578527aa56264a257c48f000e2a6454181b915361dac02985e71146186c49084af049a07441da80d511ee29d4148833c891f06e4003876715350d369608608837306e4029826fa33625242c692c083731db40038757153105162ce85d3193634543fd8ce681ab03544bc8007069a355c52640d581aa201c003834d23fe293206ac007069a29340dc8007076a0d34526848f04de44648c0825f020e05440918145148a035452181e5062a0c7c4fe86b9101106e688a81b8869b123c003826f101e201c207834d12f216244c485bd0b5216bc5238a41037624048a58a430a4e4f3c52245bd891e09bc4078807081e0d3495089788b13072c2d88604869b))) (q (ReplayFast.packedGroup 6 0x12a42ce85a114110416013857c82031a2c01384e10ab2014c1f383ed114204143b740e5808e04040408073032a00dc1448135021a0b8c013853f0cb6254c02380e50c9206760b486f8832b0304023936b010200dcb0f81510df10206023836f008e043404080ef804e17ba060c0270bde00dc023802b8056587a040c16906f900de13880ef0d2e0bac039808101de00dc01380470bde030412281551051030632f80532c3e05542ac834527b61f941738325098100de03980ef0cbe02040138047026a043401b85ef02d2030402985590fca0cf4198832305d10306023810d004e03042f7403781de197c0238b7f27b61d2401b40ef80e602040138047000217bc07780c12c3d03be077851f0a5a587c02981550aa61b942b0832d0a0226e42af40ef80a6587c09981550aa603bc13c87bf0f0e065418c83450556211a0cac2790f7e1e1cab98101854a2e6a077c3070bca17cc372832d098a26e407740c182d220b2040c04705622e6a039c0472c3e011c01385ef02d20ce2033c37704c61412013c027048900ee05f803a804f011c033815d02c2009c340870b048d019e0138047033a00ac00087970dd61cda015c1690481009e04080270056013458d402b848a197403386bf004e15ac040874900e604040ce80c12156011c3f289e3141a4a3c8a7817d032a00ac29481b30c9100ae32e88590055067602382bd1385019e0408101004e1974023846300ce0082040c101004e01cc32e874f1462137422b805303d6067402381eb057a020213bc76b0be907ae3e384f8833b014c4e1808181021922080c0270cba011c9ed845709aa13740cc874926d615ac450860d0c2222844ac87d307f9009e039865d004e1eb42378469001613740f580530c921f8c040c4930fcd009e039865d008e020426e9505287a499401381012c3e011c0b484728203011c9ed87e30fce122c32782ad02021184122813302aa0a2402a871f06ea09da080c7e70fc6122c02387f305c60b3c17182ad2b361e9c3c2957305ce0554b0f40c18bd610bc17185ec8103011c040828117360a3c03980470cba139c08186d5053205b483d84d501820404308819c8183040c345819905b61de40608d6527e61834172428f89ce19740818073021a1d449d180c121850a0614085d10bae197404084e702060a3c3568a0900410a3e039865d050206641474299a6d60084147ca3105e90a0632e808108b6019c0234263827204d41c14245ac3e011a081c5d50b9e1322080c6d5048a430a060c59d09550206039865d008e1f943a786bf27b64994344864924f61db429440738cba13ac86480470e9e28344f1874910b2040450b860d0531011e040804700e60124275865d2192283c08180bd01821d3c5068859050103ee254805281a710941b4868e80e702042f788310bde011c48e8080808f01cc0408263008e03ec4ee4073851e0204131840303be2054029807301f6000416b84e30a96155c3e6869b017a415c069875f2b1e423441742d781f6309c040428f80e603ec04084df184d098e18b8081139a04c627e8605000101ce07d810d01021e240988c2713ba01cca888a00845b173464b89bc8263014c07d810d0f120204131845c81f702bc071c0fb0001035e42c828e815f0004417808102be2734123403b80761a743b740818262020416b80af0002035c352822d0a9e2084147876f089e126c04080010d4a038c00f8301822e079a147c6010a1108b6040800102620b5c29180e300a64d4c4d64131815e020400080d708561db429240e38102035c071816f063604c400040e381c6035c2a98081063e0c6c000882f0d220b6c224800b051d038e06b85590102000435380e3037e0c7c1dc87ae81c7020400086a70d4a035c2ac80af26b208b2057c08100020c8418f831b13860a94057848b0d4e20bc4ef832f0476001c07142d781020c6c00080d702de04c64ef881a815f020418f89f5192e077c18d800101ae1ee43d685fd0f6202bc2ad88c902de0c0440d40af81020c7c3dc87ad0bfa27d48c5807103ca007c12c40818ad20c540578081258a020440a8052810304c42b480af01ae15643a783a50e760c5432f87e509160144099832f064208ec27e80550cce020422289c305ae0db429a870f0839020632582a501021b143c34131815e035c0a980708213439c09840c7803e0422057c0d702de15a418a865f03be100c28c85ef009e27d41d587b924ca1e8c05785e30d862c6c4778853018e0a02361c3ab0e9d178e2e4868710b21b0a1d5c5ef0ad20c5432f81df0806139c1d584c98bba1e521d5c5ef0ad20c5436a84c901ae05d40b78233062a17bc4fa89c30756574421a83fe899317bc2b4831509ce27d402780d703be146426487f506fe26e4177456981ae236406b856909c213742ac80530e4a2dfc2bec3ed11420f9e2f1857d09220f9a1f6c3ed0a2212442e0472581ae0b242b481df0e4a1dbc34584e108060412392c4e10af515a63a78f950acf1d242bd42c98ab61db43a740d7821a1ca406b856703be0f1c2b4840300e21c943a282c909a11c9608685670e5215a41e389fd062a197c0388519045e1dbc511884518b61d922b4c5230cfd159e08680d7078e1ca418d80c500e218942b3876f18b604341e3831b13be031401d87648acf180434e850881af04340ef83c70e52) (q (ReplayFast.packedGroup 6 0x1b0402b8efa808f031c01d80430056325c097846d24561ef439f856b0bfe1cb40568195066e011a0cad6011152145418e40ad808611b4316877f015a0b7c403412f818e00ec021802b093e04bc2e28115192e00ac1d78767131a011c64b85a710d626345e38807029a1dd49638147828e0782097c49f192e031c01d8043005604bc860862d0a1219542ea8727075e0ee42d3886b131a201c02382df02c6053400d877503c1051e0c0838e825f031c401872d0e4e17640d491f10ad6127c2518c970076010c0158115025e201c136830f10b2146c36f83af0f6e19c2097c0431319045605080dd85861e7a063c03b008600ac35a82612c5235a42b584a3093e031c64b80dd0772263206ec3af014203543b680dd04d620ec468853d031903763b3808d16360e040d48c970ad600ac4888853212204bc3a292c707a2046c18a8bc7086e2192063d629093e128c021802b0d6a35a413080850ad6453c06380dd079204543a2930f2abe14a4398930713a6327206ec08501ba031e8a783bf0142031c2149090822b00ac357860d0e8a1c5a06ec0c721224c3c48140c78c1a17342e785d10c1e095c4bd405d8852453a01dc0430cc235a4932895703e500ae02e8195028e1db4015805d0ece065401380c70caa00ec1da852103a21b4c501403b8eda00ac02e85090076031c12f824680bb009c02e865f022901760ca8567256e009c01e80c7032a00ac0ce802109ca13ac26c822d01ba017402985d70baa3394673848d1231079e2e9860309dd06760638c26820f013c4668208818f067408380c6836712b422e8052818f0654063802b0af607aa063c1eb0cbe031c0f38026818f06740fb876d03d6197c0ca8519033a00ac20181df0366009c0208a1d0116031c3fe819b21561afa0cdc2310335031e0ca876d018e1ff20d9c05303d6197c40981b30f5a1fc20f5c19503d6051e0a3831a83ef059401341eb820e06720f3c0a1143906ce04e8a1c833b0654038419b846608d43e541118b3e04420cac027031f0b0c5cd4147805628e428440cf8fbe1422057c26904da0082015c5c70c0217ec0158523019e02bc2948057246611f40a684aa815f17fc30080af24ca00ac0a3880d00a5051e300802b004e033c2e385fb00e2052c08bd2330a51033e2ff8601015e00ac2fd810d019e014c2919265022e0a5c25680a30776284208bc341057e12b2067c5450a7626a2057c749005617ec30080af021a1504003890d135102be067802b0bf618042e380af063e041e0ab8026819f01c43a4802b0bf618042e3961f015f148c294805724f648cca1d81470f91015e02980570a7226a2015c0af019e041c3a4811700560c7a08bc107022e009c0b38abc822f17fc3009265015e041c2fd8027022e05940384117800e58843a381f700e1041e3a480af019e0a540cd8796815f18040578c270bf6041c3a48e010bc218744d64107ac3e02be0838497020e1d243008117052a0c5c10180ae822f180479e829502be091a083c5fb0c02041c4d681170e9238040b48e18822f1d246e84107a54617ec2ff85e1000e187455740d1887a0d4421d4023800e045c011844f020e0344366819514fe06740f39119031e2a320cec023089e041caa680d0832b041c06880231346113a083c023089e041c08685370ed607ac55a41078046113c3b58ab506021dac55a8023089e041c53f83b503662672083c40f003e008c227876b156a14cc08b81951546156408341958ed62b1455a41078da246da011c2450ed62ad4122819d021a12bc2a98023096a0652011c02303ce455400f4023822e10540118a7f04a6041c1da952d1339094e919851d00a6150ca754023822e16244ce94f30046041ca75851c848b1dbc068819d021a48bc6ab81e6833b067406885ab022e355c88a8244833b094c0ce42638aa2014a129c58d0a92045c0ca854b056909160f39119151906565628aa2822f045c06881950d910906129810c84170ef406a4195876a065208bc195022e0ed453f4117822e06763b58ab4822f045c2a4819d089e07ae397937a833b065430a813304b6007c0e8943f0e862ac208bc195021a09340f38117089e008c0ce935300a506769e78194804718e42a1853d00a62a8c8728023156106564ce8195033a2ad412c825f14ba007ca179219154614cc591844e833b065453f876b23fe03420cac19503d606743b580d1082e46040838217085a1b3c304871924de0f920f5c19d04b2097c3f6918102a64604091844f023e041c21681dd156a27ec068949b003e1bec35986c706ba162c9748aa308b612b20cec19d0ede067412c81dd04be2ad44ce801f0866166c22781b38a6648620cec76b041506560f3822904b2355c3b580d0820b001c14341018b0611dc1b883f681df37fc80184c71fe9039618a80d986fe0bea060c645107e1e6a040c651069101ce0038a26808f0c7c02380f702b60c5c05f88831df60c5c18f80bf008e03dc4418eff0dd63bf2023c31f062e01cc19080bf008e287a039c06d004d011e0ab8070806f141427f8331070d009e0138037008e28d42f74037804e17bc0728037018202040398195061a04d4086819d008d03060408073032a00dc072830d026a043423c85ed018203bc164810101b21d3a072c0472c3e0304072868b004e03bc16481010e9e1d2451c810500a6) (ReplayFast.packedGroup 6 0x9260ee84332c22143c1244257896a0fda110c76b044209063b68757004507262fb8079059e450a0ddc4450de206ec3b582208377095c22286f103921d4c22786290e2a09040dd85f9022e1fec493841f138e12f40d084b30d8e1d6a0ddc241088a1bc413581bb04c6115425e41bb84ae113c31481c9084e06ec4934427889e1d4c12b84450de2093c3fd85cb1391090612b84450de207242138459049e1b04939824104d6113429d8f2908ae0b8a22cc44f04ae072449381bb0c51115e021804d2699109e2918257088a1bc422786290ea6072421b842703761b3c49395992bd2556a22ac25703921114378875502dd113e1da8256888b095c1da8615010e18a2220c2cf26b110e643585a701520a3a120c00715110726220820b039209040ca86270bf6008c2e5876b076a088431489c92236249a0e4c1cb04d6090433c876b076a072431385cb139214e420f84392089072e12081ca83930eb425e876b0eda07241104441810e0ed4314442f805603dc1a7441182ae0ad21c8c73d0045072e1e992728357046c2de41a7823600920c5c2810b4d04061f381fe80d717fc0e8942b0c2616142b5876716360ef44e481a72282209410a873f0ef604040128349047e01aa043c1cb03161bc4222842f049a110404381d10c2615ac1c880230bce185c1f381ff0b4e06ac14085770236144a1c8c3bb0fb60ef41c885ff0ece2c6c4129141086e04020e5c257030e1bc20c5c9270de2072c0c5822083971bc40e58411088a1d9c01185e7256652142d786a304d60b3c89e4445800e2a2482e86f088830e44053442f800e259a1fac7c507e910ae207829123323522214c1a100a5106e13c8052830f106c2d8800708aa4af482e818716362bfa20dd52b00450ff60d0839287ef068428d413382661df2054c13301510fb6099887885d704cc17540a58266029219fc1330ac504ae099812a80ff04cc03f425b8266096a12fc133067d0956099825e82eb04cc12a410d82ea04320b6c16d021905c60b8810c85630ac408642998532043204bc09702190286050810c811b023408643e78be2043207bc0f7021903d607a810c87a7156c08643c98a9e04321d6c555021905260a4810c82a7054c086415f82be04320b4c169021905760ae810c82ab0554086416182c204320a8c1510219058e0b1810c829f053c086416582ca04320b3c167021905660ac810c82b7056c0864095812a0432128c25102190cde19b810c8117022c086411f823e0432090c1210219048e091810c8237046c08640ed81da0432079c0f30219055e0ab810c81130224086424d849a0432049c0930219047608e810c8297052c086414d829a043210ec02b043901ae0fd806a870f16843ff41d9870e07621d5c06d088100c610b80308327084c0c943a9805622ea081c5c90205035e17e80d683af09b40eb43a584da29820f3c5c503cd03fe07f82f6803300ac00c4199805606621c3c02b129908be015822e870b00ac3e74383805628c21a7c2fd1d150d260158832868b00ac35e43418056129a187c02b0e9d0c36015882a860f00ac511430180561aba17ec02b0d710bd601586b48153122c05442eb89161592173c48b08d10b96245846e85c7122c2354053894a014a16cc54b00a50b5e2518052859f115c02942c988b6014a158c55900a50a662a98052812f025c02942978942014a147c49f00a50a2624e805281430284029409b8136014a143c45900a502360468052811f023c02940998132014a140c48100a509e623f805284e3001c53b426b800e2a1212bc0071321094e0038996848f001c53c4245800e2a92116c0071071089600388048413001c4204203800e20f209ec611104d02be057813c83ef4ddc90741eb8f6619920f0c60b0f5107261e98022835300ac3dd401f83ba007c219847d23ba152c2a98b7b02224bb4927419d87520eb41b4419580a61574086418d915a0a7a04ec09d0219062655d817b262905be3b6802282874a2c3fb41358056180435c8836825f1d9c01141178aae014a08ac1151a5604dc69c4115827204ec6d940c79cc2385409a8d9c81474bf4112404784d2013c330860324ca1ee46b4804712ae42c458d81c90146579c3bd80ad12ae072415e80c700ba47a2056c02b10b202b2063c41b2742338a051d265009e19846b4895703922c6c3b3802b0caa0be405186130ba21f72051c04f0cc235a4932865512ae2c6c02387b90076028c24e805d212102b64198508814700ac13487a311760e14989409f85fa015e0b7810c808f49942c2804f0cc235a41de88248077010c01d80470cc249943dc8d690b0a028c41240478076011c02b8260808f00ec021802b015a027c3cf809f008d02b601d922b00af17fc7ed404781460cfa01dc043005600ec063804700ae43042358b2b0c5618b431781b5015a045c08a959c822f06d440387590d1e1092056c0ad025e470c08b412f9106058c18f4117810a028408b831f02860efc4b589030ece062436c411781420354403814d05be4ecc32a85c7022e0632056d2eb063a02b412f80dd87421092056c73f0c1a17ec4d986550b51015e01d80c700ae201c2ff80470a1219542e780ac80af015c02391eb13b22c6a02bc02b018e010c01d805701b902b62ff856b0e7e453c1a9851480af031c021802b01420cdc1a782d902ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc08b876e8927198402782e504f6122e1e6915087f3439c3864189886e21440c4843710a21b7c1fc854707fe097c15f83fc8313122c2498feb0312411a249c6e90b25122e8248ff1209a0dbc18286eb209d0f561ea84910abd120600e812a800f001c9d4447f800e4ee2019c007006511f6003931e88ef001c283446f800e25c2236c00712c111ae00389508883001c3294029800e00a21cdc0070cf90da6003868286cb001c295434f800e3dda001c00700050d1e0038a7a868b001c557427d800e266a137c007156506a632e834483130dbc18240db84fe097a05cc0610e190176071805d01720b0c2f7405d8172036c02e82bd12d5017606d80b903ce19ac02e860d0b4e27d413e862b077a0d1c0c482e480bb006431580db13ea02e413e866b03ce1dbc1de834720fa0b942fe805c82ff09bc01240db81c6109405c86370c56036c347915105861184172800d2c2d036e05c801906a60cdc2128637009a036c16186ff077a006401181b5059e01e409e876b02531d5c2cb40db9bb205fc1d881b0817302e427981a92162109406a80db064a19e413c839304be058c1d040db817213cc0269577069e035421290b106ca036c1b481b102fe187c2d387e10cd604a21b4c0db01aa109431b83b51bb2187c3f080fc81b707ec06d4365810a240c0f783be8173006405c8353841e008a05cc0b901c50d3e279801b0972461c355434785820e4a0d4c1a909e50d0612d82b4835342c418f40ff805611aa022ce671cc61b947324019808a03fc00c413d8a8e04e612a82b48033109400c876d0ece0bf439d834103a6021c21783bd000e095415a85490b7e2adc510899a81ff011400c876d005604f407b83bd036a095409c8440808b006417e80ff00320bf401581a9088e42c402282f101c504f600c82fd01ff074c1a740e784be0c7a057c4252aee05e2010c13d07c5006601080e700320d0407f90b10709006605782fd01ce10941a380d506a611040d485cf0baa021400c860100561a3c18f879d036a03e433187e9076a02b43f0858e86a70d1c220842503520084057802b05e20bb41c2868f05920a241b4434781ce03540d485cf0baa0bf409a8021015e00ac33c834701ee0f241c290b1063e059cacf86df0bea2d4a1a3c0d5084a01ec02882ed0d1e1bfc0fd807e81cf1db401080af084a039c220834706be1a3a1a3c2b100560bb41de828d84aa01c2073c4250352173c2ea82fd0e7e0d0401080af0c02039c34783470a29039e17e81d30042180401582f701ce09fc1c282e5051a45441a3c3bd06a50a3630082fd004206a42e785d50e7e0d0428a4021815e0d0409a802107361db41de8255153a0f0a010c60105fa00840e980e706ca00ac14690b1068e0c0c1e2c0d50cf201421cdc2fd005603dc19b831a86d31fa45bd4365822e0b64158802105fa04d40d481d30e560d941de8255057a01c21b2c60105fa0084073802b051a42c431583470db20c0c098418184f22dea06bc3db0c3102be042801906820da40c0860105fa06a42e7836518d61cfc09a876d005602bc15882d90b4e0a2413c8387076a0e1406b82550cc60c0c43140af8c020bf41cd914f010a00641a0836903020034635873f0eda00ac1e280af05ca0e1417580f6878b003400d8015005611b413f866101aa0e1407b80a900f619e41e2446d83521cac1a082df00890c9630383b68133026419241f18b4a07c41c9446b85e20c0c01041c784a2189c2e381230a3616940e34469814a0e4a195c25f00e10c96047802486470bf439f41d38b8e1764284418b83a6062a09dc62b1e5904e62a382b4826f07f412a411582760454191836f05e20c9409c813708d21b9c374832b1f9d11a66d686eb1b550c8e08a823b027204dc6c386e71b0a4adc1958d748277045409d86e70dd239341928e688277045473586eb1ca20c947364137822a04dc09d8763200904ee12f836f05720c94178813b0dd63ea41918fd082773eac1918fd2826f045429186e70dd204dc09d832586de0c2a09dd2b706563ed209bc13704be25aa09bc96b06de0ae41788fa706463f3a08ac13b022a0c9409b84690dce1ba470e846b04be37fa235cdff06de0ae41798de3064637c2234c1371c06097c1b782b91bce387c37583231c420bcc6f943258a46001c09d81150a820c946db8e5104be0dbc15f82a51c7639ac375864f1cda1c141798a24864b1b9c3748e690dd2148c09d8115064a097c11d43259c9a0dbc15c82f3144a0c9471f413b8a4604ec09c88e90dd236d208ac1150dd211a409b8d3088d31ba469e41159a6604dc69f40c7822a031a231c3b90109118613c839288bb0f043d0445b96360b9a22cc65f03320be222bc4dd0e3911562d28052889f0e840bf863e85230a441c4444d866e0352222d2730edd10ce18b84eb0629109e140886b0725107e0038704817f02fc9c543ef90d602aa1c0c17f03f60e0494b43c387860fa6177808684d70fa41f788dc8443014c01d83928377045c31341458c22227a043c2210de222d411086f1010e12f4299826a810f08840438629084e249c0ee86130376078c0d08145080a169c2eb81110af2095409141458342109c493841f04421bc40a28221010e18a40ee86130b4d05162e981450a3615240914427844206ec25886f0883f088437881bb0a464862135d2190375) (ReplayFast.packedGroup 6 0x1a8c4d280d9066e035422486790da2133206cc31f062e04c40ad91ef0fd503360af8169063e197416a409f8c4a148c01180b7089603340218b2b0e3a17dc32e8001229e1a8c0fd809f101103362918023016e03343e180d900021a8c40483b104e226dc3b5824481b3197438e95c105cd033606a867902ee035433c825c816f15343b586df0bea189424c409f80f21252041c34f04a6043c199876b00eb105c2cb4047808e148c03a80cd21620af433f40478cc2013c03a860d01a2033402390b10c0602dc311808302ea027c98a801b042604a4167938b215a07cc23083fd057a0362094c0750ed60344066809f262a005404180470046013c330871d0266151c14281c90251027e02780cd01a2020c33082e500ea02dc0ba86230c1a1dac858804f0c0609a415e82c107260ff4213819b070e1fd2041c075016e1dac12880cd21620cdc18483b3087a0ffa03ac0cd008e0344858804f0c0609a40de8075057a020c146810d013e0964091811b12621cc43b783290eca19ac94580d88107033485882bd00ea0c44071407581a2033485882bd05661ff406680470ede0ca430981bd01a2013c330860304d201d4146808302a6439c08d892d0e620094882828904261c7426881a681070344066828d008e1dbc0cf8023009e020c09880010ec21a8c83781b1040a0ac43d28809030e09c2102c04f0cc207c638e915105c9020e17c8082833f03340cf41e58dca12620dec0cd0cc207ca0d5c2590569041612d86130336177a06cc96b18ca0c6a033c11500cd03460668708808f006402340cd8776033413d80d104aa0a341818c9701b21d4493c874c81a3033402f804700460344351810503561ff2082c05f008e008c330804f24ca1c7406680d10d460414144805f04f64994027860304d21cc44ab80ed02364c8445e8000820b008c06886a3020a06ae182800083131bec0434105992e09a414a85290342048c426909081a32024a9589a8819b017c93285f712ad017e0668661009e09ec24582e5022e0eec02f876b075e062404380d1020a108c89c859681b3013c30180a500b610e2068c3d304a202da066c661009e09ec06c83bb037a096406880f704f6013c330860304d20ac41e6837f03ca033418282ed103e549c49681aa819b09a4301804f077603440de866104f60f341bf81e504b2294c15880f700ae02340cd80250972033445e80e283cb0964498823302360b820dec05f00e20bb40de837f07860ebc21a41bd80e20bb406880f7009e09a40de892d042a046ca9341bd84f60344134804f031606ae64b804f0cc2180c13483cd14a6454401285a705ca0a020d3c31b059a145426d896a8317004c0d540d181a204b603883bb04a901be18d80c5013d017e13d806f04be017a037c06f04d2013ca088603192e06f40d3802504f6017c0968269009e009464b860310d504b6096818a836f151c0d6c6791ff5069e10d80f105a2430c18d40d989160b92037c0d900de017c0de827b192e180c09681a7051a17e41bd8d6502ea085c8bd85df09ae027c873812a834f045c146412d81aa041e03d832081b3017c068c27b04bd01be02f827b04be09ec02f807f05ae013c052805904ae004c134806f006217d436f81151ffd01be037817506f501be9d7807080bf01bc0de827b192e013c330860301aa017c26e82b109b6133c1e981f105ca177c40182170046462c12c833900fa11d413e405f81ee034402f805681a303dc0de827b192e013c3308269060a0bb402f881f07ca0bec096816d06a203442fc85fd05ca0a0406c82590862079206cc6032afd034640f82fb06a20d64134804f025a325c330860308ce121cabf881f02da03440f282510e0503463598cc480df325c027860304d2034403790e7119901be0de805f020e03640a89411009e03dc64b860321860c6c873806e81b303dc086830505da207c06c4107a822198402782690562136c0a982e50b4606b40ff40d181a205540a9807081a306f464b804f0c0609a406885cb043223342d1820481a3017c0de8c97009e180c13490c3020e06dc17783e50fb20d5c0d380d085df03dc17682d100de043449781e5047223d20dbc11f02421c0c17681b6820f325c30190e7020d081603285a6820f180c0de805f009e09a4083837f0fb1041e07b82ed05a201bc0868357125e1bec47a893080bf017c0a68089829601c202fcc970c0606f408380f703e20224861804f0cc209a402f812d16e60b444b580250ec224ba096c7d92a4e04b202fcc97009e1984046805b00be4244172408981ee013c3308269042e233440f808d00b6017c044830505ca05c48498258820f041c0f8c16502ce01c2083c107192e013c13481f1119a016c02f909083e3325c1348603009e06f408385fd040a430c0f881b6840b0f248bd84b523ee2332083c0f7037a325c02786610c0609a417282b1011a233408381f1036e1ddc5af876e83e303dc1348163029a0bb43819527040906f664b804f0cc2180c13487190bba1ccc41f8493059e09e40f880f705621f7c22c849d06f6072c2d38393084e06f4036814b2a4e423c012835705de101423486090b2e09bc2d681e888d311dc0f493b10b5a09ba0f8c4970cc209a441f849304f209ec64b804f0c0612741bd84270b4e07c4234449d8e5a1ed224dc5490a6e26aa24bc4930e5a)) (q (ReplayFast.packedGroup 6 0xc3427684eb036611540ab822b011a0f9c2de81bb0ff906c607b8b9b01c5068e0ab8070833f17142e984f082e705cc279419b90d6439c02b41959ff240142468ffe82ef0b440434121890a048428d4173808e0c7a0b0c00304e61e320a3c86b026502964d481cd1355016e02d81d10149035e0fa805b077e07b40a340cd884a0d8c34740bd884a1a3ca49836280c719c436540498142015a006c00d00c6098c3e880630092189412e81e500010126031862500c61db432e80bd001a018c08b860d21b61aec34380490c42177a05fd157010d01260068063022e512c02482f3061602f40ca82630c1a0a2416b874d271e005411f82170786524c1b540bd80c60034131876b0c4a17d436f8ca4809300340318195022e011c05f80cd0cba183416a804921924e2c05e85f70b210336031800d04c61da4051c5f50dbe13f2031c0cd01aa0ef40314073882a103c039406380c6011c00682d7019a035c05f81610146095406a8417081e1054204808702e60ecc039417381ae018c05f800d20ca4bcc0ed911925f2210c8ab875d055e0b243c9416ba232021a051c0d5056e095476b8d511e423b0c051829282c3018c12a80cd01aa035c0b0816b042247fc1d9838882d7101412e80010dca0fd20b0c0630a4648642db932f025e165a05cc92d0171035e006806301ae033406a817302d6183c144804702ee0ee42b5860f084a0e842bf816082ef15ac440825482e7033406a806301961374a1e80cd033603520b5c00d01ae183c26e80cd00c6011c06a825b02d650f406e416b84b60a2406e825b0ad615fc1dc8161884a113c6a38b8a802b030c00a82130e19035e26e833f00c50336031800d05ae011c15280cd01ad04463218d5b0cd23d2a066c063019a011c00682d7189a0a94144811082770eec2124111821e33a465682ad1895035e12f8d5c819b0a9412f406381ae003416b80cd008e018c10280d481af003406b856b00c60a64144810f0c2618449bb85f506124e1c68b40d780c6033400682b1051209ac14d813b0539018e1dc800d05ae011c19b82c5019a0a64158842500c60e84212863f077a43ca031c315063e05ac46d865d212e4dcc96b806305aa4464396821705464bbc31b92c301ae1a3a087c8dd28cd033600682d7008e05a43f5804702be05a418f800d0562033414c831502a60a2416b810f189a0a948f78745022210940b0839f074e519c8bb85f519dd05863a4874511b60c041c7943d13a615ac2c0809e82233134152836d0816567c37f8051055a32b2087c20b04b2003414c804702be05a418a831f056203343a4874511b6054c14480d50c260ee404f842511a60e9c9778172813f04442d382310bbd0036023800d013e057c0b4831f02ee01343ce810e81970ef412a409f808e032c3ce809f001a04d612a80eb877a097a065c09f07d90326194876e801b0324023800d019605dc18b831d02c2137c9c540cb826a003404f804700120124021831d062a197426e83ed05ce0cdc58d80d528aa19e40cf400d801a04d402380cb09b6133c06e80d50cf206f464b838f193e0f82065c0eb008601240048135013e011c1f6810f066e035433c80cb05ce18ac0cfc29f1aa9032e04f83ed008e04d40758049021e4eb40068b1b01961dbc2b5860f24fe1b5c0cf40cb87b6032a087c31f0cba116c08740cb8d1e032a075c047026a0e842128047192e0ebc1dc80d50cf201c412f816701d615aca338d5481d701c412f816702ee0b8c17283c90c56112414e81a281970e3c212400d819204d4075800d019503ae07580c9026a027c02381b103920fb417584db099e183c16f825f0d260ee421285750d1d072619b80d505be19e431e8325084a0e3c1d7836a83630124064804728a60c7a075c1350192032e16f862d03e1032609a80470016006c0bb81b101da0c7c18e833701960b4406480d50cf203ac0dec325084903ae64b838f075e5464075836b0bbe18bc26d871c8363002c0bb8135017e097c0cdc04701bb0ee406e41358362066c023804d02ee06f426f831d018a1e7409a825f05861d3209ac1b10336011c0268177037a137c18e82d10f3a0f2419b816701aa01340bb84df063a004c0d881c90c560b9410d8019026a1b7c2fa8b53075e1eda10dc56b01aa4e741e8873906520ebca33820587560ce20e4c0d5053e03f20dec1b1033601340bb809f008e0b8c38e856b0c560fb49d6860f01da067c18f41b1809a136c2bf82e28337027c0cd83ed009a066c38e862b05c605dc04f80470ad64eb4307819f0ad60c7c0ad87eb031a0ef41dc83b319a5067e19b816701aa19e40c68d54833701340bb819b0caa027c02384df099e1e740cf833702ce035433c939d009a03546aa85c10c61067e175860f063a097c0cf83e1077255da0cfc25f0c7e0ee4212419b808e01340bb809f03360fb426f831d04da0b7c370862d0d260b942b582eb22f605f4ac5802512de510205fc0470f3a02fa0cdc04d02ee011c0cd84df02c21c749cd8316833701340bb8047063e0c7419b816704da0b7c06a862d0c6a18f417280ad0ad64e740c680fc82ef197422b409f8eda027a05fc31f062e012405f412980b204aa087c71d00920b5204fc0230a46011c225809f07a60eb4087871d05ce01242fb8489066e035409486a3240904a633c94dd1349043e023865d0002) (q (ReplayFast.packedGroup 6 0xe340b0837c807f11e4288803f0bd1013e13686110e660b44007808b012a2334012857109a100de0088611001e0ac406a86790b8201440b3959f01f9004600782b10a46013c06a867900220034028815502ce0bb418c82d3064e00dc3b8404f801e013c02cc16700b1013e03880418082003c006816902ca20541584041801e0594013403f8cb600ca01bc76107aa164a018c00d01ee0e12008c02b00461a9437a400f80820bf4011803f0022003c01b85430a5e26ac0e5803104a6202c2d9841503821c4c19b80d500fa07a201bc041007e0044007804f066e0c1c013928b029a0ae401b404f81aa012633c83ce8083003c008803f0082035433c83cf0a8614bc4d581cb0062094c40585b300fa07040f44041866e00ac1a9403f807e17bc01f8011001e058c408403f896a0484008800f007e010c0208049066e0354055867903f60c9409d4049831e0042020c047057e270a01fc03f009219740208011096a04840278383066e03549cb8204809f03d40b6860f0022485c2d2859d009e01660138336809f03541338204809303d401f816d023a003c666804905ca013c34080f5096a048402c8010809303d40b680110c5618b4330831d13a20cdc06a90b7040900fe008815100921984013951b096a048401f8010809303d40248ccd00220544a8d84b50242003c172800b009e01663e4803e809300440a8951b096a048432e8383008e00fe19b80d5272e03f2009c1630c4d004607a8011002600fc2fc8627017619743fa86df0706237c532804702961faa020c027008d004e00881bd0026004407a85f9006213c418484b50dbe17d47f84013802203d401f800f09e62f3c009860d033e17e418a8063096a17d436f8194807f00440de4013802206f407a81c909e611645e78011006210ec21e82fb06ba03d42fc84f1097207245e7819f269600c4306851900e6066c0208024802303d404986110a3200440098171021a047c08d8043004a24b42b88213220a069c10384e7043a011a009c0f5017a024c0088023001e09340098431009208d401f86a5018900fe02186110ebe0162009c0f501260044308800f007e01bc0a181730d6e011c27382e5062a1e840f5856b00ae004c1e880ab07720ca2037c6110e6649fc10b86b300b2043c3ea867b020601ba02cc1730d6e430c2b582e4807f03d4008800b0086013c23281eb063e0c540cc810880630944939401181ea13cc0078059062a043c06080110016060c0188089021100c618a810f00ae025401f80d50cf20c947fa8f571bfe3934803865708fd004607a8059062a03040498031030a07ac10a8819002100c606080f5001e13cc02c8315021e2f3c0498519074a1e64018814b0211004607a8bcf0a3213cc02c8315001e043c35b80c10eca067c04986110336034c37d87990f260d84496801081a703d45e7851900b20c5400780c1227a1d940cf80930c2206140f58057109641bc9a083ef03860ee4069405981820162062c2c7010d016607a81c909e611640498519018a010402c81a88393172c0ec895e8353549c1f1405980b2052c08d92f30049031604980f5033e2f3c2798611017a015c0868123046e0944411944f2515024e07a80c10352024c02b80c5021305cc399927f021207840e4895f05f20f920e4c31503771fac8f787f9073e4842084c1730d6e49fc02383150fd647bc3fc81d70e6a4842062c7a1008e17ba049c0f50352003c0498315008e203a049c0f5018206a40b986b70ed604240b8818500b2031493f938d0dae020404987fc8353030407a800f0287009c081c10309e60c7c05d84cb0cc217f41724103821e0c5432f822f02061d92087c68b0352203a084c1fd04b103063b087f4817b00ac17e817281770c6c1ec817280e703d4084805680c70f742ca404980ae08e4086400f8092003c3fa404980921f44024837b04ae06840a583928093003c02482570342048c3fe83e707250126007804900c602842938047274e10ca031c0f500920354031804709e6106c945406381ea003c18a91ef00d1003e02480f503ca06ec0b1814d06f6095c00781430cd62d349cc9377012e0f9c0a68163066e03544dc8865035632140318dc11db63ae47128ed70cee01cc23f94930c7d018e0318e31065a3c82031c6eb05523b2c76182f300e6524c1e1400f8376058c1bd814d04ae025c1f3808d01ea012419b800f09e62f3c20d86b10d6e0bcc9d980630eca02ec32280bd0dfa0e741df40bd8c8a03041aa835b086a297c01240bb91a20824299803680c706ec0b1837b0379003e0dd816306f6025c1f3808d01ea012419b8287059e0a3c0de81e50d021ac4179800f0c220fcc087400f8c22018c007949b028a0ebc05d801b268202f2031c6710c220efc00780bb00c6211406085a7218608f421a41bb837607340e48277037603d402481e5066e076a0f2c0470541076e06a81d3872611845a98281053d07262938049008e0cdc06a81bd0c220e4c2d2859d1af203f20dec76f085e0bf40e941bb809203d41fe8527008e06c6230814282af0cf419c82ab04b901260248157173501263fa80f500920c1c945822f0d0a095c18a811d05b5012607a84f3063e0c6c4b589c313be012207ac0f701ea056401340f581ee00ac07a84eb06a503d640780f701ea055e050802681eb03dc07a8b9b0362) (ReplayFast.packedGroup 6 0x649ce803d01e203e4008800f0a8e152424d81a104ae0ff4468919300bd0186008800f027a04e40e6849a80bb004400a87f4802f07f43f54015802a03ac007401580c2183401e80f90022003c00a805924e6005c847959304ae088c2ce8547028e0174425837700f2089202ec2350ec21a349a54017807a004418580170d0101662fc801100b2003a00bc7d100c1005603085f9007a0c2c0788011001e0054094938f1ca6005c9398065046601740fb83fb0a8e0e4a02ec0110d01005e01e830b0022017400783b904bd005603085f9007a03c407c8011001e005431d848300de189c2b8873102e90056030800f04be00542b8846300dd005601e830b00c2472430680f10022003c00a806f002e1c34939823309d201cc340406f8bf200f407c8011001e25bc02c401580c2003c01e830b2392183400a84e900de01ce3ae868c80df00f4008830b0d010186007801100c203ac09e4061801e097c00884bf00c214dc2a4849b11a202940d0806f04aa004412b803d01f20064222876107fa27a449e406f802210fc1c9406180220ad409a800e807b003c1b7803c80bf1cc41fc403d8022038c02f8011001e13ac0d9803d09da0c1c407840303be0a54028876300c60684371875d00c1018e008805280c3415c4a7405f8022038c008800f00b608bc18a89df0f21016e00887f480b305d4313404f8f0201c2020c01105290066008860105fa006407f80ce803300ac00882fd02e603c430080190a06142402f84468023016406a806100e601bc03180b7001e01fc17580410022016403080730ede139435480f901e2013c14b809900b615c483e407f80820044007805901aa018407c860f05b201ec19080a903be21aa039c0b700321d9c19180410022016406a807f05b219e4007806100c6134c07c807319d2013c05480bd024e20641d7808a80ff006405b800f0082004402c80d500c21394354806301f203c41758073009e230404782970132016c3e58571034a41f40c9406180b20182031c059001e097c02c800f019201fc06a80630519032602c800f022e097c1464059816e043489e811b002203241de81b5267e09ec087800f04b60a9416c8058821f003c020801104b603e4086813310590326309811b0082004408780f9077255dc47080c903a9046e00780cb00820044038830301b9043e008801904f6010407f84e509c603c4281410d80220032036c3c100d900de1e08036810f0f2c043406b878201aa084c3c1139103960728086820f0f0419a41058fb2021a081c7ab010d0206040808681ef1e6404340f587822142074c1af010d036e1e0956c81a71cd404340cdab5e021a062c651010d03069f88086817b4fcc04340bba396021a058d1c7010d02ae8c08086814f20fc04340a38e5a021a04ec219010d025610b808681270f7c043408b878210da044c42d010d01ce00c800f00c604b2037c00f00220104031828d09ca1aa407c84d309c603c40068321077601ec3b7832901f618440e7859d05020754012810502fa07fa031c00f020e045a027d3c900e1010600880410d6e003c027806304be01bc13f831c80df0044020800d0d6e013c03182ed0cc5018e35b831f04fe0f12027c04105b21124008806300821adc007804f00db18b4ab6831b01b60c72027c011001a045c02782d900c6003c8ab938e80c70104008800d00c61adc331406380c60044020827f001e097c007806d00de045c12a81fd078d01be31282ea80db0044020827f01aa0b6433c8051001e004406d804080c70104008827f00e2018612f800e8083010416c806e80830104008808906fa01c403680b3016a0aec16e82ed0082018c307850d001e01cc386806100e2097c84883bd267e0372044c0b705d6003a039c0b100db003c0208011001a12fc298837d006a03a43c690a300e20034298825f054a09d415e847280c7018c03782d900820044006882c80c7018c05b876f00de0104007808904be0ae40368523049201cc053813f067a0cc41fa4089808201c2039c3cb0a1e455a037c041016e0df4008800d0a62003c25f82eb00e2097c152888d04ba11cc32682ed06d202d416e4063816e0044006804f0082003c1958011001a0bf423d8821032e2d7c05b800f05d6180427b928300320104152827b063a1a5402c91050796018409540598022003400784bf271e11bc711888d1c59010605b8011001a0104027c3850edd010605b8041001e09540fe800f009e032c007404f84be0f1a020c0b7001e095412d81d118b60104286850f126d010605b8c5b001e004400682eb009e1ccc3cc8040809f02dc007825505d601bc62d825b03a200440068059030a010400d804f00c6070c8b1819c80df005c2404059816e003c12a82eb04b608cc62d81d10c260044006805900c620843b2406385fa208c0c086ca80b3029c3ae937f009e0fac268404f801e0c6c18e82bd04bd0106007812b02520a0407d403f8ade15c40fd83bb02760ed41b38178806f0ee41d980cc806319d420f4011801e0dbc013800f002204dc03840118a9a1dac051400f801e004401580308023003c1e9876f0082003c1e482b107a6004401b80590516036426e882d013a00fc3fe869f0ef100fe01b800f0562010400883c900b20a2c06c84dd09ca20b427082a50c2212fc0279453016200fc2ca832906da)))) (q (q (ReplayFast.packedGroup 6 0x1d8402684290dc500ae01d865d0079009e01583bd009d003e007816f004e1d5c048402b8056013c007876b012201ec04580b123fe01fa045c04f04be00ac007876b0122105c1ff83b5011501ee015800f0ed6024420b825f009e01c41ff402b84be003c027876b005601c418483fe80e30ed421e402b801e00ac011804f00e21d5488a80b100f647fc123407b801e013c0389115019a07442a0825f052a077c06f4071801e00ac011825f009e501c12781d10ed60354058846d11ee0e5a027c04f0056008a027c04f004e00dc1b2921a80b7197486d803f0321013e02783b900b6003c3b580d5009e0ebc215884280b7105c0158023009e1c6c9dd848e809f00ac011800f084a448c3ab80230ed6183402f826f012200042fb940700b6027498a402b8eda003a013c76b001f00ac12a81fd009e00ac12d8255001e152400f802701aa0744309807100f6021e06a8527072603442ce8281043e0ed4a3b407184be3602027c0cb005701c4195800f0a920ad41618026803f00ac0168022801f018c2a0801f041a096c1a0810b082a0cac0078027087e54b413e4027801e009c05b401f80c61504309808703ba02a412a81390126003c00f81a10422169c36785d719123294027824281530ed4043c0630712103c04380d505220e548ff8343042202a40c440878196021a05cc767042102de049800d034203ea043c38900c6150419583bd23fe084404380a9a80e04ba040c1a10101021e09c82550126021c28780be814f008c04f87670b6e0242052c7670121027e0b7806281370ed401b400f801e0fb204cc00f2759024e007833e8123003c122408f801e080a041c00f0459020600782208077003c01d407f801e09c203cc00f05a901d6007852880e7003c30d406f801e21a2036c00f0fdd019e007830e80cb003c3d24063801e26a2030c00f2b0d017e007846a80bb003c41d405b801e164202cc00f04c1014e00789ca809f003c157404d801e5152022c00f28950106007944c807f003c9ad403d801e1aea01cc00f037d00de00788088063003c4d2402d801e0c3c107401d801e15242a089a90ed6003c2a0854913520904122401b84f203ea00bc84d002e090c00cc5db0241005e42685bc802b456c2cb40118cde4e4407d400f8022003c00b801504be1fd200ac3bd003a0a9400b80150022003c00c80610c1a17e402c8031039a0e4c2ce828100360c743ef84f507a212dc095802d022a01142fa88e31b49006e00e801700c201640089273054a006401881cd006e0e4c140859d0b4a149c167828708c217e43068015001e13542ef801b0ebe08e42fa811511d2369201bc017002a0044007823300cd006e02c800f0bba00fc125812b00364d0401b40318022005c030805924e6005401e80390eee546c90b86b70d6208cc11c859d09064d2c01f80db081200c201fc0c5014d00e60078547002e018400a8011097e00e433a876b0bea3de470d8da5083e01e40414039801e151c00b801120a2368403c834e803b0b0c00b805a8033005c00a803d002207943fa4017801e005c00c82c304bd006600c80d5003a00440db800e803b003c029828d007a004400a81730d62005c9bb801d0cd6068436e401d807a018c0278047007d006600a8519002200f40b9801900a61dbc070801726ee003c020849b0a8e095c0d080910136018c00e805e802f017401c80530022003c0268547027a0d040e883b5077a07fc9db825f002d013602e80150022013202ec015007a004402381e5036500e600a8011007201361fe81b0807300e4029801901c2346c032805d002a00f4008800f009a0b9432e806d103e039c04983bd1e49019600c80531a36003c2a3801100ba013417286330892212c1a0403980a600e42fe8011001e462c09e4039801e151c0298011027a109422983bd0071014e02987d080bb00442f7405380a6004400a87770ed62992029c05d0bf2004400a84b509e200f402980430c4e05040238bc708b9007601e86b7003a030c42d856f218501762fc80150eee014c0a08011096a13c4021803d00ba145c313804726ee01943b08933173a237c00b40658bf2004400a84b509e200f402186270282003c062805f02ee03dc09285d50f02016202fc17f0e19017601e86b10d6e4ddc008822314ca03a43b0808080a700f400880150bf212d4278804700a619b411186270fd62e7401e80150eee00442fc84b509e2011c029866d00be003c2a380650fd60bcc36b86270dee0fa402e8471061201e4127807480cb17e400880530dae189c01e8015096a13c4023800f00be151c33686f704461ddc22e8b6b173a03d402e405f80220ff202ec03d002200542fc84b509e2011c00780c70062145c1c94031802a004400784bf0a8e411470a8fcb00623dc2029c03d002a1ddc358876b0db5005601e8011002a017402f80530366011c2758433020e1fac0dd91ef285a19b452a87f9272e06241d8805880a700f402f800f00ba005407c801100a6151c7fd86790ed6035436f8141077a04ca029c05f0bf2017401e801100a6011c18881e712be106c8e481f680a7017400a803d01e203e4008800f00de230428b80530de60192037c01500ba099402f837b0bf21834008825713721b7c36e875d0cda19ac20d801709ae027c02c40658c1e02e48c990b280bf017c00a804080bf) (q (ReplayFast.packedGroup 6 0x24009807f001600dc0e8824d0182101c02e80030046161403584248027002c04d400f80c600e403092a30c2e148c03d400b8016004403185b1001d00260048003013d0046001816e801300240368003004635fc052400f8d9e105c1a64009801200dc1da807e8017001c0484009800e01b48b78090800f000c0974005801607440c540038e7600060118005000600043b580068007001401180030372003a001c003001200444e18046802300140048003273a1dbc0088b9b01aa00340098075003a06841fe8043029a056404683f7063a171c2e985db097609b401085a7028a035a00ec5390a86018a009c00d0092003401584610dee0e4c2ce803280230d4c00680e28013000c0028353001a0cdc0714003800a000c3b580230002001e3ab805e8007000c0028023037241740314003800a008c0088003004600b40138005000e0cdc18f80090ad64f9c1de83b921e21dbc0bd907d01c604c428580d8801300140048022800f03540018023000a000435180390ad64f9c03291430b86001ca958036800f07ec0f7878b01fa1f840194003804600b400280070c5609fc06a80010d46000c01c80110ad64f9c03291432a56170c01b81fb03f20ed480a81568007008c002802d000e0a0c21280010d4609fc2b980030e0e3d1c0da92e10dde15b41d183b703c64e5c0178598800f001c2b9800307160d7c1e64003800a008c3a38013000200b41768027060603543518699011e020c1a586790ce61d2c3eb8003016a1dcc22087c10ad9004e15e8746800f008c00280070023161c004c1b90071001e0028023079a0004351803927ce01941de83b3006e061c03f400580461a5c0338045009e0014134865f062211641828073008e1a1c003852300120044025838b079a0ef41d989d9036a517c0828721228617843a04011808e161c00883bd076629b41a389b704de1dac90c834480230354008837f062607cc190881700a100460088425083a0dcc1eb401180720eec1d78a6d068e0714a0380e507d2080404a8405231a24a2004c0470e0e10941c58746800f001432f803f00ce0c143fa4005809e0114026806700261b1c0028009001a197401e868b003a16d43fa80410022097c06a86c70cb2001c6f885b9029a42dc69882a71bc5001e23f8007016a28940a690b7022100760048067001a001400986c70fea0f3c00e83368023181c1b8803108850026004800500a100260138005009e019c17980410022019c1798027000a004c0278045009a002403b40118a5a16d416980350bc9001601d8425192e004c374804d00ce0eec1d783b901aa19e4002800d21b61974029805b007a06342fa86410d16221437b876b004e0104021814d051e06ac8418730800b035433c804d0022009c33c86e9000a015c03486e900b2015e02b831480b3059c07e403b80261ba40278045009a022c01d837906ea0dc41f88031082500ee01380098012019c1c684790bda0cdc0aa959f12f90026013836d06ea0dc40048031083a117c0b380788013019c30f83d7066e059c0048d6b01a900c61c0945f07660e7c07e80d48027019c018803b001a197401f84cd09fe019c32e803f001a007419b80d50cf2016c0e9807500b217dc009403b804e00c4033833701aa024c033833705e601342f7814d27661e0c350867900760ba438884c0812700c4033833701aa01340b38169273a01e4049820480f3019c19b80d501fa102c00440358cae00d2034c02b0a4d00d605a80068063013c033806905fe01e4323865d013a02a401380051ff6109405780350a8614bc031803102760ee43b5803701aa02440e3807d083201b201acdff006a3fd2057cdff09863fd2054c069004e148c34b80a8813b1a5c04e8523004e02a600286ec813b01dc045c027000901de30385ef0b6a0e041b8844280d3019c18a8069004e01dc04581a30bdd022e0af815b0f1603541de80dd06da113c8784077801a01da034c315084a01a4045809d0366009c208409d804e01340ad87eb0772024e1d7829c811701a4033800d0cba00fc7ff4069862a008c291806900ef197401f87f480d3148c21280690a72150c03183af0ed601fc4db809080d3009c0d1852680af1fac0ad88848013019c182829d053e06341d78009015d013e34b839080670adc0c6402b82c60ad2002c06708b20bcc1c6806705fe00ac17980051bfa00cc69381651b8900ce03382f300560bfc0028dfd001a37ec24882ad2b0a01546d781531b8900ae03382f3000a0a54015864f08b2019c179800d0f160c8440a85350e0200ca015c64f08b2019c1798005005602cc23f803306da0a9433c83e7077e100c0ef829500d20a5c46e402b80ce0bcc002823b029e0a52002c04f00ee019c179868b000a00ac29a400580ee019c17f84590d160bcc37485230366197401e801d00ae022c7018f5b1b0e0cec00288e68117116403382f304da1fac3368227073e0ea203dc3f700e9013e3758523009e01ec04588fd13be393c1cd89cd1c01022e00e844b0a461234293807b01422e6a03dc04f0896148c24685270c9a1ba4375803500f60bc41768e211bba4e646f282a9111a1504226407b803a013c375864d091a00d470082f71eb2148c47e844b0a4e023405080d5272e044a027c06705fe0bcc326848d065e00d600e84c3006a114420080028077) (ReplayFast.packedGroup 4 0x2c45a820c8017002c1b6813a80170004013801d0ece002c007820c8017007c0008767010a0f9c12681d1076a04041cc810900161cfc3bd82790691003e165800f1015007614c8002801300740088229005611f400489aa803b009c00880030532148c00e8007077a035445a82110d9e512200ec01104fa009c00182990a464d4a002c0ef0009005600a80048033456c0024017a5ca0012009d42f0009002621080048007009c00280310a720a54001812302a20044017806f0569000e0188005000605740b1801f066e035401784fb0a7219e470b8da11cc6015401480b30231000e0028011003a0014001816d005e083446880170026025a001c003004600bc01080090eda0832004c01f01e603b400488b111a2009400c8abe805f001401780270452007c19b80d5006214e433c800300461db43b381ab061201c4822403180060204011402f800600c406a8023005e0202018c00302de00c401380a107f900c6002853904520ef40d5402f800a14e40d6402d8096516a015cac500090086002801d8a7a0ad2009c5390569003e40e800480170e4c00680fa80130eb40e340058006029c0048003004601740058037049a0014007811f0026144c58d40138012003c091801100ea018c9518038801f00240058037049a0044aec85db001e))) (q (ReplayFast.packedGroup 3 0x10942e583a102060bb43fe400f803e00240008425001a4d640da80850146002c17a80d3074202b40f9801a8017142400040038a46000c03a400983c600160008005002209f40138009003a094c3b380148013001400888b504f9001600480110016001410688b5001600141068027003a202c003801905950016013824d03a2030405d816b024617d436f8075001e007c0e88027049a04041f38613077a0eec06a93b5002e00340aa81491b0e35747c8802d0556001200bc01f004e0f9c0438da4801f01d436f85f501323cc2005c00b001e22d401089ab0002005c05c40218002009c12681d102460ed43b39220801f) (q (ReplayFast.packedGroup 2 0x224055816b000e009c001821102a2054c20b8fea8013001c1d9821101aa10343918005000e08440138609276216ec03e801c80030014000913900560832000c00904b20ebc0048001003e000c15a800d26b2028c21281b5002a002c00782f507420c140f988ec802b000400f800900060ad40069359036a) (ReplayFast.packedGroup 0 0x4400280130002001c10891ff0711000601580010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36346 : (runProg 6 (evenMask 217) (s36346,get4 s36346 0) p36346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h56 h64 h78 h87 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u32 (R u23 Z1210 23) 32) 56)
  have u28 := (R u92 Z1413 92)
  have u96 := (R u32 Z1625 32)
  have u160 := (R (R u32 (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s36346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R (R Z7676 u24 24) u122 122),(R u1 Z3 1)⟩,⟨Z618,Z5028,Z618,Z618⟩,⟨(R Z1570 u78 78),Z5737,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2363 109),(R Z6978 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z164,Z4362,Z164,Z164⟩,⟨Z926,(R Z5137 u78 78),Z926,Z926⟩,⟨(R u107 Z1819 107),(R Z6234 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2688 49),(R (R Z7186 u16 16) u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4752 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1132,Z5287,Z1132,Z1132⟩,⟨(R Z2018 u167 167),(R Z6574 u30 30),(R Z2018 u167 167),(R Z2018 u167 167)⟩,⟨Z2953,(R (R Z7340 u16 16) u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z446 65),Z4896,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1336 92),Z5498,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z6823 u24 24),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3328,(R Z7489 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4118,(R (R Z7771 u30 30) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z693 u16 16) u142 142),(R Z5057 u78 78),(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨(R u23 Z1587 23),Z5816,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u128 Z2475 128),Z7031,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z186,Z4510,Z186,Z186⟩,⟨Z986,(R Z5167 u78 78),Z986,Z986⟩,⟨Z1870,(R Z6278 u16 16),Z1870,Z1870⟩,⟨(R u56 Z2746 56),(R Z7239 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z333,Z4773,Z333,Z333⟩,⟨(R u23 Z1159 23),Z5325,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2048,(R Z6674 u116 116),Z2048,Z2048⟩,⟨(R u45 Z3115 45),(R (R Z7372 u16 16) u116 116),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z481,Z4921,Z481,Z481⟩,⟨(R u92 Z1389 92),Z5624,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2235 107),(R Z6869 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3489,(R Z7536 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u78 78),(R (R Z7792 u30 30) u122 122),(R u65 Z64 65)⟩,⟨Z767,(R Z5079 u78 78),Z767,Z767⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5855,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7098 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4631,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1029 92),Z5202,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1955,Z6391,Z1955,Z1955⟩,⟨(R Z2784 u120 120),(R (R Z7298 u16 16) u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u136 136),Z4811,(R (R (R Z379 u16 16) u24 24) u136 136),(R (R (R Z379 u16 16) u24 24) u136 136)⟩,⟨(R (R Z1253 u96 96) u120 120),Z5396,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2065 56),(R Z6748 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R (R Z3182 u30 30) u64 64) u190 190),Z7405,(R (R (R Z3182 u30 30) u64 64) u190 190),(R (R (R Z3182 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R u43 Z519 43),Z4954,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨(R (R u45 Z2312 45) u173 173),(R Z6918 u16 16),(R (R u45 Z2312 45) u173 173),(R (R u45 Z2312 45) u173 173)⟩,⟨Z3668,(R Z7599 u30 30),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4208,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5115 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R Z6068 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z7146,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z268,Z4692,Z268,Z268⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1983,(R Z6462 u24 24),Z1983,Z1983⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7320 u16 16) u24 24),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z395,Z4854,Z395,Z395⟩,⟨Z1299,Z5456,Z1299,Z1299⟩,⟨(R Z2098 u120 120),Z6786,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u128 Z3246 128),Z7436,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z559,Z4991,Z559,Z559⟩,⟨Z1509,Z5696,Z1509,Z1509⟩,⟨Z2329,(R Z6950 u30 30),Z2329,Z2329⟩,⟨Z3849,(R (R Z7654 u24 24) u30 30),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R Z7682 u24 24),(R u65 Z19 65)⟩,⟨(R u45 Z628 45),Z5034,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u32 (R u23 Z1574 23) 32),Z5745,(R u32 (R u23 Z1574 23) 32),(R u32 (R u23 Z1574 23) 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7002 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z172,Z4465,Z172,Z172⟩,⟨Z931,(R Z5142 u78 78),Z931,Z931⟩,⟨Z1833,(R (R Z6246 u16 16) u24 24),Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z7196,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z307,(R Z4757 u78 78),Z307,Z307⟩,⟨Z1136,Z5298,Z1136,Z1136⟩,⟨Z2025,(R (R Z6582 u30 30) u116 116),Z2025,Z2025⟩,⟨(R Z2968 u60 60),(R Z7347 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z460,(R Z4905 u78 78),Z460,Z460⟩,⟨(R u92 Z1345 92),Z5587,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2210 43),(R Z6830 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3372,(R Z7504 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u78 78),(R Z7776 u30 30),(R u1 Z36 1)⟩,⟨Z724,(R Z5062 u78 78),Z724,Z724⟩,⟨Z1591,Z5823,Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z4533,Z190,Z190⟩,⟨Z993,(R Z5173 u78 78),Z993,Z993⟩,⟨(R (R Z1887 u108 108) u116 116),(R (R Z6288 u16 16) u122 122),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨Z2754,(R Z7259 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R Z347 u87 87),Z4778,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1163 23),Z5346,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2052 56),(R Z6722 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3137 109),(R Z7377 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z495,Z4926,Z495,Z495⟩,⟨(R Z1412 u123 123),Z5631,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u43 Z2243 43),(R Z6874 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3496,(R Z7558 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4169 u78 78),Z7805,(R u65 Z68 65)⟩,⟨Z775,(R Z5083 u78 78),Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5978,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7109 u24 24) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4652,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1044 23),Z5213,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1964 u166 166),(R Z6416 u30 30),(R Z1964 u166 166),(R Z1964 u166 166)⟩,⟨(R u56 Z2789 56),(R (R Z7302 u16 16) u116 116),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z383,Z4833,Z383,Z383⟩,⟨Z1258,Z5417,Z1258,Z1258⟩,⟨(R u56 Z2069 56),(R Z6766 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 Z3198 128),Z7417,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4959,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1489 u30 30) u157 157),Z5675,(R (R Z1489 u30 30) u157 157),(R (R Z1489 u30 30) u157 157)⟩,⟨(R u109 Z2316 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3769,(R (R Z7603 u30 30) u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4232,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R Z6094 u122 122),Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R Z7163 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z272,Z4705,Z272,Z272⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z1987,(R (R Z6474 u24 24) u116 116),Z1987,Z1987⟩,⟨(R u56 Z2846 56),(R Z7325 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z399,Z4870,Z399,Z399⟩,⟨Z1305,Z5474,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6794 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z3293 128),(R (R Z7456 u30 30) u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z5000,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨Z1515,Z5707,Z1515,Z1515⟩,⟨(R u45 Z2333 45),(R Z6959 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3976,(R (R (R Z7658 u24 24) u30 30) u122 122),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R (R Z7700 u30 30) u116 116),(R u65 Z23 65)⟩,⟨(R u45 Z638 45),Z5040,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u32 Z1578 32),Z5790,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7006 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z177,Z4482,Z177,Z177⟩,⟨(R u23 Z941 23),(R Z5157 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1853,(R Z6252 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7227 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4762 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1140,Z5306,Z1140,Z1140⟩,⟨Z2034,(R (R Z6594 u30 30) u122 122),Z2034,Z2034⟩,⟨(R u43 Z3011 43),(R (R Z7362 u16 16) u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z470,(R Z4910 u78 78),Z470,Z470⟩,⟨Z1360,Z5596,Z1360,Z1360⟩,⟨(R u43 Z2216 43),(R Z6849 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3380,(R Z7509 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u78 78),(R (R Z7780 u30 30) u122 122),(R u1 Z40 1)⟩,⟨Z751,(R Z5067 u78 78),Z751,Z751⟩,⟨Z1614,Z5831,Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R (R Z7063 u16 16) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z4549,Z194,Z194⟩,⟨Z1016,(R Z5181 u78 78),Z1016,Z1016⟩,⟨(R u45 Z1892 45),Z6306,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,Z7269,Z2770,Z2770⟩⟩,⟨⟨(R Z352 u87 87),Z4784,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1167 23),Z5358,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2056,(R Z6726 u116 116),Z2056,Z2056⟩,⟨(R u109 Z3145 109),(R Z7385 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4932,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1447 92),Z5638,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2249 43),(R Z6892 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3560,(R Z7571 u24 24),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z87,(R Z4181 u78 78),(R Z7834 u116 116),Z87⟩,⟨Z812,(R Z5091 u78 78),Z812,Z812⟩,⟨Z1754,(R Z5996 u30 30),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R Z7115 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z4672,Z249,Z249⟩,⟨Z1076,Z5217,Z1076,Z1076⟩,⟨Z1972,(R Z6430 u116 116),Z1972,Z1972⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7308 u16 16) u24 24),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z387,Z4841,Z387,Z387⟩,⟨Z1281,Z5442,Z1281,Z1281⟩,⟨Z2080,(R Z6771 u16 16),Z2080,Z2080⟩,⟨(R Z3209 u122 122),(R Z7426 u24 24),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u107 Z545 107),Z4965,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1494,Z5682,Z1494,Z1494⟩,⟨(R u109 Z2321 109),(R Z6928 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3799,(R Z7624 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z149,Z4236,Z149,Z149⟩,⟨Z883,(R Z5126 u78 78),Z883,Z883⟩,⟨Z1782,(R Z6172 u16 16),Z1782,Z1782⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z7175 u16 16),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z283,Z4732,Z283,Z283⟩,⟨Z1124,Z5263,Z1124,Z1124⟩,⟨Z1991,(R (R Z6486 u24 24) u122 122),Z1991,Z1991⟩,⟨(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184),(R (R Z7330 u16 16) u122 122),(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨Z403,Z4877,Z403,Z403⟩,⟨Z1316,Z5481,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3317,Z7462,Z3317,Z3317⟩⟩,⟨⟨Z596,Z5006,Z596,Z596⟩,⟨Z1550,Z5724,Z1550,Z1550⟩,⟨(R u45 Z2337 45),(R Z6966 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3982,(R Z7664 u24 24),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R Z7710 u122 122),(R u65 Z27 65)⟩,⟨(R u109 Z663 109),Z5046,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 Z1582 32),Z5802,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2457 u16 16) u176 176),Z7023,(R (R Z2457 u16 16) u176 176),(R (R Z2457 u16 16) u176 176)⟩⟩,⟨⟨Z182,Z4493,Z182,Z182⟩,⟨Z970,(R Z5163 u78 78),Z970,Z970⟩,⟨(R Z1862 u164 164),(R Z6266 u16 16),(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨(R u56 Z2736 56),(R (R Z7233 u24 24) u116 116),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z322,Z4768,Z322,Z322⟩,⟨Z1144,Z5318,Z1144,Z1144⟩,⟨Z2043,(R Z6622 u122 122),Z2043,Z2043⟩,⟨Z3105,(R (R Z7366 u16 16) u30 30),Z3105,Z3105⟩⟩,⟨⟨Z475,(R Z4915 u78 78),Z475,Z475⟩,⟨(R (R Z1383 u28 28) u155 155),Z5606,(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,⟨(R u43 Z2224 43),(R Z6853 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3417,(R Z7532 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4157 u78 78),(R (R Z7787 u30 30) u116 116),(R u1 Z44 1)⟩,⟨Z758,(R Z5073 u78 78),Z758,Z758⟩,⟨(R Z1621 u96 96),Z5842,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2513 113),(R Z7073 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4603,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1021,(R Z5192 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1925 109),(R Z6342 u122 122),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2780,(R Z7293 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z360,Z4802,Z360,Z360⟩,⟨(R (R Z1248 u87 87) u96 96),Z5383,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u56 Z2061 56),Z6740,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3153,(R (R Z7393 u16 16) u122 122),Z3153,Z3153⟩⟩,⟨⟨(R Z510 u78 78),Z4946,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5646,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2301 45),(R Z6901 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3635,(R (R Z7576 u24 24) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4186 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5096 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1769,Z6046,Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z7139 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z4676,Z262,Z262⟩,⟨(R Z1090 u87 87),Z5241,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1979,(R Z6450 u24 24),Z1979,Z1979⟩,⟨(R Z2834 u120 120),(R Z7314 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z391,Z4848,Z391,Z391⟩,⟨Z1287,Z5449,Z1287,Z1287⟩,⟨Z2088,(R (R Z6777 u16 16) u122 122),Z2088,Z2088⟩,⟨(R (R Z3235 u64 64) u191 191),(R Z7430 u24 24),(R (R Z3235 u64 64) u191 191),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z554 107),Z4985,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1500,Z5688,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6939,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3823,(R Z7639 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,Z4251,Z159,Z159⟩,⟨Z908,(R Z5131 u78 78),Z908,Z908⟩,⟨(R u43 Z1802 43),(R Z6188 u24 24),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2647 56),(R Z7181 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z292,Z4745,Z292,Z292⟩,⟨Z1128,Z5280,Z1128,Z1128⟩,⟨Z1995,Z6502,Z1995,Z1995⟩,⟨(R u49 Z2902 49),(R (R Z7336 u16 16) u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),Z5492,(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R Z1330 u28 28) u30 30) u154 154)⟩,⟨(R Z2177 u170 170),Z6812,(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨Z3322,Z7476,Z3322,Z3322⟩⟩,⟨⟨(R u92 Z603 92),Z5021,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1566 u78 78) u96 96),Z5731,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2357 109),(R Z6974 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z4031,(R Z7670 u24 24),Z4031,Z4031⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4048,(R (R Z7678 u24 24) u116 116),(R u1 Z4 1)⟩,⟨(R u45 Z622 45),Z5029,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5738,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R Z2381 u78 78),(R Z6979 u24 24),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z165,Z4366,Z165,Z165⟩,⟨Z927,(R Z5139 u78 78),Z927,Z927⟩,⟨(R u107 Z1827 107),(R Z6236 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2693 49),(R Z7190 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4753 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1133,Z5291,Z1133,Z1133⟩,⟨(R Z2020 u167 167),(R Z6576 u30 30),(R Z2020 u167 167),(R Z2020 u167 167)⟩,⟨Z2963,(R (R (R Z7341 u16 16) u24 24) u122 122),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z449 65),Z4897,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,Z5501,Z1338,Z1338⟩,⟨(R Z2203 u108 108),(R (R Z6824 u24 24) u116 116),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3352,(R Z7492 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4119,(R Z7772 u30 30),(R u65 Z32 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),(R Z5058 u78 78),(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨Z1588,Z5817,Z1588,Z1588⟩,⟨(R u128 Z2477 128),(R Z7053 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z187,Z4512,Z187,Z187⟩,⟨(R Z988 u87 87),(R Z5170 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,(R Z6280 u16 16),Z1876,Z1876⟩,⟨(R u56 Z2748 56),Z7240,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z335,Z4775,Z335,Z335⟩,⟨(R u23 Z1160 23),Z5326,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2049,(R Z6694 u122 122),Z2049,Z2049⟩,⟨(R u45 Z3121 45),(R Z7373 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z483,Z4922,Z483,Z483⟩,⟨(R u92 Z1391 92),Z5626,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2237 107),Z6870,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3491,(R (R Z7537 u30 30) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4164 u78 78),(R (R Z7794 u30 30) u122 122),(R u65 Z65 65)⟩,⟨Z772,(R Z5080 u78 78),Z772,Z772⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5856,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z7101,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1032 92),Z5203,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1956,(R Z6402 u24 24),Z1956,Z1956⟩,⟨Z2785,(R Z7299 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z380,Z4812,Z380,Z380⟩,⟨Z1254,Z5403,Z1254,Z1254⟩,⟨(R u56 Z2066 56),Z6758,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R (R Z3184 u30 30) u64 64) u190 190),Z7408,(R (R (R Z3184 u30 30) u64 64) u190 190),(R (R (R Z3184 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R u43 Z521 43),Z4955,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1477,Z5661,Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z6919 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3670,(R (R Z7600 u30 30) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z6070,Z1775,Z1775⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z7158 u116 116),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z269,Z4701,Z269,Z269⟩,⟨Z1101,Z5249,Z1101,Z1101⟩,⟨Z1984,(R Z6464 u24 24),Z1984,Z1984⟩,⟨(R Z2839 u87 87),(R Z7321 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z396,Z4857,Z396,Z396⟩,⟨Z1301,Z5458,Z1301,Z1301⟩,⟨(R Z2099 u120 120),Z6787,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3252,Z7438,Z3252,Z3252⟩⟩,⟨⟨Z565,Z4994,Z565,Z565⟩,⟨Z1510,Z5697,Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R Z6954 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3854,(R (R (R Z7655 u24 24) u30 30) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4076,(R (R Z7683 u24 24) u122 122),(R u65 Z20 65)⟩,⟨(R u45 Z631 45),Z5035,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u32 Z1575 32),Z5746,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7003 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z173,Z4467,Z173,Z173⟩,⟨Z932,(R Z5143 u78 78),Z932,Z932⟩,⟨Z1837,(R (R Z6247 u16 16) u24 24),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z7206 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4759 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1137,Z5301,Z1137,Z1137⟩,⟨Z2028,(R (R Z6584 u30 30) u116 116),Z2028,Z2028⟩,⟨(R Z2970 u60 60),(R (R Z7348 u16 16) u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z463,(R Z4906 u78 78),Z463,Z463⟩,⟨(R u92 Z1347 92),Z5591,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2212 43),Z6833,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3373,(R Z7506 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4130 u78 78),(R (R Z7777 u30 30) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z747 u16 16) u143 143),(R Z5064 u78 78),(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨(R u23 Z1592 23),Z5826,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),(R Z7060 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z4535,Z191,Z191⟩,⟨Z999,(R Z5176 u78 78),Z999,Z999⟩,⟨(R (R Z1888 u108 108) u116 116),Z6298,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨Z2759,(R (R Z7260 u30 30) u116 116),Z2759,Z2759⟩⟩,⟨⟨(R Z349 u87 87),Z4779,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1164 23),Z5347,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2053,Z6723,Z2053,Z2053⟩,⟨(R u109 Z3139 109),(R Z7379 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z500,Z4928,Z500,Z500⟩,⟨(R u92 Z1441 92),Z5632,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2244 43),(R Z6875 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3498,Z7561,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4170 u78 78),(R Z7806 u122 122),(R u65 Z69 65)⟩,⟨Z776,(R Z5086 u78 78),Z776,Z776⟩,⟨Z1731,(R Z5982 u24 24),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z7112 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1056 23),Z5214,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R Z1965 u166 166),Z6418,(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7303 u16 16),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z384,Z4836,Z384,Z384⟩,⟨Z1267,Z5431,Z1267,Z1267⟩,⟨Z2076,(R (R Z6767 u16 16) u24 24),Z2076,Z2076⟩,⟨(R u128 Z3199 128),(R Z7418 u116 116),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4960,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1490 u30 30) u157 157),Z5678,(R (R Z1490 u30 30) u157 157),(R (R Z1490 u30 30) u157 157)⟩,⟨(R u109 Z2317 109),(R Z6925 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3773,Z7606,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,Z4233,Z139,Z139⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,Z6118,Z1779,Z1779⟩,⟨(R u113 Z2613 113),(R Z7164 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z273,Z4706,Z273,Z273⟩,⟨(R (R (R Z1121 u24 24) u30 30) u150 150),Z5256,(R (R (R Z1121 u24 24) u30 30) u150 150),(R (R (R Z1121 u24 24) u30 30) u150 150)⟩,⟨Z1988,(R (R Z6476 u24 24) u116 116),Z1988,Z1988⟩,⟨(R u56 Z2852 56),(R Z7326 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z400,Z4871,Z400,Z400⟩,⟨Z1306,Z5475,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6795,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7457 u30 30),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z5001,(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨Z1516,Z5719,Z1516,Z1516⟩,⟨(R u45 Z2334 45),(R Z6962 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3977 u78 78),(R Z7661 u24 24),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R Z7702 u30 30),(R u65 Z24 65)⟩,⟨(R u109 Z657 109),Z5041,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1579 32),Z5791,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7007 u30 30) u122 122),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z178,Z4484,Z178,Z178⟩,⟨(R u23 Z953 23),(R Z5158 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1856,(R (R Z6258 u16 16) u30 30),Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R (R Z7229 u24 24) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4763 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1141,Z5312,Z1141,Z1141⟩,⟨Z2035,(R (R Z6596 u30 30) u122 122),Z2035,Z2035⟩,⟨(R u43 Z3016 43),(R (R Z7363 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z471,(R Z4912 u78 78),Z471,Z471⟩,⟨Z1371,Z5597,Z1371,Z1371⟩,⟨(R u43 Z2221 43),(R Z6850 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3382,(R Z7513 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u78 78),(R (R Z7782 u30 30) u116 116),(R u1 Z41 1)⟩,⟨Z752,(R Z5068 u78 78),Z752,Z752⟩,⟨Z1617,Z5837,Z1617,Z1617⟩,⟨(R u113 Z2510 113),Z7068,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4551,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1017 92),(R Z5182 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1913,(R Z6314 u30 30),Z1913,Z1913⟩,⟨Z2777,(R Z7270 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z353,Z4793,Z353,Z353⟩,⟨(R (R (R u23 Z1172 23) u24 24) u151 151),Z5362,(R (R (R u23 Z1172 23) u24 24) u151 151),(R (R (R u23 Z1172 23) u24 24) u151 151)⟩,⟨(R u56 Z2057 56),Z6728,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u109 Z3147 109),(R (R Z7386 u16 16) u122 122),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4935,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5641,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u43 Z2251 43),Z6893,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3613,(R Z7572 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u78 78),Z7837,Z88⟩,⟨Z821,(R Z5093 u78 78),Z821,Z821⟩,⟨Z1755,Z6014,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z7119 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z4673,Z256,Z256⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,⟨(R u23 Z2807 23),(R Z7309 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z388,Z4843,Z388,Z388⟩,⟨Z1283,Z5445,Z1283,Z1283⟩,⟨Z2082,(R Z6773 u16 16),Z2082,Z2082⟩,⟨Z3211,(R Z7427 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z547 107),Z4980,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,Z5685,Z1496,Z1496⟩,⟨(R u109 Z2322 109),(R (R Z6930 u16 16) u122 122),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3800,Z7627,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z151,Z4246,Z151,Z151⟩,⟨Z904,(R Z5127 u78 78),Z904,Z904⟩,⟨Z1784,Z6174,Z1784,Z1784⟩,⟨(R u56 Z2635 56),(R (R Z7176 u16 16) u24 24),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z285,(R Z4733 u78 78),Z285,Z285⟩,⟨Z1125,Z5266,Z1125,Z1125⟩,⟨Z1992,(R (R Z6488 u24 24) u122 122),Z1992,Z1992⟩,⟨(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184),(R (R Z7332 u16 16) u24 24),(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨Z404,Z4878,Z404,Z404⟩,⟨Z1317,Z5486,Z1317,Z1317⟩,⟨Z2155,Z6803,Z2155,Z2155⟩,⟨Z3318,(R Z7466 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u92 Z597 92),Z5007,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1552,Z5726,Z1552,Z1552⟩,⟨(R u45 Z2338 45),Z6968,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3984,(R (R Z7665 u24 24) u122 122),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R Z7721 u122 122),(R u65 Z28 65)⟩,⟨(R u109 Z664 109),Z5049,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1583 23),Z5806,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R (R Z2458 u16 16) u64 64) u176 176),Z7024,(R (R (R Z2458 u16 16) u64 64) u176 176),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z183,Z4495,Z183,Z183⟩,⟨(R Z983 u87 87),(R Z5164 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1863 u164 164),(R Z6270 u16 16),(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨(R u56 Z2737 56),(R Z7234 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z328,Z4769,Z328,Z328⟩,⟨Z1145,Z5319,Z1145,Z1145⟩,⟨Z2044,Z6630,Z2044,Z2044⟩,⟨(R u45 Z3108 45),(R (R Z7367 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z476,(R Z4916 u78 78),Z476,Z476⟩,⟨(R (R Z1385 u28 28) u155 155),Z5617,(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,⟨(R (R u43 Z2225 43) u171 171),(R (R Z6854 u30 30) u122 122),(R (R u43 Z2225 43) u171 171),(R (R u43 Z2225 43) u171 171)⟩,⟨Z3418,(R Z7533 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4158 u78 78),(R (R Z7788 u30 30) u116 116),(R u1 Z45 1)⟩,⟨Z761,(R Z5075 u78 78),Z761,Z761⟩,⟨(R (R Z1622 u87 87) u96 96),Z5845,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2514 113),Z7079,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1023 92),Z5193,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1931 109),Z6350,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u120 120),(R Z7294 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z366,Z4804,Z366,Z366⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z5384,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2062,Z6742,Z2062,Z2062⟩,⟨Z3158,Z7398,Z3158,Z3158⟩⟩,⟨⟨(R Z511 u78 78),Z4947,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5652,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2309 45),(R Z6905 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3637,(R Z7579 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4188 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5097 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7140 u30 30) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z4688,Z263,Z263⟩,⟨(R Z1091 u87 87),Z5242,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1980,(R Z6452 u24 24),Z1980,Z1980⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7315 u16 16) u116 116),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z392,Z4850,Z392,Z392⟩,⟨Z1290,Z5452,Z1290,Z1290⟩,⟨Z2090,Z6780,Z2090,Z2090⟩,⟨(R (R Z3236 u64 64) u191 191),(R Z7431 u24 24),(R (R Z3236 u64 64) u191 191),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z556 107),Z4986,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,Z5691,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z6940,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3842,(R (R Z7641 u24 24) u122 122),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z160,Z4252,Z160,Z160⟩,⟨Z920,(R Z5132 u78 78),Z920,Z920⟩,⟨(R u43 Z1804 43),(R Z6198 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2652 u60 60),(R Z7182 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z294 u78 78),Z4746,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1129,Z5284,Z1129,Z1129⟩,⟨Z1996,Z6518,Z1996,Z1996⟩,⟨(R u113 Z2937 113),(R (R Z7337 u16 16) u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4889,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1333 u28 28) u30 30) u154 154),Z5493,(R (R (R Z1333 u28 28) u30 30) u154 154),(R (R (R Z1333 u28 28) u30 30) u154 154)⟩,⟨(R Z2178 u170 170),(R Z6813 u116 116),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨Z3325,(R Z7477 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u92 Z605 92),Z5023,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1567 u96 96),Z5732,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2358 109),(R Z6975 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z4032,(R (R Z7673 u24 24) u116 116),Z4032,Z4032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4050 u78 78),(R (R Z7679 u24 24) u116 116),(R u1 Z8 1)⟩,⟨(R u45 Z625 45),Z5030,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1572,Z5741,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6980 u24 24) u122 122),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z166,Z4444,Z166,Z166⟩,⟨Z929,(R Z5140 u78 78),Z929,Z929⟩,⟨(R u107 Z1828 107),(R Z6238 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),(R Z7193 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4755 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1134,Z5293,Z1134,Z1134⟩,⟨(R Z2021 u167 167),(R Z6578 u30 30),(R Z2021 u167 167),(R Z2021 u167 167)⟩,⟨Z2964,(R (R Z7344 u16 16) u30 30),Z2964,Z2964⟩⟩,⟨⟨Z455,Z4903,Z455,Z455⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z6825 u24 24),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3357,(R Z7496 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4120,(R Z7773 u30 30),(R u65 Z34 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),(R Z5060 u78 78),(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨(R u23 Z1589 23),Z5818,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u128 Z2481 128),(R Z7054 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z188,Z4530,Z188,Z188⟩,⟨Z989,(R Z5171 u78 78),Z989,Z989⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6282 u16 16),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u56 Z2749 56),Z7242,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z341,Z4776,Z341,Z341⟩,⟨(R u23 Z1161 23),Z5341,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2050,(R Z6715 u16 16),Z2050,Z2050⟩,⟨(R u45 Z3124 45),(R Z7374 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z488,Z4924,Z488,Z488⟩,⟨(R u92 Z1394 92),Z5627,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2239 107),Z6871,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3493,(R Z7552 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u78 78),(R Z7803 u116 116),(R u65 Z66 65)⟩,⟨Z773,(R Z5081 u78 78),Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5862,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7102 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4644,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1038 u116 116),Z5207,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,⟨(R Z2786 u120 120),(R Z7300 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z381,Z4826,Z381,Z381⟩,⟨Z1255,Z5410,Z1255,Z1255⟩,⟨Z2067,(R Z6764 u16 16),Z2067,Z2067⟩,⟨(R u128 Z3186 128),(R Z7411 u24 24),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4957,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1487 u30 30) u157 157),Z5662,(R (R Z1487 u30 30) u157 157),(R (R Z1487 u30 30) u157 157)⟩,⟨(R u109 Z2314 109),(R (R Z6920 u16 16) u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3756,(R Z7601 u30 30),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,Z6072,Z1776,Z1776⟩,⟨Z2575,Z7159,Z2575,Z2575⟩⟩,⟨⟨Z270,Z4703,Z270,Z270⟩,⟨Z1102,Z5250,Z1102,Z1102⟩,⟨Z1985,(R Z6466 u24 24),Z1985,Z1985⟩,⟨(R u56 Z2841 56),(R (R Z7323 u16 16) u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z397,Z4858,Z397,Z397⟩,⟨Z1302,Z5459,Z1302,Z1302⟩,⟨(R Z2100 u120 120),Z6790,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z3263 u123 123),(R Z7453 u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z4996,(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z1513,Z5700,Z1513,Z1513⟩,⟨(R u45 Z2331 45),Z6955,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3866,(R (R Z7656 u24 24) u30 30),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R Z7697 u30 30),(R u65 Z21 65)⟩,⟨(R u45 Z633 45),Z5036,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u32 Z1576 32),Z5752,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7004 u30 30) u116 116),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z174,Z4472,Z174,Z174⟩,⟨Z933,(R Z5146 u78 78),Z933,Z933⟩,⟨Z1849,(R (R Z6248 u16 16) u24 24),Z1849,Z1849⟩,⟨(R u113 Z2718 113),(R Z7215 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,(R Z4760 u78 78),Z309,Z309⟩,⟨Z1138,Z5302,Z1138,Z1138⟩,⟨Z2029,(R Z6586 u30 30),Z2029,Z2029⟩,⟨Z2971,(R Z7349 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z465,(R Z4908 u78 78),Z465,Z465⟩,⟨Z1350,Z5592,Z1350,Z1350⟩,⟨(R u43 Z2213 43),(R Z6834 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3375,(R (R Z7507 u24 24) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4132 u78 78),(R Z7778 u30 30),(R u1 Z38 1)⟩,⟨(R (R Z748 u16 16) u143 143),(R Z5065 u78 78),(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨Z1610,Z5827,Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z7061 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z4536,Z192,Z192⟩,⟨Z1005,(R Z5177 u78 78),Z1005,Z1005⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z6302 u24 24),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨Z2768,(R Z7261 u30 30),Z2768,Z2768⟩⟩,⟨⟨(R Z350 u87 87),Z4782,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1165 23),Z5350,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2054,Z6724,Z2054,Z2054⟩,⟨(R u109 Z3141 109),(R (R Z7383 u16 16) u116 116),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z501,Z4929,Z501,Z501⟩,⟨(R u92 Z1442 92),Z5633,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2246 43),Z6878,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3517,(R Z7567 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4171 u78 78),(R Z7809 u116 116),(R u65 Z70 65)⟩,⟨Z808,(R Z5087 u78 78),Z808,Z808⟩,⟨Z1742,(R Z5984 u24 24),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R (R Z7113 u24 24) u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z4668,Z244,Z244⟩,⟨(R u23 Z1057 23),Z5215,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R Z1967 u166 166),Z6422,(R Z1967 u166 166),(R Z1967 u166 166)⟩,⟨(R u56 Z2795 56),(R (R Z7305 u16 16) u122 122),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z385,Z4837,Z385,Z385⟩,⟨Z1278,Z5437,Z1278,Z1278⟩,⟨Z2077,(R Z6768 u16 16),Z2077,Z2077⟩,⟨(R u128 Z3200 128),(R Z7423 u24 24),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u43 Z532 43),Z4961,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1492 u157 157),Z5679,(R Z1492 u157 157),(R Z1492 u157 157)⟩,⟨(R u109 Z2319 109),(R Z6926 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3774,Z7619,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5122 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R Z6134 u30 30),Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z7167,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z4707,Z276,Z276⟩,⟨Z1122,Z5257,Z1122,Z1122⟩,⟨Z1989,(R Z6478 u24 24),Z1989,Z1989⟩,⟨(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R Z7327 u16 16) u116 116),(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R (R u56 Z2861 56) u64 64) u184 184)⟩⟩,⟨⟨Z401,Z4875,Z401,Z401⟩,⟨Z1307,Z5479,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6797 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7458 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z593,Z5003,Z593,Z593⟩,⟨Z1517,Z5720,Z1517,Z1517⟩,⟨(R u45 Z2335 45),Z6964,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3979 u78 78),(R (R Z7662 u24 24) u116 116),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R (R Z7703 u30 30) u122 122),(R u65 Z25 65)⟩,⟨(R u109 Z659 109),Z5042,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 (R u23 Z1580 23) 32),Z5795,(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨Z2435,Z7010,Z2435,Z2435⟩⟩,⟨⟨Z179,Z4488,Z179,Z179⟩,⟨(R u23 Z954 23),(R Z5159 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1859 u164 164),(R (R Z6260 u16 16) u30 30),(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨(R u113 Z2726 113),(R Z7230 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z319 23),(R Z4766 u78 78),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1142,Z5315,Z1142,Z1142⟩,⟨Z2038,Z6606,Z2038,Z2038⟩,⟨(R u43 Z3018 43),(R (R Z7364 u16 16) u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z472,(R Z4913 u78 78),Z472,Z472⟩,⟨(R (R Z1381 u28 28) u155 155),Z5601,(R (R Z1381 u28 28) u155 155),(R (R Z1381 u28 28) u155 155)⟩,⟨(R u43 Z2222 43),(R (R Z6851 u30 30) u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3412,(R Z7517 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u78 78),(R Z7783 u30 30),(R u1 Z42 1)⟩,⟨Z753,(R Z5071 u78 78),Z753,Z753⟩,⟨(R (R Z1619 u87 87) u96 96),Z5838,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2511 113),Z7069,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4552,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1018,(R Z5185 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1918 109),(R Z6316 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2778,Z7280,Z2778,Z2778⟩⟩,⟨⟨Z354,Z4794,Z354,Z354⟩,⟨(R (R (R u23 Z1173 23) u24 24) u151 151),Z5365,(R (R (R u23 Z1173 23) u24 24) u151 151),(R (R (R u23 Z1173 23) u24 24) u151 151)⟩,⟨Z2058,(R Z6732 u16 16),Z2058,Z2058⟩,⟨(R u109 Z3150 109),(R (R Z7388 u16 16) u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z508 u78 78),Z4936,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5642,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2299 45),(R Z6896 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3632,(R (R Z7573 u24 24) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4183 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5094 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1756,Z6034,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z7137 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,Z4674,Z258,Z258⟩,⟨Z1078,Z5221,Z1078,Z1078⟩,⟨Z1975,Z6438,Z1975,Z1975⟩,⟨Z2827,(R (R Z7311 u16 16) u30 30),Z2827,Z2827⟩⟩,⟨⟨Z389,Z4844,Z389,Z389⟩,⟨Z1284,Z5446,Z1284,Z1284⟩,⟨Z2084,(R (R Z6774 u16 16) u116 116),Z2084,Z2084⟩,⟨(R (R Z3232 u64 64) u191 191),(R Z7428 u24 24),(R (R Z3232 u64 64) u191 191),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z548 107),Z4983,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1497,Z5686,Z1497,Z1497⟩,⟨(R u109 Z2323 109),(R Z6934 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3810,(R (R Z7634 u24 24) u30 30),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,Z4248,Z152,Z152⟩,⟨Z906,(R Z5129 u78 78),Z906,Z906⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2640 56),(R Z7177 u16 16),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z286,Z4734,Z286,Z286⟩,⟨Z1126,Z5267,Z1126,Z1126⟩,⟨Z1993,(R Z6498 u30 30),Z1993,Z1993⟩,⟨(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184),(R (R (R Z7334 u16 16) u24 24) u30 30),(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨Z405,Z4882,Z405,Z405⟩,⟨Z1327,Z5487,Z1327,Z1327⟩,⟨Z2171,(R Z6806 u24 24),Z2171,Z2171⟩,⟨Z3319,(R Z7474 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u92 Z599 92),Z5010,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1554,Z5727,Z1554,Z1554⟩,⟨(R u45 Z2339 45),(R Z6971 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z4004,(R (R Z7668 u24 24) u116 116),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R Z7769 u30 30),(R u65 Z29 65)⟩,⟨(R Z665 u78 78),Z5050,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1585,Z5809,Z1585,Z1585⟩,⟨(R (R (R Z2459 u16 16) u64 64) u176 176),(R Z7027 u116 116),(R (R (R Z2459 u16 16) u64 64) u176 176),(R (R (R Z2459 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z184,Z4496,Z184,Z184⟩,⟨(R Z984 u87 87),(R Z5165 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1864,(R Z6272 u16 16),Z1864,Z1864⟩,⟨(R u56 Z2738 56),(R Z7235 u24 24),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z330,Z4771,Z330,Z330⟩,⟨Z1146,Z5321,Z1146,Z1146⟩,⟨Z2046,Z6638,Z2046,Z2046⟩,⟨(R u45 Z3111 45),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z477,(R Z4919 u78 78),Z477,Z477⟩,⟨(R u92 Z1387 92),Z5619,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2232 107),Z6857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3420,(R (R Z7534 u30 30) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4159 u78 78),(R (R (R Z7789 u30 30) u116 116) u122 122),(R u65 Z62 65)⟩,⟨Z762,(R Z5076 u78 78),Z762,Z762⟩,⟨(R (R Z1623 u87 87) u96 96),Z5846,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2515 113),(R Z7086 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1026 92),Z5199,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1939,Z6371,Z1939,Z1939⟩,⟨(R Z2782 u120 120),(R (R Z7295 u16 16) u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z4805,(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z5389,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u56 Z2063 56),(R Z6743 u116 116),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R (R Z3180 u30 30) u64 64) u190 190),(R Z7399 u24 24),(R (R (R Z3180 u30 30) u64 64) u190 190),(R (R (R Z3180 u30 30) u64 64) u190 190)⟩⟩,⟨⟨Z512,Z4951,Z512,Z512⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5655,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2310 45),(R Z6908 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3639,(R Z7597 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z828 u96 96),(R Z5100 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1771,Z6058,Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z7141 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z265,Z4689,Z265,Z265⟩,⟨Z1093,Z5245,Z1093,Z1093⟩,⟨Z1981,(R (R Z6458 u24 24) u30 30),Z1981,Z1981⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7316 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z393,Z4852,Z393,Z393⟩,⟨Z1292,Z5453,Z1292,Z1292⟩,⟨Z2093,(R Z6781 u24 24),Z2093,Z2093⟩,⟨(R u128 Z3239 128),(R (R Z7432 u24 24) u122 122),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4989,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1506,Z5692,Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z6942,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3847,(R (R Z7652 u24 24) u30 30),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z161,Z4310,Z161,Z161⟩,⟨Z921,(R Z5133 u78 78),Z921,Z921⟩,⟨(R u107 Z1815 107),(R Z6200 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2682 49),(R Z7184 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4750,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1130,Z5285,Z1130,Z1130⟩,⟨Z2006,(R Z6570 u30 30),Z2006,Z2006⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R (R Z7338 u16 16) u24 24) u116 116),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z4892,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1334 92),Z5494,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2180 u170 170),(R (R Z6820 u24 24) u30 30),(R Z2180 u170 170),(R Z2180 u170 170)⟩,⟨Z3326,(R Z7479 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z608 92),Z5024,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5733,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2360 109),(R Z6976 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z4044,(R Z7674 u24 24),Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u78 78),(R (R (R Z7680 u24 24) u116 116) u122 122),(R u1 Z18 1)⟩,⟨(R u45 Z627 45),Z5031,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u32 Z1573 32),Z5742,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7001 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z167,Z4452,Z167,Z167⟩,⟨Z930,(R Z5141 u78 78),Z930,Z930⟩,⟨(R u107 Z1830 107),(R Z6242 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2712 113),Z7194,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,(R Z4756 u78 78),Z300,Z300⟩,⟨Z1135,Z5297,Z1135,Z1135⟩,⟨(R Z2022 u167 167),(R Z6580 u30 30),(R Z2022 u167 167),(R Z2022 u167 167)⟩,⟨Z2965,(R Z7345 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4904 u78 78),Z459,Z459⟩,⟨(R u92 Z1344 92),Z5508,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z6826 u24 24),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3359,(R (R Z7503 u24 24) u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,(R Z4122 u78 78),(R (R Z7774 u30 30) u122 122),Z35⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),(R Z5061 u78 78),(R (R (R Z697 u16 16) u30 30) u142 142),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,⟨(R u23 Z1590 23),Z5822,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2483 u108 108),(R (R Z7056 u16 16) u24 24),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z189,Z4532,Z189,Z189⟩,⟨Z992,(R Z5172 u78 78),Z992,Z992⟩,⟨(R Z1885 u108 108),(R (R Z6286 u16 16) u122 122),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u56 Z2750 56),(R Z7257 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z344,Z4777,Z344,Z344⟩,⟨(R u23 Z1162 23),Z5344,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2051,(R Z6719 u24 24),Z2051,Z2051⟩,⟨(R u109 Z3134 109),(R (R Z7375 u16 16) u122 122),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z489,Z4925,Z489,Z489⟩,⟨Z1397,Z5630,Z1397,Z1397⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z6872 u122 122),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3495,(R Z7557 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),Z7804,(R u65 Z67 65)⟩,⟨Z774,(R Z5082 u78 78),Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5868,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z7104,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z4648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z5209,Z1042,Z1042⟩,⟨Z1962,(R Z6414 u30 30),Z1962,Z1962⟩,⟨Z2787,(R Z7301 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z382,Z4832,Z382,Z382⟩,⟨Z1257,Z5411,Z1257,Z1257⟩,⟨(R u56 Z2068 56),(R Z6765 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u128 Z3188 128),(R Z7414 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4958,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1488 u30 30) u157 157),Z5674,(R (R Z1488 u30 30) u157 157),(R (R Z1488 u30 30) u157 157)⟩,⟨(R u109 Z2315 109),(R Z6921 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3765,(R Z7602 u30 30),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4228,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5119 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,Z6086,Z1777,Z1777⟩,⟨(R u49 Z2576 49),Z7160,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z271,Z4704,Z271,Z271⟩,⟨Z1105,Z5252,Z1105,Z1105⟩,⟨Z1986,(R Z6470 u24 24),Z1986,Z1986⟩,⟨(R u56 Z2843 56),(R Z7324 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z398,Z4868,Z398,Z398⟩,⟨Z1304,Z5473,Z1304,Z1304⟩,⟨(R Z2101 u120 120),Z6793,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7455 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z4997,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨Z1514,Z5701,Z1514,Z1514⟩,⟨(R u45 Z2332 45),Z6956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3868,(R (R Z7657 u24 24) u30 30),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R Z7699 u30 30),(R u65 Z22 65)⟩,⟨(R u45 Z634 45),Z5037,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 (R u23 Z1577 23) 32),Z5789,(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z176,Z4480,Z176,Z176⟩,⟨Z934,(R Z5147 u78 78),Z934,Z934⟩,⟨Z1850,(R Z6250 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7218 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4761 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1139,Z5305,Z1139,Z1139⟩,⟨Z2032,(R Z6588 u30 30),Z2032,Z2032⟩,⟨(R Z2972 u60 60),(R (R Z7351 u16 16) u122 122),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z466,(R Z4909 u78 78),Z466,Z466⟩,⟨(R Z1358 u122 122),Z5593,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u43 Z2214 43),(R Z6848 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3378,(R Z7508 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u78 78),(R Z7779 u30 30),(R u1 Z39 1)⟩,⟨(R (R Z749 u16 16) u143 143),(R Z5066 u78 78),(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,⟨Z1611,Z5830,Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R Z7062 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z4548,Z193,Z193⟩,⟨(R (R (R Z1011 u24 24) u28 28) u148 148),(R Z5178 u78 78),(R (R (R Z1011 u24 24) u28 28) u148 148),(R (R (R Z1011 u24 24) u28 28) u148 148)⟩,⟨Z1890,(R Z6304 u24 24),Z1890,Z1890⟩,⟨Z2769,(R (R Z7263 u30 30) u122 122),Z2769,Z2769⟩⟩,⟨⟨(R Z351 u87 87),Z4783,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1166 23),Z5351,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2055 56),Z6725,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u109 Z3143 109),(R Z7384 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z505,Z4931,Z505,Z505⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5637,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2247 43),(R Z6889 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3553,(R (R Z7569 u24 24) u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u78 78),Z7812,(R u65 Z71 65)⟩,⟨Z810,(R Z5090 u78 78),Z810,Z810⟩,⟨Z1743,(R Z5994 u30 30),Z1743,Z1743⟩,⟨(R u49 Z2526 49),(R Z7114 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4670,Z247,Z247⟩,⟨Z1067,Z5216,Z1067,Z1067⟩,⟨Z1970,Z6426,Z1970,Z1970⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z7307 u16 16),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z386,Z4838,Z386,Z386⟩,⟨Z1279,Z5438,Z1279,Z1279⟩,⟨Z2079,(R (R Z6770 u16 16) u30 30),Z2079,Z2079⟩,⟨Z3204,(R (R Z7425 u24 24) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u107 Z542 107),Z4964,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1493,Z5681,Z1493,Z1493⟩,⟨(R u109 Z2320 109),(R (R Z6927 u16 16) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3794,(R Z7623 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z146,Z4235,Z146,Z146⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z6170 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R Z7173 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z4708,Z277,Z277⟩,⟨Z1123,Z5262,Z1123,Z1123⟩,⟨Z1990,(R Z6482 u24 24),Z1990,Z1990⟩,⟨(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184),(R Z7328 u16 16),(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨Z402,Z4876,Z402,Z402⟩,⟨Z1315,Z5480,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6800,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R Z7459 u30 30) u122 122),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u92 Z594 92),Z5004,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1518,Z5723,Z1518,Z1518⟩,⟨(R u45 Z2336 45),Z6965,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3980 u78 78),(R Z7663 u24 24),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,Z7706,(R u65 Z26 65)⟩,⟨(R u109 Z660 109),Z5045,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 (R u23 Z1581 23) 32),Z5797,(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R (R Z2456 u64 64) u176 176),(R Z7022 u116 116),(R (R Z2456 u64 64) u176 176),(R (R Z2456 u64 64) u176 176)⟩⟩,⟨⟨Z180,Z4492,Z180,Z180⟩,⟨Z960,(R Z5160 u78 78),Z960,Z960⟩,⟨(R Z1860 u164 164),(R Z6264 u16 16),(R Z1860 u164 164),(R Z1860 u164 164)⟩,⟨Z2734,(R Z7232 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z320 23),(R Z4767 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1143,Z5316,Z1143,Z1143⟩,⟨Z2041,Z6620,Z2041,Z2041⟩,⟨(R u43 Z3019 43),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z474,(R Z4914 u78 78),Z474,Z474⟩,⟨(R (R Z1382 u28 28) u155 155),Z5603,(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,⟨(R u43 Z2223 43),(R Z6852 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3415,(R Z7531 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4156 u78 78),(R Z7784 u30 30),(R u1 Z43 1)⟩,⟨Z755,(R Z5072 u78 78),Z755,Z755⟩,⟨(R (R Z1620 u87 87) u96 96),Z5841,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),(R Z7070 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4601,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1020 92),(R Z5186 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 Z1924 109),Z6318,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R Z7281 u122 122),Z2779,Z2779⟩⟩,⟨⟨Z357,Z4801,Z357,Z357⟩,⟨Z1239,Z5372,Z1239,Z1239⟩,⟨(R u56 Z2059 56),(R Z6736 u24 24),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3151 109),(R Z7392 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z509,Z4937,Z509,Z509⟩,⟨(R u92 Z1453 92),Z5645,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2300 45),Z6898,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3633,(R Z7574 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4184 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z825 u78 78),(R Z5095 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1768,(R Z6038 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z7138 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z4675,Z261,Z261⟩,⟨(R Z1089 u87 87),Z5240,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1976,(R Z6442 u122 122),Z1976,Z1976⟩,⟨Z2830,(R Z7312 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z390,Z4847,Z390,Z390⟩,⟨Z1286,Z5447,Z1286,Z1286⟩,⟨Z2086,(R Z6776 u16 16),Z2086,Z2086⟩,⟨(R (R Z3234 u64 64) u191 191),(R (R Z7429 u24 24) u116 116),(R (R Z3234 u64 64) u191 191),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z551 107),Z4984,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1498,Z5687,Z1498,Z1498⟩,⟨(R u109 Z2324 109),(R Z6937 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3813,(R Z7635 u24 24),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z158,Z4249,Z158,Z158⟩,⟨Z907,(R Z5130 u78 78),Z907,Z907⟩,⟨(R u43 Z1801 43),(R Z6186 u24 24),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2641 56),(R (R Z7179 u16 16) u30 30),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z289,Z4743,Z289,Z289⟩,⟨Z1127,Z5278,Z1127,Z1127⟩,⟨Z1994,(R Z6500 u30 30),Z1994,Z1994⟩,⟨Z2893,(R (R Z7335 u16 16) u24 24),Z2893,Z2893⟩⟩,⟨⟨Z406,Z4883,Z406,Z406⟩,⟨(R (R (R Z1328 u28 28) u30 30) u154 154),Z5489,(R (R (R Z1328 u28 28) u30 30) u154 154),(R (R (R Z1328 u28 28) u30 30) u154 154)⟩,⟨Z2175,(R Z6809 u30 30),Z2175,Z2175⟩,⟨Z3321,Z7475,Z3321,Z3321⟩⟩,⟨⟨Z602,Z5011,Z602,Z602⟩,⟨Z1563,Z5730,Z1563,Z1563⟩,⟨(R u109 Z2356 109),(R (R Z6973 u24 24) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z4029,(R Z7669 u24 24),Z4029,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4117,(R Z7770 u30 30),(R u65 Z30 65)⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z5056,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨(R u23 Z1586 23),Z5810,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R (R Z2460 u16 16) u64 64) u176 176),(R Z7028 u116 116),(R (R (R Z2460 u16 16) u64 64) u176 176),(R (R (R Z2460 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z185,Z4508,Z185,Z185⟩,⟨(R Z985 u87 87),(R Z5166 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R (R Z6274 u16 16) u116 116),Z1867,Z1867⟩,⟨(R u56 Z2745 56),(R (R Z7236 u24 24) u122 122),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z331,Z4772,Z331,Z331⟩,⟨Z1147,Z5322,Z1147,Z1147⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,⟨(R u45 Z3113 45),(R Z7371 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z478,(R Z4920 u78 78),Z478,Z478⟩,⟨(R u92 Z1388 92),Z5620,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2234 107),Z6863,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3488,(R Z7535 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u78 78),(R Z7791 u30 30),(R u65 Z63 65)⟩,⟨Z764,(R Z5077 u78 78),Z764,Z764⟩,⟨(R Z1624 u87 87),Z5852,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2516 113),(R Z7090 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4629,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1027,Z5200,Z1027,Z1027⟩,⟨Z1943,Z6386,Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R Z7296 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),Z4808,(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z5392,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2064,Z6745,Z2064,Z2064⟩,⟨(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z7402 u30 30),(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R u43 Z516 43),Z4953,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R u92 Z1460 92) u96 96),Z5657,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2311 45),(R Z6917 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3641,(R Z7598 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4206,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5101 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1772,(R Z6066 u30 30),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7142 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z4691,Z267,Z267⟩,⟨(R Z1094 u87 87),Z5246,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1982,(R (R Z6460 u24 24) u30 30),Z1982,Z1982⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7317 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z394,Z4853,Z394,Z394⟩,⟨Z1293,Z5455,Z1293,Z1293⟩,⟨(R Z2096 u120 120),(R Z6784 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 Z3241 128),(R Z7435 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4990,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1507,Z5693,Z1507,Z1507⟩,⟨(R u109 Z2328 109),(R Z6947 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3848,(R (R Z7653 u24 24) u30 30),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z162,Z4351,Z162,Z162⟩,⟨Z922,(R Z5136 u78 78),Z922,Z922⟩,⟨(R u107 Z1818 107),Z6218,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2687 49),(R Z7185 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z296,(R Z4751 u78 78),Z296,Z296⟩,⟨Z1131,Z5286,Z1131,Z1131⟩,⟨(R Z2017 u167 167),(R Z6572 u30 30),(R Z2017 u167 167),(R Z2017 u167 167)⟩,⟨Z2952,(R (R Z7339 u16 16) u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),Z4893,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1335 92),Z5497,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2199,(R Z6821 u24 24),Z2199,Z2199⟩,⟨Z3327,(R Z7480 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z613 u108 108),Z5027,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5736,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2361 109),(R (R Z6977 u24 24) u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z4045,(R Z7675 u24 24),Z4045,Z4045⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36346 ok36346)
