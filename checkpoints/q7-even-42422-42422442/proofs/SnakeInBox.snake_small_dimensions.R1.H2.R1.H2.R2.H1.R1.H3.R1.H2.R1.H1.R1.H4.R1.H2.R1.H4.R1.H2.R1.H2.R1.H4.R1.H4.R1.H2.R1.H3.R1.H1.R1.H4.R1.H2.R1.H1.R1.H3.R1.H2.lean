import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131113) (lf 7010609522600271380530) (lf 57349)) (node (lf 10846928731713944436742) (lf 900827140743299136) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114341567) (lf 7600959365160463040542) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 1062965523153518652) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454791) (lf 3293455) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 918821195066474526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 927851485944463432) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 8560226073697495678984) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671497359) (lf 3408225) (lf 10671497359) (lf 10671497359)) (node (lf 11879653521) (lf 113259362353230) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 102262903865402) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 8707601874500905631764) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080595987) (lf 112163273441356) (lf 2080595987) (lf 2080595987)) (node (lf 450585) (lf 900803496411463704) (lf 450585) (lf 450585)) (node (lf 134704738771141) (lf 1080987064193646688) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722499121) (lf 9003083054849314373668) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597579) (lf 14020088513050675216444) (lf 8707718990081450033212) (lf 1597579)) (node (lf 2751782949) (lf 109964250021960) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702576) (lf 8855392005370522796062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843421) (lf 1099005866588143720) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3326247) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 1080956279210246184) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 8264979114614571089974) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 7231862344203410636812) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879456911) (lf 3178861) (lf 11879456911) (lf 11879456911)) (node (lf 133603213631667) (lf 7084261376612771282968) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 8855365002464456196160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 7674692292762348781588) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220749) (lf 878307490654584856) (lf 1220749) (lf 1220749)) (node (lf 1531963) (lf 8855446045267516456984) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 950340894631034892) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 1153025969352065062) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 10000343173) (lf 9445881521099733975230) (lf 9003074060844199149628) (lf 10000343173)) (node (lf 7046832169) (lf 123156242038880) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 7600878305864728363048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348688) (lf 1153002877594271752) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3195197) (lf 1155085) (lf 1155085)) (node (lf 16040468647) (lf 864793392700719162) (lf 16040468647) (lf 16040468647)) (node (lf 13893214411) (lf 1008906380142968886) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 8707709956493916209164) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 7852154917) (lf 756688308603781144) (lf 7852154917) (lf 7852154917)) (node (lf 114912858316945) (lf 105561438748736) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856897103) (lf 7010510435711887654948) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 8191210140077751713934) (lf 837759151492251678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029098) (lf 8264898036627138740254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 950352990869733412) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 1153025969620500522) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 8781695128555888640080) (lf 9597689991)) (node (lf 1044928033423917192) (lf 864774701003046936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630279) (lf 9371846801737359360040) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8560081958509419560968) (lf 1892515) (lf 1892515))) (node (node (lf 13758505101) (lf 3490125) (lf 13758505101) (lf 13758505101)) (node (lf 1071953479747289230) (lf 918844284810657864) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724082885) (lf 900822188109135930) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461640) (lf 1153018271159943182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 7986470967) (lf 8264979098121896673304) (lf 7986470967) (lf 7986470967)) (node (lf 8265082710607389065360) (lf 954875279242330188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114734831) (lf 7010609514903689986084) (lf 17114734831) (lf 17114734831))) (node (node (lf 352291) (lf 112161730093132) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 7600896314765679738910) (lf 1564735) (lf 1564735)) (node (lf 1008925627771322520) (lf 1062965521945559082) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 134706416615636) (lf 7231979457584931782704) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 548871) (lf 8389615675) (lf 8707718984583891894322) (lf 548871)) (node (lf 10847144912192639614982) (lf 1008913531800387648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819325087) (lf 7600977379558972555294) (lf 12819325087) (lf 12819325087)) (node (lf 2056395) (lf 1098994320172548156) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454789) (lf 3473695) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577771) (lf 1080950781652107294) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 927853684967718988) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 1153035862943596552) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706443) (lf 3514795) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766697) (lf 1080987065535823968) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 6567806583544469602324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269907) (lf 9664659523) (lf 1269907) (lf 1269907)) (node (lf 8120623145) (lf 8855355973274968883224) (lf 8120623145) (lf 8120623145)) (node (lf 9003002018649834406084) (lf 1144037459111149664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 7010555472807673069606) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1089541) (lf 2089087) (lf 8560172059089269456956) (lf 1089541)) (node (lf 26940786663433) (lf 112163273277516) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 1008893186003435550) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 140753327775852) (lf 794719) (lf 794719))) (node (node (lf 5033287691) (lf 3309867) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 109962706681928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668971721) (lf 7822284278442500816950) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 6936723446222775697420) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3342701) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089973376620322978) (lf 8264852997332330070040) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523156041) (lf 8265096213702441074752) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 1153025968144105492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810573) (lf 918841536568459288) (lf 1810573) (lf 1810573)) (node (lf 34638576115755) (lf 1080947481506611224) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 140746884276236) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 1153049059096592422) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11074117765) (lf 141304358904033) (lf 8560172060188781084734) (lf 11074117765)) (node (lf 92919941079177) (lf 131954482577520) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 837761897721184296) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 7674584199774221926408) (lf 843877) (lf 843877))) (node (node (lf 147339658502154) (lf 3522881) (lf 147339658502154) (lf 147339658502154)) (node (lf 12819194023) (lf 1080966174814896186) (lf 12819194023) (lf 12819194023)) (node (lf 13893197963) (lf 100063880609846) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 1153029266142167052) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (node (lf 958525) (lf 954857689203769368) (lf 958525) (lf 958525)) (node (lf 132506252353743) (lf 8855355999663247949896) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573222) (lf 7674611236765148987428) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1843359) (lf 927848736225869854) (lf 1843359) (lf 1843359)) (node (lf 9224227823600260169882) (lf 94568604172318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 1044957720103157796) (lf 5973385241) (lf 5973385241)) (node (lf 16846315699) (lf 1153049059365027882) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 1153052360450097232) (lf 11208351879)) (node (lf 1342104577679573002) (lf 954846693550620696) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13893181639) (lf 8265069178910537269288) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 7010609499510527197192) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446953) (lf 1080973871396290632) (lf 62126769446953) (lf 62126769446953)) (node (lf 112713566560397) (lf 8855355991966666555450) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110232232) (lf 8781496933888400261134) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12282159251) (lf 83572547936280) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 7379562404179991855128) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609772716176) (lf 9371954907919625748556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911055) (lf 1153024869706203172) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400995) (lf 139651064365182) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 837756400431480862) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 950367285326413872) (lf 1007699) (lf 1007699)) (node (lf 8523817079) (lf 8560226095687728234544) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1204357) (lf 17114816747) (lf 8560226096787239862322) (lf 1204357)) (node (lf 100616656707719) (lf 105561169879104) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325175) (lf 918821193724297246) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 140752455172156) (lf 1810525) (lf 1810525))) (node (node (lf 110512261177481) (lf 3195173) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059277) (lf 94569275457576) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754527527676485877768) (lf 1008919577772163150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 1153055654153191432) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 3228003) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833297) (lf 131951059992688) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465358) (lf 7600977398250670227520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 7674638249566820237332) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671579275) (lf 139651064135806) (lf 10671579275) (lf 10671579275)) (node (lf 991297) (lf 8265069170114444247064) (lf 991297) (lf 991297)) (node (lf 729159) (lf 139646433460344) (lf 729159) (lf 729159)) (node (lf 141303419363561) (lf 1153018272770555942) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630585349) (lf 14093884496544365527102) (lf 8560226102284798001212) (lf 4630585349)) (node (lf 57727112241161) (lf 1008922877850550356) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1080950780309930014) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 140753864745076) (lf 1843423) (lf 1843423))) (node (node (lf 10403029131) (lf 3244337) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 131952939237488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 9371810780636921724982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1153018271025725452) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 3375473) (lf 114910844559501) (lf 114910844559501)) (node (lf 499763) (lf 9371657641756916432920) (lf 499763) (lf 499763)) (node (lf 62127843434569) (lf 9371900858127027437632) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152620) (lf 9002947938064399990804) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 990895282450497676) (lf 954870333587488792) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105016045559987) (lf 1143997876692516888) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023635) (lf 950352989795991572) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 1153018273038991402) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221798021) (lf 141304291655872) (lf 1153055657777070142) (lf 13221798021)) (node (lf 128104447402121) (lf 139651063988344) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 7822284270745919422504) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583339) (lf 918839886764146752) (lf 16040583339) (lf 16040583339)) (node (lf 42336231399437) (lf 7600923351756606799930) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 1153052355886694412) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14295408787) (lf 3441021) (lf 14295408787) (lf 14295408787)) (node (lf 4093943829) (lf 7084369463003828371480) (lf 4093943829) (lf 4093943829)) (node (lf 132505178579145) (lf 8265096218100487585864) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584176538450182222) (lf 7674638258362913259556) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1843353) (lf 89620801847326) (lf 1843353) (lf 1843353)) (node (lf 8389107771) (lf 7600878300367170224158) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 950362886608748582) (lf 8120901705) (lf 8120901705)) (node (lf 7852679253) (lf 7674647272159237783600) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1122313) (lf 3326217) (lf 1153051262549065832) (lf 1122313)) (node (lf 10994736881380117200906) (lf 83572548403224) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165191) (lf 954855488033030184) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 8707709954294892953608) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794827) (lf 3424599) (lf 43432789794827) (lf 43432789794827)) (node (lf 167133284139057) (lf 1008918476381487180) (lf 167133284139057) (lf 167133284139057)) (node (lf 130306960662733) (lf 9371873833230728282170) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742763) (lf 1153035863346249742) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 107212988088350) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 8265006119719660945432) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 1008919574550937678) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 1153025969217847332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 125905692598437) (lf 107214598504502) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 7600923336363444011038) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608356753915930) (lf 140752455073840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 1153035865627951152) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1204359) (lf 1144052310303654074) (lf 1153051258925187122) (lf 1204359)) (node (lf 127005875298439) (lf 1144021520621748288) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 8855364983772758523934) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1098994320709419076) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454313395251101828) (lf 3162407) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 918826692624613416) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 123156846051424) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 7231790286609372577804) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 3211625) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 139647641436280) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 918839885421969472) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144652) (lf 7674647256766074994708) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1269909) (lf 837753097467224088) (lf 1269909) (lf 1269909)) (node (lf 4362412057) (lf 8855392002071987912728) (lf 4362412057) (lf 4362412057)) (node (lf 679959) (lf 1004399483054063624) (lf 679959) (lf 679959)) (node (lf 132507191877809) (lf 8707709970787567370278) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2483200005) (lf 141304358985967) (lf 8707908141265799938108) (lf 2483200005)) (node (lf 2751766537) (lf 116561319788628) (lf 2751766537) (lf 2751766537)) (node (lf 42336097181701) (lf 1144001175227432990) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 7674485120582419595272) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 11879669903) (lf 918834389206007862) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443753096) (lf 8265096208204882935862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1153019370537369612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027202705) (lf 3359091) (lf 14027202705) (lf 14027202705)) (node (lf 4094058533) (lf 7527028270378879615000) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192781) (lf 9371954901322555981888) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 1153051256911921172) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10551960982613777399822) (lf 107212585238552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 7084306415907579953182) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 1044951121959649300) (lf 2023623) (lf 2023623)) (node (lf 1990771) (lf 1153019372550635562) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 1153051260133146692) (lf 2617319431)) (node (lf 128104984289417) (lf 756688309945958424) (lf 128104984289417) (lf 128104984289417)) (node (lf 7822338331541218279556) (lf 9371810772940340330536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3424585) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040386703) (lf 1080969473349779520) (lf 16040386703) (lf 16040386703)) (node (lf 59928551661581) (lf 864793391090106426) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 7674584203072756809742) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954846693886673028) (lf 3383707) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 819738703387082776) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 8855365009061525962828) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 7010564478907416199204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15101075609) (lf 1144003926154002462) (lf 15101075609) (lf 15101075609)) (node (lf 12953559227) (lf 819742001921966110) (lf 12953559227) (lf 12953559227)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 8389566549) (lf 8560136023695180660784) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 9740205152082650513412) (lf 3293453) (lf 1153055660864077932) (lf 9740205152082650513412)) (node (lf 102815948431499) (lf 819742003264143390) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 1144006672785539112) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 8560145008904202862600) (lf 7852630117) (lf 7852630117))) (node (node (lf 1216014782356905994) (lf 3440987) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 12953460909) (lf 1144026465202847820) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 9371954898024021098554) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 6567779561946705330196) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893333) (lf 107214867136570) (lf 10268893333) (lf 10268893333)) (node (lf 1107986125593821334) (lf 9371810764144247308312) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1744981) (lf 1080980466855444564) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 9002947946860493013028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8412490009117514285188) (lf 1080971125435793466) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 864777997927317534) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 140752455090226) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 8781713125362212110384) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 13872496543863466164312) (lf 8707709977384637136946) (lf 90117)) (node (lf 10847144912192706764834) (lf 918841539252813888) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819325111) (lf 8265042151815214858270) (lf 12819325111) (lf 12819325111)) (node (lf 1728715) (lf 1062952873400983612) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3424537) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 927828394321231902) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745221) (lf 1008916279237279816) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 8707800026287440527368) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 1144027564714475598) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 1144016568390189114) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 8781388850795878055956) (lf 16040943819) (lf 16040943819))) (node (node (lf 3959676955) (lf 123154966773827) (lf 3959676955) (lf 3959676955)) (node (lf 991287) (lf 900803496679899160) (lf 991287) (lf 991287)) (node (lf 119311307415701) (lf 9372026976508780085344) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 1153055656032239652) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335443) (lf 14020088513050138345532) (lf 9002866895261339729980) (lf 1335443)) (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559293) (lf 954849990474891294) (lf 17248559293) (lf 17248559293)) (node (lf 14832804045) (lf 140753059340392) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3162411) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 92368641392680) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 837769594302578742) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 7674584201973245181964) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026940559) (lf 3195245) (lf 14026940559) (lf 14026940559)) (node (lf 133602945163411) (lf 7379409281792660979736) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125265038) (lf 927847084408291392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 8707709960891962720276) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1548437) (lf 900827138058944536) (lf 1548437) (lf 1548437)) (node (lf 34638710399027) (lf 1008889887468552216) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038938879508502) (lf 950352989259120652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 1153029267886997542) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11074084997) (lf 9445881521099197104318) (lf 1153051259596275772) (lf 11074084997)) (node (lf 57727649128457) (lf 123158389522528) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 8264961092519480180776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 147335430619140) (lf 3350935) (lf 147335430619140) (lf 147335430619140)) (node (lf 12819243151) (lf 918836588229263418) (lf 12819243151) (lf 12819243151)) (node (lf 15772262603) (lf 1008906380411404342) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 1153024868095590412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 7852154901) (lf 819749700382408728) (lf 7852154901) (lf 7852154901)) (node (lf 123709085573321) (lf 1144019866925072448) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 7674593222366639472676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302681) (lf 864780749256523806) (lf 1302681) (lf 1302681)) (node (lf 9224227824150620029082) (lf 756691606870229022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 1004399484933111844) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 1153029268155433002) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 1153049061915164752) (lf 10134560903)) (node (lf 1044931881915957384) (lf 900803498022076440) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5302198343) (lf 8265060171711282511912) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1153018270757289992) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 3359055) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176731369614) (lf 927851484065415240) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306155323595) (lf 9371846811632964010042) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110461608) (lf 7231970431693979353102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (node (lf 3691307031) (lf 837753101628162072) (lf 3691307031) (lf 3691307031)) (node (lf 8855378520966094717072) (lf 8855446073854818779212) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194319) (lf 8707709969688055742500) (lf 16175194319) (lf 16175194319))) (node (node (lf 417827) (lf 112163273670732) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 8264979101420431556638) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1071972721200316458) (lf 761931) (lf 761931)) (node (lf 134706416615636) (lf 8560145030894435418160) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833459) (lf 9002866889763781591090) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 1080971125838446656) (lf 12282306727) (lf 12282306727)) (node (lf 17114325179) (lf 7822338308443889827870) (lf 17114325179) (lf 17114325179)) (node (lf 1663131) (lf 140750105501756) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3490079) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059301) (lf 86871083253790) (lf 103915460059301) (lf 103915460059301)) (node (lf 57730333745161) (lf 1008918478260535372) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 1153049057083326472) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3539297) (lf 10671480967) (lf 10671480967)) (node (lf 97318390276241) (lf 123154966970464) (lf 97318390276241) (lf 97318390276241)) (node (lf 61028331806735) (lf 8855337980866691924032) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 9002776801278559600660) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 13087408248) (lf 1269899) (lf 1269899)) (node (lf 8120623129) (lf 918817894920978456) (lf 8120623129) (lf 8120623129)) (node (lf 8117540287063797563540) (lf 131949717815408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 7674638259462424887334) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 872488965) (lf 69827243729007) (lf 8707746011679214305340) (lf 872488965)) (node (lf 57727649128487) (lf 1144026468625399884) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 1008893186271871006) (lf 565315) (lf 565315)) (node (lf 778319) (lf 140753327874156) (lf 778319) (lf 778319))) (node (node (lf 2885902347) (lf 3326251) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488486564) (lf 112161729937484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 8265006136212335362102) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1153012773467504652) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3162479) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089971177395601554) (lf 8855148807692109463576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 8855392024062220468288) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 8781532965983954173972) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1810621) (lf 927848735823216664) (lf 1810621) (lf 1810621)) (node (lf 34638576050203) (lf 1080947481775046680) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023641) (lf 140746884374540) (lf 2023641) (lf 2023641)) (node (lf 141303419117745) (lf 9003074048749571244070) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13221601413) (lf 141304358904001) (lf 1153035866567475262) (lf 13221601413)) (node (lf 128104447402149) (lf 10939760760) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 9371783751342576058408) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645))) (node (node (lf 1207006482449645572) (lf 3547567) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11476983951) (lf 102264246042682) (lf 11476983951) (lf 11476983951)) (node (lf 8634004080183119200394) (lf 1144014369366933558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 1153035863212032012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704458261) (lf 3375485) (lf 5704458261) (lf 5704458261)) (node (lf 303125) (lf 1080958478770372632) (lf 303125) (lf 303125)) (node (lf 123709085573265) (lf 918844283200045128) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503521126143666995278) (lf 1153014974101405732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 15100797081) (lf 954870333990141982) (lf 15100797081) (lf 15100797081)) (node (lf 1548349) (lf 94568604205086) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 140752454975524) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 1153051258388316202) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208417415) (lf 3211529) (lf 1153055658985029712) (lf 11208417415)) (node (lf 1342130966965346338) (lf 1008889889079164952) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15503794375) (lf 8855364989270316662824) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 7231970428395444469768) (lf 1597603) (lf 1597603))) (node (node (lf 13758734477) (lf 3473749) (lf 13758734477) (lf 13758734477)) (node (lf 167130062790696) (lf 109960827437128) (lf 167130062790696) (lf 167130062790696)) (node (lf 130305886871693) (lf 9371864826031473524794) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992018976014504) (lf 1153024868229808142) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671546503) (lf 107212585435160) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841239) (lf 7527136356769936703512) (lf 105015642841239) (lf 105015642841239)) (node (lf 696403) (lf 9372026965513663807564) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 7674701308757696561188) (lf 17114718415) (lf 17114718415))) (node (node (lf 1466531) (lf 900827140072210486) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 9371783745845017919518) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 1044957720908464176) (lf 1007691) (lf 1007691)) (node (lf 8121147447) (lf 8707800048277673082928) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1335429) (lf 17114816699) (lf 9002947954557074407474) (lf 1335429)) (node (lf 12282290311) (lf 107215269593152) (lf 12282290311) (lf 12282290311)) (node (lf 140200551833759) (lf 9371864810638310735902) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 140751649882174) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884139) (lf 819747500822282280) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455614661) (lf 1080977171810222158) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 6936615359831718608908) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3309923) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607913) (lf 131951060025456) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929432590) (lf 8265060184905422045248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 9002803822876323872788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12550660251) (lf 878288798956634136) (lf 12550660251) (lf 12550660251)) (node (lf 335897) (lf 927825094175735832) (lf 335897) (lf 335897)) (node (lf 974937) (lf 1004392885984198664) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 7231970444888118886438) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1409392645) (lf 14093884494345342271550) (lf 8707800054874742849596) (lf 1409392645)) (node (lf 3288670245) (lf 1080980471888609364) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 6936606350433440595976) (lf 1827023) (lf 1827023))) (node (node (lf 11476770955) (lf 3309873) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 11543904376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560226109437932765320) (lf 900819989085880374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 7231925394598193938444) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456905) (lf 3441009) (lf 11879456905) (lf 11879456905)) (node (lf 417829) (lf 6862945483724127797272) (lf 417829) (lf 417829)) (node (lf 62128917192783) (lf 8855446067257749012544) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 1153035863748902932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302559) (lf 1008913529116033048) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 1143997876692549656) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728663) (lf 950356288330924052) (lf 1728663) (lf 1728663)) (node (lf 9445818464107209818288) (lf 7231925411090868355114) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 7231862348606289805445) (lf 1157564758318907584) (lf 9002947964452679057476) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 139648916504700) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 8265006128515753967656) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3293509) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040419471) (lf 927847086018904128) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162629) (lf 7822284280641524072506) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 1153055654421626892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876933) (lf 3506557) (lf 10268876933) (lf 10268876933)) (node (lf 7852236837) (lf 8264961083723387158552) (lf 7852236837) (lf 7852236837)) (node (lf 114912724066449) (lf 1008916275747618888) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735787) (lf 8560081973902582349860) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1581201) (lf 107212987891742) (lf 1581201) (lf 1581201)) (node (lf 8389140541) (lf 8264961087021922041886) (lf 8389140541) (lf 8389140541)) (node (lf 5973286937) (lf 1062965521677123622) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867093) (lf 9002812845468741419056) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 1153052362060709992) (lf 40134926082057)) (node (lf 12550774955) (lf 1143997877900525592) (lf 12550774955) (lf 12550774955)) (node (lf 15503777927) (lf 1008898683561574440) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 8781496930589865377800) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789794823) (lf 3473751) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369155863667154984) (lf 1080976070419546188) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510062301325) (lf 8855446063959214129210) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 1153051256509267982) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 107213659177000) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 8855301930079440338968) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728707) (lf 9371954909019137376334) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 9002893903664964468772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 125905424130181) (lf 1144021519950659638) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823216705567) (lf 7822284265248361283614) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 950367285460631602) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 8707908134668730171440) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1597575) (lf 68727329366077) (lf 1153055656971763762) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592317) (lf 927828392979054622) (lf 4362592317) (lf 4362592317)) (node (lf 8389369941) (lf 140752455336016) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793297612932) (lf 3211559) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 927833891879370792) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 131952939040880) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455))) (node (node (lf 9731956873) (lf 3228009) (lf 9731956873) (lf 9731956873)) (node (lf 3959873587) (lf 139647641436284) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717199) (lf 9371864829330008408128) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314408012) (lf 8707664924895688933396) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1269901) (lf 837759151089598488) (lf 1269901) (lf 1269901)) (node (lf 8120705065) (lf 954846691940007960) (lf 8120705065) (lf 8120705065)) (node (lf 778263) (lf 950373879711924232) (lf 778263) (lf 778263)) (node (lf 141303419347177) (lf 8781496947082539794470) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630683653) (lf 141304358985919) (lf 8781695117560772362300) (lf 4630683653)) (node (lf 7046766629) (lf 1144030864524427348) (lf 7046766629) (lf 7046766629)) (node (lf 55531042054213) (lf 864785697729937448) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 1152999579059339272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 16040468651) (lf 1008906381753581622) (lf 16040468651) (lf 16040468651)) (node (lf 1663051) (lf 954863184614424630) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 7231970430594467725324) (lf 1908841) (lf 1908841))) (node (node (lf 7674638247921714299016) (lf 3506547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094058517) (lf 7822176175558769311768) (lf 4094058517) (lf 4094058517)) (node (lf 62128917192777) (lf 1080969471739166784) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1153055654958497812) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777367054) (lf 89620399226904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 7527028273677414498334) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 1062965520469164052) (lf 1630359) (lf 1630359)) (node (lf 7852679219) (lf 8707709972986590625834) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 1153052359644790852) (lf 2617368583)) (node (lf 792726454291169416) (lf 94568201715736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412634141899923931268) (lf 7822320299542938452008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 6936768480020026228744) (lf 1925351) (lf 1925351))) (node (node (lf 9731940485) (lf 3457353) (lf 9731940485) (lf 9731940485)) (node (lf 16040583311) (lf 105562780926016) (lf 16040583311) (lf 16040583311)) (node (lf 100344827939109294114947140) (lf 864793391358541882) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 1153011674090078222) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 3691405351) (lf 7084387477402337886232) (lf 3691405351) (lf 3691405351)) (node (lf 123709085524113) (lf 927853681746493516) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 7674647265562168016932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1008911880251703440) (lf 107213658980392) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12685107373) (lf 9371765731446508404766) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 950362886877184042) (lf 14564368537) (lf 14564368537)) (node (lf 134706416615636) (lf 8707709976285125509168) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 79791760605869319544422404) (lf 3326221) (lf 1153055660998295662) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 837756401773658142) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 100067101835318) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8781505937789120135176) (lf 7315693637) (lf 7315693637))) (node (node (lf 1216014782356905990) (lf 3490139) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11879686289) (lf 1008919575893114958) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629901) (lf 1080966173204283450) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 6936714443421567451156) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893321) (lf 105562780491840) (lf 10268893321) (lf 10268893321)) (node (lf 1107989974220062870) (lf 7527172385566955733016) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327135043605) (lf 116556555026516) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 1153035864822644772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1026913085091496068) (lf 102265521111098) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200686117051) (lf 864777998195752990) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810587) (lf 950367286131720252) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 1153051258790969392) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 9002857882564526833714) (lf 90119)) (node (lf 10847144904496058220550) (lf 954870336271843392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 105015911309471) (lf 8855337962174994251806) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 1062972120223285308) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3359007) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511147) (lf 954849992085504030) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933166948361) (lf 1080973873275338824) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 8781587002582412951560) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892722831) (lf 3473761) (lf 13892722831) (lf 13892722831)) (node (lf 16174817457) (lf 1008922874427998292) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 1144016568390221882) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 9002749779680795328532) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959644171) (lf 123158389719136) (lf 3959644171) (lf 3959644171)) (node (lf 4362526745) (lf 9371846792941266337816) (lf 4362526745) (lf 4362526745)) (node (lf 134704738771093) (lf 123153624793184) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 1153014974235623462) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597587) (lf 114852565098911132447113276) (lf 1153025970828460092) (lf 1597587)) (node (lf 57727112241189) (lf 1008918479804039244) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559281) (lf 954849990743326750) (lf 17248559281) (lf 17248559281)) (node (lf 1810645) (lf 140753059438696) (lf 1810645) (lf 1810645))) (node (node (lf 2885787659) (lf 3195179) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 92368641425448) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 9371783759039157452854) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 9002749775282748817420) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 3244397) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213598867) (lf 7526983234382605828120) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 927847084676726848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 9002857866071852417044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1810581) (lf 918817891967852568) (lf 1810581) (lf 1810581)) (node (lf 34638710399019) (lf 1008889887736987672) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 950357387305697292) (lf 1777875) (lf 1777875)) (node (lf 141303419314385) (lf 8560226090190170095654) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13221568645) (lf 9445881518900173848766) (lf 1153052359107919932) (lf 13221568645)) (node (lf 7046766601) (lf 123158389555296) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115941660810297348) (lf 819747499211669544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821457) (lf 6493992579054663139336) (lf 17248821457) (lf 17248821457))) (node (node (lf 1207006482449645572) (lf 3375425) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040583345) (lf 927843787484020794) (lf 16040583345) (lf 16040583345)) (node (lf 13758980235) (lf 9371954895824997842998) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 8560145011103226118156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499749) (lf 837764098891923480) (lf 499749) (lf 499749)) (node (lf 132505178595529) (lf 1144019866925105216) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438324303) (lf 8560036937906308562980) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 878307491057238046) (lf 1302673) (lf 1302673)) (node (lf 9224227824150619963546) (lf 756691607138664478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 950362886474530852) (lf 5973385289) (lf 5973385289)) (node (lf 16846348531) (lf 8560226092389193351210) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8781713142954398154832) (lf 11208302727)) (node (lf 1044931881915941000) (lf 918817896531591192) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6912860231) (lf 8855355982071061905448) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 7674647250169005228040) (lf 1925315) (lf 1925315))) (node (node (lf 11610988677) (lf 3457359) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176731336846) (lf 954873081829687368) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912724082829) (lf 7600977394952135344186) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 8560136005003482988558) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282175639) (lf 13087211555) (lf 12282175639) (lf 12282175639)) (node (lf 7986405415) (lf 837753101896597528) (lf 7986405415) (lf 7986405415)) (node (lf 8855446076609906966672) (lf 1008918474770874444) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718443) (lf 8781496945983028166692) (lf 17114718443) (lf 17114718443))) (node (node (lf 1351843) (lf 131954482970736) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 8855274911780210950174) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 1098994318964588586) (lf 1007709) (lf 1007709)) (node (lf 16443539668) (lf 1153025970023153712) (lf 16443539668) (lf 16443539668))))) (node (node (node (node (lf 1106053) (lf 8523833403) (lf 1153025970157371442) (lf 1106053)) (node (lf 11342766215) (lf 105561169854499) (lf 11342766215) (lf 11342766215)) (node (lf 140200551866527) (lf 8265060166213724373022) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 140751649865788) (lf 2056347) (lf 2056347))) (node (node (lf 92919001391241) (lf 3522847) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 86871083286558) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 1080976072298594380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1153051256106614792) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706439) (lf 3162467) (lf 13892706439) (lf 13892706439)) (node (lf 132503030833321) (lf 123154967003232) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465414) (lf 900825486644019264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 1153014973027663892) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1532059) (lf 10939924604) (lf 1532059) (lf 1532059)) (node (lf 532521) (lf 918817895189413912) (lf 532521) (lf 532521)) (node (lf 9003002018649834406036) (lf 1144046255204139120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 8560081975002093977638) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1409359877) (lf 14093884496544902529118) (lf 8781532987974186729532) (lf 1409359877)) (node (lf 2751782921) (lf 1008919579315667022) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 9371954882630858309662) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 140753462091886) (lf 1040479) (lf 1040479))) (node (node (lf 5033517067) (lf 3178801) (lf 5033517067) (lf 5033517067)) (node (lf 8707655931444491223180) (lf 113261241565262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 864791192066850870) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1153014972490792972) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456909) (lf 3244399) (lf 11879456909) (lf 11879456909)) (node (lf 1089973376418857106) (lf 711652312061558808) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434573) (lf 954868682172563520) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1153029266679037972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12684796045) (lf 954846689523687448) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665754) (lf 9372026936926361485336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777815) (lf 140752454778892) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014928) (lf 1153051258119880742) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11074183301) (lf 141304291786976) (lf 1153049060707205182) (lf 11074183301)) (node (lf 97318121824393) (lf 13087244408) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 7379562412976084877352) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1153011673687425032) (lf 876647) (lf 876647))) (node (node (lf 147339658502148) (lf 3178821) (lf 147339658502148) (lf 147339658502148)) (node (lf 16040419495) (lf 1144016569598197818) (lf 16040419495) (lf 16040419495)) (node (lf 1679437) (lf 7379562422871689527354) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 1153049057351761932) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5704425477) (lf 3391869) (lf 5704425477) (lf 5704425477)) (node (lf 958501) (lf 94568201519128) (lf 958501) (lf 958501)) (node (lf 132505178595473) (lf 918844283468480584) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503584177088541573198) (lf 6936768495413189017636) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1253521) (lf 1008913529518686238) (lf 1253521) (lf 1253521)) (node (lf 4362575931) (lf 6863008537417445982238) (lf 4362575931) (lf 4362575931)) (node (lf 8120967257) (lf 950352991003951142) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 1153055656434892842) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 8781713156148537688168) (lf 13356032135)) (node (lf 1342130965958639626) (lf 1080947483117223960) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13490512007) (lf 927833890268758056) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 7674692286165279014920) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369155863667154984) (lf 109960827469896) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 130306155323589) (lf 8265069188806141919290) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 8560145012202737745934) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 86871082557470) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 7600923333064909127704) (lf 135801968418983) (lf 135801968418983)) (node (lf 942163) (lf 1144026463994839116) (lf 942163) (lf 942163)) (node (lf 9372026984762366017742) (lf 8560145024297365651492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10773348921001831055364) (lf 918841538581725238) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 1098994319367241776) (lf 614427) (lf 614427)) (node (lf 8523800691) (lf 8781587024572645507120) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1597573) (lf 16846315707) (lf 1153035865762168882) (lf 1597573)) (node (lf 15503646887) (lf 107215269625920) (lf 15503646887) (lf 15503646887)) (node (lf 17114325151) (lf 7822347315643144585246) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 1062957271447396420) (lf 6510321741) (lf 6510321741))) (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 864783497096069160) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 1080987067414872160) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956877) (lf 3342691) (lf 9731956877) (lf 9731956877)) (node (lf 132503030800529) (lf 1144046256412147824) (lf 132503030800529) (lf 132503030800529)) (node (lf 100949364644899552838074382) (lf 8855355995265201438784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429645) (lf 1153018271562596372) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12550627475) (lf 94568939978776) (lf 12550627475) (lf 12550627475)) (node (lf 991273) (lf 927825094444171288) (lf 991273) (lf 991273)) (node (lf 729111) (lf 1004393985495842824) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 7674692302657953431590) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 2483134469) (lf 115457101795695841518534718) (lf 8781587031169715273788) (lf 2483134469)) (node (lf 26940786647049) (lf 116559172272212) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 86869741076510) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 7674476113383164837896) (lf 2089183) (lf 2089183))) (node (node (lf 13624254603) (lf 3326257) (lf 13624254603) (lf 13624254603)) (node (lf 11879669927) (lf 11543904380) (lf 11879669927) (lf 11879669927)) (node (lf 8560262138234951729288) (lf 8265060179407863906358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 7674647252368028483596) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 417813) (lf 7084306412609045069848) (lf 417813) (lf 417813)) (node (lf 53331750395977) (lf 1008911877701107776) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218401956012) (lf 1153049057888632852) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10551960965571011592206) (lf 1080971123154092056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399648939) (lf 6715371534432717832222) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827015) (lf 950362885400789012) (lf 1827015) (lf 1827015)) (node (lf 9445818464106941382832) (lf 8707664936990316838954) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1105927) (lf 1157564758318907584) (lf 1153035866970128452) (lf 1105927)) (node (lf 128104984289445) (lf 139651063988348) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 864783495485456424) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 3342661) (lf 11610988683) (lf 11610988683)) (node (lf 12819161231) (lf 954868683783176256) (lf 12819161231) (lf 12819161231)) (node (lf 44535388872717) (lf 8265006138411358617658) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 9002677718788222386190) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14295441557) (lf 3539325) (lf 14295441557) (lf 14295441557)) (node (lf 7852236821) (lf 8855256894083166552088) (lf 7852236821) (lf 7852236821)) (node (lf 123709085556881) (lf 109959485259848) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090831) (lf 1153018272636338212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1843345) (lf 89620801880094) (lf 1843345) (lf 1843345)) (node (lf 1423205656265465914) (lf 8855256897381701435422) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8120901657) (lf 1098994318696153126) (lf 8120901657) (lf 8120901657)) (node (lf 8389599349) (lf 7231970450385677025328) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9740061028098481635332) (lf 3195149) (lf 1153055660595642472) (lf 9740061028098481635332)) (node (lf 11611234443) (lf 756691608480841758) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 1008898683830009896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 1153024867827154952) (lf 7047258181) (lf 7047258181))) (node (node (lf 1215988393071165446) (lf 3359067) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369155863667154984) (lf 112159850692684) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 130306155323533) (lf 1008908579166224442) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255266859) (lf 1153055654555844622) (lf 8255266859) (lf 8255266859))) (node (node (lf 1677893641) (lf 13087637648) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 864774699392434200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990867) (lf 1008922872817385556) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 8560226089090658467876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 774711505958748292) (lf 900827140340645946) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 8265006123018195828766) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 1062965522482430002) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 8781695110963702595632) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204363) (lf 14020088513050675347548) (lf 7231979464182001549372) (lf 1204363)) (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 4362592305) (lf 9371873817837565493278) (lf 4362592305) (lf 4362592305)) (node (lf 8389369933) (lf 1062977069569114216) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454317793767399558) (lf 3227943) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812916909) (lf 954855489643642920) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 11543740536) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 9002677717688710758412) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015049) (lf 3309929) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319406406267060242) (lf 6715326495137909162008) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297862) (lf 7822347334334842257472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 9002812830075578630164) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1548443) (lf 837753098071392280) (lf 1548443) (lf 1548443)) (node (lf 8120705049) (lf 954846692208443416) (lf 8120705049) (lf 8120705049)) (node (lf 974919) (lf 1004417075240370184) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 1153024869840420902) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630814725) (lf 140204578824383) (lf 1153049060572987452) (lf 4630814725)) (node (lf 57727112224777) (lf 1144030866671910996) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734143692805) (lf 918828893258481704) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 6936642379230459625480) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3506491) (lf 13624500363) (lf 13624500363)) (node (lf 12819243175) (lf 1080963975791640630) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 954863184882860086) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243913) (lf 7674692288364302270476) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 7852236851) (lf 8855193843688383250456) (lf 7852236851) (lf 7852236851)) (node (lf 114912858317001) (lf 1080969472007602240) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574827) (lf 6494001601647080685604) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86441664369572064459407374) (lf 107212585271320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001260109995) (lf 7600815249972386922526) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 140752454844436) (lf 2023575) (lf 2023575)) (node (lf 111830139851395719213236274) (lf 1153024870108856362) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 1153055658179723332) (lf 2617434119)) (node (lf 1044931881915957412) (lf 819738704729260056) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412670170696942895236) (lf 8855337967672552390696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 7010555456314998652936) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3490121) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780697633505422) (lf 105562780958784) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344237589254090412032012) (lf 9371810782835944980538) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 6936723447322287325198) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 4228309031) (lf 7379535382582227583000) (lf 4228309031) (lf 4228309031)) (node (lf 132505178546321) (lf 9371873843126332932172) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194343) (lf 9002812838871671652388) (lf 16175194343) (lf 16175194343))) (node (node (lf 303139) (lf 1144006675268616232) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 7084387480700872769566) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 950367284923760682) (lf 15101272265) (lf 15101272265)) (node (lf 16443654372) (lf 8781496952580097933360) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 9740205152083657170950) (lf 3162383) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12550758539) (lf 864777999537930270) (lf 12550758539) (lf 12550758539)) (node (lf 57729259986953) (lf 105564659974208) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 7674728314962298044424) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 16174686381) (lf 1080977169931173966) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 1080966173472718906) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 7231862348601457147924) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876937) (lf 107215269789760) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 7822320290746845429784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 1144030862041350228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 1153049058962374692) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1026915284114751620) (lf 107214866939962) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 9371810767442782191646) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 1044951124644003900) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 1153052358302613552) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 155655) (lf 8523849851) (lf 1153024870645727282) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 900806794946347038) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 1071972722408276028) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111943) (lf 3408159) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292621) (lf 1008893187614048286) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 109962706485320) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 9002947931467330224136) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3490145) (lf 10671480971) (lf 10671480971)) (node (lf 16174686353) (lf 116557897203796) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 7600959383852160712768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 1153011674492731412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302683) (lf 10939924600) (lf 1302683) (lf 1302683)) (node (lf 8120705079) (lf 8265060162915189489688) (lf 8120705079) (lf 8120705079)) (node (lf 134704470204565) (lf 1144037459111116896) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 6936768496512700645414) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 7158066364012550996100) (lf 14020088509751603462204) (lf 7674728343549600366652) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 112163273244748) (lf 3288670247) (lf 3288670247)) (node (lf 1153027620231151792) (lf 8855446048566051340318) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1810637) (lf 1099008065611399276) (lf 1810637) (lf 1810637))) (node (node (lf 2885804043) (lf 3244331) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 105564660170816) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 7600923349557583544374) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1153011673955860492) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940489) (lf 3309933) (lf 9731940489) (lf 9731940489)) (node (lf 837769598262853778) (lf 7600770210677578252312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 9371873836529263165504) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 1153024868632461332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1548429) (lf 918817891968114712) (lf 1548429) (lf 1548429)) (node (lf 33539064487979) (lf 9371954879332323426328) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 1098994316951322636) (lf 1827033) (lf 1827033)) (node (lf 141303419314353) (lf 1153035864956862502) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 10000375941) (lf 9408965512754617893054) (lf 1153055657642852412) (lf 10000375941)) (node (lf 97318121824421) (lf 131954482544752) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 7084387486198430908456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 6936714436824497684488) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1207006482449645572) (lf 3506497) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040468623) (lf 1008908580776837178) (lf 16040468623) (lf 16040468623)) (node (lf 15772278987) (lf 1080963974181027894) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 1153025967607234572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 499733) (lf 864785696656195608) (lf 499733) (lf 499733)) (node (lf 114912858284177) (lf 7600977402648716738632) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438291535) (lf 1153012775078117412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1581215) (lf 918841536971112478) (lf 1581215) (lf 1581215)) (node (lf 9224218816401005428890) (lf 9371702681051725103134) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901717) (lf 1004417077119418404) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 1153035865225297962) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1153051260938453072) (lf 13355786375)) (node (lf 1400875) (lf 927825095786348568) (lf 1400875) (lf 1400875)) (node (lf 5302181895) (lf 918826691014000680) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 1153019370268934152) (lf 1990851) (lf 1990851))) (node (node (lf 13758472325) (lf 3391829) (lf 13758472325) (lf 13758472325)) (node (lf 1450033) (lf 1008916277358231624) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 8265060181606887161914) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 8707709957593427836942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546515) (lf 89620399390744) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 9371783742546483036184) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906933904) (lf 1008918475039309900) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718439) (lf 9002857874867945439268) (lf 17114718439) (lf 17114718439))) (node (node (lf 1368227) (lf 13087637624) (lf 1368227) (lf 1368227)) (node (lf 69823350956091) (lf 837756400163045406) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 950362887279837232) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 1153029268558086192) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138821) (lf 17114816755) (lf 8781532982476628590642) (lf 1138821)) (node (lf 15503532199) (lf 105564055994432) (lf 15503532199) (lf 15503532199)) (node (lf 12819292319) (lf 918821193455861790) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 140750105600060) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187435657) (lf 3178789) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 1144001176435408926) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 112161729740876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1153052355618258952) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892837519) (lf 3195235) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607917) (lf 1144037460319125600) (lf 132504104607917) (lf 132504104607917)) (node (lf 100948774286038799349235726) (lf 900825486912454720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478797) (lf 6567833605142233874452) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671579283) (lf 13087408252) (lf 10671579283) (lf 10671579283)) (node (lf 532505) (lf 7822347312344609701912) (lf 532505) (lf 532505)) (node (lf 9003002017000365523092) (lf 1144046255204171888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 9002803832771928522790) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483101701) (lf 14093884496544902398014) (lf 1153029269363392572) (lf 2483101701)) (node (lf 7046766631) (lf 113262784872526) (lf 7046766631) (lf 7046766631)) (node (lf 1630403) (lf 1080950780041494558) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 140753864646772) (lf 778271) (lf 778271))) (node (node (lf 9597722763) (lf 3211569) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 123156846215264) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443769540) (lf 864791192335286326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 6936768482219049484300) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940557) (lf 3342703) (lf 14026940557) (lf 14026940557)) (node (lf 8929061901273685835922) (lf 711652312329994264) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 954868682440998976) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152652) (lf 8560226080294565445652) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14832607381) (lf 954846689523949592) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550600218) (lf 83571206193176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728711) (lf 950340894765252622) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014896) (lf 1153052357631524902) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 13221666949) (lf 141304291786944) (lf 1153051259730493502) (lf 13221666949)) (node (lf 128104984289447) (lf 139648916504696) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 7600923341861002149928) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940491) (lf 3195205) (lf 9731940491) (lf 9731940491)) (node (lf 12819193999) (lf 900825488254632000) (lf 12819193999) (lf 12819193999)) (node (lf 59928551710789) (lf 7527136375461634375738) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487591464) (lf 1153051256375050252) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268876947) (lf 3416479) (lf 10268876947) (lf 10268876947)) (node (lf 958485) (lf 6863008534118911098904) (lf 958485) (lf 958485)) (node (lf 123709085556937) (lf 8855365006862502707272) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541540430) (lf 7010555471708161441828) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1581209) (lf 1080971123556745246) (lf 1581209) (lf 1581209)) (node (lf 68723839311931) (lf 7084369466302363254814) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288921) (lf 1004399485067329574) (lf 6510288921) (lf 6510288921)) (node (lf 8389566579) (lf 7231925414389403238448) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 9003074085033454960744) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 83572548370456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 9371873823335123632168) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 8560136001704948105224) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 167133284016168) (lf 927853683088670796) (lf 167133284016168) (lf 167133284016168)) (node (lf 114912724033677) (lf 8855364999165921312826) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1153029266276384782) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 86871082819614) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 7822284261949826400280) (lf 105015642742935) (lf 105015642742935)) (node (lf 679955) (lf 1008919574282502222) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 9002866882067200196644) (lf 1974385) (lf 1974385))) (node (node (lf 95119098552453) (lf 954870335600754742) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638576148511) (lf 7527136360068471586846) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007643) (lf 140751649767472) (lf 1007643) (lf 1007643)) (node (lf 7986896951) (lf 9002947953457562779696) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1138823) (lf 16846250171) (lf 9003074055346641010738) (lf 1138823)) (node (lf 15503515783) (lf 1144019869408149568) (lf 15503515783) (lf 15503515783)) (node (lf 9371810785588751548574) (lf 8265069173412979130398) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389402717) (lf 1062965523690389572) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379382255801213173892) (lf 3326245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 900812294115098664) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 123156846018656) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 6567707499954620760076) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 3178857) (lf 97316511015053) (lf 97316511015053)) (node (lf 8855301943827363070096) (lf 9664692344) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 131405666967755) (lf 918839885153534016) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 6936777493816350752788) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12550627467) (lf 107213927677976) (lf 12550627467) (lf 12550627467)) (node (lf 991257) (lf 8265096191712208519192) (lf 991257) (lf 991257)) (node (lf 680007) (lf 950352988990685192) (lf 680007) (lf 680007)) (node (lf 141303419363537) (lf 8560136018197622521894) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 4630618117) (lf 141304358985975) (lf 1153035866433257532) (lf 4630618117)) (node (lf 57727649128485) (lf 116561319755860) (lf 57727649128485) (lf 57727649128485)) (node (lf 55530505183301) (lf 1144001175227400222) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826975) (lf 1152998479547695112) (lf 1826975) (lf 1826975))) (node (node (lf 10403045515) (lf 3227955) (lf 10403045515) (lf 10403045515)) (node (lf 12819243179) (lf 864791193677463606) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769480) (lf 918834387863830582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 9002812825677532119052) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 3506545) (lf 114910844559497) (lf 114910844559497)) (node (lf 958515) (lf 7379454317788934766616) (lf 958515) (lf 958515)) (node (lf 62127843418185) (lf 1008911877969543232) (lf 62127843418185) (lf 62127843418185)) (node (lf 1067481769849749676) (lf 9003074038853966594068) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777399830) (lf 89620399194136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 6862945487022662680606) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 950367283447365652) (lf 1826967) (lf 1826967)) (node (lf 9445818463007429755056) (lf 9002812842170206535722) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1006706695) (lf 141303352131776) (lf 1153049061109858372) (lf 1006706695)) (node (lf 128104447385737) (lf 711652313672171544) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 864783495753891880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163))) (node (node (lf 13758472331) (lf 3375433) (lf 13758472331) (lf 13758472331)) (node (lf 16040583335) (lf 1008911879311720512) (lf 16040583335) (lf 16040583335)) (node (lf 59928820162573) (lf 8855301948771138011194) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 6936714440123032567822) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408773) (lf 3359103) (lf 14295408773) (lf 14295408773)) (node (lf 7852040213) (lf 819738703118647320) (lf 7852040213) (lf 7852040213)) (node (lf 132505178579089) (lf 1144024264971583560) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194347) (lf 6936777502612443775012) (lf 16175194347) (lf 16175194347))) (node (node (lf 1843393) (lf 107212987924510) (lf 1843393) (lf 1843393)) (node (lf 106115557187757) (lf 819742001653530654) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272277) (lf 950356289807319082) (lf 15101272277) (lf 15101272277)) (node (lf 8121131093) (lf 7674692308155511570480) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 9740205143286557491204) (lf 3244301) (lf 1153052362329145452) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 94568604368926) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 92367299215400) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 7674701293364533772296) (lf 7047258149) (lf 7047258149))) (node (node (lf 1216014781350232070) (lf 3391835) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879686313) (lf 112159850725452) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629957) (lf 1008908579434659898) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 6493992585651732906004) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573011789929414664) (lf 102265521307706) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 864774699660869656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728659) (lf 1008922873085821012) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 8781587017975575740452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1026915284316102818) (lf 954870335869190202) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405495) (lf 8855301933377975222302) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810635) (lf 140751649783858) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1153049059767681072) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335435) (lf 14020088513050675347516) (lf 8560145037491505184828) (lf 1335435)) (node (lf 26940786663461) (lf 109964249989192) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 8265096195010743402526) (lf 4362575921) (lf 4362575921)) (node (lf 15101305045) (lf 1062977070374420584) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399556) (lf 3309863) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577741) (lf 1008898685172187176) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1153002877862707212) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 3342697) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 6862900447727854010392) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 8265069192104676802624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314358860) (lf 1153019371074240532) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12684845205) (lf 864780748853870616) (lf 12684845205) (lf 12684845205)) (node (lf 8120508441) (lf 9371900836136794882072) (lf 8120508441) (lf 8120508441)) (node (lf 581655) (lf 140752454746120) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 8560145025396877279270) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 9463472261) (lf 9445881521099734106334) (lf 8781713131959281877052) (lf 9463472261)) (node (lf 3288670217) (lf 1080987068958376032) (lf 3288670217) (lf 3288670217)) (node (lf 55531042086981) (lf 94569275260968) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 7674512142180183867400) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879637135) (lf 100065222787126) (lf 11879637135) (lf 11879637135)) (node (lf 5167996939) (lf 8855446061760190873654) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755017) (lf 8560136003903971360780) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 756688308335345688) (lf 3422855189) (lf 3422855189)) (node (lf 132505178595533) (lf 9372026958916594040896) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856929871) (lf 6936723459416915230756) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12819095695) (lf 1144003925751349272) (lf 12819095695) (lf 12819095695)) (node (lf 7010609527555859234970) (lf 7822176178857304195102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896691) (lf 8707718980185845383210) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 8707908152260916215888) (lf 4765048839)) (node (lf 8560081976655523119240) (lf 837753103238774808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 900812292504485928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 7674638242969750470664) (lf 1892547) (lf 1892547))) (node (node (lf 11611021453) (lf 3391821) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176731369638) (lf 1144019868133081152) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939109294114947084) (lf 7527172404258653405242) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 6936768483318561112078) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691241495) (lf 3473791) (lf 3691241495) (lf 3691241495)) (node (lf 4228309015) (lf 7822257240352062128152) (lf 4228309015) (lf 4228309015)) (node (lf 8855446076609906966728) (lf 8265096220299510841420) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735759) (lf 1153019372147982372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 319523) (lf 112161729380387) (lf 319523) (lf 319523)) (node (lf 105565801365676) (lf 7527109338470707314718) (lf 105565801365676) (lf 105565801365676)) (node (lf 14564270233) (lf 1044951123436044330) (lf 14564270233) (lf 14564270233)) (node (lf 16443654356) (lf 1153024870511509552) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 9740205152083657170948) (lf 3211535) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15772115115) (lf 900806796556959774) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874309) (lf 918844286689706056) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1153029265873731592) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956871) (lf 3375457) (lf 9731956871) (lf 9731956871)) (node (lf 12953460905) (lf 113259362320462) (lf 12953460905) (lf 12953460905)) (node (lf 8117504253868195217548) (lf 9372026955618059157562) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 7674584206371291693076) (lf 15906726059) (lf 15906726059))) (node (node (lf 972861642219094152) (lf 109964250185800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532535) (lf 8265042148516679974936) (lf 532535) (lf 532535)) (node (lf 102762974726248130400632852) (lf 1080987063925211232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 9003074047650059616292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368103) (lf 1144016570873266234) (lf 1368103) (lf 1368103)) (node (lf 140200686117047) (lf 7527172388865490616350) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 1062952873400885308) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365750) (lf 1153055656837546032) (lf 1144050111280365750) (lf 1144050111280365750)))))))
set_option maxRecDepth 524288 in
private def p32850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c7294007843a1eec72f877f1d02092c3ee8e530f720d6c18e80070401367688d88989b371334065489d90c2227248ac64f10ce24521eac1e5066a0cdc71f83d51d0d277e26684d9215a39f2460c1e506620cd419b8e6d1c7e3a1c14583d5809a1a540fe40098f76397c0f289df1c7e01340a0800903fa195434586910d2a0cb47408e831d0e1dfc6cd821d05da22b4457885b10ba228c46090d51cb20ed4736881b07a9366e4ef8e3f03ca013400481fd0caa1a547438141065a1eec72f83491cda0ec420e8e768013366c4ef8e3f03ca002483f87c31d0e0d246ce40099b3607c41908009054639b41a487dd1d0d448639790918df61bf43074009a242396488a88a510ba226c451885b119a22b41ac8d9b13be38fc0048d9d87b639b2004ce8303e208743dd8e5f0692107c74382ed0ede1dfc8418e810d4e092c72990912192080410184770af2161c00080090c92111473e4d9ba24239644ef8e3f0282079486f8e87069239b415082a31c6a3a0c05286f104de02de45188a510b62174456889b0282079419687c90cce0c9c026821d0f76397c05b824b06d23a0473b877f083a0bb205bc3591b363674729820100aa016c0138e39017602dc0d7c1af0c1d44864ef8e3f028207941458e6d04e6447e86f83491d0d444e44c8947115908663368027043219b401387fd221b05bc1bd49df93be39641dd828b03e244321ddc1e50776194c32a86951d0e0d5473683b5065a007414043bb83ca07f4007801107760cb43318280877707940fe8049028e0ed41dd8e6d06aa3a1c86486250361277e4ef83592226445c1a78e86a23b228c88dc85b223322b4177511783ca1a543e181fd00220caa886ce6d06aa44324efd11313bd44564f0826b1c6a1bc41528e82a22707c41a7910d9d0e43863e187dc93bf0d3c4ef8e86a1ab1bc413549e1814a09a24efc21d03ca1a543e181fd00220054014804900a20cac71a8e7d014a09a445188a510b6217444d89df0416394a4efc2030d361a8486a866d1d0a136437c8e828f7707944ef90e11c7e0cd44f0834f0f76399472c8e87043a091c12a87c303c21a547298e8103fa1a7c008804921be0cac71a83a106b2080c88691119136443e4a488a48f77277c86c8e7d03ca07dc3dd81f4a21b029413886ed0de61bc47428e830f1e1cc2884c1e52211442e0f281fca21301240fe510786060c1461d5105a1f621ca881c42d00a21a5c22d5101885a014434b845ca1ff077c10150fd83ca1a2c0fb50fb928e228a870c9df03ca01348708e830d2207f2870d0e1034238d2870c0c10e1601344ef81e503fa1a2c34b86951d0239f474384d91002140464745078b5a0dea280c5070bee14024efc1e505360a5c14c82831d0639b471a8e5921c2277c73e869705ee07ea87cc42d08be009c31390f7898a140a87ad0a7036143ce06590f1924e43be47e8878a1db1764875c6250b1943a613790e79146216c86a50e590ee438e49e88d093bf0a6471a803705363a0c26c867b08560a5c73682831cb2438405286f103c2079417b81fb0caa1a54743881b0e3a2484492885b10c2228c468826f088e0e841d3857b1cca277c71f50e1814a1bc40f081e5002200a4028804d1cfa38fc215867b09b2032c439887710b6218445188d104de111c1d083a70af6399474390df8f860cb23ddc04d1c7e012471a8029002210ac0f286550cde1a2c34886951d023a0c74384d90af6111c46688d110b6218444c890d10ee1eec72c90dd814a032a3ddc2bb05720ad47428e391ca61bbc34e805b03be193c10487bb06b20cac73250db83ca07d286cc1e500a21a5c0fc50d7924a224e49e889293c3278471f8347066a0d3c7368e651d0e0ed461ec6950f860cb400881fc93c301340fe86550d2a3a1c1a483371cda39941da89df82820cb20f9ce530d760b9c1158c3d0d3e277c4f08011005201240f98e350e72435c72c82d31d0a1de464687b10dfe1cda86bc0a521aa216c44c88a3040609a41ac831b07420c9c73250d590e6032a488c8611222193a869c71921a3228c4a389208e730b9c09d8aaa8e6b1cd43298738a19f078402d8204a19b256444250cb8d121b82864c7c30fc1430686490c10a6e14a457e50c9a1822ba42968ae2a18f0e241cf8b50a18b07ac0c4818d0659430e58387d9162d43065778af30a622b8285fc0590d3e0812643cc3f0d8a321a85ec26304b61a2c37050bb817a183a85cc7c311b71a1c3ed46eb926a236a374c6eb0ca21ba285bc6310ae2175c2df50b58456087c72550b38c66427a858c4a3092a16fa857c7010ed912e640b88150cd9064684981c10322009a259c4b90b5212ca856c42d0b0e1a4c22f50ab83ca1a5c0fe47018e061c0430750a98bbe05fa853c1890316009a473c9010da3253c47346cf8da2192436750a5929e240226ec4bd09b9428e26485248b3716842cd882ea14318cc23484c10a7a147a84fc4690a4542764098842a137204c3e4832ca133393c1178e60878320bc445890912c10efe1e0860d077d425e3788716a12b1a74379874aa127059c0c781c0a1231a1c370508f812612d2846c42b0a7614e4221508b87d24212844c6290b86184c31f5087a10e0e3c1c08caca10f2dd41bf8b56a10b057c0db50839d0a3a0c3ba8e5e816302c405a860ea10301340fe507f82820caa83ec1dd03d9) (ReplayFast.packedGroup 6 0x44be31485cd0c2e44ba548c1d3152143b62b890ec9177253c45d47658eca4602477c95911de168a8c0c7f50ff219b2875c57121d5453e2f7914e8ab318c42ac85dd0c8d232646588c8926b257c472c93511c945fe41791550c7d453625c914c8c77172c29d863aa2fb15d4307514d88060f0c1e28321229945ee35686e4a2f302c4013514b8a9a148a485d14b02ba242c0db888d919622328bbc3531ebd45d648188839286220a8adc71320f122168ad8884a2e72044407866ca2af15d440787ca9117222c8ab8420a2e318d4409840d108d45be081851e8b1b15c4311858ca2db15c42c64589889216228b5c0e10c4e150426084fea2d3185c31488c511fe252c21086410f02208a8b3c6850e61459625d8504a2c715c42c449079212241a8b0c141064d027e0ae913e813b0274006809e9c6b1a9c3428e34a2bf1d943b3866ca2bb20241e78820a2770f4c89d51338c5a44ca8adc95911fd45661e88820a26718fc47f8959110a255c89951478c5a451a8abc909118d455647f915392b2255a8a8c62d0fe60fac417514f8c5a1fcc1fa882ea29b09fc336514b8b9e18fa8a4c3ed0c5e451e30b912b226e25342c9894f120218fa0a9c183101218bc0af831b07de0eb445d894f110e06da0a7c153029e009a8a2c469096d450e8528820a283253c4a6513f8c5e0f940c181b6a27b23b44848953104144ee41090a5211123a64a188e8a27315ac2e1857f11ce422289bc62d100e44ac4179135929a253c4ad5133836e1684417513188162102897c8210c7e4296852894ca25b24244454945920e24244a2512b900e20820f6c03d03d944a62ec86250b15449e31184490b15449603c88999132251c43451238d6e1ad42df511f9026446e3fd884093bf079c35b89de987b1a4c61e51158d0a1b8a874c6870dc5392634490b10dcd38fe37f80b3052a0a02003c0071c920d1473680071c920d2c71f50e78f3e1a14356824f0dc50eee0f583baa15b1bcc84bc0a704d9420e21584d9088d4206454887991fa21e40614e87a1f6223a742c1eb0f860caa741c1eb0f920caa469c8fd11a53a061da888e9cfb1a343ee4e3f834638fa73bc6f10e393996354866c9cbf11b401341e39122078c1764e598146030a729c68721c138e62ec85be9c6b1e243724c3d8b0e1f924efc06d043524a602790ac923722c4460c93d123506560cb8195004d21d64a48874916f229c44e90ce90b3216400548a59132251c451c8ad05d5219e348873090cb24f4492445f885a13e422f485d885619fc2bd844690b7079484044f789ee139c30747bb8c12140a0fdc1e503f51ee63278921128e24320fdc68b03f51ce634883d583ca07ea101c42d08bd07f60f1892283ef1bc40f081fc83e721d40f1c949115d02de34a800983ca07da003c1e503c6001c1d080b703e6080c0fd801107aa3a1c00490df051e0a8c7328e59074e39b21eac0b703ca080c0fd804d1c7e012471a802903e607d473e81e306aa39b414582a31cb23a0c43280a509b2439c136420383e61a5474382031c6a0a843dc4203816e1a4439c8e590f76397c3458e811d061dfc432866f03ea39f40f181fd814a136442d41f3816e07940fb869103e502de0f180070742079405b83d51cca080c743834f03f9080e0f28c3c83fb38fc026814103fa195419640b7840639940f180070742079405b8e83054639b41a383491c7e3a1c1ddc14121bd02de1018e6510ce39640f1800707421bc41dd8e6d054238d4052885d1d0e0d3c71f80b704d921761018e6503e24382101c3371d0e0cd471f81e310ce001c18d8e59074e39b41508e35014a0a8c74186f1075239dc0f787bb1cbe277c101824b1d0219c43bf885b8e32248442d88a304d9080e72c86f1043a394c13688a510ba226c10182010d42016c74282db1c71219e1458e6d07762304732486190ce24a21ddc3bb02820d1c71f43bb83c6001c1d081e5223d0ed64a3889883c707940f081e31cb239941da828b1cda0d1c1a48e3f1d0e050443043b583c639940f08e5903ca0eec71f804d028207f432a8695065a3a1c1da87b9869239b239cc00903e61ee47434007800e079439c869103ee07ec151804d1cda38fc1aa833b1d0e43847324739800e07d473e81e51d060024743886503e61ee472c873903f600a40248e35014a13648744739800e002474381f30f7239644328e830cf207d473e87bb1cbe1a2c740877f04de38d41508e6d1036425c490885b11464452137c0a509b2434c13741f583ca014434b81fa83e73a0c3dd8e5f03ca43640fb81f51cfa1a2c0248e811c6a14043bf84d9191a1ce40f982d90f6121960048e871d061eec72f81e50dde1bc47428e590f7243640fa8e7d009238d428082d309b21ce23dcc1e5051639b419e83551cca38fc026814103f61954139832c80133a0c3dd81e50d2a07dc0fd801100520124028804d1c6a39f471f87b900121bc472c828b1cda0cec732886184e6437a3dcce831cbe1dbc3bf90831d020c7635386e280133a0c33d84d908561a5438c8925124e218443288d110f2111c2bc80cb014a39641458e6d0676432473240078f76397c10e80091cca0cc419a833711820f547368e3f1d0e39640f881ef05420a8c88a8e351d06228c45288a70de2216c42e8861115a248444d88b713be001c176871906fe192433882031d02)) (q (ReplayFast.packedGroup 6 0x1412923c9070c7d49163e087dca487204c42352418b7212da91fc4690a3948f6311858d0b161f342198c7ca4231c4c90884daa477254c4838640a47312f4479522b8aae48aa91bc04b08b148d63058502a467118c89c523188ba1a3c281522f838248b6083810b004d48ae0708502a453101c423492f8ec624ba913c20d00dd48962d485bb02fd488e34b8202920b239448252218a5644e25a3c3ef030646fa553caa7039a2d1a90fc6f90e6548762dc8524a4371bac44452198096116a90bc7c920fd48563b1851ca42715148fa448fa342123a908c5eb1039482e30d814b2415483e3048504a41b011404b520b8fb215fa904c7fb0826211a8ebc18323ad481e0308096a40b1054901c81310814806261866ca3ff17ac416514f816203b2842d0cd22a6453c842494f8ff6104442047558bae253a263c66d098e1d5428e51fd8dde19c43658719122624628fdc403209547e60208096a3e3035c8f851f7901a1c063f4862c8a371c0428d84caa3eb11a428f51f3886a479a8f8c4c509fd47be3f48374a3db118c28751eb91ee24628f4c04508b125260b78948a3cf184c3e9908911cf239c2be51e5a2aa18fa87cc61321f1478e32e87dc82cf059c01351e187c2477e3f491dd900e18b28edc5cf0c514766349845a8fcb130428e47df8fca19543ef51d7901a0fbc1e041e383c641f28eac67720f943e631e89010da243e28e9c6130fa6474631e88e70afd473e0b3814491f3218c47c51cd8ff621028e5c68908b5472610582e4a297082c1bd510d8422443263ed14b10052d1e5a3839718f946460159190a38f1f342c751b790ae460a8ccc20b04c5464672c90ef11660baa855c0512155452e2ce848ca277433447f8628a27312f428650f98fae15fa86ac04f08b5431e080918ea17f082c1b950b589c6183a84bc895210743bc06649e1808201142c5495980ce16fa4a7c61f0c8d25260b48026928f013c87c49438c5646da137c67b04dd250630b913a832318dc0c8493d8306464249dc183233124e63099138925f18cc8a541ed8d0607b2495c1df212d248e33d9082923f0e6c8634909845242d2465c231217d20be0f089e08c87078486a41b98c5e06e2100c1df040118a63148642840b077c102420983be0822136c1e104d909a60f0826884d70784135427183c209c2221c42b088511162158444888310ac22044478856111a287c62b0a1d15fe2b5857e8afb15ac2be46418c521902316c62d105d06f631781bc836b18bc0da41bb8c5e06ea418c62d106120b6316882c906b18b441a45158c561452289c62b0a251436315850c8a2318ac28848bf919622fa47ac90911e9237648488dc801724f4005486d927a21b247bc94911ed233e4a488ce9123252444849139292248a42fc94310bd243e4a1894091e3253c47848df929e237a47dc95911f523ce4ac88f29173256445c48c3918624ba47ec8c3123d235646188d4910323f4440486f91fa21ba327c9470c9d21664a38858921b251c495487d928e21f23dec93b0f7923ee49c87bc8c9f243432748f99226193a47bc90f0c9d17c647c85f091eb23ec2f848f391ea17c2478c8f70be1168e47985a290bf23c42d1400b90be002a8e2c7e9187720340c18c3aa3871a7c103c1df040d18ee314863aa3831a1c3ee51bf82be06de31781b68c7b18a431e45898bb2188c2c448338c5a20ca845c62f2115467e2a2919ea2c307ac8b051298ae244a242ec03b10b942b60f090aca1bf07ac86f509d8c6a4272851c6332145426e0f5909a88af10b422b445d885a11723e5c5750f9505162bb814483f307940fc421b83ce086a323c6310c8d163e2b8858e8b1715c42c544cb8862132a22cc42d08b1116e216845a8a3f18cc28f4475885e11d2140c1e90501148631985208a3b18cc28e45238c66148a292c6330a49211e31a8846907f18d441f48438c6a210a196c1eb06590cbe0f5832e865707ac195432783d60c9a194c1eb065141fe0f5907e908318d442048458c6a21128c7c405231d455e3fa91569c7f07a471f50938c6e424a8dec04509fd46ee0b6840f038318dc0e051b98a721c4c83351b7836a17b428751b588d2151c25b51b3897a136a8d8c01902b146be2608502a35b00fc04a51ab826a0272499c65d0dc523462bd8dec90cb219446848d992662362470c953121223828d4c68b0dc944c631a8813226118fe314863ea32305748c851a7927e200a8d2c62f02ba06da8d1c8c5084146864a188d8a33f1d8c84f519d8a52322a4abc9590c5a255c417519b901a18b41f887f3105d44ce89985950b260f028b2c70b22c946662e6880d07e644ca8b7c63708d2151c8b7511b8c6e104c88d509f8c6e043c84f46c78d861b1c642519788c61242499c9431265218e00588fd10c5242e317890aa10b18bc1fa9084a30718d48c148ed921223b2471c95911c54656353876ca3270ba45584931a2a624c22c4c5710b11449e2b89126a1333e341229098a32320243f48c3b87e60f0631683c095232a4461d518f8c6e05b40c981c0a23f1fec31a911ea31b1304307511f880e447a8c5c80722fd46261e7880922ff1f54897511fa23e204c4238c3f8ec2215a61dcc3f072230ea1bac6290c2e201c8bf437386e616f41ba494d9202253c4a6918790121f548ac43c1878206da8c2c56b0fa615fa8c1c407223d) (ReplayFast.packedGroup 6 0x2629e0d10521594efe32f8217004d4ef6356821aa777019403082e0a4e309d493853b787ca2b329d1c6350c6e4e8c9db83f127734e5c5fe53b7a74618d431b8bcf19624ed61f98c9ea767229c350805b113a08229d8c88f21f642b20fbc67b03ed4ebe35693ad80ca086a868c6f104d9373e43087169b7f43448564d959b2a373c6cc82231b8536566ca821f0452364a6cacd95046a36fa9d5c6ef0e314ea62859094a74f010404c51d78fe6475a9d2c77905d94e8e31b93a3179b0fb41f583e717994e8e31a8637274632941f28bdaa74718d431b83e307d22faa9d0c95101854e7e8778e58a54f18042ff86350c6e4a9c20b539b803619b29c0c6350c6e4e0431a863727362ee49cec3f318b14e6e31a863707ca2f1e1f38bc687e30fd41f88bdca73301649be539787de33729cac6f126914e4e1ae90fea723224445782eea71f029c136538d80b2081a9c5c6f304d94e263bc93878d3a1b2a9c2c05b26f94e0e0328026a703311c5db8c4b87da312a9bfc05b04094d460029350a6fb1a84102537b814e4d629bcc7250cd94dde0578110a6eb016c34f8204a4f3170c93c5373a2a620c29b8c07926df21b4458536d840a1b2c9b5c8fd11414da60308110a54b4a941754e879d0e09b26f5c34706963d9a6e4cdc91bd608ec6e14dc9846609046e45367806e110c872d0e501894d96017907ca6c71a441478736a6c319f49ae90d70e314bc634e92f0a6bf02949ac52f18cee4bc49aec03520f94d6e2509102a6b31bcc17792a5a54a09b29aac05b26a94d5e17781f3018d4d5634f935385de4d468898204a69f19243268718a69b01e49a5c8d510e14d26052826ca68f118c297850e9ab3043c8c74d4f9a9e35242978d58a68b4d1478c834b1eb54d1619983351dfd351e29c85330a76351a6a7c52b0a6a353a9a1c6f90e5d1d6e08f856888df1d6c237851ca683188c260853f0e4e114c27e4f2f894e1a24022845c9e433c447908f2f05460a9c77f8e9b267f00d411b91d4a67b172c297863ca617172c985495f8b9618a2482c62701d606c22c8c5330e86164441685930b3a18f4482850c8b23257c4b088e5120e14342c8863ca677011434484a708b54ce637f8691051e1cca004c28f00114cde5d1838119814cd61c1839716a54cce0aa858aa64f11dc3704e4f88fe3522721ce4f046e08ac1218e429c9f4c9c11e82251c9d4c9e9938e44990f11dc22146c795221b1c6438c9aa6631e2488a532f94861b0450d532d82fa0252995c69103f13d3e112822b1e9d3a6601c803d006a3a627e0c3a71f8147462e191d0a6530d0479d532784623cf2992c25321b54c8e9918f5d069e3be2991c34d06963c72004c69100114c864a8907ca63f1aa43ff531d96c61f545b2531b94da14e453253198bc618f2951c6df25454c5e30a863ca62b185429c863ca6271584988c7b70a321eba8f5d1eb0d954c3e02680510b154c363129162a563057c3f585cd07ea4ac4943d2870c7d4af695e8900a617185c31e53098ed64272983c7dd0d26162a982c5f90bf60f12981c567224e1592980c4c9004d4bfe29185210b76182c0e051278bb2449a97ec5d9096d011e023804b0b15485e1e29217077d4bee8c08844a5f303f407f8026a56f012495b52f79012208297ad1730ecb21043b28842a5e7173c31f52f18d964bbe47e8896a5db20344ab4885910a46fa975c2d30381494e3f9837482a70f440a951cfa4a6110a0c7c18f239d4ba60e98a6aa5cf09cc15752e58d9601e4971c86f12394b8628c8564a5bf14ac25e8510a5bb09cc1df416b8c12210a0b3c16b02cd4b6e3b087aea55b0f5c95652d98e26202441152d78312132c30752d58faa20241e8912ea5a723d44a9513da27a15fa4a8c89310ed23a62e4861b0fb2482c474895122b14b4609f8170a36300348d852cf809a4b3634a910aa597003c00e8158a58f173496352c9809e080a963c5c70baa2e5a962c6190afd1aae35586a90b7d4b0e309857ea5832e6c2e78d74a57f1a543f052bd91be137a95dc53d09fd4abe0f081eca2ef4abc95d9177200d4aee19e83411ed14abe7c192af208d4ae63f9895792ae18f295bc691054a442a95ac8e912a22092959c0a704d14ac62f385e507814abe19c901aa55b0fe4955c27307894aa613982a8a54f09cc1e3427b84f619b2952d10f115d4a8e2348545096d4a860c69264a53f11440ab9128a53b218438c529b8e324344136495792ae23fa94cc55702754a5e8a08886a52b0c843f1519985fe4662949c0b9004d4a461fb8426a51f19fc47c528d821e1492433c6ff10cd4a2e2a487630f694a263fd9280a50f421447f52858862183a941d089225e240436883470afd4a063b08844a4ff212c93ec3fb0ec2427293dc43309fd49e6309863c910b22148444aaf955e2a9a93bc7d922b149d6200876b108949ce2de81c0a4e3084c013526f8faa4982936c18307e62034899526b85fe49a6105825c8dbb1b5c36e866ca4cf1be4336515990124562931c00f24c5499640983c2a4c7189c06b90f4a4c3201c3f4881d10061dc4416525fa1ca110a92ec27f0789496e313860ea4b30bfc213525787fe45cc420525587fa109a557c1d3155d494e46a8896a4a31a3c22d51d782be475a927c0ed001a0442926c80911e5257642f895ca4971f5482348bf875a22fc4aa5249898a))) (q (q (ReplayFast.packedGroup 6 0x11c5c1c39725d12d7e3f48c3a96bb18cc2348e38935f09cc16f46bf8c4a137698390ea889f0434013404787064d54a1e844f072e51645ae86bf03a618545c189af0b9a185429a863d1202237c31284cd07b206340d880c1008e1f34875858f0b5210cc8819219009613743478b950ec6428c182940f055603b2023d4550b9a18f4481890f17661fa440183950d760fdc5a083132862082c652919905ba011c90346bf83a650f4227839728b2173430a8a630a6a18f44809141230e297c2e68615287a298c29a863d1206243c480914111fe454c3ea84cd07b206341fb8b5f0fd2201c8958803103a20b41a28347072a1aec35f870b0e1e2e141879106970b1cec3d885610a121d2c48688ad05da3c4c77b8b7d8d2a50da5afd45514e52d760e98b5d170651245ce4b5d8b9a185431f89012282461c5ae945516be51245344b5f970a4a0c5be4b5d96be353c5ae545983a62972a24c5cd0c2a5122a29c1d328a5113e2279355872e074c52b5257a14a4562227c1d3089d26b60a587d72589113e30a9453135a43b4894842d089e4d541cb945916ca1f7449d9257176551663e687dd0f86495ca2bc5cd0c7e23fc4809153228250ec93691df07c20e541b9820b166550ee8ac8b66a4af1fdc334865d1096495a9aac3d9031a0fdca1b49ada8a60e5c4d68a70935f2d9449d89aea3d715149aa49afa5122eca4d6c9ad0b9a185431f89012282461c5af9283251250ea4d6d4550faa11dc2e686150c7e23fc480890322a645044878a730fd2201c89592831006207441689af135a0e54198870f0e2a1a7447d91eaa8ab212c8c15453872e2972a05c3ff28155146391866c8a0f16ac283544f87e647da938c2e524e20b8aa1dcb6728762ecaa26cb6512762eca944c3ff10964a22941c7d3250550562a29414a89714ac69054498fae239aa1ed449287a512a941c8070b9a1854941544b839a2b62a24d43d288f0e5c5b9543d839e50f2964c68f25915116126944380ca0262473c535086a239c31e54418d2a1f72a1fc5210a4a11a42b450bb8c6a204c85d83c4a87b0e5c0e98a6ca87718742e6863f0ad6479c3e98901228223fc317861d0306202447984cf103950e61469108a86f49143ee8321078550d6881858ea86714d4574540d8bb65032a18d40f009200fc132427f83d2086613f827d043150be9f2862ca85b18549794ca58b5616b44134c3b82ba30ea5edc3e907ca32925e6cbcd17b62faaa15d14107a61f544104a5985d22962a14c2e91521509e0a88157004d509636a86db22e5508e3b0841105c9508620588131f7d40263ea87d71a5d3efe0c683db25553ed67da8fbf20120e9c8104fb5a8423eec1d18fb4a8430ea41d29002a5af00742bb92d681a3034406e8026a83f0b0415e8846a83b4ccc2ed91d92819506e0b081448993062c26480be97b70f945ed541980c200fc04c5131881644c461f9242a82f14e42968afa80ff256c45d83ac80fb01f4000807ea82b1d8c91f54138fd218743ea83d3226d50460c1924ca29710443fd81652295428e08490a2a81f09f413980eca81b055487551f5820a151c8fa53558ec642ca5edc3e307ce2f6a96cc22b26a947ce30e92d89a9f172c8f949418fb22502515c6ff14550fc61f583f09a8f351c6a7532d80824cb28e8c61323a14d8e37f9362a7df08d49b24deb869e37aa960d2c72581479e2e191e6a457189c91548fb8ada23ea3dec56d0f7945464039150a6631a9c998532580864c928f8c62723e1482e2e4920a83db07740f64923806e248a2c5c5d70b1522f61d688bd117644b44ad93eea603148c29084712601502e42584269c7315c471c4599a19a18bc404913f03061664479451b8c1e02ec28d540980ce125c23a53f7885a199c32b862527ed4d1e25e93468b2320342c85407879e4b6246cc07311b14ff6216842f0cbe195c2ec93fca80b50141a49041069a3d8aa02cf7f068a4102a01c7d70faa28e29f9c6650cae4fcc3989401885a10c431380e10aae13fa89ec7d9227927964f1871313c94fce31393f2a4cb0f640c683fb24c94ffe8a0881ca6671894999461f8bae187c8b153fd895e12c404886e2a7f71f4c83a53f9885a199c32b85db27ef1f748b153f59032183a4a6c617129a4c2a9f9c42d086203842825061a0be3fa43ba9060a1f3173487c53f18aa613fa9f4d32306663c129f3c25303f14cbe9978a3e9c8715749f449099c864f9c4848f45046a395292ac2f924a94fbe0c193ed87e618b49f5c5a1036d0ede1db860e947b1fec51e53338bb64cca9f4c42d085e023c2ef84b0a7cf390c7308f5304463e329ebc25527ad28f60b285be94570a243994a239456288c21a8a3c91b314c48cb88d90f0d162e30f858a904f082c201837a903f207c2f28826a3a717348e953e58bca17bc48553e392c620c222fc04b0d1e117a3abc75d0eae19b29f0c20b06f14f7e0f581e9078d4f76384866ca6a7016c9a948cb83be232a913c5b50b6e489a9edc06501294f6630a926ca657012499553d78d164f5602481f8a7a7060c8d253d18c6a18c442853cf8d16095c02181f8a75f09449d753cd8e96243448b53cb87da4f261f38bdea77f21bc44a539b84ee09d49df939b04354f1e3568d98a78b0b74359876c9b871acc10d4d998f3644526c9cd931b8608e46cc4d93847e08cc6c953c38956) (ReplayFast.packedGroup 6 0x12e48be54a38c4e15f42bf8433028e43e6a5184fe925f11a4497448f8a5e123c99e4d2ba1f234aaa91c53b2a4554b6a92895aaa5714cc68351798b66058c8bc41ff83fe1cec170544b8a72512aa94ccd307de32a2a93c20b04b5549645d83aeaa4714bc69055218d1e080aa8fc18d27bd4e5e9da9397196154761cb83951669546e1c3839d16a548a63fd9228aa33084403755178a7618a2a8ac8ff12bd544e17791130401544646188a098970f94625522188c6257c47f88e32441318e63e8c62970b100c5c25247a48e231aa87c04d21b54aa617d92a897b70fb45ed4ce387ca0fb4671550d84524e62a85d42721d954260f581e9077d541e02692e8925f041449755058e560c44159550380d2086aa80c68f0d1a458aa7fc38316a153f694b8822a9f70fbc485527b920e23b431e857d0a4e49eaa7cd187193d46f6313860b237a429aa7bc60b245544f630d913c969f0e0c5a7490b8c2e242aa7ac7a710ad53ce66791c51a3553c603080268c331f4c30c52118c3a4842a77d11104e148c691884fea977186c3e9915ca943195c01354298ff61044a50530f902653728c9d4bb120127868c994291541222e22a89e1111502c605884ca91174c3c02941b7911606da919c529246529768af94b294b3296452e94ed84161fec208837aa9d716bc30754e98892176472f80830961539e22994d2a9cb22749be54e38c364572247c48f120551c694f9471284d538630b863ea9bf230c44b54dd8ec252caa6dc7630f5d504e31c911e8c3314dc30c53b587ea4ed2375c383156d186630c84350d821baa63ed41303a231f2a64d4c90c1d51d6999941d0c4a0554a3a54d98806082c18182e4a547024c95154d787360e1c62154d5851a24eaa69d181226153461ed81b0a99f1fec203924297072aec5c1838715ad532e34784568dd717443755413a9962e0c56b941307362a7aa09d4cb17062b5ca098c7d22960e1c55d54cd872a314aa65c1cd18f952f60b280932151523630e915ca82731f4a4681cd161a504c5874f29882e4034794833f1ee135de3ea87d71aed52365c18c7d039a2b5a63ecb83297a523249fc89d10ed23ae105825e8a8717742a1864690931fec20888488dd715f447586d10dd624fc63e54c9902642ec1e294c78e0e132aa62c4b90c1d530ea108a5aa9830f4c40f54bf83aa29b2a5ec3912979504e1f69412a97b0e5c0ea8a609cbf10bc72f54bba282207aa5cc70b103d52de1ed8aa6a96b21d443554b38ff6104442352818ff6104494054b181aa2522424c8492501508e1058303284544f60a5913ca95f1fec2088844a95b201c4048cdca9571a1437054a98ec20b82a53c8cb00b24492a48c5f92921529606780db1291528e30581b0a943210461f8846a93f5084553549d84160c0416e549b8a8e42caa4cc091096d525e25e88e311e6165c89c4cf9a92e33541f68cf8a92f0f941f98d38a91b2e0ca4654958cb219a43ee54938ff61d841058847101e50daa48c60d0361523e02492e8a3c719448f15471929251c2a46c391072e2dc245fc8bf22b1522e32b86670fb9448e891821aa913195c32f86e2a8c31944a3053f58cce199421893f4a90f195c32f86e0a90b0a3496753d584a64f52a41c16506f552061448734a4470a649924df986f60dcc3fb832c9707073c5c14dbd9b9636f419f8df890bf014491145f190be17c2a3fc6530cb61b8aa3ec04d07a951ee25586e8a8f3062419754778ca6195440c5475809606c2a39c141065951c62368e38a8df07940f482a8a8db16ac2d683789a9f2df46a75469a8d21a3c30788170e5d472e24f91ca90b71a5c42d45c78b8e4612a35c14106ed51a634786fd0e5d519e01e8683088a5196469889503d9518e37f872ea8c3196c397545f809a0562a2ec7c11031516e23680870969516632986630fb9515e5a48e7c967b0e5459e54558f8220643299244a8a7018404a53d58d2a0a649ea544d85361cd2a1dc20b286f0dcc1bd8169065950d63b58564a8630a1c49d54118096080a5c1c1d71705503e404880719fd4d563fd8844a63b2d1c5a952839012201c67c4f8f853e1cd26a8c20b05b932963e1944096fb1a34347858e96931954331872e968b0e5c5354b338c5e50424cec5c70ba235424ccc46d096d23ee2959316808f0e0c023470f8d22442a023d453287a011c5c183970e1e23ec0e98a7084ff09fc36d86d5229909fe105827f16fa09724cac105216523ee47d943c927702cc07648fb91f6201c1ec85cd0c2a1f5449d830f034218fc4809141194924ee49d8395152124ee3ea88fb0fd20fdc2e686150626069431f92831206243c4cb89951692200c0ab815104161aec12e92cf04fd23eea2a871583a629ca387c3970e1e4a2430a944c8e1f0e5c2e6861526aa2d1441487e9100e18fc49d88ff1202240c4cc899d263a454c8a0890f225e515c416881d10060c1419883bb0d3a1c54387839511f6244448a8b331162228410582ed21fe3e3a5a2c5cd0c2a18fc4809141168a0c3ca0587d528754d562e6861507ba2d149238952968b461c5a2530784f20f12652c81d04e61c2c157427f994a082c8b1837304ba0c8434b827f0eae0b7a974c69507a946663129107a1da50d2851c68d0fb5100620090249def11c42924d4fa1da116c2c74b9d8c4a183a5cac1d3150d2e1613982e2808f)) (q (ReplayFast.packedGroup 6 0x527c3dc43958b9a373c481890f1202450447f91530fd618bc66d911f080634ac6979449072a343ca5e8c569a5705944d287f706420dda317c5cd1b9e23fc8a989012282240c48787eb0c2a18e4428862f15bd1fae31c88510b9a346468d86170c5f1f543f48807105a200c695881c8bd31b4c33644618b9a373c481890f1202450446f88ff219a18e4a1e88570c5e185c56885390e2644aca5c8c9f103a48440af87eb071217bc2f48433188e46fc477933308c254a2895c639102650842058735108650d48dc4d2b8e762a9c3858d2aa23f35149588cae9b9f538431f86151a3134ae35d82fd0f5d334e26280be934b176c35f48278ae64a123a9c61710451c561e981a7208d171e29791fa87bf0e441ef44e98ae21c2c27b91c7103d10f60a3918c87bf17341ef94e1008e10f40e68adc887b011c2e683df29c21d6221dc827159d0f7e2748753039a24048a087150c4e011caa083df0876402421e84559a5e185ca9f443d9582459456e443b8ff618d40b286270ae250342ed933302aa4fe4229845523c61afc2df92450cd21f0c21d90a700da0de221dc6350c1e1304a04922487bf550427485c708ee1d4c0e6890122821b4447f91530e2a189c02385cd0c7221444d287df2012334c2be92c3086610ec21e834b068e3e0c82383df07963b4c266863905160a8c7e690790a0a140405286f10982032c2b394f710f61dbc6e749a5a81a176c0aa86bf072a1fdc3e189a5188e513c62c49a582ca4f82274c715008e18e488f818d0b8e1d4c0e68903121e24048a086d111fe454c02385cd0c7221442748827134a44ac8049229028e4b0c6958d2f1a62185c930512b8c4e1734a068155247a1f340d886c1079634f48958d3e934b0734413818d134a45f2413c53b15b113a602385c70ea6073448091410da21c5427488272452011c80481cd0b9a051c9618ad4a453189ca9e512b8c2e44aa413c18d02ca189ca0685db02aa1f3435f81b10fee0f2ca7b8395104e315a274c63910a207340d084e922fb1f7c80494d089d30634313940d0bb64ccc9fc89a528b21afc22984e909de14bc334917d15a5334e698944f19a5171e3a981cd008e2b740238715120245043a981cd288e402436886270c72185c97388572452460caa0953f0b8e45940a38ccd297a550e1ca8c46a453011c48091410ea60734a2390090c2e1b443139229295a550440e912f0e160f2ca9f85c723ce051c219953b036154fe8ac8cd2a9a30634a6852e78c2e011c38a890122821d4c0e69447201254fca0992e72a83011c0758aa6aa7f185c023890122821d4c0e69447201248a455380eb25cf456466692e719a548a60c68047120245043a981cd288e402430b86d10b9a53dc9148147230a2b52a7bc61722562b7aa68c1a1034e48a48235447a666112456752298796241455347538ea6011c3acc39716ed1d4e48091410c2e461ca238639008e1c54a6887530ede215ca7b4753836618e402381db0e2a511ca68953f2a81101e8c18813080e5424914878b07861d643a985010642114c3365541a36e335aa9fc6392a7e50a259ecb3d036154fe30494f9245554f68c68aa6a88f185c0d98639008e076c481890f1202450447f91530b9a20a43f4880710a220b439d926f288e155ca7c87b3062a5472a7cc72b154d53de8c1927ca9a30e5c5bc54c3900a50a291ed1a1121e176c91e54b98f9a1f4ca068cd2a2cb202430b8901228223fc2b587d323ce2ccc40e843322c94b9e2a892e6a94704142a0934189821482973c61322821b442e687d323ce528c21983cb2972140293ec39716b5118623085cd0fa6479c401843308f21aec66685df211d49661e98b58a31b0634a684cbd90122d5630b94e114bf429441149a78faa1f5c65e49a58c4e15c4999940d08a613bc27492451c36183a2bec6130af91c5602383970e2a07341c894fe8f7b0e4456e471587221c523dcc38329f11c561c18047156d113e39594f6808f18e40d98419039e113c3b780470e2a0e5c3de8b8d0c7210640d98047134a269c3f485cd0c2e538440388ff1202240c48391532282243c41687d5225e20743dc880294b7085416f47bd872e1c5441481cf03a6296c538861714bd1ee633886ef06621a7438c87bd0f71296e0e981cf089e1c541cb85cd07b229c430b94e1100e24048a083050faa20743858b5514b545fe18292e696ab03ac973427f87ee0c14a84820b04fe0c7c1b9488b8ae218cc260853f08de4d0238ac397039e222c38a4b4f8c664632445c44f039e212c445927d0b9a2d5430b94e1120245048c38b4e96ab0e0c5ac4b3d879645fa445d289089f073ca61844f072e2eb49588b550c7221345d588070faa44bc1e592591679113e1cb94c3039e074c2e68a7314e2185ca7087d511fe240448191532282243c93040e781ce222a084c109089d297e539926d14bd54ee313860b03361412a9cc5b900dd4d369a68442aa6f085417252a1919e246285dd2a10642204c91487fb0c4e06341e293df0c6a15c485d860f08620b341bd85ad02de509c35f54c383a6073c1cb94c3039e074c2e6839714be29c4a9a94e08c5318a4a9ac901228254c28ded1bd036154ce260853d247d54c630b9186aa5f102c3b2525987fa496298cc889219a239447f93190a1d45f6319846f22f953163b59354a6834d04a62517d8cda) (q (ReplayFast.packedGroup 6 0x1c3e147870e97270fb48a990cd172533c667883f307ca349a678ccd107da33c289dccdd0e86335a5edd13b27a52f365ed8bcca2fb170c961457d8b8615f24cec5cd133945d60899418929b14ec4a6516583ce4e6a137c1e104dd453630e9406a2974874422512d8f6a13b43d7512b89861c226e7c61724ae53825cdc617120245046e74a178306454c866880d27d91d661f68743142d101e0af87588433101c1808219039a073c5cd863910ae460c55f837f15b52e6e5cd8407102608640e6830129ba42ee1bf8abe97370c0410c81cf039a2b6a203c219039e07341808b19162e201c56d8b9b281a1f342034d31a10a34c2393c1cd0e4d32be3958504973725045834b93837206ec2f7859a8c5f1cac2a885028b8f06341ed8904880f0f4c8a443d981d61cac13982fd07b60aba13fc8ff2632238c4a14219860209fc5d7821907b20c0431c840703a6171c1c291b7284231ea2e3c40703a609fc65744e98816490a203c27f0e4d0f6613f8219060249fc5d78d4110260e14a6e8cc884ff0f6413f81d304320c042e343d984fe074c1ec82190602101c4098b75173642244a088ff0bde433484594dd16ad101e10c88130c4e063431a827f0aae03840e983d9104e0c045ba83d3080e068c0ab81510c5d101e40986350ae2183c2608b93136e130c30b88270c72449c5c0933d1202450427494e70a0109fe13f83d98c2e086418092f312021b4490583d903a6101c85d86391a5a215c1c29183197542ee30b92f312021b4490588131a5a0e14a6e8cba880f0f640e982190602101c2e3c63910ae460c843440787b203840e982190602155c2e384070346155c07086271026063430b92f31202450431a84e90a02114c2b8860f071e130c4098635104e18e450794d2880f189c0c688130c6a209c20345c78aae204c313818d0c6a038441383cb080f101c84343d98c2e4bcc48086d12416086418086390366076c1ec83fb160e0c041c090bb157d086610c838f0b8e44aa50bd0cd22a620c441985ef27d5171e50b821907a618e42e3841910a60dfc1f681b303b60e3c180912d034640942018b56a25b189c2308b4c8b8f08641c785c722570c045d845c78b8e285e10c838f11170c045d745c784320e3c180880712822e6c10c83d322921f341f681b30c7210640ed94010aae0e3c0c68627060216242e381a30c7226dc4288b81111640dc2978b928b8f162430b86390b1a26dc4288b810b82222c9438b930b8e2d5a10cc219142e0c045ba4d7b855e1ce41544a178432285a698c8ff0c81285e0e9827f860229ba10cc2191af609fa441c14128bd05de8ba81768e4f0c0458b42ff87620dea10cc5cf0c4e185ca7089010da24504905827f03a6038410c8d31100e1c9c0d1912a8433074c2e794e11206220c48091410c2e057417f814702ae05440bb8381072601c48968a19142e32c410c8c58a25b074c17f81a301c2201c895caa71b9e1c2c88fc27305f60aba17fc6270e4d09fe0d9863903b60f6413f83f907260bfa77bc431085a14126e7c81d0692208a17fc84d084e0be417f8a9088df201c411427f84fe11bc6bdc1d3195f0c046a0446f84fe074c0c6862706020c1c6578a0f08de348a657c5cf29c22404368920b060e173ca708903110623fc47194010aae03840e9815d0c4e0c0431c8d431a5a21441e08cad080632bc0d1912729f2343491587b308c614bc25d873b0a1909fe180827f162d17a66c883c1199109fe313818d036618e40ed83d90b9e0c04a7089010da2482c2f48d7b03620e4c1ec818d13162c1c551815704fd35ee0758301156517a618085e88c5f204c9ef840b060e1d8431792f9078a0b9413e93829a5f241ca704d2ba3e2509a657c18d036254240a3815702a205dc038862f860e18ba5b7c4c11ded2cf659e95231a152cf629d952a8fd7185c3098d7a8fcb241c89692f30bce46921e0c5cf02ba0fd43f9928727ca179c1e047598fe60f02393c461154d18be97c813a8bd329bc58b8b190c5e2afa237c76308de17a236cc5cf29c111be304853f0fca11bc21784b90e4e13f434487b08c5f185c2e792868bd318cc260853f29d61f9222ac4032a6e45321efc6d90bd10e5602494d486030c041ca83df008e0e440a385cd1b9e346448086d1072e2ddc0aa862f258a34ba180c3910602185c2e68395028e538448086d1230a4504023875902aa18bc22a47598b9a538448091410c2e461c93e43018722185c2e68395028e538448086d1230a068c0d08047072e0c040e68b6f133e2684a7f815102ae2a9c20192f905f609cc95482af293a1ce2180c047072a185c2e6814729c2240436891850c7206cc0ed815515a90866201830104164be412d837304c60b74190868b04310e561c8839488c3037c8c64395808e0e540e68759008e0f7c2e68dcf120245041ca81cd11fe1ee4657915308c218e4a14860d100a17e43f58b3c88c3118493e4caf880652dc55380df04e64c148c647eb81be2a9a3dcc39729fd18be3e6940d20110e560d98639008e076c1ef8391072a2b742e695351b9d1186a2795311a890e5631c839510ae50f43178add15a21184895914b2a8518be56e8395287a17346e78903121e24048a088ff22a6185c9378ade872b18e41ca862f19b644c43fd8383195d18be1ca862f29ba204c560462f8c2e17346e789012282) (ReplayFast.packedGroup 6 0x6d407880f30bde525c901856d0ade385439f8741006e4a3a841c42d0862189c9f841afa1060d24923419f833e06ba442c88511e1538e88290d0945f0f9c517513da9c61654a7088ff120222e489e54e38c2e0f3c40483e5030644fc44388bb227b45041d6833722b928be4068743106127262e483d3227926ae51789c9072e26aa516d14129c527264e481d1145927265178301038627229f4c8071281209e31b8193104d435e991833527d13a8612b8ea08e9f1bbc33e871721ae4d923a6c74d0c9a1d3aab1c3e519fd51463949450aac30cc480c555f85064f9aaaec4ef197d48ae30b922b24ed4776a70859323b9468e72382291e7d32661198f9097970e141c38b4c956b2ad40ea91a319322f2aaadc5db02aa1afa8d1c1c515693a0650b91a2993b3a049cc4c9999320c0464e55598a5a1c4c403846f0e8620b44a552d3a5a647ca740ce8126c9555e55585351551555625585688aff186c2bf55538fea0ca28c2c031230915fe2e2857eaaa34c1c728554f8aa6140a7a0c2371e8146762a2923e9907320c297919c9907320c2958c7eaa9b1a143c48730aa97016c86780f51102227aaa4c6f90f1e1cca8e5c4ef2395551e3449218a6d71a7c9b555238d3a1b2ca918916a6d71b2c9b590ceaa8b24343a555438f56215aaa0c03f025202bc8ba82c727d654cc076538d876a2474438938d0d9a0e2c03d51098d1644229b6c2250d3e016c9b6553f894232fc04b553d849e45ea876c04b08b643b410153e780864f9aa9bc04524a154ae01584d5230954a636692e300f5548e1da88caaa2f135457054ff8f920cb2663ccc71ad20c048a5cc13038a2be2663c1d515f132fea0e84588b37256c443880d0b3644fa5eac1670b7d255e41191351061178e2e687e90bd6178c4ab48e191c2208a0b5c16b22952af655e8bd503aa32fa5eac1c5198e2f52381c703099545668ac894b12a64334483913f0b2a5382a7cc1831215331e1808cc6a9ef1a5487083bea9d707ac0f38372a30b19d48c254e98326204c20683c4a7371a84379939a92570ed487d90cf0c9a24aa747ce8f20e6121c82d54e7860231f2a69c6850e5d534620a810f108e182430685250b760702a5ec3e907ca328aa5cc6f1150a029474354b7879a0f4c5f454a1806a527e37880a501965276882826ca8bf15d419648bf87de22fa9d3c065274d516606f82ac93c32784553544798fa2b42a01d403288d42ee1c890ba984b309461a87d9184530963ea87d718493e262439366947b18d451e4f4f9e9e3e22375c6eb15b5513e058860ea89313649b350c3a1861f5c4785009a01235043ec8d2ca88f28dc3ec8a4ca86b079c0f482e0a2f305848bc54198d5242c437453dd9ed208847ce5317a08e200481e5307847208b479f5247866e0d347ab51ef84aa43f289cc027032a4c1a852c02d0ce6121c2bd844525421b32583c02f271a3a0483e4ad5852e4c92542c67d26b920b647191532272167441649458fd225121bac5cf06e923c658393dd15aa071c542830111e134be29c8640960b34bc4a948f183ae2c12412c8e1104922f68529316863720340c183f3117901fe18d807f233522262e691ee8b2f491c2104515910e222447888e50b2e14529eec391160d4c661288098917f202418d83d1117d24de20793188f0f172c29d8787126e241ca8b527382f204fc0ac448fa4e6211a074c5cb08c6123a06cc0d901d2009a572c52b262e17bc47f48b7916e24aa54ec5730aea180c30293dc94d329a454e807315c94e3e378938ea823134c2408442a8131a24a0850058d5a277a7b3c72b0a01277e4ef821b00d616fa7aec6a1043e4d4a78ec017001e02621a8c28f279d0cee19d8351200a0d4c19c8f1c8677502419d8f6706863d5a19dc33b06aa3d72a04cef91df60cf4782500586a23c5c1a08f2486a30d5c1a8833f2009501e3ba93aaa7db1dcc9d553eba8a601840e18110a4af00c492b8078a7bf029c85680f7110222a29dfc8a111564e6e102800504d94e4e0b68513270718340e052ff882a1dac08792fea697154c94f9127089247c40a894e9284d4cf61f38830a63305b40879305830e0702975c34b06663c7a973c223046a3e42961d2c325ce3c1c19d8f5ea5cf0d4419c8f1ea5873da4793833f200d4af673a8487205d4ac63499218a50b1e0c2448ae8a4ff1de43bf9076a4df003c937527d89b24d8288ad461222949be05c8d7a981314cc29c8c08a4c34dbc03e5257a77e07b2921c1f507aa1a2c25a5203897a14ac38992bd0c8142762068193240642742de92eaa47b19d4243807d2696110a91cc739055e436a4a2c5cd0d8218ec4a28802a457254c4839278a4530794a5083d4a43b48747fb87771fe148763bd877920c506f63e1832882bf060c0af83ef0379484602b91ff805601e28fdc6710d3e12243be86caa38f19d44658443237f233c44d51b9844e4e4a841d0831eba0d14802508386620ccc7b34f3b8c6e061c413451191c6454c2884ea1808607ea74cc7192106249a49ac0650492026a01dce99126a3a5401d8ea0926b00cc01b8efc906b10641c890868bdf18ac30a92388bdb3cec1a58f828b4315c42cfc5750fc5144e3fd88468a23144c288859d23fd06ee34286e6837306ec0dc859f0b4217b42f78515126a20d28dbc68723c61b9a8d2c02b0ce213648c2c4870885))))) (q (q (q (ReplayFast.packedGroup 6 0x49c24cbc4112925007e00f926284df1bc4137499181c654124bec61b24ed25e61c8951c92e30fb49da496b807a111a4b2c21506f5250e0ba807a9267189c3128202923f1a0c8e781ec921f012c22f84f925fa4942485c67d20f9031e06389511509031e01a84d7018d23ee19f83431f05039e31180e691f323e447d8f5104563dd247dc225043e3fa247ccfa51f1608dc7a1488991124264120823f1ca92226113822f045a3982415c82b0442089c1178f52905720ac119823b1f1920ae79e82411e89209e9948f06900714ac57e4747a63629aa3a2ce9d066e3a5a314c67d26c918462d9860e8b3322741004467a0fa19249bf446590fa21ca21fc16d1bf1106e176911321fd05ae23b847481e3195449940e9882a1dac087816b29a220dc2474047883603c407481d703a6011c4c2441b883618a450481d512f9106e074830101e106d62b993f481e31d140e381b501e203a420d89b3073a28220dac1c90e8903c63a281c70e8a06d407881c512f1106e0e1874481e303a421680f108364ccc1cb89a0883703c4074842d266607144b540f1887e03c423284670836143e0e288f08837209c402841a88cb07144be441b81d21f4c444841b225d03c607881c5132110fe07885f9087e1194233c1c5131d11964d580e90b9a119447d88ff22a617e48ef83e103863efc553839d132d119631385f908123efc4f1443f943203a41c389f313d210147df40f19026209c31280f10cce03a432b87db282618e44d5842d085e070c3a3852b087e16b42de920522e2215c39d87970f22488425789a3071627aa21fc9ab01d2204c41386110b9a18fc47f88e32826103431c81c30e8e14ac25e86670cae1f6c481890f1052064c33281c1038a06ac07794e90b3244c484e82cb0e6e1f9c42b876f268e4b7c287846508ce263c47885cd23ce1f4c48f843f10061b2c48b83b5121a4df43a486ef1f551d1e4f6838b13511d160748745072227123a2c1cf13260e5c0744629872203a221cc08f215110a6120823b1c8906061eb917e81e71b148cb40e993164fc4074898b036a27f40ea8219148503c64098635086215cc0c6925a81d3262c0e68a27135606d44fe898b03aa290c4dc85cf01d2287c47d89010da226e42168a4d01e244a49058a3681e310b400a8667004a195c3ee899d02b103a62318a2703aa290c29586151372173c4b2842903a6071447d8a1313a623fc0ae90cd11c6454c4a1923301de03cc078873b01d210e421b838513e2533c52887450e8e0fb4a1787ed105644cc0c088f881d326e42e788fb11fe238c919873b1206468448088df1426118c2958615097a03a426d848d00e61dc44ed8a4729b220d22ccc813081a064c333802504e650a419583c8836b18a42cc89cd036a18a44b88a43149a16644d581830c2e26c44dc926d121629441f789bc936310b499989b1245628da0dac62912e2290c526880912ca26ac21684290cca195c52389cb144e1cbc4eb8183036a26e49998a370ad6170c57241b58e26185c40492f302ba23fc48081b527fd275e31489cd0b31272e4d5862912e2290c52389cb149927360e389d29397189c2998617101219044f380eb1dee1c2c5cd49bda51227c24d8c52f1316390c50f49a3885a26a44d189bd136214a43e9843520a518a6314859912e2074c4c24629860218a24b8c1d70b3118a62cc89ab0c5228f484181d7139a272c29589712802271a4e5c42d2666272c0eb89cd2456275a841ca3d0c5226ac4c985d512e20754a0089cd138e275ca9a88fa8c5316640eb89ab147a27344e785330b9a18a44eb4a3d838e16624b5c39d12d528b607090828b33435c1c88598933b176498648e78fa6239a4a6c5df147916664a68a4313561664299852b1316291ca008a268b3325345218599234e28dc9158a4c929b07544c54741939a31f451245998e82166486b89ab129a28b44ce8a43149a28dc299922a933b199c32b874121ae166442b894d0fb6521c4ce932f148a4fec518499d8cce195c3a089ab21ae166442b894d145a1f6ca43899d14421b04a019074933b26ac86b85990e8225345168533133a185c31e89012282500c8ae4a2d943a291c51f8a49146614bc93c87d3145a24024a6c9ab129a28745238a3f149214bc4048617261650ac480494d935610b4218894d1486287c5268533261620241e78617120245048a68823144e1c2c4f386231dee13f40718566929b18941ce93f91366268c4a689bca313202431584bd25a51d063a090d68b33435c2cc874183aa07444b5839d1315166686b85991436287c8c48a208b33480c3a089ab0b9623ec47f8615097a435c9c193930b324fc60e289d28b3316645265393838a172c47d89012282539ca9889d6a707480c3a089ab0b9623ec4809141131654c44c7497582da4c123a0c9ab24064e0c4c089ab24064e0c3a08974a70714bca008a290c2e4c2c4809141230e289a901d203144a50044c25323882a04041714f678aae038c7b3528f8c464fe2901c985148631f40e289cca1af435c4be51a78bb24fda86bca13038a271418081d51411162e2c592cf0c3d38562099392995f175c9fb48e7904245048d347418c4e10b421880eb195d1cfe209911b02da4e0a2f7c5c311cd15be86b8337264515b64048617261624048a083d1104506d638990cd0c2e2024299862b0306) (ReplayFast.packedGroup 6 0x1a7c45b510ba04a442c803511183ce07a416f510b87523ef2872c3351ebd22f629c88bd23e5435e0a98abca14b515c9254a5f94be18f2841c7df208d3e2e0c194fa9e8b004404c4f2585763ef2782c3351e4d3a5e3368215286d38862ed84dc9c2f1f543ec8cba9bcb0b647ce4de3809a07ea6f0c16d020207026efc57728bd07ce0f982ee9bb7376c70e4ddd9b76389c2bd8e1696870e745e58b429bb720047134dd98eea1bbc26c87189b8b371411b8dfc9baf206c7104dcd8c0615c42fa885f2202127c2814dc184564dd26d8c22b127e4dd26d1c81b1c5d323e495887298e31a8487f48a58de64e2c3bc869d1156230c3a4485b84824e921add08127150bfe872885c816f3a5c6e088a51d420bfc74b8dc11b2e37946ef8801016e375c1208c711b46216c6ee86030bea1a446f0850509b2319c0f88c8e85ff3a5c6e0835b114a365c6f2804307aa092417f83371bb1365e2ba8571257d31c60d3835a90b73a5c6e0835b0d2e216c2b88e971b82440445284a110be0d6c30185f50a060a8c8554b9f91aa21ec06649d791a6249c48e934f0d95250e95086ca914b0d6c74b8dc1034636c44528da300920a84966834f1bc922964528ddf1b2e3a5c6e0835b034636c40ba85a50b6605fc05b8dd70ae216bc4a1885f220242ac25b82a30aa2154c6f0877f14d9250e05b8dd71b2e22946ef835b034636c40ba823f1bba275c26c8de1069e16846f248a59b2e3a5c6e0835b034636c40ba85a50b6605fc05b8dd7047e22944a1824b1b460d6c74b8dc10c0617d487e81f5054637742828de109b22ce24a1c35b05fe0cd46ec42ff8aea15dc2d885b3065a0bfc19548a59d2e3704345835b10b70124150910a8d37543411488a48ae7046ca29435b9bb602dc6eb8e971b82181c30285750ae215dc34d83c5078e0cac1ac836907ee373420f885b1b46250c0a38b8f009a05646cb9239039a098c0e888f1069215cc56b8ddd23a212041ad4b8f8ae215dc0218f049287376c2bb85750c0a181c34d83c706560d641e283691b9a3e2c42dc0b71bae107c1138e971b824adc6f0885b1d42377c3bf869f0835216e74b8dc1009215c42bb885b02b20d1c6d8485b8b6616940d0817e8d9b15c42d785a5096a12dc277885e8d37376c2ba85770d990d6e05b8dd700560d6c6ef822900b23a5c6e081e500f221a443583b5119e081ca86869b0c92378c2218f451e4915ce05b8e971b8207942ba85730ae2217c88090ab03ea1b7439282ae86b702dc6eb822900b23a5c6e085712386227c437807908ee121c8808ddc816f3a5c6e085750aee02dc14b8ddb06b61b3619683311bb10d6e6388d971d2e37041ad82471b9a016412a8ddf016e087414c8da300560a6c6f082970c0e18142ba85710aee0f1c19583592386226c44f88cf10de469403c8ddd08ee44021adce971b8202dc14b8ddb06b60d246f2435b9d2e370405b8299052e181c2fa9507036102de74b8dc10d9a02dc6388d971d2e370436692cf1b6200b410e824704aa37346ef80590d3e216c6ee8487128621a41da820706b20d6c88b8dd890b73a5c8558dc08d9b31c474b8dc11bca2e3c5cf821d048e09546e68ddf0ce6200442d8ddf0d3e365c02c8ddd0062121c3668917123a0ed44378207070201ea5cfce972a1e37025c7cc711b2e36c40168e971b8215c42d985a502ea05fc5c7821d048e09546e68ddf00b21a7c3398801214a377488084772a512e3e6388d9702ea3a5c6e081e50c0a180c2b885af0b6243646ee857b167608b41228dcd1bbe1a2c15f86ad0582507c8418de30a4a2e7c5cc8743171d31c674b8dc103ca180c2b885f504a631c473b8da3222236c486b93e7279e436434886951bbe37742828de11bca20042bd84d91ac1435e6388e971b8244440f28e770c0e17d486b51119d2e3704638806104a604749964c719d2e37049928e971b82094c63895071bca0a5c1a48dda98e33a5c6e086070bea44446d88e971b82010c12981e50c0e180c2b985710aee4f9c9e790d90d2a377c6ee8de50af62004638822f1b9a019401380bf024e23c2888c29921af0a5c0d8509d808a548284cc677044a1a7c36550838f3e1e5454e50538eee1b2a7d5c77b05dd3e963c992e09f1b1a143ce86e493b7121c4ed48db8aea15c446d4f8b8bea06c27a2c5750ae61a149334f3d80ae01e2792c4d91bc13a5e1a2834b1d2e376a782c17d02b13a5e0d18db09cef00fc2b98577015e53c2732c6270a05395631185029c8b1a849c295110e95390e02d850b1bd74e1444f888101ed35b648b8919076a21d48e180010195331e1e9914687370e6c1c38bb48b431a342d04b9d8ae22e72572d4e71a2529466848d0d06022fb251ec5351615286650c8ec920aa135c82c4a2d8902545a50cca1920ce13547674a1989a613647654a09998e35b24fec9fd1bd63bec1a68f2493fb37ac1a283491e090ee63799399222209b21dbc3b9076d27ce3fb8e6493e311fc48f49ed890e11124f4c79f1f1d279e3cc92e093c7204ca9749db8062471a4ebc0312479274e057926e932f4c3c4cb491f807a247a4e6c67b2821272e33e8e76938b28b49a545ef8c2a17ba00fc021003d25ae341896a90cf0a3c43349bd8df2553249ac043126926ce3df91c093630a649eb49ab854a4caa4d4c0bd298d1156a1a84549347170c93d49a1a86a)) (q (ReplayFast.packedGroup 6 0x2a1ca9a8af0984f360c6b18cf3184e3604740c61d142e4bd255ac2c127b91bb68218ab519161bb46b48ce7170e24f46b24c8b984e1c4c6064ab5974a30ac6c48cf702ba47146c246ed8e2631f46bf415799162ad205ec1db02ae062439a80df05f63b0c37692c9205e00dc05e41a5859e409205ec73505f63f7c06f8ec31c1a38440cc81a522424244a3b86850d22183c81e82a91ed202f4265933f192b041444a939f1dd51bb676187351e4e00cc1ad82a91ed21bfc397868d06ae411a1add3390d223ef49a180a506b641122c2d105271506265a487351c1a38440ed80df0c4a3b0c0c4819927ae4484a3985850d2245da0c4cf2716fa00cc39786ed0dfe3ef4052949d0185055e8218e811916055c0c48d830e2635a20c4c8071929055e8218e81191638440ed80df05f618947ef946f055e06240ab819902a206d497c8eeb27c64d1c8128cf917e94f8e16482d11f3a411435082270eea4d4a969cb87165244ee63e8ba28313076c06f8625036206249694c95a276076a645cc950e26322a89dc0df05f63b0c82182af0566099c42f902f09b2344c6068ce707da166c0c195249d032e946158d811a6e362467b8cf9013e3a04406888d0eea4f8a473c7e9100e239a1c4cbb907122f3a416ccd719a244ec296882caa6b47cc50b894aaa6308a47a349658ffa2592801cf630666400aa1ac5db286a45b21fac3f5080d54be54a8073159d44ee89d8cd084f712e413d529187ae4a42986ce7d261954a67508e74aa4734ec3898d16aa431c4c607551d92922d72a8bc2e917895416379950180b253ee35082052a221d22a78d251056514463a18510a9d3136482154d9a5aa2c7a58ec3831639489691284b091eb29eca5d8a8c878b202447a427b84f60f12a68c04b2ab952f630e9558a6031a843a54b0784462c1a87bc51d2601034e06990f6a543106495052038ce2480a4f6c67513d9031e05180c693cf04944f353a98eee4ea28fdc23123f54a36217928c881b204c20651d1805e47428fec4d923f937862078de0939b00c44e6401f802e007a8e5c04b2395529e06a8734a92f04749f549a38c26268aa49c2312a4545e62db9178a8cb029caa5536d8cee4db22cdc3f30b35479e34e91e6a8bf0e1c1ce8b1c898f1ff4263543f9cbe12daa1ac7c31c412d9e5b383e51661131e2dc87f7098d50be17e89aea857142c722541f882a1d92a09c38f1761504640683af26be20c287bc55721ed47b625e91eca51b195c333928ca6471d849915401a2e6211a88bc42f086235823b2d1170ec94ffe5d8926d16c506de1f281b6a7f7112428053f982de08441bc51ed8a5247b29fac417179a40929f8d15722bd4f5e2b8950122414ed61c78b2ca757011c97c52a38bbe4a8a740c3ed1d014a363ab8431251a011a900c6cf25c601f2225d3750a02140c2259200a557043c9a041938326102495553a585723ef29c9c6890dc94e0e20e9020a6f31f646c253758e5a4de29a5ccc107c633d29a3c41d2049211642b8844a65f1054171440d881a064c1e4532b847a2a42994c4e509e6183a992c2ab25720aba986c2ab291e0aba8a1d14329c1457e3b5804722bd4bf6047813a81e714c407952fb8e561ec297ac94b08dd4bae2e688bca5cb50fc2b252df8eee3f6293ac7fb24e910061f78400a5a73c9c782834f259b437c8234a5f8c2e20241e88a5ea58f17e430484fea36b0b4c09d4d618a4a011a288c5330a21302e3928277055d2cde27782b280ff0fcc0c1880d07a201fa287cb370a1e302a6afc08f23692cde59b8d5f0602358259bc1d511e110d621a8b36a30f26a41db40f38ba601cc07948f591ea254c8c352c1a8ca25aa95fc0430e714ae602481fa867707ac0f2833a847b39d47b4823d20794a864bc838f071a2cfa93dc979210d401e7ff8f83046a3a423ffc7bf0ffd2f2e5e58f5f069a406a782d00706623c12803d007068e3c7a93bc0590d3e4b92938c5a90b561ae291ec431247949be48d82f2a4cf121c8d752638eae0b7a64cc2211931485690a8f55047e393290ac2390466398a648c88111653226324864b0e95147621784310a3a011a641c42f0862011c2a692149903320c6488c890a6a320291ec42f247a011a3abc763008e1d5a92dc2351fed492633487f72492009a925c32306f9492619187caa47b153428f4fb7876a4e62785c5cd0c793c267848f0b066a3eda784c34f066e3c22872d2eb21ca3c1a2f6c5ed24770d341a78f06a4671a2c37147678ece1fe42744aa5901e1efc4234aa195422a643898aa49d070efc74183c496772a8429c8a9896730134a39865507a910d659c8435167520f6304883d0a493d4e11c823f1ea548be30b914d0a7248ea910c623249146d62ef91b492630fac95c478592621e12463c8130791231621088c5118e47768a9890723b931eea5e8bd707c62f9a5e5c333066e3e0a5a1cb43179631ea902c16d081e48ba901c771275547f633d80370885479e3b891fca3bf1a4414d93e709da477a44cc07511324e628efc29b2202436412a84b6a3a319dc11e907ca39f01641118078a35f08c48d751c7814a088c1dc51af8056529a858c68921621b828d3c623169d465e31191aea2ff1a2c12a86e4a2e3011c97a876c805b01644658489005a4492899d11d271d44c696092c70b8617245d15117901e20448af92faa227) (q (ReplayFast.packedGroup 6 0x56c39e87f188064d1a39ec15b017a073418d415b82b62fd2104c4d709aa082218cc1d3017900a6039818d074238440ab80bd01be3b0c139911f25523ef434880a5105e22a487780c3005200cc01580371e4e39d481790d52592129449993d6817b02f4543407380e6072403981c50631172696c8f9c863301cc18c81c70b92103c8128ad7158e0f9c58745c980e6172439e8abb070a29aa3f3c807101a33da39ec1c7036d17260e180728a9300fca29431986324a042a4459b83e20aaa2a4c0730386105481281c7036e546c9a5442195e22bec2948ae6880f4af481e43afa05e53a4761431980e6072418c8189038a01ca18cc31900e50e6629b8af08633071c18c81c3126e0c6e18d951b0fe10c6ea8d8ba28633070c49b81b799560e045b841899612159481b941715e1027e1118f9c80e701cc0c4809f080e1cf4210882d03aa0744310876f187217241ce8acb16324f4c0ae8183036e166c406831b187622341cc82e711760ebc18c87e712c62a8c13393f927c25044418820b0b5a3b0c39d864705c215249bb482d83aa0744464815d11ee2b6a210c1d514fa07540e884208e7b101c424809e8a874fd44aa88dc880f027c0ea81d1080e150c2e4839d0ddb0e1455f4543a88e2b6a203c1d514fa101c1ce838517ad101e0e881d514fa517c596409f939207343b784070a86056c37681830e7a20b41f2815d013e290452181b70732221c446859d1176258c9408d87063630eca0883190fce3b0ca5293e094b3335465581531a6d272605e84068b3b318c6394437872230a2203cc2907222fd2200c2371ed106260eb8189172a150c0c181cf0b3a361c1f9880d080e10da0c4c1d700e6073c4e486ed0a864a240c484011981062663e81889393073c5948c2925120e2c5e9496d98fa2bc24aac417272e40920dbc183036d23de63e94f291bb2ff420b8bcf07e24092464cb6b18fa2dd22e4ca6f18fa29920a5c14b0b924b12416c73d1a6a1fc61c28cc08e7b0e7457246eda2762e1a316c2c11f391676a738d6919ce2d7c5c34437a04a0ff4660407380e610dc0e88c2b1916410c8528c28886f01cc0e881cd017b2bc463e8b0a80e701cc05e81d7172901ce05e843700e5055e39a8157208510de0eb84371ace31f46c24437883210dca1e8d7e886f10dc2a1cce718fa33d221bc1d31c16060c5788c7d0c3a47cc8c4894b219a2d1c6b79275198106261c58cb4817b150c21b80bd03aa30ac5f18b291916202482181891392307a2a1c437017a01cc0ea8543071e2d845d28ba107ca4534812894b219a104498e454399ce2e1c1f29025070a104465a4437817a10dc0ea8bf4886f02f40ea815b9a2631f469a40bd80e602f40ad842195160e7452b415b886e31f40ad84211756167467e442188420f9467d442199f640940a9854282b710dc538815b07ca2b2a0adcacb030645344a58955219a232484593d3227e10840ad8a588b3b0f941c290250a87104455e4437886e0f945614437a04a29941c28411157102f653e81db15a231f469d8621017a35041f08e0b086e150c66c83ef298a32b22a1d0c10ac640da21bc54319b218740c191891a4502f66a0902519b247cc4a590cd27a62d1c2088b5080e702f40ea80728413410ca65902e80e7309c05e8073041230e45f4420980e629f46758c7d15be0fcc66c4073841201cc21b8b670b3a35ac5d68d8f19fe4f4ca07861d29f916762ce8c7d19f6285c4a58bb3071e2eaa2cec38f171110de68a8d3f19ae2fdc7408d3c80e7409420b83590412410c0398fdf0dda29f4174882d15022a34547896f12da29fc52b8a751766201c29b85d30416252c4a98f9d22a6237431688310b3a1fb43f887790e7a31c4246889b086e23da376c6ed16962be458d8acd14e6453494b93d2969724f463e8b4b14e30e3c5384b4b9766252c50b8aca927b0e3c532482d8c4217745a48e1128ae411c41690c28ddb24f468d8cdd16f2351437693d2927b24f463e8b4b129635045d9c61d08dd2d2e50b8ac0927b34646678b6b127a345a416d3d703321372104c2091b0220b45a58cf31b052d2e5f7871317f520b6675871319b634141f28d44841301cc7ef902504122ecc56c882d169633a463e8cfa96971c2c18d8183101a166c18c88bb075e099c6718b4b073a326a671c2af03423c125d9cbf716cf2cac1ce8c2e905b35ac63e8d8c8413105c1ac8775208a0b6c16b82d11dd63e747de805b271e229c44e820104120ba43518a7d15be2b0461d8a6080e72ecc6b180731b024092039d04329023ef439a86211c160bdc6b19025105a027473a807316ce2fa653d83e7151d2d9ea978b2080e72fa46258ce307da01cc5b34be9aa5e2de41f98b5a905b150c4168be914fa360c30e9105183a2fac1d59188a20b52f41f38be09b074f24609482d99d633c425e8c39105a441261cc3ed276d20b630e94ad1046252c599882d19b92ece5d98c391b03360c6c095631a7d441666d8d449767358c8128bb3150233ce3898a8c976733ac3898cdb1a8a0e3c5d94ceb99e6346c1f28cea9b072fdc61983e717c936061f683f319ad30e66b1902497d32fa45fd83e71871336e1f983ed19b5358e20b82b7058a0b0c15e83591f7a41147758f9d276642b2679c3ed07e6333a613c1d701791bb694b91f2817b02f437681d30e16309c5638b0f161a) (ReplayFast.packedGroup 6 0x39d40ad902f22063da411e86292a8a223a0adc69d0ce2121c8d288d3123a0914365409f89ae027c1838ae0813f135c3b7802b0912120481e902f0f2a440c8228f690dde19f474c4077805218e403b9037027215a203bcec3013e052403b903d1cea00a42938d4709120af429c84d504122ba4817862522061a3c86a81b102b6182c62e81210a420c2c90f42bd8056031443b889321c654ac817910323a23da20a4c0a501460af203bce75005600a431c8685145654f47de8f9d014a016403b90370ad2157c09285091dd603dc43f88751cb101de01480770a7214d426a8ae9205e440c0ad8c5d0616321203bce750d0a54f47ce805914563ef405281e1005600a4062887710e6438c436861f00ee40bc881815b1256048477540779cea10ac240844110b2110c03c8077029219fc0ad8f27208e0a6c967409f9cea3b0c01490430d4a027c09c9036813f410c26b809f207a1df42448d48813f410c26b802b019a21dc44990e3139a40bc88186891ed254f433e809f26b91a9631c8569206e135c30fcaf30a762b822b9d03720861edc26985728b371a3c90c458b8912120481e8573aa8e40ba2acc1151dd510d626b84d5208654dc81743058d4a21ca15ed3a51dd509be26b84d9206e09a6250902e83273bac0c4c2bf1f39056e73a8f69047a088c342953d1f39055e23b8259049a128481e8f9d206e1df484c407385a63baa014c02903aa00a40e8862100e606240ad8559013a39d40c981571fbe08fc5484157832607443108559013a39d40c68e0d1c220c140ab87a30f3e42443aa9037207a532c244902f04d2212411e4269886a317c1ce8c4c82af064c0e886210ab2027473a876f031a0e848218a9104d23e7415f82bd05820ad477590451f7a015c05386ef03c209c445488ab10c2055c86c94f7205e162c823842b006209bc53488631d8615ec09e804902b23c9a0abc76f1ed208f433e87a902ae1c6481b840189a640ba134c22304623da481e89b12a1e06c20c9c1d10c42156404e8e75031a0e8417e82731fbe3ef40c9872904d208d47b489ab28fa06c2134c76f22320ed487d92b304d209ac77580050c9a1bcc10283179bca41120c9cfbd1fbe07443108559013a39d43b783a12086190c87d88ad111a0bba0adc15b03ae0c5c4f08fde82b718840c68e0d1c2209cc0c98fdf02b642442b9847729a644842cd903d0d2210022cdc18d1c1a3844a349121205e1a34348873c8ae7056c7ef81d1013a39d42b982350452090c7b48f9d207a1a448bd457382b609cc0e8809d0c4206347068e112122534ca349121207a40bc3468691257a411c30f82a90b36316a0adcfdf04e63ef40e886210742410c15782ab0c860394453889d110e17743238aa1114639d42b9809509563bac032815b2079228e1398fdf111b090c992903c910f074404e8e75154208a41218f9d207a108635691a8832709cc7de81d10c4206341d08e0d1c22064c14f829b21223b0c0d88f69014a09a44538893084239d404e932d0bba01943238f9d0956128481e902f044a07b2210c3a104e63ef414f8ec3014a09a4453889305363da48e894d32079064e7de81d12086190c45388a91126438c877819308ee10847b482b103420d2c793442185323b0c8fe81f5205d064e04e8e7503263da431486e90479064e14c91031d8640bc052802b09b2032a0c4c02900e606240eb8193154e01cc014818903260c0c0e4821d0c4206341d08e0d1c22108484888871f7a1cdc36d868f0d224a2c8178f69255e223c87d92b3105e09a47758ec30142493a443c621031a38347089091109218840c68e0d1c22424418187370db61a3494589a90c1e0ef48bb48498d221cda210c02900e606241818fdf0c421dbc10e83a12086212421093469093410c7ef8fbd223a190a416c0af1dd510867068e11230e1424210419386063f7c3b7821d074209cc7de819305da22c4456889321f620bc321826904d63b0c82180030c960a9483e8f6883270c0c0c947f1a20640ba0c4c02900e6075c0c48aa705ee09cc0e8862107421fc4821818d1c1a38448488fbd043a20b4a34912129a611dc81781f1207a3da415492bd255e0394903809700ca223c775892b1f391fc617b8fdf1f7a087432190fb114506260c481939fbe1fc40c9482d843a06347068e1128d2448481781f10d1a1cf67b482a9208e519c2cdc1a10af63c9a210c2cf05a23bac822877505a20b2418dd0451f3a1bbc7224189839208740e88621031a0e847068e1103124094210831b10265322210d02503920744984831b84220fb41c8941284230e449da419383a220d20c4c2c3058a0af415b8eeb208a3e747de86f3270a029ca7741578d12551c86a81b0817b094c12a8406801b0d6410e800d00aa05bc10884711f3a01bc12c8253207a3da48e1889b112207b4817834d23b2411a014c029038a02f4014807302ae070c0e38ad72542356420283590ede08741058f9d0312064c23b86df207a1a7c87f88a111fa42643658f690cea0c66855902e83271584210903683130c0ca84928d032609cc4d788150eba1d5ca28859a82af00a40e181c7036e070c18d40bd805201cc05e81c51ab2062205ec073005207140ab8189031a1024087827321263a0a014c07300520c6405e46a5a1f620ba02fc6a500be08120adcdc11f3902f605e83071fbe)))) (q (q (ReplayFast.packedGroup 6 0x234c493867b26ce4fb405280a300e741140398fbc83130c0c7618037001a11dc01486391ed21a0c1ad904303123f7c0ee9037095640f499f8237112a225c87788fd1cb24e247759045023e14963c692e083bb00dc26a925f01990626761800d06060d6c82181491ed21a0c23b80290c724d9c26a9037026e1e8c24d84ab0aca40f4a408fbd0882411434e81dd0a4a08940c445258de63a1c0f641dda08a1bcc34181dd1d8600dc2158eeb0a4a42b42fb860b114e06c48718911028e11143e889388883279c1608eeb1f3a0894495888f03d90d6e01b847704de1102181cec3001a11dc1818fdf1cea00dc1ad903d048619d443f88771cb2030c7758005014a01e47de887105a6223647e9389208921fe12188c110da4e2403c8f3d208a10d602c8de51dd50d6e761800d060611dc73a843510fe21e482180370f3a0d6a43fc47710f2410c01b8433206e12cc26a80cd10ee21cc87190fb0886192c9a48fbd26721b7c0044879806e1364220cb9f23f910d67618fdf006e3da411a81ed24ae2254002887886070034181843508821e8ca2644418536110221acec3006e003423b904309b247f446a887b086921261699044888310cc8f784b2886b39640658eeb014a4e92181ce751d8600dc00684771ed21a0c1819043029210d481b8149005218e4220903d23a2223c44a90fb21de396477589e705724114352d38b1f7911060a480c310ee224c9b2822321ce3e7221ac4d526cd0c0e7b48e75006e13648fe891f11aa088c43d8f9d1cb201de15f8eea801b3b0c0068fdf00ee0c0c817910323d2011499d8f69283a40f401a933f112a43bc72c88491dd640dc08f9206860701dc0068fdf1d86110418186a500861dbc21a90370f3a1e3481e904510fe21cc87790fb116622347758061114622ee08f809891470874177488d8d2242b47de82ef051e08740fc487f8d3a010c01b8e591dd6018408f8099043a09247ce80c326a20bba21ac037086a212443b887321c643ec43f903d0cea221e23f844290ff1e241a890450eb73ef4052938a8d4b0c0c3b784411d8600dc03b800d1fbe3da42908895112243bc4578849206e1e7481e823705dd14867b481ed267e087410f903d1f3a1a1435686e6860711047618077001a00a431c86a526723ef41818521206d0c0e052803710920c0c439903d21f60c4c9c590448d4b3b0c01b8fdf005218e47b486a5112a43bc72c8eeb10921d6c81b4849886a0332352c1ed267e087410f903d1f3a1a148bd44419d8601dc0068441206e1a944248135208619ec7ef8037005218e42b088631dd6396443d88611bb21d8c82248638086018498882570131212622090371d86003403b82b3026a410c26c8aaa8d4b110481b8077005218e4290c1350ad10c4e353831288833b0c82184d90cf600347ef803700ee00a431c878106160334822887721c647f423f903d0d4e110475082b30ec63202220cc8d05660c4e12b91a880ef14848179103062639d40068fdf0a4240bc8818f69046a110481b80771d8600ac8218629112a43bc72c81231dd5148622090371cea00347ef8ec30d4a410c424876f0f3a1e3481e852120892126761800d1fbe39d422086a5208640dc03b802b005218e42af850910924ce47de80a5018621cc87d887d2716411428c8eeb10b3015c07b48499d8639d40158fdf1ed208d43418c9520f91fc6761802b1fbe3da411a868326420332352d037005600a431c867b09b2033443b887310f6438c43e8861230a376481e90450f26157c28485191dd6015c05180f6888301dc7618e75001a3f7c01485270276071422086a5205e440c7b482350fe20c4ea65868f24a2189486a80110362063479383131ed11fc67b4876f0a4e3b0c82187b309ae4d8416986f11f791a9624084d517fe0c046a54441820a351a03bc00d1fbe3b0c73a80290c7201dc22090370ad21e743c6876f207a41141218521205e440c7b4861fa7224cfa290c24326be3ef401584870cea4e2493b891d1f3a21bc90882cb1dd511067618a2d205e440ca65868f24a23da431290d50022555c8c68f2706270d5c96692c2813f187c29c943280ef3b0c73a800d1fbe00a482186a50ede01dc81b809f205e440c7b48235023b4e44314409f805239d4352802b0866136433d8ae1019a4af443d903d10c21e4c6ec904480ef3b0c82184d72aae2b8415984810fe100367618077013e00343cf87a3029240f481b9537060640ba006c09f0ede01dc76180290c72410c08e9037026e1ea43cc8561207a411437785211ed211048178045197e0274903920d061a0c4c0068b43154d14861298043013a026403380610a4a17dc305817d03611106761823b24f904768218527086a148408e8eeb0146110481e87ad05823e74181902f22063da411280c6860711fc1814521886a410c290903d15c211fc8178045197e02741868aaa8e7b0b1c7754521886a11063ca933b208a40bc01b867b0617033487893ec813f01dc76180290c72056c81b8435013d056e09b8568813f04cc30f40779d8601dc04f9043060e056a181c4d5057b19d49b3415b9cea1e8c81b879f207a122457084d5205e440c11e812586062a5a04fc76f1cea00a431c809f206e1ea43cc903d208a056c284856106220c540928eeb0146082481791032655082633884d91f11056e377903d0d3a) (ReplayFast.packedGroup 6 0x4b648998f9d1f7a0b348228375a712246c177435ba08640f43388fdf0efe0124057811901da0a347de86f1062e3e7416c90450f5e4e2434e8565122e1424aa243178d3e1b2c47e93be86073f7c821903d0efe440c95e83031dd64b6418b91331f3a037c7de82cd0f5e3212181c119262615a203dcfdf1cea410c345807b206e1e040c483031dd644cca1c8fbc860704548218fdf206e1e041818b11072250f2181d0370f661b7c54c852b0ec62a6a0c4d1030b1640bc2698c7f01be2b8203dcfdf009239d431c91cb205e00c4097818908ee01ec7758f3d10d243ec9c7830280f718e473a81890952126423b91cb205e00c433d842b009202bc7d280ed208a0a347de807b1f3a092c921407b83c21bbc3ba80592a1a1a84a82889b113e22841da89151226443c43788ad0fda1c5c321807b05da0f9c1ba418983123bac18bc0490ad21dbc8998303a9aa3ef20c4c68b009204642b485611f4a1dbc28490450dde06247ce824b07a90626a869511260101de73a9043001a00a47b4802f0cfa01dc7ef82350c52225444b886f11fa062423b8f3d1dd60c0c81e877f2712426418b4303846a18a444888af06060c7681b878105dd0c0e01782350c52225443784771e7a3bac44790fb0c72382c70785270232472c817891f28ce1854267927911fe3e9482287750e9e0c0c7de938b015649343214303805e08d4314889510de11dc79e8eeb111e0ed4a8681dd85963e720c4ce750052003403b800d1ed200bc7ef8235208618a444a88d310de0624006812f1fbe08d43148891115e00a431c85690ede0bba0c4cfdf208640dc2c589cd1e7a40bc7759547207a1edc08a928480ef410c7b4867d1cea18e403b9037026207743148189111e225c8e5804b121a23f481e94311f7a0c0c23b8193208a279c775892b0c590c0e81b86390ad215843b787990a12425482241dd9ed208e473a41938ee24e1a0c4d02f206e04c431c8e750cfa07b444b88fd031215a423b819324ad06263b787a90f3240f48228487270d01de7b48e75031240bc11c867d1cea00bc3148895112e21bc47e81dd0d1240f4244877d23f61b2c7ce869d00ed077673a921908ee01e40c9c05700b2064a0c4cf690cfa39d424084d3139a247c4698223124e3e749f6807785824112006cec3001a11dc0c4902f00ee1a3c0ee84a1008a4cec81b903d06061c3c7de80a50fa23f7c3c184d105de22c445688c121f609b4325864d0d950c0e7b48189205e077499d903d1d860034250903706063f7c11b87830c3d0c0e33b8ec3006a05240618877112608ec83e41dd9d86003403b8189205e1a3c0ee80510e1e3ef40528e75063a3f7c268893303ca00ac2168477060640dc24f903d018621dc436887f00f219cc02a9047125243d2181c0771cea07740c4902f00a2217c18e8fdf09a23b0c00685d90d1e24cc0f2842d08ee149c181835b123a40f425b878308da1b3c87a8929262d134610e873886b739d4761831d1fbe062481781dd00a200ac03b800d08ee00a418188b306b621dc43691ff00b21ce41258f9c86b7033429c82ee863b062481781dd00ee0a6c85541dd9d8639d40158189205e01dc347800d08ee3da40ee8fdf046a0c747b4907d0d02411c49492c30f8643140d886250fc50c0e015830284df00ac72c94b51e79077673a868f08ee3b0c0a48f690056030c43b8873112621b487d91d1207a077477582bf239e3e720eec79f14563ef47b48ec3242242b4111835a80ef0624817800d08ee3b0c82181dd09424cec1379037207a1df403b84d10f6e2bcc04881f489a3094c0fa43ab814a1bc47938719006643ca03bd03d208640dc3be8ec31ed213447ce807705661edc6464077875601da268c22521324bbc54243ab806a19c4063830b044a0d6e316904483bb410c0c4902f085a003423b8ec31cea00ac0ee81e500a21a5c42f893306b63f7c1d58eeb09a240dc24f903d04861dfc33892771f3a01a487a942701720abc85544d19cea3b0c0068189205e410c0ee835b07563bac34b80511266217c0f2802b085a11dc26b80cd10ee21b41ea90ab043a0abc8ff80b900aa509c87a435b831240bc761800d03ba39d423b80290c720d6c81b849f207a19c41d58eeb13ce41143b894931f3a091c0fa43ab831240bc34b80511d8600ac00684771cb221dc4369211043a0f521adc189205e3b0c00681dd0d2e014473a802b08ee135c066887710da0f5410e824723fe01647ce41dd9cea00ac23b8f6903ba3f7c11a8629063b2254181d0ef10de030c002807883bb3da473a802b08ee00a431c81dd206e127c81e823d23a222548778e591dd6279c822877125e107767b4867d1cea00ac26b830b019a411443b889320fa087411e86890f2a0c720c4c00d060611dc0c4835b1d863f7c43c904303ba12ac81e86750a4e00a431c88dd1f7a02941d58eeb023e1494822938b114e23041209388875719d4052936709a2185401b8e0b1c1e396443b8873113a438c87d8dc1088a09b49c592b31f3a49e437a904511fe0b5c47983ab20492376021870e83bb3b0c81b84d5006e0774066864b0cea21cc81e90fb06a223269a48fbc90f311dc43c435b83120c0c1ad904311471a443e8c29b27cd0d6e181800d08ee3b0c137835b206e12ac81e91fd11a6249c33d80290c724d9c90180a3208a279c775435ba3fa)) (q (ReplayFast.packedGroup 6 0x41143c48145043a4cc20a2c09f08ee4cec817891f0a7204b2098c77b046604b69c892ae824b4abc44783b521f64e6c8568f9d1dd609448ba41179ed23f7c01f86390256045c49d8fbd024a41143c68734822f18e40958117207a08dc293870b01820a547de8125208a1e3497085691dd611dc25080a7205e4abca33891f111e184c93c90fb120209b446f86f709bd049608b903d0cee08dc092847709424e24817891911224aba092c117207a1de411b85612a6e1424817909529be4aba08bc79d2aa901ee03d829f022e01244d589b10d220874123903d2a92411408c90370eee04b48228f9d009253540768fbd015e1bcca158eea82330a7c09887a3294e03b208bc07b053e39d47b4802f023240dc0a2903d047a122433b8125022e3bac02b807910d621c446788fd02ae40bc3479549208a1a748294157891227b484686cb0d9e1a743eb9045208e1a34aa44125828a40f411e8119206e39d403d829f1c1a384409284b300961a3c499914f0df61cda092c489024a027a0a2c9e900f5046603d87a31f1d01ee95b807a81b700c433a80cf9e7a4b8c9c4407b9fbe39d47068e111ed200bc11a807b01b6033c06f8119206e056c81e8783091219dc93b8f9d03ce055c259842d08be1a3c48789330b7611ac2368e5f214e509ca859091028a1f0c336415780f639d47b480db01be04642cd815682b701ec06d80df02323da47ef8e7503121a1481b815b0e66487c37e9045247e1dec254418980f6036c06f81191ed239d4aa38157a05e40dc2c58fdf046a495c02b8558823339d47ef8f69046a00bc08c8eeb02ae40f433b81890d1e494423b855d1e7a487c446887083133da473a80571fbe08d481792bd24ad055e7b48fdf0d0a1e748e58733243e40bc37f90450d063ef49d893ee80f739d47ef8f69046a00bc7068e1100f640dc0ab903d0f06122433b92771f3a079c0c484b3085a012c22f868f121e1894235846908da429c848866d0e6e035472f950b0f824b5a0c4d03d1cea40dc244809f15c21ed4295876315c5055e7ef8f6902ae1a140ad9343206e056c3428e0d1c2241143bd8499247e17dc305912082b711dc11a802f0ede1e2436f904515220a547de935905de00149b841579fbe40dc7b4809f2a8e162c3c4902f208a1a0c11a936524ae2aa44478005052a43ec352407b9cea3f7c7b4863900f640f40ab847723a219dc11a802f112a225c43788fd1e7a4e2477585252089055e7b486771cea3f7c11a85690f1a41142cd902f257a4e2448c889103d901ee7b48fdf239640bc34186390f3a15a423b8527046a00bc38580c126ca519c48f888f112a184c93c83b521f621bc4808f3d11be3bac26f8525097e41149c5950d03ba3ef203bc00d005201dc03d922320863da40ab815b0c723da40c49037043a19f499d902f007a134c0c984770886234c49393ed156a41120c9d33b205e134c01f812928623ef4378809f22ea1dbc3ca8eeb0e3236fc82241898636056e11d903c82af410c094863902b640dc0c9903d0312055c54882fd1675055e0ad9037007e04a4a188fbd08ee134481786f1049a055c0498f9d122e246434f83b511220d6c485874700020e041034189a07a40dc821803f025250c47de86f12aae027c18687ad22ea0b040c48eea8327096499d8b3b205e1dbc268847703f5056e01f812928623ef433e86f1063640f40ad8477094240bc22081ed208a225c47e819282b70c6c81e803f025250c47de815b0f32411434e835b22ea02647758065116e3e721adc03f025250c47de824d061a3e7407688b710590c6e3d484ab02b501ee006807700523f7c03d831b1d42090481e431b9fbe410c31c831b206e1e041ad80df279e40f43db8573012243642008c648ae7440c81784d31c9d0d6e8218fdf0c720c6c81b8781007e53547de86f106b611dc2b9903d0f6e19c418b8b3b04923e722b9d03720864cec12b902f09a62a621adc639063640dc04f87b70ae6095c54c431b9fbe00fc821812b26b640bc33d94d51f7a0c6c23b84ab06b640f4775877f271e4dac45390fb1f3a2304456938905da411416b9346863704ac82185690ac214244318eeb29b61dbc12b84cf0f26019418d407b9fbe3da4119807a899f00fc09593c280f701dc006812720863f7c7b48077001a00a403d8477099e40dc3c084d1205e4cec3db8ab120863da47ef807b08ee40dc268902f26761edc81e87810556187c77592d909323e7416690b28c3f3f7c81b84d1205e4cec81e878115e614ac424867d0dde1a749e6938889a3134c48f44cf88ee19f429384a1095640bc81e81ed28ce1dfc44b886111fa1b2c367864d0e2e0d2c8e9407ba0863f7c7b4807b206e1e040fd87b7013d07ee33e86bb267640bc0f684d3112e247c96088610a5e172c30993ed0e3e027c57790450ebe2bd44738af880f7410c7b4803f0c7215a42b0850929b61dbc99d8793205e41140f686ef111e24349808f9d00ca4c6203bc00d00ee012403d829903f60c0e10e90da83f704b482189b1207a0a64024943101da3ef405786f11dd62a441238189a2263e7203dc00d00ee012473a80291fbe01ec10e824303f640f203dcfdf1cea410c31c807b207a1dfc18190370f6e0624259885f0bb2451424c80df095332342958c928933200c5794303a08640f43388fdf0efe0c0c23b835b1dd6) (q (ReplayFast.packedGroup 6 0x34266805d1d86063c0c89045032606967ce822b0d3e02d47de82d325b23baa0c9c04300ca092404c85570d8e0b341574191a0860034004805f03120174761818f1fbe40f43bf84cd0dde1a749018921124e21841da90fb121a43bc45a81911f3a08ac6e0939b18e21d241768eeb1f7a0fac0d24191808600342668249028a3bac05180c8831f002443c826880bb410c81e84cd09de017409584f30ce23f7c3bf84cd031e3e74115869f016a3ef414682d10159063e02181e51c1a384403282491b860b643598099012a05942a8853d0936253416b8047215e40940c881951b024954056405da05e410c81e8fdf1c16383c822818f1f3a08ac0ef869d0dde10ac338877f23ce480c24184791242249443083b5121a193c46088b518e208143a487ef10161b2417683eb00ba2574380418f8256010c8218fdf00ca092404c84770482479a0c4c05f02b73a84004414580c222ea014c4ab005104b601a9097267d02d637880aba53a4efa02fd0431fbe017c81b87811ed219f400684cd01563b0c01a80cd061621dc43d9045112621845428719043e1bc405a8f9c8157410c7ef805f206e1e040068f690cfa13340558f9d043e04b482281311dd60b4c7de86f10e32248449290fb11264344001890a82631e049a982ef03fa4d3a096c21f0cfa4fb44908925076a224c9be8001121502ae8218fdf00be40dc3c08f690cfa003426680ab02330b641668eeb1f7a1bc4869938e8157410c7ef805f206e1e043d98073801a03ac096405fa0863f7c7b4800d099a017c76182b300e63e74055903d0efe08dc9b086ef0de2411405ac2cd1f7901ce01a8fdf0cfa0034266821f1216223c44a889721f643bc430939500e502ae0048f691fbe09441198a9080e73964a03807280bf410c7ef8f690cfa002400684cd09de40bc01e805f207a1dfc11b890b2582225c2bc886111fa4d3c38f86c90fa6420a02fcf69007a410c7ef867d1c16383c35d80a91f3a087c485891f2582223c44b85c5076a43ec4309407208a02d47de90d100be001405540b58a4e01c47058e0f05a63bac02d937f00be0804351849111ae23bc1b382d1204902a60328251099d002605a80a91cea3f7c00684cd001240dc08c8ec30056033443b8873113a21b487d8131028a40f4121848923fe09bc21a4145801a02a405a8fdf1cea002408c8ec3005613340668877113a21cc87d8131028a3ef49a4864d02b63e7402c82290409056e3c486a70df21a440f282d9049638d40abd0a105ae45c20a2c0b5001a02a47ef8e7500120464761802b099a033443b889d10e643ec098878910cd04c67618e751fbe4114a868f9d0eb6411481b828f05963bac09d93410a162ab208cce75001240dc00684cd09f20a944d5902f0902046425980e115510466018821d04963e7402c807910d221ac1da88cf088619241024009801a133427684f5205e3b0c01880cd10ee21cc877889d21c621b487d88b3230a40f40048f9d00b208a4a86904502623ef49a4864d0409002627a8ec309da40bc26686ad04963e3423b84430c964d240048fbc816b02a473a8fdf208602d4761802b001a1334066887b10c221cc43b889d10da43bc45990fb272a3ef42668119208a04c601582d31dd6015c1668f9d0452080403a838505d50466a03950d240619ec33c8f9d207a40bc823824b00a24ba205ad0431fbe003408c90370f0202d409687b7221202a2096c0e11561046682180a91cea3f7c00684cd09de40bc33d80b5221240f43bf8243257a275c8c240ad9fbe4d1c2138aa681571bc433d888f112a225c1da90fb11a6218410090d10c86111c38e836506c602ac056861b101217c2076c24b257102a673a8fdf001a13347b4802f046a02a40768ec30fe240bc06684ed10ee21cc87790371126227487d88b326ca19243258fab208a232416982cd1dd64dfc7ce40ed9fbe3da411a84cd09ea13e481b902f0902247a054ce751fbe3da411a802f001a1334821890b112a43bc05480cd1d8502a67ef90431ed239d4017823512162244457831d001a13347ef90431ed219f473a802f046a242c44b8861280e411444888af112a234c447887d21f60ed47058e0f0a4e13bc8178443090a11ec05a80ed1dd6015c9c78fbd059a3e74168937f04020bac81286a306ce0fa42d180f501f62394054850c81db3da47ef8e75046a2a4416c825a816b03ac006407b813201941178f9c80ef127c88140298f260c4a006c029001a01dc03d80b501da3da412989aa81db02d414f807b007e04a4076812d207a02bca188fbd023204c43c78f8e826319dc81b8eeb208a1ddc28586f3212a24b4460823b0d3a39143658f9d08ee093478e412d8f3e529a08cc0b500f600fc08c40b5a56e01ec09380b4822f3f7c9bd8fbc816b01ec08b9037007e04b407680af016a555c555852b0a722ab49098ab0825b01ec08b90371ed23f7c01f8639052a03547de8131207a1e0c11b8677028a1be40ab8477025a40bc216845f0d1e056c7ce81890e5d056e11b815a8313079c03286b3214e009ca2894272a161f0c793941b031e00e40ed841903c5056e33b869f2132245c48c83b511220814000907c825b04b47ef4157846e1e0ca9b812d205d051681e86771fbe08dc81b90450f6a027c23b9389122e246487d88912716000c83e4131852a3ef499d902f0262) (ReplayFast.packedGroup 6 0x19dc26684f509f240dc817803d110d01767b4805f001a1334065903d0cee01747de80a11f3a089408b8ec3025225449ae4117899a13d427c8125206d028602f81171cea0284004824d04762a4208bc00d099a474444a90ef11a604a48c2811680bb3da4065903d0cee017c8228009001a0ae4775805d1f3a08949c2889b112207b49ae8117a05e13e476140cb9ed2028402f8009001a032c7de811727ba017c34280090f3e411400684cd057e54f47758477215a229c45490e321de04a476184f9205e00f43418442822f3ef48228a9104b2093c73a8f9d238e4e64761889b09f222440f6902e8197002402f879f1ed2028437f91668143017c8228009001a133414f82891d863ef40a486f3293a04a202fd04520861bbc004800d099a017c81e869d0ee2480c490892521f624348718117019639d41298043025a3ef4856938b0e963bac0508509292d04b6129955f05061a5434b9047205e2174a878f268197045c822800d099a480c49390ef124a438c49083b5230a40bc06588cb1f39032e004800d099a091c15a90d91f7a0a6476180a50056032a08bd045001a1334901892121f60ed40048f69022e3ef48568eeb057e3e74112939a825300d486e4117801a1334901892511263da48e88e75118224841da8771001207a402e8f9d044a4264542890b270a07b423b8ec300723bac817812901663c9c030842d029e483202fd04300be54a400489b11d860034266802b02b6095414190fc80bf410c8228009001a13347b4805f1cea04b47618035022e056ea4f8fbc82af538c0654117801a0024822904300be045c73a412d84b23da433e86ef099a045c7de812d1dd642b4455886127da1c6481b876f28f504b633e806122ea133c23b84a7206e40bc9f6803d10ca110a08bcf690cfa1bbc26682b9056a3bac7ce86a1015a40dc3b993ed0a16551449040ad84b21ea4a3d405f9ed219f48228009005e02b4761805f1f3a0afc02e8eeb1f7a4f0472c40ad8cfa4114004800d022e3ef4056802f0cfa133415f824f1dd642b445388ab21c621849f689cb206e13bc817896b08861f6423b91b7208d045e33e805d015b3e7402fc2231939017615a80099fbe017c81b812d207a1e0c056811700ba002400684cd02ae3b0c0ad8fbd014a032487788b304820bba0adc69100860a3c16981f91dd609242e441579fbe1e0c26684f9135640bc10e82490cea11fc7ce869f0d96245c48c83b5119e08140008442825b056c056cf691fbe02b481e823700be40dc02e800d099a04b2056cf691fbe0034004805d022e055c7ce821f099a02b47de818f1d8600d4066887710e6224c87d907d0c964d220c7cfdf02ae3e7410f87890d4e133427c902f123e11dca5541578f121a9c34286f903ce094471a82d902ad02b608b805d1fbe003426680ad1d8600d40668877112622741698eeb059a3e7410f8466815b383470884eb09f638fc14a83b70159045e02f90371fbe41143bd805d001200342668117032240f40c98fbd0de6063c27c89ab205e0874124847f0cea0c5c7ce4193822e017446e800883230174004800d099a0d449e78fbd054a063e3798ec3269202940c788a8822f017c81b805d1fbe00342668f69022e40f411b812d825a3b0c27c812593e240ba08bcf6900be40dc7ef90450ef6049477581171eba3e7208bc05f206e3f7c7b481251dd6017434290450ef600249d781910466045a0c8c00900ca079c8228fdf1dd6017c81b850b0ef6147402e800d099a0b2481281911d86028c064887321de21f448688b301f21d341f682f0832300fc71f819508a9049602f90371fbe41143bd805d0012003426681911f3a087c0d28ec309f2064c8178fbd123e11dc09241a5806a07cc0664193852a0b3c056419180be1474822805d001200342668e0d1c220b2c7de81911d8600d4039419184a24ebc35681e70d0a00fc05791751292127425686e30b7e1c843fb83de83134e1408cc93f0189017e02e805f0d22002402181e5001a13d476184ed205e00dc7ef84cd023241143c686f9005240f433a81891f7a0294065936710ee21cc23b889d21f609b4417864d074206447ce822b1b8243fc7758359023e146490380470ace072c0ec854305b61d920c8c04303ca019412486b301320b5c2a091708313002402f8119208a00a481e805d0d22010c00684f51d8613b481780371fbe0a3c16981f91dd6092472c8db11f39046602e805f0d220024021800d09ea3b0c276902f006e13c42718fdf099a383470880731f7a1bfc1a8828f207a07e43bc821d015a0edc14080a126ad01ce05285850195017e02e800d09ea3b0c276902f006e3f7c2668f690d06017c43b889321c6321c290405f80be411402e800d09ea3b0c276902f006e133472c80cb1dd6029408c405f80ba003427a8f691d8613b481780371fbe133402f903d046e4cfc34e888f112a0ed48778e5901963bac00280a51f7a08140ee405f80ba003427a8f691d8613b4817803700123f7c26684ab0a42223c44a83b521de39640658eeb000a02947de82cb1f3a087c9be405d9fbe00342669043031240f43bf867100ba40dc02f8ec30322411403981a4832319c4901830b124e000c0c7d0ef019104661698fbc80e70464821405fa08601740c487b71fbe40f43bf807280bb410c0c4903d0ce23f7c3bf805f0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d122fdc30f281517c642692548bab2d5c9438bb08143195c050446588ca03da2e4c7711fd913762d587f509b909e613c8e828b8b15c48d345a3a20653c21cdc20f059a50021c4c39b0711063e112818e832708740c94427808a54fa1a2c835084d06961a281a48b3700ac72c405f8486017a0b7c16f2a310c1e18393228a93119c42b412584920492089c1130a911656335928c8b17445c4d04585846249da1fec3fd287515ce33392488ab3477c42f402d846200b22a1c10f008e48b229ec81724b91496a6e8caa8a4314d4567450d88ce34dc1ce8d8489f747948cd44f397fa0c046a144eb929647744a944df964624bc59344d1821e2c021d6c3ad0b2a0cdc24c44c98c2e450a24cc6170991115622a8499008d132658292f6895b104c4ba44a982a62d8a24ecacb02a62afa24cc76b295d0c7618e8ada89073ac42418ffa8923187441284da890b39fc71b84d91d19120e26c8fe688f7074453781d708f30e3c56d446783a207540eb83b7876e106222ac4110ec9111e9228b9c87d32f341f444418346449a21ac275099110ae9e282e280cf018c03390b6879320141e4441988322982213c7b9210d10661cb8ada88172ee49ce8c4688032034a9643e987d24ee465843e992e20fa21f8ce9b067e3ad21f5c33f20210fa61f88bce877b103c55e43b7871e0eae1c88a6e86cf0e3c1b2c39117510d8e32d865d10310d6e89a897c86a3102c463432f8baa26b218ec38f14dd0c2e26b830a863314e456842c388ee1b9a0ecc1d905850c4e5758a3d15e90c0e456890d0e99082610485350a56341a178c0e101be1cd20c4c76b008e07a40c442c582860c9a161d0311cda121c81342c19d523afc71989db1d750af631390f882ff1a140bf42a580220c9a14fc6272379082668485291a3d05fe8c0820882af16cc0bf40bd82ae02f47c34289895646aa140c24b0956010ca2142718e36192c38f42698dde53ea127c5bd2a7108f622490ca8413509441f4207858640820fec06312b1055e05e81571e9907ee02c91fe83f317e43dd41f38bf2483a0f1c5fb2469077e2b38b6f0ad10286333843122be02820eed551260e088472341d983b240a42448e6a83b311fc2408e6e839706947ab83351df50696199834b1e2d064e4bc92a107262dd20c7c69f0cee1b24977935c83130b443b24167814608220adc69f0d91055e1118e5a829333c45f841378c6e2f52096c167038102c60d480b1001904a61de87c9065d049602193da823325241bc40cd814604b2064c0c90006033208bc5b10019036e0df81da819738246fd857b1b69031687d939a817b468c11a821f1ca102862178d6080f711dc22d405f890e036a02ec4770902551c815400d8352066c30740098012017403d805f11460a6c73a91ef207a0034118862c801b002402e807b00be0a6c8f7903d114639d400684cd01423b0c0a4802b05823e7402c80bd09da40dc24480c5296a01e205ec00d099a002402e807b00be0a6c4518e7523de40f4160818f1f3902864518e75099a13e44d889ab205e40f412380bd0cea00c48c28f9d119a234c46a80590d3e4e3202fc05d001201ec7b4805f043a0b047ce8225266240f202fcf6900f60174004800d099a017c73a815b1f7a02847618035025221dc449907d03da19dc817903d04b2129c71a40a185823e747b4829f058e3bac4de903d0d3e02848df90ce80bf3da4004807b001a133402f8f9d022e40dc0ad8fbd02323b0c094887710e6227449580cb1dd5046602c802f099a13e4817868309024d3208bcf6900f6003426684ed09ea40bc761868302b63ef4094895126c901ee02e8009001a13348218117207a19c40ab8ec30232049410e81891cea01ec81b85010efa1a5caaf947d07563ef203dc05d0012062473a81190086049410e800d2086045c81e81571d86133409b82c705763bac7de80a321a222a487790dd006e09a403d4125801201748218117024a40f20c8c6f1116d062608b903d00be3e74006800900ba410c0ab8ec3005613340c48eeb0146031443b889d1195062600482c700b9046608b903d00ba00247b48119044a18b208cc00d001201748218117207a055c08c8ec282af055c7b4804905320c0c0ab8f6905763ef437884cd031239d41608f9d0d3e0a6412990d9205e4f5482382c11f3a0aec7de9541058a3bac05390cf1136443c467827110ba0e848858b391e4d06260ab8f69053213341608f9d0322062481b4191899a13bc0c7c9db205d06268fd8919119e461418c415785823e74112812585823e7434f82bb1f7a1bc445b873c822f410c02e8009001a1e54353805f1f3a045c761818922fe0494004805d05763ef4052800d099a00ac0ab4189801a002402e805f1f3a045c7619043099a3da40ad94a11f79056e00482bb00b9049673a8029094e140208cc4cd150a225487781291e49045e82189b1156a26c47b482bb1f7a1a9c3ca82c71dd624ac447862903da39d48178259094e4e4a065c059058640941ae820080bf0174160800880bb002400684cd208a017c02e88a31cea032c81e81171f3a08c40928ec3029200ac08c9398825b00ac0c441258d3a39d426684f509f240dc81792bd0eee19d44a19184822f032c81e800900be0174451829b001a133412389ab21b23b0c81792bd02920af2065c00900be017414d91ee8143) (ReplayFast.packedGroup 6 0x1d8c28e8527086a24048a088df0862505427d843d103a17ac40384db0802288a2bfca270602271a21ec2fb020617c402387630862505405086670cae1f6c21e88510803100451b85ef143d10f6216905d09b21c5476942fb82060bec5238301139e070c1ce89b485f717c442b86570612199439780a10cce1f6c023843105f6500c7ff90790efe1c4c83a898123ea521a17dc43d01420c2417d443d8be2215c32b83090cca1cbc05086670fb627942f442fb8cae199439786670fb60bdc17d948912e6262c4c088f10d861c4c3e9906e8143040c21e8a49149a13ec02384310cd6263c05091f50bca295221ec309145228e408180470862505451094030bdd100608184fb0b9a1474293863d12024504a468387080217bc4fb94cf13dd10064fa94cf13d50c2620086650cae0c24398870b020617c4023842d002a10c48b5862701d616249188527280610f451b8a4d1426268c4a994c0887b199c32b87db0cbe1b842f8885720ea040c27d85cd0c7a240436891410bf6282c5248a33143a52ec2bf843d13f117ee360897e89f7184c30b8a38861313ec1f94103946229144c28a43008e10c418485d5144a040c8b7923d1436186451f45f180420fca2f4d40320f117965109403128917563a08a428b930bec1f944fb81d613ea2c4c047085a10c431380eb257514fe16982ae89f7189c77b44a9926e076a24ed42107e50abe15783f2886b1c743204401808e14fc3b1851c85630ac41f943ff8c2e45621f9c3ff07e6100453b43f387e60c04559840183a62a9c21a83ff080110d61f98301086a07345a6443583a60e3c553440187222f22187c151061d0ffe0e281c7154e0e44559435b86b6466a1f9c46707e62aba1fec183117d0fce1c88c9684ff0fcc20091f682bb118c29785cb02ba09fc4af43f585ce0fd41fb415b845e056a1fdd21d1ffa41cc3c1906886f308541bc43f987f23fa47f987731fe90fe61fc877d0eee3fe21fcc5c91fd50fde830877b0f0241b21fac7790f0641921eecbef07b30c0468b43d78986140a1ccc55725f505de2e7861702ee0d1c1a784c886632e9c1c08cc4804b0044012814102310c3e08293aa8043074c0104309885a45ac02342f98a8e4ff204fc09f15ce0e6458441a5834a0d1c1988ef8828f17941fa402183ae051c0e38021151506065ae8169253e0604084843501ca52c20c0d29f2a3901fea758e96804300840a38b0a8043051c58b82f90042051c58c861724da2b2c10c8af500fe0fdc40392f312021b441ee920b173623c4385871316220c3c13992dd03020aac0d08ca523310be60108617028e0fe417c81cf27fd0be6187807f038e0f741fb818d2522073ca7592ad04e617e440a82f9041650bc931879103e249aa17cd2dd063e09cc59f83d70cb64c3410980e501aa068491489fc80430ff40a3861725e624048a086d102e601fc1ff94eb07ba17ec3fd898b1622482c478862507262a8c184910d00422b2c1e891f315ea0fec07583d8804318941ff94eb00420be4a1380e523190ff60a381cf14dd051e0a38b0d0602051c0e38a8c85f30ffc1ee926510260c7c30f4147838e051c17c871a828f0c040a343fb87fe1fec88690bf04160ff4a76865d0f8616b485e91f922d90f662c4948b0ae21fec31a86270b121124893947103321314910860f101e39f217cc2f9039e2d1217cc2f9072e0c040e781c729b10be617c83d907f1051e1cb814687f301fc1ee85f085f30c04a1081c70dcd01fe0eb807e828f073c0e38a5680ff071c1fd81cf093a051c17c8cc11b0a30a40a9807e85f3073c24e814709520fec2e786c729c2185c47f84fb219a332c61b8b471a05051e0e7849d266e0fec0e7849d028e1b1c53782f907022f5a17cc5cf29c2063431283dd04321934665880717361c2c17c83f9255a09cc40a921705565104883427b81d609ec48244a989522eba1fdc49d0baa33046c28c2928420fea2eac49d162e127455f81cf093a50842548acb1f162a2a254cb5709522cb224ec1c70df60e0c1808a7884f71cac0f141478d4a071c0e79131028e4cdc0e79131038e1a9499a81478c861fac31f89010da217540a3849d04f517563f5863f12021b4439085d50bd11c866128c0f165a052c61145d58c7e240436885d5241635f49438cba828f171c10c8147184a45f461146a5a842071c0e786fb0c8612746808cc90d4a30d2321c301072e190a363c5e918690c966bb93791ae909ee68086c71991065e0438998832b065c25c8195004e0f0c192827a87f7054c67a43d784e650bc16e87910ec6274c9b4888880430f5c1fd881300411c7e3df85be8e3b1854309850e8e3725b4543470f8c2a4bb2380ccc307022e9237ec8e9197101fe03f8ca1071633d203fcb61174e01fc5a946fb97062c2a37bcb6306022c7a37ac381196d1b9e96a8a7a8d8f30d48eb8d908d4b060c1f788848677525419d46a39f8240322d1c04f0b451a56351869525ce54c2351c6951c9a087c72b46959cc64b9c7aa427989da2cda0cbc197003a09e22cec59d1781196e32d918c8cf303ac482865b9af6013415440218042005c007801d0c3d19361e08b188bd317a45d74643963a2cb2316c32b035d187ea84913882ef173c0ae817725e5028602381050141127624e8a8a89f718fc47f84fb142e421465144fb97ce13ec5eb461b8032)) (q (ReplayFast.packedGroup 6 0x296c31143f98b9e2f6a1fbc7cd281a30921fac3f907ea1dfc1fb474f8d7215fa3a6c675090e16123a5c275017d1d062f587ae8e7b1cf40e28b2a8e7b52fc352830117511ce684487d923251cde3ec81cf8d82073c5cc87370386308239bc3011af1073e1b281cf0e6e34f41c88d8a8e6f070c0e78737281a1f341f98391229230ba39bc3d307e50d962f8836516e50fcea1e8d3a802b00541f9444b88960fca1ccc39907e5168e2d183f28c5f18bc1f94195832a0fca39ad2dd07e509ee13d83f28cb7196c1f940d981b20fca33cc67907e509e613c83f2889f113c1f946598cb20fca399cc0b07e5188e31183f28e633d9c1f9472da8b20fca395c9af07e51ca64c883f28b8f171c1f94725a31a0fca391cb8507e5162e2c583f281a303441f94721a54e0fca38ad16507e51bee48283f28dcf3c841f946e58e4a0fca151c2a307e50a6e14d83f283df07bc1f9429d853a0fca14bc29707e50a9e15383f285430a841f9428d851a0fca148c29107e50a6614c83f2852b0a541f940eb81d60fca072c0e507e50a4e14983f2851f0a3c1f9428b85160fca141c28307e50a1e14383f284ef09dc1f94285850a0fca13ac27507e5035606a83f28dc31c8c1f9431186220fca186c30d07e50bf617e83f28dbb1cac1f942b385660fca156c2ad07e51b1e39683f283e307c41f946c38e520fca154c2a907e5037606e83f281c7038c1f946c18d821a940ea8ad9162207441ce8a6c8d83075c352cb0903a634cc1c88d7e8cdb074442b466b8b3a2f0c38e8c7924da3122334c30114e9199e35692328ccb38dc7648eab13b63b32062c3b5018909fe0c1827e86b71c142bf418187022e5c1ad8b60802b00540c0444b802a112a03fc01500fd065600a81948213005408440d9802a03621cdc015073505fe00a817e853f005414f4119802a046209bc015026d04b600a812c898f0054263465f802a507a32cc01526e9195e00a92048c9b00543b24643802a27ca311c01528a1187e00a950a8c3300548bc45fb802a278a1efc01507bd17be00a8a5c8bd70054a1245e9802a509a068c01501a1179600a89488bab005436e414f802a053a2e1c0152301165e00a91728b2b005487a4589802a429a25cc015097115fe00a866c804f0054013454b802a06d43ef85871a55147660f8c7d1ae913ee70b89a719911186233885284e709cc1f9443b88ee1b92218cb3d1a12347c2988d32885f214c872440d92f24a8462a440988762b5a200cdcb069a38c21edcf7b069a41aa192c46706490f266f488d11b650d460d185ec86770674307430986120d3c19a901685f70bec79c43099e6e0cdc78d42fb866a4062155c1bd0bd906d615585f1141e17c415581b5072e267a0dac1c30be20aac4e1830103690aae17d840905560f2c0da833b06120d441f083c923160e3c4db81c313a10f264ec8187038626fc2e783c90faa293a1e4c1e903d6126426483c913fd0d4618481b508120aac0f281eb071e0d441ed85c3080228ea1edc3db198d10061848669134a26fa1a8c617079619a40f281e703d6165c173838d0ade1f348e0914704ba2772184c1b5081219a4184880925aa250421889a514690c2619d8309138206341a8430983d207ac2068308867707ac0f281b5081210bc180833b13f50f6e3e6856e8677006c15542fb83460aae33481e50cb207ac19d82ab071e26ec0aa87e3035d0aae15581b507b60bec0e181b505561004218d2d5071e26da200c99b072e27ea1edc1e503d610bc18442fb87b62702155c401036a0beca8f85f92a120f840f481e508620fcc4c6846106220aaa218c3d308610beea8f880505f6294c4a0838f067628ec0aa89be89d75034478443189d6185c23788c50e160b9c06f4401880210c40da8977038a27ec18089c0886317c40da8639031a0d444298430887b006c1df44318cd2079432c81eb071e0e445e590e50fc6161c99989b688130e44525435183d207ac1a8440188020e3c20481c512cd10260e18401836a07940f58401081210be1e783ff0f9a491c216c1a30add10260da8301149510060da89d507b74b544e84309872227ea17dc8132a3d0bde17b83f285f323ec41342ab8346068408141b588ce17c40da8a068397214496141a5834a072a0dac3911481040ea3783f281bf0aac1f940a19f7e0fca023c0df07e5008600a81e92525006e1ed83f2802b00542ca801b014210b49998caf0042076a00dcc83002b06d401082fb008e199432f86570e5e005400d86e105f2280450a8a03141614dc360871320be040c83842f9802a06d417d80a1085a4ccc65781c50baa0c041ce89928207152c42b401b81420be40234015814210b499980a1195e06d401080a110ae4fdc050842d002a197c32b801b0bb2025c04f86e10ad2418c82a81031d1106d601080a1008e10b49478caf22d6076c08780a10c4610b4023916b00424a3c65781db1e76061c9fb85ad0c6610bc0e0883d081206d2010c3090042028465781c70baa4fcc4c2430985f602842169333038e0c24180899286130e5c17dc2fb1426074c4c542fb814210b4999838f1371040e243897e8143119c02384310be2040c18480a1142a284c5028a030fa617bc50094150be2028450a8a13140a1f4c1848a030cce195c3ed86650e5e215c8ad8a0a8143500c081830901420bec2ca857f008e) (ReplayFast.packedGroup 6 0x1c438583cb15060c1e00d8b010c5620243a98953120e1b640e18a668413119c038801503770e44585415f80e20054233815f02920a4c14e85f10f1e2b9c2948afb021e0b8c0e1840f02ef29ac1c08aba82bf1c9c29a8a7f03860e3c531401580e2119c2f881bb002a148456b4015837617c4233814900e205dc361870b15ae17c423381770a4e14ac30a8add15a642cc91f80ef097617c48cf8a7d036a0f2c00d8ac110121d4c4a590cd1666057c2b58ab711e2131c00a41bb8be2119c0a4807102ee1b745684177837205dc20441b995ae14e456c417782ee06e4a9983191a2906e63b58ad882ef1a9468995330ed501c60a484670be201c40bb81b91a261b74a5184310be2119c69b81b5003627140e68cd51a5223a45b8417782ee06e6393807108ce07140e6838f165105de03881490a4e0a4c153829d08ce17c40bb82091a12041429b813b0d4a041417085230d6e06e43da8251037505de03881490a4e119c2f881770d4a14b44ca8d1e82ef01c40a4852705260a742f881770f6a06e623388511a6a0c1c63e8bf482ef119c36f94cd1a6901c60a485f1038a06e403885350a7214ac29381770e4e30144ca8c1882ef14d429c8527289626546854071837214d4295829d0a4e071400d82a70be20cbc1c983011a460414497813b199a343c0e68071101205dc5b4439397e224bc5f6432f838a1c9c1c781cd09bd06e60e2801b0e160f2c0dc86dd065e30445ef88090ea6254c48386d9039a2c92197c1b90dba17c439383d88373071400d870b079617c40dc81cd0e7a173c19787271a7a32f466b432f87962f9465e8c30837306d414e8527038a006c0a482930e1617c429d8533037204143d6832f0e4e17ec6688d25138a073468e88e916d90cbe29981b5038a006c2f8865f183618ac4e281cd182a23a459341b9838a0f2c17181cd07c206e41978727071e2c9a197ccd11a4a2db42e78cbc83734d048598b7b17fe337ca7c8d4c8303170c274414988aa05242f881810372006c1c9832e88c329fc29d8a88872717c40a48763036a1da432c86270aea115423082a3033a2d3c3e487c117950cbe3b1873b26860cbc68a8319038a0f72197c70b0e4e0cbc608851518250cbe346868f08ce07140e1809f263624dc4ce86f514124fa42874181837217c40a4876308ce06043cf8d13038a070c3a38937070a32d20c0c5f10a4e052423384550796006c3b4873b0e1606d432c81811a6e34e4a56832f17ea33e4418895b2282207c3ea8d34865f071456b41818aea189c26084670e4e0cbc0e2810f030e070c28f8b4f126e16a43e08701034616343ed818115750cbe393873b0e16119c1e58c2b17c630b494183e71062256c8a0881f0faa30a20dcc1490ec6115423381b90d4a14dc26687630df21ceca69934307261874346868f0e16119c1e585f100361f5c9418d0915ae208c6af899d038a254c5b88d350a3a23b4197439388ce17c43eb8d36837305243b184550e761c2c1e585f10a72185400d81b91a7a2c4c39381c5186106e6a0787531296254c8a989070fa6073431f85cf0e79052622a873b0e160f2c2f887d1003606e41c987e70a5634945698d27295a2ecc0e2894b02924dca3f3c3930796333c68d8d19101a2b443a981c512962fbc8a98ceb10610e4e39383930a5612f48a585158796201c3a9894b22a620c49e583e7038a2b0a25ecaf7038a30421c9c3cb0726356c6ae8ce50c2e12f21c9c727079618541c985150c5612f640384bc8c572f840e28ac48a2b2c0c0e28c1c87272c040e28c1a8373006c22a87d10e761c2c23383cb0be20e4c0dc8d1f1ae233b46b9861d250612f61f389568727119c3cf81c515e106e6233845500361cec29382a7053a17c425e87d7041234dc69c8cd515ae52b430e81c517ea060c67c839301de06e431585148727119c09d81cd01222dc41c987b88faf006c38584670e4e1f6c3f387d70f26071461547db88ce30b40e28b0e8faf1c9c23383cb1766252c8a9883107ce2b1c0e28be28fa72b64564933d16291f4622a86f90dba1db423385f110a60a8c8f183508f77119c3b587270f1e14cc54144558be21d842a484548f73119c5e0872718a51e8e00d84670be21e3c0e188f114d61e4c4748ac68ed72b5c2998ad28cbf30243b545fb88ce17ec32f876b8f3e14b43d1465fa89614cc68845fb8d4a512c68a44558546115432a868d179617b40a0801b065911563b0876b036a119c2f884550bf6197c3dc87bb0fa2335c86b8d3c8fa3119c52c85331a4a33440a98ca68f772fd45f8853317ed1ee62f8876b0ec206d432f87ad0c9a0b6c22a82a7053a119c39387b90f760dfc5e947bb8a4e14cc5418bd10276023c1c28b268f73149c55e838515124bf41b247ad88ce10c439387ad0d4a30142978c188f5b119c3d687a30a62300a3d6c53b0a6630023d1c467182e1c9c68f479f88ce30343938d128f1f119c543872715ad1d961bf839117ad1c9e393838f0f3d1c9e3b287270f1d1e7e3b2888b0f1d1d963c7876503060f941e588090c2e44f23ccc79b08c11e3e1c8878e8f2b0e3c5d2479388ce2c323c7c4670f1e0e3c5d1478f88ce0734585476580361d923bbc1551c411d963b281cd0eee0c04565477788ce1d940e68ac68ecb006c3b28467071e2d823b2c301071e2d8a3afc46703b51d6e17e81b50526))) (q (q (ReplayFast.packedGroup 6 0x145c38141938326103211cc23929710cee449890a866310b40d7432f80b637aa193c133024e0ab218cc3190ef61e0483b4319a0ce1dd4834430784563d020c7cf71031e413204dc47701350bfe2cb8846854f223c9ae42a39f9e403c759935f1f65063e7d0818f1d8d0a761198e6085274b545fd426588ce1c9c52882651a6a31f43cf42658602172c66c8dcf1a81067e1808ada82ff1e243cd817e82974e8483e41499eaa3c541ab8ffe821f1efc73e4015806e0bfa003c1a3000e1b742f88549002901fe0da85c3101e20ec03f8328817f13c485a407192a2032200ac007002a138c27886c7054601c40a58dbd0b421f743e0833a80e30a8c03887c30bd901c600386c705461f742f64015800e1b1c00a82a31ef63ccc1ab833f20d6438480a4007821e052436190e1021e052400a82a3017e1e843c581810282001c196907f07621d6a003c00705260a740a480bf0f160a8c00a87a10302043c2f893d1003601c20c0c1811dfe0d3c7bc418186960d347984071a77606d40a0804100e2009a05fc007021e052400a829305460a740da85ed08020f6c0a080410f1a4eec013801b28e601c63e4857522c2067c05d82e306d20b82003c10f0292005415180070f3a1e6c1ed86c321c1001e0a4801505460a7423385f104ca0cbc3d0800710a205243c587a1021e1b0c3708071002a0a4c15182a7053a06d42f8882903020c6487080bf046a0c1c19394dd08221f243ad43278c4a0c9c8b080111a9d0cbe08781490d8643841518350821f0524151810f0f420c960d190e482bf0fa4794410f802a0a740d1810f02be3f4419f8f1082bf043c153801503460fc40878015034605240af876f052600d41928895112243bc45782ef018608dc0528fc4864b0a741e5933f07d61b9a087c2a3002a068c0a4810f02be006c2d086e10ede0a4c153829d08ce3d6c7518f491b8e3d447ba8eff00660c943da876128ba06740d5851b1db2396496c88731e8643ec16b92b307523daa192c5f10f160c64414885082bf0054151879b1ef61e6c00a81a302bd043e1518015021d0c667518f491ea23dd47bb80a51149043e0d1810e84132fec1048b208293052415185f10a92515c5e543078f720c1c3938c5718a248ac6234307978a2efc9158bb685f3048c0ed420997ba23a45f941b78ff60df20a5c2f91ebe052c80d417787d2105c8288f71068240320a4c01b054617c42a48b4928e6515c2f6410f821e3de47ad83431dfd043e0bb9013067e3cc2038c637002a0a8c2338071021e2d240ce8209038a068c2b48149214615ba0afcf33067e4052087c071002a0a8c0d193450f424392038c63705260a8c14e85f100e2006c0de832722c20ca40c381c3038a06ac00c80110cba198c5a487c925ae1d8c08780e923d60b8404b821b04ca1e642f640718036103c0b6896500e218dc00a870b036a119c1e58ddf030e070c0e281ab03464c14848893701de041c265860f0f920cb440c857f0c460044a76868f0d0a2df42b293eb086a12cc00388ff14d2238c39c8af709a247b4576414b86ae3c7a05fcf51069a3fba038c1c3017e057c00d81870202119c08781070c6e1c2c0388ddf03564244265860f100a2bc43c98a6b029623c20bbc34106ae3c62038c07102be0404233810f0ac20054151820882bf061c8dd8176817f01c400a829305460a7400d81c3017e057c2078177838a119c0bb415f8c4a061c31b82e30382068c2d6816d058a4f5c3c69344817f15c431b81870c4a42440da80150546119c080810f0216041c2b085e909962df45ce92450b1e116c00894ff268901c60af8015054617c400d8071036e18740e18637030e05240db8b492146119c05f8de1126e15942338857064a41aa05fc637030e05245a4870b08ce0ca405f81c501d21594104c1a32689052631285d927ad01c60af8071029206de23385f1038614345d241498be205240e18344829317c4385829d0526006c30e81490202103c0e181b70ec252cc407875a836f119c94181b716e2052c69441b788ce0e3c535414b8c3a0f2c3ec92b5029505260c381c3041246ec05fc46707960cc405f846f1296454c8a88ca10dfa2d4a05fc467036d01c68cf86e1030e006c0af8293054e06d42ec929f00e2052400e80bf0cae12ec14e82930412070c00a84670e02006c23392830bb21c2c1e583070f9a124421981a322510c1e30e86250e160f2c8b1843311c2136a104c761265d057e23385f11a260e446b241498c4a061c31b81b5099604b40d18b9d082a51748b640718c6e061c31285d927ae15c4848810f0216041c26586c30c6e061c0da84470c3d00560af801500e2052429384670be22bc43c786dd0d4a4aac2338afb0a622b9c22087a2802b057c00a872700e217c410483070f762a0436e8a88860f057c00a872700e21c2c1e58307003612f456188090ea6254c48386d903862992183c209002a1c9c038870b07960c642998306863301c436e870b07962c4c00d8ac910121d4c4a989070db2070c1b2420982be005403881490a4e08240879341038624f2104c15f002a1c9c038814904121184a998a808413057c00a87270dba304400d8bdf25aa303a0afc0150e4e01c40a485270e160f2c0af82090a720c6484f8a8900362a3453d88090ea6254c48386d914ae4a8c1c68a748633082429580150e4e) (ReplayFast.packedGroup 6 0x7e4a59834486d74b4c5c5830116490b168b08141213652ca119c143058a0dac84d8512807704d401d818084231cb43af40c78e4e084201dc10500760d341a58f131daa3cdc74e8233018d00ee01d852106173a947c08f7f1ee619ec185452180760d3c74a8efd1e023c0c33f830a8a3b170c423436b86d60b1228dc8470a26554a03ac02b00e9145e12586668a1f00ac06143db8a1e1d120ebc62703ad037606e83da8a2b19a45514337866e0d3c19a8fd2866f3c4c19b8f0e8a1f0d3c19a8eb68a1b062441f41b78bca06da1bed0e312450de618c8ffb1ffa1dcc7f8431d863a0de21a9c5e506f90cf6a908c2e86730ce47b7833d1eb10ce61a98339201513ae0f281e901bd106656d84eb083114162758ada89e71e1441944eb8386074453e830115ad12d656b84b503860c0453e44b5872e071a217c467085d11e654b8535153d112e1808bfa888f042487b43dd87ba344a1c4c3890602539ca6b8d12881306bc31643c99d0a06921e3cbfb1a820c0469b431386261c6c47890890602240453e914111e90eae1808a82874f170c41f438d85720ac213fcc5518b22ee413f8c4686f3036456f434788ce214218ec0d90e4e2a3a14bc4f31a71095612a8c7b17f20fbc656425598f633620b3ce5b1d5e3f6c7ec8edf02ce3f520fec3d3079a2d920ebc0eb0a09071e1d585f114c1067e030802682b305640cf83aa8377181c0fe8588833f0f4c1c8812b22922a2a0acc1c30755036600d80d882571f343ec84ea81b3036456585f101b20e4456040d98be203641cb847881b304ac06c86170796462c9368a6f03862a2a095c5f10256070c3de831c825717c4095845514f904ae06c8727033d036623385f103762b5a065c0d901960c044c440d981b205644b440d981b204aa0acc1c312dd03660e3896e819703644b480cb02570e3c4bd40d983a2260a065c1d7130502de06581f5016e032c2b8885f0d2e15d42d785a50be203642ac825504a612dc2a8854f052e1f8c42b80091b4638a206cc12b0ae2032c42f81e502b20a8400380d91b9a098a0acc1590256032c2b8885f03ca036413180eb1b99036630185770bea128404380d90a05056609580cb00a215c442f81e50c0e15d42bb86e50baa098c04981590df504ae2f885710196217c2d785a50496092425b8551068e1a5c1bc85750ae21f8c09543798ae2032c42f85af0b4a092c12484b70a9e0d1c02881e50c0e15dc0ed8657068902de065857110be02dc15086030bea001c6e6954f0c5e0a5c2f8846706f102de05b857101961a5c2cf437990ae388c7148def0efe2c4a05bc5710196217c30185af0bea16941bc80b70be20e9c36684b7071a18bc2a7828310ae388c7148e2f1bde20043bf8d8a874f02dc2fa85710196217c30184a101d6140a1c6c3790b4a02dc2f885af0d9a12dc15784672a8600241a48e2e816f16bc2d28379019615c442f84ed096e117c05b80510aee17d41c680931bbe0564392438d83ea032a1bcc0cb093e15c442f81e50aea17d40fa86d701d6112a1a3c5af0b4a154ca4c40b78b5e1694065857110be02dc276834706f212dc0fa85f101260d121bcc5710196217c0f285750dca17540fa43478ae2032c42f80b703ca15d432c85b10b660de21a1c2c9055d02de2b880cb10be17c405b86030bea0d0caa785030c5e153c42b8009083e2b721a1c571019603ac42f40b781960d0c05b8ded0692379a05bc5710c0a181c2d785a50ab20a641418e011bea373405b83c71bb60e9c68043438e160d0c06582f703e90d0e2f885f50ae2032c42f86031bde03ac281862f0a9e215a0abc0d5004d032e0ab80cb08ee15d42bb85f5068e365c003828b016e1c941968342868f17d4065860702ae06c21a1c347071a19ec1a180a528910d0e6d08da7068636921c6cdbb1c4e0d0c6fa43479c3236dc1a18df282af15d42b885770b5e16940268159171e12d492186df0d161f842f881cd025715c433690c31c5d032e0d082990be24adc02481e50c0a180c2ba85af0b4a032c25a92430baa092c146870902ae15dc2d8812b015e009c16d910d068904ae06a8446819714342d785a51d4212bc09582a1072a02dc0f28e77256e012423b857701aa009ca2d8065291e0f5433784091bba032c1e483471b7236bc3bf838c881315c4478438d8de2181c2fa938f1156218438b8409071a08ac9b5450d83ca181c30185f501d61414003828f0dca0a6c37d804d0c0e1bec2ba85710aee16bc2d2867902b2175484741af93fa05040d74429842e1ae2122c245085113c659d8a9e821b11c4086851e845f08bc7cc44478b6616bc2bb844680df16a42d6806e89d31ea43ce82b289bf14ac8d944d1868a265c0c944cb8b921c8a263c4031aa112f630a8d2e804b007401244b9a4720aa2248c0310e990e661888398878717c4390435b83d20d6a190c4032a1212e41e1853d064215fa0f5c1eb0f8615fa237c1b5128d0c5e115831688c3532c42f9237056511561c88a8a888f01bc01344418e624404394443181d61b74280440d85fa0aca204cdd31baa206c6e8438d8c0a180c1c68dd71bf91006030802087e342cc30d90f687d703941edc1ef05650f662f2924a8763188c2bf86db0f610ea602c91252a190e4e75c83351d3d0e3670f8e1d0c1d055e2d2815686b71a9c1ad436999b233541808bdc867f)) (q (ReplayFast.packedGroup 6 0xa442f881b5079605943ea807f0b9e2d540a68181067901fe03f8b2c82cb0a2c0038291050a06740b241cf81b2075c30b815f02aa1c9c0e080e7000e0a440ce83cb0f9a1f7c31281cf0ff62104402880f248a20843bb869312a607cc48386d906ca2c7c59692eb1649073e073815501b2075c3e687df0af21c9c1e582110412073c61942098796055439380d903ae1f3410881c10be20c7410442118b9e1264264880717d5082630b8727000e0a140ce83cb163e2cc48ae83e7226e254c7f2904f0b26241c3c0863c83af05543938467086d0596104907882bf0a4c0aa40d982aa1c9c06c815f06fe2f620afc155071e055406c81c306fe2d6206cc1c1033a057c0b680d882bf05543938a8d071e073459740d9838a4c14169935501b105560af84670be205541e3415f8be205546a08467038a12d20aac2550422057c0aa81c1000e0a442f8819d0796185c0b28cd9193e17343ea81d71042254c483863b262a18f46668ccf0a4e4fea0ebc805239a52b20b2c255042218942b8815f02aa039c0038291050a17c40ce83cb04ce32b413f823d03ae345ca9188bd1c5617042e585cf1a1a2dd4a0693330eee0594249871e83af185c00382910be2067415381f303ae12ec260894f1a4616446a142a78be20a44003827f14222834404861705160a140ce83cb08661124686930b0b9624044818a5f22824684388870d10421f3c155877f0d7a1b147588f550c9e0a9a155c48d08c62b6c2a08d22847b3fc483383190efe548c83185010d4e08f213fc5270a7214cc68b91971a45099e96a815e84ab039c2f883f28423057c073828b000e0a4414285f1033a1f7c8049079041234ec69e92d519ad08267c1867d1da63ffc3bf87750f0241d483d906b05a63bd4051814b043a51ec803415f8be2119c0af8b71072e34d20c0c1f308a619320afc5f1042105562f8846702aa0e0c69a415587020d642f8820902aa0e0c5ba415583820a2c2f881b5033a070c0c0862502aa5034a1a933302be1a4c326420986b207042f8819d0af208240e187df201241441c182548413184c2bc83590be22d6c5bb87d907fa08240e286ea8383070414587df06a107060ce82d1038252bc0d186250516067426e883f101e0ca487241c18be20a14155828b0075063e1ed907320e21dd47fb414b806a052a0a6d0090e4e3092073c28b007610541fb827704ea1dbc145800705220a142f88267033a0f2c3d792db0f6e0b4c166945d105609743ef80e7029a09fc1c8818e81cf18940da8187038204b41d981a30b5a039c19f441585160d460ce835087ef0a2c0038285033a0b4401d87ae876718dc0c3861103810aae1d981a3000e067416887af0516189415583f7082d0c760e6831c87ef001c0ce87af24d210bca1a81928557067420782ab085d0f6e93f8ffb0ee21dfc7fe43b79fae4b7c7ee43578b564902006c0b30336003499494c686ab156c2aa845a868f27f40ce85ec82bf06740af43379d9e1dfc76642c5a0b21dfc82b40d981b22c6a07dc2c51ed903e607c800501f50c4e7ed90390ef240fa185c35506ae3d8a0cec42303390c26165813a858b3e7c10f8fe2854716bc2ba874e833b119c4288549033a1342138c5f70c4e4b920cec1c3033a07343c7419d84220734151827108ce214403f8467079606743938a8a854707343938a790e4e0e0c54542938e4e1d92138c727039a2a32132c44b1a6d01fe3e6940d00fd08460e68504833b530c89741819a5a0e0c6544153842209c20a6c40b0e4e051e5e38bb6818f34c42f3814681770bdc17e90e88077068c01d85ed1ca6439401dc19d0356068c0a980c7008e05340c08007084600ec0da846710a2215c31a876f0f4a1e441328ea1051604ec149821d0dbe092c0f786d50bd62a7430780bb054626cc08c83448547001c0da8309066e0f6c8ab8f090afe1bc49af912b0466116c15183351e550a4e211815303250996211846710a2068c0a98181007615bc92294290689054e0e680c7818e054c211846703b6108c063846710a2470442b8791082a2a920a9c4670846214442b8791030249140a942338cf6136438c8211a1e20322063c0c70076108c2168ea108ce215c3d286df032607d42ef81a32449031e0638423076d031e01d842d03865034211807f018d06fe85d86ea8303068c343868b007615ba0a6c423029900ee211803a829b119ca7a403b9ca600eca0681cd2186394c01d940d068e006c23388570f2208cc3d2800711e2069c0d181c30f1e24e4844814d12021b442be843303023a8485480c6830306041a5830a82a7070ca5986eb0e4e1152063c78f11e2119c42b87a5003644042188265062629ec9158a8c80ff0fdc3939008807700ec1a3801b08ce215c3c894f5000e069c03f8e15068901fe3c881bf058a146c03f82ac80770d1c00d800708ce53d442b87a50f22069c0ed803b02760b14108807f0a360f8406381530e4e2dd41808b7082a7119c5968b1f165e4b5459440c7818e119c1b481530a260a4c5fc4513860253e46a0415388ce34dc5fa81530a4901fe345881100fd0b163c882c5106e203c41d8329059650da162c2cf0a3500ee23381db033a06ac0d38e53068e006c00394f510ae1e943c882c51bbe18d40da8ea1055a144c266933b007626a40c985eb0c1d144e23381a70a26031c1ee4513800e) (q (ReplayFast.packedGroup 6 0x554071415b800e3e640a48ea11ce105369ab82ef000a53944584149800e052411482311fb6053481c4149800e01f4069815b029211dc0af902b2206059481c84892066410c3d5816d825e0aca0b2c00701a6440caa380af0f4e0aca0afc0070ede1244240903901ba40ca0adc007006200bc0ad4149800e016403e876f00f221c447e81492072124484c815ba05607d47b1414982920556003814d8f4e410a0a4c0071fb60ea40a6407d800e034c10e831500fa3d8c159814920721b6c36f80dd243240cc8158683007a05547388481022a3b9c79e886b119e11142bc8007280a43248014155800e0c5403e80e28293001c18a807d0566049c00386bb062a01f415980df1ec639c4097807e81bb001c3d2904280fb001c18a8fdb0ede01f4738824904ae3e6481c92d90197046c773407d800e07c418a80dd1fb60874069876f02aa0bd445888c110da01f481c80cb208501f60a4807d072e1b3a0aac007062a03747ed80d3000e07c410e876f071e0e4482180cb207205249004153824e39c20a6d03f0f22410a0a4c00708ee121c22d902a827b0bcc9b78f3c81a70384069411f85924082069c00701a6103203fc007005e40cc3b790390f62122433b858500fd038e09382b281a7001c0f28731089e014434b83d50c4e1bec06980e3012202042f4844081c7001c26680e31d820c447ed80c910ee21b439880510d2e0f5410e82af0aae40cc8218e712532032c16590391f3212240fd40e7800e08a404940cb800e08743b78791049640fc05acf990d3601641bf9512815f001c821409385963e6203fc2cd1f3101c60da857e80df16c4151403b88f22a6200fc20d00dd006e17e8fda802b001c206400b803e001e2f881a3034e001c00a8071033a01fc0058f0d1c823c1c79c82391d3d002e0ce807f21ca006c2f690df027a024c00a807106963d2c7538e4d03c20294019803b1db6015c2cd887700161724065403b80fe00540ce90e50bda1f0c049803b0242039c0e182bf04c2064a03fc07f000e0054038819d015e3f347488ed3016a41e2057cca5033a0e4c08f8015033a02bc720411f800e047c0ce82fa823f01c40ce811f066a02d4786411f80e2067405a8fb880ff01c40ce807f069e068c786407f823e00540ce807f069e068c720411f833a0a840d6923a80ff068c03f819d000e0d3c05a8f388183029428740b580564e540529080815f00540ce83351ccd00560d385f1002a01c40ce8da91b563ab40578ad500863a847588ecd000e3b3c19b80b51d5609249748ed300fe05f40c940b58ce21bc4120869f03024efc05a90d104d6218447e84bf030a1c5c0ad861d078902be00a819d1d4e0d341a583331da63a7c75c81410036437a055c03f015e067a049c0710125005600a819d064a030405587c30346039c00d81c321be006400880970fbe176435f40e78be2119c0ed81ab01b338843ef40c1802a0d42055c007002a01c41934093800e0ab200ac0ab014a024c0fa804325d22b54750819d03460304073811f01b21dfc26c8fff002a3c5208fc19d20ea0d3c79a40e78156030437880a50086024c1ea866f03ea17c407340c18086068c04992e9000e067483c834f1e7102ae021809303ea4ba456a80071d4201c40ce8fc91f963ec40558fcd1f861dfc064815310ee1f641be409380e2067404981a31e1a0d3c19a8fcd194a3ee2055c071033a001c7e584cd09ae13647e3935b1f85024e56a8249043a001c750819d012603047fb8f911ff61a7c37881490ce2053405540c18ede092456a819d01263e447508ff70d3e029410e8467000e3fec0c7867103221df47708ff1023e14649708567099a11dc25093671fcd024e56a821d1d4206742f8800702aa024c0c780c102be1dfc34f878320ce0bac45888ad113a24ac87f8ef306b2047c375415f800e02940ce90710de24a92060c007014a0674393841d06fe03048389395114e22a444e90ef0402000406140c18efe1a7c827946505b63bca049c155000e0294060821d1d420674233815f20e24b6434f8ef3030209b49c5864b20ee059426680931432047c28c856108ee1b2c48b88fd076a22d40b64181914e43ec44e88ad02db43fc1bf82ec82cb1a7c0b282ed083622c41c188c102b505961c8837f1ada056a049c0070be23a8456a819d08ce1334881935b0122024c3db906706ca0e3c0dc415f82aa2b54124821d1d4206740a49395114e22ac87d889d10c222b4176837f21fe19240a6934e82ab001c0528ad504923a840ce8fa91f5a1dfc33886f102924a6c0a6c6f1099a135c881935b08ee418c7d383171fe10526750819d043a09240fb8fe720ae3e8c3389395114e43ec46088ad02b60e4417640e78086064c974817d01b200dc26c90f30e3103660ce905d069e3cb203fc19d069e3a7a038c273082a01c40de828b033a0c92038c19d038201c4233816d038a4c141699355034610540c3863701ce001c14887df23c651542b88b9d126e042c4d49303224e140423a84530b021c7c3ee407181b205540e080e705160a142f8819d039e01fc0a68071083a068c0a440718516001c1488285033a3f94763904f1ee20ba4389807115090536393819d186636041c7873720a101fe0eb80d902aa1c9c073807f17ca4b54617407f82be1fec0e0819d108220140e780d903ae055439380e7000e) (ReplayFast.packedGroup 6 0x19dc815823b007a41f2016c007043a093401640d3800e4e14112947b207102b600387ab208501a617e800700ba39c401a82871f763b9c85688ab11864ea481c8259114e22747b180690d5a43a4a024069800e3b9c7cc8221270901760038ee700ae00d40578467000e006c14380eb1f764f7c284850b20661eac2b24035800e3b9c7b18ec105660ac4034805d015a39c43d4800700ae00d4051801b056a3e64111832f270a142444f886f00f211dc2b184cd019902b600382b3015a017600382b105663d8c81c80d3044a0172069c00705620acc15a80071ec640e476080351f324e1444d889123a9033e00384252085032e1f88a9a80d3001c7738ec12066028c15a8f990442390a02ec2b51f31006e2e4801a805b4e147cc401b800e00b481f8fdb01960acc00d877b0229006e00380cb0566037c016903f1fb601a4773801b01c639c406780f72066142c0e980d3023e3484a4d934100ba342a069c0070196034c06780f720663d8c0718e71005e0874159802d207e3f6c7cc83a901c2017208fc00705924e0a067c00701963d8c06980e31ce200bc10e82b3005a40fc7ed80691dce40e433b80cf09120456097903281c7001c07140d3800e032c1598f63005a40fc7ed80691dce006c0699039046e03dc819850b18d6526c62e848902a503de003816c81a7001c06582b3005a034c0938e71025e001c81f80691dce006c819850b18d6526c9a0805d18b9034e00380cb05663d8c7ed823502a5032e00380691fb600b40658f9905c2034c114822b1ce203d6750903881a7001c0348ee700b63f6c016903f270a226c44f887510de2204069877b20660a3409a80071ce240cc0348ee700363b04051802b2422119c07b84770a12366c2af40d3800e01a4773802d207e1a849a98fda8197001c0348ee71fb6006c0238ec1014603d408f80d3019631742109039022a39c40e68934822b001c01584872056440c26693568197001c02380f5023e0abc164902100d23b9c7ed802d207e006c6ff8e030496092410590391ce204ec55e805f0a4e0d841af80cb2056122c23e80510d2e0d5447795150d49034e02380f5023e045412580d2822b001c034802d293611dc7608ee7207e006c635850b206604d408a411f800e3b040348ee71fb600b481f801b0ef60c4c819824b084211dc255811584de39c207ac007005a006c07a8517062503d6003821d1fb6006c07a8421048240e207ac007008e0abc1649021005a3f6c034801b293603d409a8e710486145c81c40f5800e0abc016903f00d23b9c00d90330a16074c6908273038a33bc1f28c1881a7001c23b802d062640e47ed801b0122082c7388abd0197032c1c3838b24c20bca065d2010d9e0e14937407da6f63eea016c007005a3e641668047055d00b6003802d025e3b0409a8e711fb608a40348ee7055e4644003807c805b001c0168069008e052409d405d800e017203fd041000e0c2c0d08f22805b001c0348ee71fb640e46e0822b076a22b401682af025e01fa016c007207200b47388fdb00d23b9c6e083b5115a08ac09a807fa0661e0c177407d883a0b44810402d800e3f6c0348ee71b82227c437889b10ea08ac0168ec1056600ac051921124ce11dc8158d9b220500b600380691dce370445088fd04561a7c0979033005a1e0c2448f2326da1b2c7b18673290a4102034c12300d101b61148059113101a6003811b1ce20454760802b02420abc8198fdb00d240ac240807c80d3001c08d8e71022a3b040158121055e3f6c034847700fe40fc036809280ff001c09081150a7d01a60038121022a0abc03480070242045415782b322061334760811b1ce240cc7ed80930ef600ac114814c80fb0b2c1698f99207e01b611483a880d30b4c81f401b800e006c00381331ce201a4815806d2066120401880cb00fa0b9c03f8ee7027603d4069904281eb001c738805705ce40ac819848100621dbc81c84b30f62090c79e82d7059a1d8443490211f76318443e80a7027a0fb407a40d3800e015c3b78791207e142c0ad8f3d10d221bc43e88b310b20bcc053841d023e3eea03fc2e700da04cc065811502c901b60038069205604cc73880dd208640e43d587971fb640fc02f81231dcd01a617e8007026639c40348155019601f40698e0502be01b4035817d03023d8c03f80de8303440c42f83571c7105f6097815482bf012c0af8dc304361ec4328855d08b5057e003804b03ce07d406f80b3004e17940d78929256210e4068c5f1032501a60aa8115000e055434480af0f4e380470280cb00fa01a49de87910d5a079c06881691c920dc4321827705c501a600380dd02aa012c05787a71fb61e4481f9033026639c406581e700fa006402a806921ee3b9c285821302b631b4620838703a6313a0adc007046a3d8c14693df1f75055600381330196057c0ad903902aa05960038309055d057e00380d30aba410c88187ab0565056e00386bb0196056c77382d906221ec20adc13301de0c4409d413385fa04d400381330f62049c0a4cea1056504ce00380cb059a049c15740cb800e034c7cc81491ce204cc815933b05fa40e47ed822b0d3e1dbc9a980ca8267001c7cc81491ce2056c0998007207205247388fdb0196001c11586750d3e0524738876f1b82228447e86cb08fe04d4819415b800e3e640a48e7102b6))))) (q (q (q (ReplayFast.packedGroup 6 0xd4738802f005a006c02f87a504963e64a868059113e21bc0188ec100ea05cc1c283bd03b500c600380351ce200cc7ed91cb034240ac791803102ea01b202fc00700663f6c20e9021006a39c4017802d003640e413182d51dce017c815807f09de0e5403e407f800e0d0a034c2cb055d01860e18514806b17c4003802d008600cc7ed802f0e76006c01a8fbb055e01a403f8f990d42018412b90390626021490394d1205619d406288ad122e216c1c886c8810b001c019873b005a018412b8313207201fc7cc8fdb006a3eec379847709420212030c00700fe3e64034806100663f6c01a8fbb0de60abc01680430e7605142678477094240e41898085a05619d418b407f800e00b40f28033006a0abc03480ab00c2010c7ed802f003638047028249024a510c2ef81610936448c2df82d506da40841df8fb5083a311a034c007006600d47dd802d00863f6c017801b1dce029c0ff8f990492510c1408477094240e481586752712245c87d938a806b001c03480351f3101a6003802d008600cc7ed802f0e76006c1249443050211dc2509039062640ac33a8374806b001c016828d1d8200cc034889b10ea01fc77380a3006901fe0038033005a01a41da88ad1fb6010c017873b003601841679021083a0bb41898257278501a60038fdb0d4200bc8dc938520420b3c7734033805a0a0c003802d1f7600cc12982471ce201747cc4033800e1bcc01682991d82029413688a71152227487780691ce200cc6cd8007019e006c05780691ce21bcc01682991d82029413688ab118619143d5831b0aca40e4284869d0ea220a442a4033800e00bc00d8001006600dc9be8f2320563e6425093a6806b001c01a802c80d3001c379802d05323b04052826d115243bc02e8f99057e166c773405d800e00bc01682990772029476040358186032401b84cd26b640aa017c007006a3b9c02e802d05323b041418fbb00d240cc17e802e80d342b445490ef0146142c061800127bd00be003821d003601740348035005a0a6402181e50e7601fc0328085051200ba042c1d1010a077a03fc007012a16240e8932d04e206c2034c00700ba00b403482831f7501a6003802d00ba00d477382991ce23b0485688a921de166a02ec0071fb600b402e8e71048203d202ec007047e3f6a01ac007005a00d4738805d00d23f6c07382ae80d3001c01a8e71057e08b47cc405d800e017414c8fda80bb001c10e8243257240e201ac007005a087401a82991fb6090481c803da57200b201ac02d007a0afc0038ec1005a00d401e821d00360a0c7dd80a52066010ca2980610132177c23b8e011c0a4e2c45390e3045e40e4253902b006e1354221867f208205ec35580ba807b001c7ed82af05963e6411580f4806b001c00d821d005a010c0308099095640e401a8fdb055e08ac0494035857e001c016821d003601840218099095600be1179038805b001c7b1802d005e00d401e8e7100c201741c682b280bb001c10e84cf047640e201ec007046a088c02e4035800e006c016802f007a037c15980351ce20184167902100d23e643508fdb1ec603ac213902b03da223c1da91b8806b001c03480351f3101a6003802d007a0b2c06f4035800e00f41598fdb005e3d8c01a950c807b001c7b1803d1ce200bc01682bf05723e641589399006b00d444d403d807a00b202ecfdb057e3e62017c007005a00bc738803d800e01847b19003069606d479180410282008405582b0805f001c0168f63005e3f6c15f8f990d4200f433786830d0240ac820900306961f0c79183bb20fe161c94a403d800e2c1c1ae8206805f001c17380df1ec608d4819877b005a0b2c05a402d800e3d8c773802d1fb600f47388235005e40cc285877b05de22c44568893121a32249b2403591220172017c0071dce00b401e8e711ec600d40038fdb046a00bc00d805d112a224443788af1e7a0bbc23b876f08ce03ac2b4405d800e47440f69039239640aa01ec007005a3f6c01a8f6300d200f402a80651f32087c9be889b112207b481584ef09424ac403f403d800e01a402e8035007e00b47ed8f630036037481c803d013a025a01ec0070079027600384eb1ec6037c059814f06963c8a034c00700ba00d401680df1fb613ac7738f630e76006c81987b10a1602749a0846715f6027c0348aff03860eaa04fc0071dce00b47ed90330e763d8c01a84eb01be01743d8809d2682006c285846715f601540328f99043e4df444f888115fe0c0407c409d800e1dbc059933b013a01947ae8f98813b001c815803f0036009c2c480692666053c4788f23283615ec85c904080d300fc04b86df235901760038035007e00b47ed8ee70e76006c02e90330a161dec57e90b30a464d0404f847103a2025a02ec007006a00b47ed8f630036017410e809d04a2019481c867701d6109c81581ed112e23f49c4847700d10276003805d043a00d47738f631f32016c9be889b1122001c00d81ed205613bc250806988ce15a202ec007006a00b47ed8ee71ec6006c02e8f9900b6087c9be889b112207b481584a129a2027202ec007006a00fc0168fdb1ec6006c0549443207200f623b84a10cee08dc9c4902b123200f4448907c805b001c01a8ee71ec6006c02e8e71007e0a1c7dd90ad114e224c44e8069206602b401680d31f3202a4a2290390942) (ReplayFast.packedGroup 6 0x1e7406941af819e136404a41ad807e010c07c41ab831a51e20a3c5f1028d067e06a819e835311cc21441a78dba03ac07c41a59f52121c7d141a38022437c872419f84ea03a2069c0d300ba1204034419d8be2076a0cdc187025906563c68110825309cc09441938be249ea0c8c19118860754549419183222ed40e28a9283230c04622418b87a600220c2cfe31cba121c7f0400f836a005c00792cb01cd001e00383b68303001c0ec417d800e0af20bdc007075d059e003816682eb001c275416d800e06ba0b2c0070791058600382c082bf001c274415b800e0c820aac00708c1054e00386fa8293001c2034147800e072a081c0070205051600385a2827b001c0ca4133800e1cd2098c00704f504a6003865a824b001c13c4121800e14f208fc007053d04760039346822f001c3994115800e12e2089c0072215044600382ae81f3001c15940f7800e524207ac007034903b600383c281d3001c15440e7800e1652071c0071d7d03860038f9681bf001c80f40dd800e408a06dc0071dc50366003901c81a7001c81740cf800e39aa065c0071fa903160038f928187001c81340bd800e40b205dc007206902d60038fdc8167001c73940b1800e40ea057c0071ec102b600382b08157001c06f40a9800e4002053c007036102960038e68813f001c818409d800e39ba04cc0071fb1025e0038ebc812b001c7194093800e3942042c0071cb501fe0038ee480fb001c7494075800e3ef2036c0071d8501a6003903680c3001c81e405f800e3e7202ec0071ce901260038eea807b001c7ef403b800e409201cc88b165d00568af8014806b102c6258146806705840134031800e0aa427a80de8013001c004402f8316334a016c4730b7e01ac35c40158b862112006c0072a761bea000c007000220a43b780030ec20bf4159800d034200b40178015022600cc01a80311eca391c37795008063001c3b780310c5200ec4478fb71fb900c60038e731c7a1bbc350803900621d2201dc76f023900d600380330ede3e1c79f811d1ca100ce00380bc805f001c41482e510763f7c7b48f9d043e00ba00ac00708ce0bf427582b301be02cc139800d000206840168033101e183430482770be21d844fe81a50f9a04a400c803501d6070c088919d28ea00ec00a4035800e077441583df0c3500ce3fd8411290500b6003846705fa13ac15980df001a0684407860d0bf217c405982c90596039409681db01b227f200dc411036d0036003876129660bf406f82770be20acc275846701d600343d8802d0066076c07580e50ec218d40cd81a90162068430c84472836006c34390b90b862d74a0e401b800e006a019c63525fe02c2016c0070aea236c204400d800e0bf415980e501be02cc275876110521dbc001800d0b6215dc7068de71c0e211c01387a5059201546e282691ba1003600382fd056603ac06f82770c6a00340c380e90352513a006c0070c6a0bf415980df01d6039423385f103b600343ef801b834227f2006d41d0a8a003200ac59d086a1c744809141071231dc97b8c488003000400382fd01be0b3c16584eb0ec209dc12e86db0bd61472000c00705fa037c3b08015043a20a43b7800300360b2401780011fba3ba47cd825d000e087436f86db0f4a40d409884cd09a648648164001800e08743b786ef005a3b5c76e86a129f61d240008031867624b2016c007043a1dbc0168f8700623e543d2825c8063142c18182ee805f001c8228eeb1f3a00b602d82688037001c17e84eb0ec2006c3a088428037001c3b082fd002a037c27584671096006c2fb86090c161c1c423848f0b861fd436d87b109ca26a48f581a103b6534406c86988037001c425876105fa0b941069423002a037c00380b309d6119c0d0819b0036203c40983eb004e04b40ed83292835006e31a8117108d000e23385f1000e410c001903f187e001c4289042800b201c5aa4003800e00cc00180351f31000e003802d007a39c4021803300063b040189033005e006c002828304a63eeca2980c510e6032417e81d1099a13c2002c00700063b040189033005e3f6c3bd82ef116222bc44e887526fa000400280c2807b001c0018ec1006240cc017802d005600f47cc80491fb61dec1d4814d08ee1204266910320550126003802d050601747dd403d800e00cc01ac035057e3f6a01ac0070066000c17380688067001c0018ec1006240cc017802d0e76006c77380a30a160cbc7cc80331ce2015c9ef8fbb05063f6c3bd82ef19222162019c1e5008609240654003800e00c4819802f005a0a641468fdb1f761dec001937b1dcd000e003802d05323f6c1468fbb006240cc3bd8049005e1cec00d80031ce200cc3d8803504923e640629118806b514c07581d109e100ce01682570079000e003802d05323f6c1468fbb006240cc3bd802f26b20bbc0018005116222b443680c500f23e6424480ed207100c600380351ce200bc00d803108ce2a7c01981a11e4605d403081c68067001c01a8e711d8200ac01982af1fb600bc2f8801b00622a5420e902105920b3c7cc8ee72a1a24fc72c40318be2006c20c80070be200d473880331fb600bc016873b083a119c810805f0626092c7cc950d00b2226c44f887510de01b40188ec080db001c00d859b00ea3b9c0b980da80bf001c0198fdb083a408423390430be2)) (q (ReplayFast.packedGroup 6 0x37692c823c804b185426f40238046009206bc5f501b900be06b802e85670bf407442b188ee1782157c47708ad0ab623b845c855711dc22c42a988ee1ba20e0c4b703810a9e25781c0853b12c40e0429788a20702148c49f03810a2e22481c084e311340e042658aa60702122c547038108ae25181c08117022c0e04223892e0702110c4950381081636f81c0812302440e041df8dae07020eec6d30381076625381c083ab12940e04083810607020e6c5d90381072e23681c0838f11ac0e040cf83ce033a0e1c1b106cd06fe000830103aa1a920dcc6c1037218e413641b98446062c61841b1839a00020d7c76f04d902360468000834b0b2c09dc13b0001067630080a681bb180c05b84fc815f41c4746848720b102a619c80dd015e0d04054414b84ee052a0b6c6d50db6077c0b641198fee010c00e83230231065617e819505c1065e2ce8bbb0602319a0c3c5df038105be14583d102ab0994133414d85fa52a207dc0fb060e3d3a0a5c0ab0dc203a405582f10001051611883fa82733a2c92d8f7c825f09147a9829d1c95043e1f183ef04a903c65e283cf176d02d605a800280bf017c10240cf85920e6a02dc4871cf5016602d80591c7501ce07381d30bd101860d28e5680bf24fc064404982de0a12015c02b019221dc43680491f0a01cc7d74049845207ea01ec06900be012401e80610f064b62065c13900010056078822f28fe005205ec551038102e641c822e816b02f405a877f0161025605c8095013304bc0004085810a052c04c409581721e8400187970f5603e4000876f0aae157488181c1012602cc0658085012a033c0d780370299032e02c810f01321244065410f9b3a4df205cc13305fa0004023819d0172097c881885f0bb2065c02886970276040c499830f01cd02e609982fd0002011c0ce813b020606c43d881f501d202e408781452592013c0a88583287d043e17e84670002011c099813b033a06c43d881f501ee061c2d58357021e43ac0aa4187830e211c0eb41b18f160a620cec3990dba46d40884187859e03a20c1c635045d06062d685e5200905ce2e181d682b308ac04e414b890e032a062c1b1039502f63ba8771013102ce05980bd090e02c2049c093018a121c0704133896606040e0412b8aba070208ecfa71d963bc482a8f7b01461a0c110814a822703e4a3180e8810f021c0e0410b823a00f2072c469038100060728000820f08bc00440e587220a5a002c5dd0381000623d82711616001400081591631000600281c700022a2c0898b11161609c458b812b07fe2b2c98781be800b00040b9819c80032c5c13883d3162e044c5888b0b130e070c55f81830b9e0004565930f080a463c58c80050e160bf413981330216044418f80e48003070c55f8b0b04e2173c65e84990e1600040eb8b1907ce0762000c7cd03862afc0c381131622261c25681b9000217e40858107218617a40a99106838709c41c281838386071a089c18315162c2c148876f03ba09b4154873f0826460c08941838ede07745858271054e2afc1368b172306060a153c29106b20aa2148c76f16162c441388b1703862a2c148818383062b2a148c49d03bb2c64585827103ba05660ac8b1683bb2c645858b1104e205cc154829115fe14cc0ee82a723b62b2c07788ff231e1d64545429182e60a4415442a78a66144415341139596061c138935522360b4c4078b17079e48bc0898af528e6054a154c1c70dda09c2153c8ff23b50a8e16982c701d10a86341814a853f1b7411840c1860a030214cc2d3022100562f88014837f17c40df42658be2099214bc5f108310a4e2f883dc852317c4254428d8be20a5a145c5f106d10a262f882f882ef17c40bb42878be20fa201ac5f100690a162f88344850717c49e842818be24e8a13fc5f1270109ee2f88c5284f317c468942718be22b6a137c5f11a3d09b62f8885684d717c469242698be234da133c5f11a8109862f88d1884ab17c45dc424d8be2315a120c5f116ed08fe2f88b70847b17c45a8423b8be22cd211cc5f119b108de2f88cd4846317c4427422f8be22152116c5f117f108962f88bf4844717c45fb421f8be22f3a10dc5f117b9084e2f88bfa842317c45fe42098be22c82103c5f1082d08062f88d4283ff17c465641f78be234ea0f9c5f11a6907b62f88d3883c317c4655406b80c601ac13141df83d603d20edc7df0ae5075e2f88850816f15c405b910083a709d4088408f811e07020e7c4b30381072e0a487a10301072608880e90d221cba0e0c1c10396075c1c88ce08383074c0e081c9039e4b540ed41d383a607060ef81c103ad077e23381cf06022bac23381cf0396077c1808ce083bf119c0e681cf060235540eb83e508ce073ca7c8b808397119c0eb849d0395060e1f28183079e20248b490cd11720eb489f41dd8a6628bc8aa91da83b7071457541d9881e00ea0ebc5f103ae070c5b483971a19075e2f88bed03ae073c1808d0c83af17c40ea8ace83a7071457641cb8722355c0e981cb039a2baa0e5cc0717020fb40e793e50fca2584418873b078232cc57581cb1a9650b447f8b9301de132a0e9c1c317020e1465990c715d5074617b80f8839f17c468483911aa503960728156839708646a98301039a0e745bf41c18722301a0dec5f110ae00220dcc5f1223630fc90441b18f36) (q (ReplayFast.packedGroup 6 0x4ec0d8846700ca026c0ec85e9213a1b74136802a817b0a7c01540b78b860bfa058c68f0d1208e204fc363215d021e35790ae80ef07a406740518156117c074402f801e01440958001005d014616a804700a2003c09280f90d1e01ec1578045009e044c02380f70c4a1c940538103001e03e407486ff0d1e1c2c09281c50a4e10cc15e815f0f1a1e841d3834700ee1a5412f8035004b16740cb86150c82240446f802509b631b42f18c6e80ef43940f587c3042a06aa028c0510d1e13b4322807b00e618840278725001e01ec15785d7009e068c875407380960992028c2d5001e049407c804b00f60aac34985d7034243aa017c099019603e43478112800f027c00387830ef602c2015d12d002f0fec0dc400f808e1a5c028800f00f607d400b829b08ce00ac102829104da06e49a1802f0093386c6f8877b1c5900ae23380170536003c9b181e500a21a5c499885f00f606c40fa80b70092007c0398543051200ac1854073a6862d2417082e3041a082c2c4832b01da4482024c467002e0a6c007936303ca014434b893310be007c03d81b103ea012401380fd025601c6048813a8093083401581950a860a22017c69700a201ec42f893303ea02dc1029457224206648cc402b8396021c1068304802f07d417b811103ca014434b8933001e217c00f81c703ea0bdc088801703ca014434b8933001e217c00f813b00ee09d4013820d04c5007e00c815101cd005e007885f0d2e014403d893303ea0794129808700e5003e0fa800f010200bc0a9860b01d6005c00780190d2e01440fa81e5009202f4732800108ce0bdc08482ad0056007c2c6402b80e209b4075811101ee143407581170372478c3b6802a817b0a6c276813a80e30834127404981fe003a017c00f002e03ac34b8051126607d40cc846705ee02040e881e503ea0bdc040801900a204240d891b105161a5c05b84ed09c2048c913808105ee183c0178473009100be0dc81e50b2e42bc117802ba64e063a00bc00f01fe03ac0fa830d001e0204163813a801f0144075869712660794073800f055a17a401580eb002e0a3c017402d80e207da015c1e500a203ac34b893301ce003c15685e909da07d417b81d2801f000402880eb0d2e24cc0f280e7017a13340fa800f05360a3c372802d02de169c31886350b6a18cc11781c11b5a37c46cf824b232a00aa0b7c05101d61a5c49981e501ce0a2c93981b10b1202f4007829b005a04ec1478883016e13dc233816f04da06e4004817705b60fea0b7c1f5016e07940ef90b10f8a1962016c09103e9003e02880eb0d2e24cc14581b1001e00b40fc81db050902f60d8828b110603ac34b8051126607d40f2830d08ce1b7405e820502221edc11c802d03f21c140b98c3d0f9501c61e6816e805b00b428184c300e1078e3cd911483a303fc09d41c781fe008206dc5c3046103660dc826d07f50296052848701b101f6001807d01b6070e377823282f309f40fb417782ee086a04fc007013e1de405d417782ee1a8a09bc1f71bbe04da0bbc3a507463ee209bcdf70746384a096c1df05621aaa06bc30d03e203e2056c53b0a6201ae1378d6f073a2e42016d1e3005a03ac280402d825a00b405681b503be194406b81ef055a03aca0681e31cca0a140a985fd098a160c2f286aa805b04b405681ef01ae194431380eb03c6140c0a985fd098a00b435986af0d6201ac2c18187110651b4142406b836a16fc09b85e502f24b4417b806a805b04b405680d703de03ac31381e30a0617f426281530ca206d411c824704a649c4184802d055a50343fe8284800b00142eb82ac825b02b407581d0815b0c5c075850103ea02b40e181e30cba06d473281530c0617f4262804f056e0ae415d82b504e604b4a3991e3038e49c401687fd0ff208c40bb41c7809e0aa411586ab051649ca016c04f0ca21ae401681c7063317a4156431785fa0c5a00bc501002e00742628e5508dd0c5e18b86d501d6070e0e18500862f1d7411c4187830e176c15643158d4e4c9a189c49d03ed0c4613981f6861f15dc30186070e96009a173c79d0d5a10ea0b1c16305cd0c2e07e80268613071c0e041fd83ee07f41e88240860f063c3d781b8860b07040e7825f039a217a181c6a708750bee05584f901d10be614782570471093610281b881ab0f341e8824c807f00fc06a85e484730fd43d881b8843710f40fb4131858e04c20cec5f3033907de0fb838f05f107de0fb8239038a0c0410d41bf898206fa067c5c3019d0be617c81f788ce07da017c0fd005d0be60d881c50ded0bd63b7810685e71e6c75080f885e3009c2f2946a85df07bca934109857e042409d42ed8256073a175c12b0371039607285230ec606e2173c1cb0b7d0b662fa8607014d0996075807a846f0bf40dc41f783ee06c45b041f7846e0e7467a41c383ea03e20dcc1c5037106fe072851e837306e40e181bf03ed00061328000848b0914000408b81160002095c12b0001024604880008107020c000408f811e000216ac5c90001011e0238000858f155c00042c18aaa000215fc54100010af62a680008247048c0004135826a0002044c0890001041608280008203040400040818102000207fc0ff0001049e093800081fb03f4000411b823600020e2c1c5000106ee30081ba81e303c412a416582ca0d1a11ed5610005) (ReplayFast.packedGroup 6 0xc54000400b83ee00fc0fe83d1079a0fe4134400585aa03ac009817d000a002c0268041054604ea005c0eb0c4e004c27f84c10bfa180c0be8199258e002c2338005004a005c36386f90362040c00f801b232a1274136864d0312253c16d80e922c201c4a8393f08037040c0e780910106009c08a8141059a0b440c9801b010e0d4a00fc0eb0c4e004c27f84c1258e001401280170d8e133400f402182360b7412480650135007e0dc8467036209b400f82d705a20b6c18a80ad20c63e9c7658fc71de21b1464780c8803f119c13681b90362071405080ad005a01a2009c00b01d6119c0028025002e1b1c0dc8103038a139c00780e9003e171c16881f705a60b3409d811f008a0434041808104da0aa40c4801311f200d482540138a6214ec00980fb18d1007e0758033002d002e075801723e200cc005401780421402002c0eb0076001400f81b9002e0de401991f0803f1b743d94017803e03ac01d81b906f21b1c024800f051e005c9dd81d0802f03ac002804d0362040c2f48115110649cc00b404981d603a41398467007607140168008802f03ac31384ff0c064b1c233803b0372012400280170362040c2a5804b0cba1f2c99385ab0b72024414e404b825a15fa002c00502f900fe1d094b707a2084a01dc467000e10c41364033800e013c36e84e70d1e03ac0818627001e067c07482a305a209cc2338199006618142ff80b90c9a027c0df810d063100ce233802504da066407580210df2009400780e90d1e040c0dc82a305a2028432682cd027600cc8ca85c51e5d00ce01e813709ee37c471287831c35009607582c705fa10c436e8021801e03e200fc62701d61b941eb401384de066c1f28c16800f0b54002c02f001e001c0098005008a03b448440058026001c007812f001e001c0098005003e372410b821d005e02c401081d5030e026a010c02f002608e40588007043a001432e800f003e085401086b5042e1adc33085bf004a03a40ab813f028603d2012c2950e2a04fc0374021801e15dc2b8871500a1007e007882a802b1ed40dc40058026001c007882b005e004c11c8007043a02c4007814b03ce15fc00285b90fee540c9d6890f02750016007802f000e004c00a8dc9037202c40a581e70afe15d410e80d9000a277c00f80b70289007e164836f05f616fc097807b0445005601780b1001e052c0f3857f002608e4003821d0f6a1b74101807b039a007c1418014803f16e43fb93ad03810056017801304721b7400a80b1040601ec0e6800f0296079c2bf8575000e16fc111812e802b00bc058820300f60734007814b03ce15fc2ba8013000e08742db85bb0b7a277c0e0836f007e05a407484010b15004e003821d005e02c4007814b08ce004c00f933b040601ec2b880150042079c2bf8025006616dc0c0921504ea4f1c05540338ae208746c98e48804b1f1c3df833080430874110822b001e052c6ca86951b3205d40558275004205cc2df40219b2a16f42f2802102c600ca010c21d03250056009802f0162007c03d933b0029007e003821d001e007c0d382a8803f003c003821d005e02c400f81a70dc5007e0ec8015801e119c00386ad03ba09b434a401388ce001c10e802f0162003c009804b008a03b407c80fd0d2a1e6c00a40178f6a005a003c0cf003e0b7c017802104720a54888800f029602c413a8007004a170c05b851d035217a407b4007819e007c16f802f004208e414a80b12222003c0a5800701ee1474012c02502261ed4015c46703ad009601780bd0471001e067801f005e008411c82e5004a1cac0fb92c90dba001c0dc4025801e046c12f40218042068401080eb005e02c4876800f281201cc11586bf0f8603d2010c00f029600bc05880cf003e0b7c88882e50e5609d401580ff00c60094027814f004205041a98284804b003c0a5802f0162033c00f911105ca1cac01580ff00c6041407c870b01ee211c233806f0076197401286d5045e0044067801f0e56003c19690e4804b119c2198035014e09c40ee8025032e167429c81b8814f119c1548131004a019e0cb85350b3900ee01780b1003e444406782e501fe01bc08d8467001e052c395802b00c603dc423810501f215fc03380a7015207ac01d93270f3617b201dc00f01f20a5c138803b05de1b8a054c00f028d00ee102879b006a065c335803b29ce03c2053c0110362119c16c80f7033a0a940b887cb0b7e1604158822a80df24cc073406782d60882031c5c30d52190c98f87ff050e1f1c054402b819e007c08082e4803f033c00f800f005e02c40a5802b01fa012c07582028057003c02881e9005e02c40228f2f12660ab4101823900de075411180eb0dba00ac318864701b606ec2df9273014d00ae11c8045016200ac06d822f037618d441d84f6803f011c08480450c4a003c0cf802f0162052c08180e9003e09cc01381f700c601ec04140638206003c07c802f01621b74031875501b6019a031c00f01f21b740dc8063005e0204092800781aa001a092c1b9051615c401780b1087650640c180488213011c07ec02f001e03e40748295059e04ea067c00f005e033c076c04b008a069407440cf83ce00bc058800f1266011c07482cb019e039c032813a819f003c07482cb005e02c40cf81e7019e08342f482ad00e1033e00780e9059603e4017819f03ce)))) (q (q (ReplayFast.packedGroup 6 0xb849b180010012046c0938135046e119c08e8017032e167400a852b01ca2ef41808c6c802f32647aa82271e8d00560008066802300340048011024e04d411b8017257e03a4168801480330b2495f8084802f00340048017257e08dc0938011026a03a416680158056005200bc00d004a08dc093810302360b9416e8373009201ac188832300c600f2006c009046e049c081813501f204440d6800d006a0b44166801700420c4400782750bca141c1bd85b9054e016400c81b101350086004801d8362064a00bc111059a06b407c81030d160d6c1618275011e020c0138119032500360938237026a08e405580308013049c09a8237003a00340048238801b007400b80890102004411b81270206046c09a81c508ce075c0288025002a094412b82e5033e003401386430046029a00ec03b006a02240408237024e040c105801d01f203a4168827500c2009c3fb83d8803b082c00b808901220234093823704ae007408880210092103c01ec11b026a119c016803c803b082c0448081046e049c081827503e2009c08c806a802f02240408237024e040c08d801d049200ec009807f06e605e400b802680770234142401d846e0c440744011824e046c0d88011007608dc0938103023604d400e8041014a09dc17c80f900de0972020c2c90492021200ec03b046e0b8c1728277041e01dc32a807a802300ec11b81030022010400c801d032652cc20887fb05e203da020c03b046e03240c940118022010c02080f700be0592064c4110b15031623381c502a902fea7381f2817b000423381c5052502e600081b305264f64146400b8742002a05ac76f060500b61d0802c81631dbc99340ad81ae06e2055c2f3037102a617681b8814f05b40dc40a5829a06e2050c76f0391025604a81b8813f03140dc40998ede06f2043c76f0a2d021615981b880ff131c0fb407b876206e2039c15b03ed01c609081f680df05fc0dc406b8eae06e2034c76703ed01963b7917080c70e8421f40618c4606e202fd4dd0371016e3b7946080b30e846fc40558ede2d22029d18303ed014637081b8809f1e940dc404d8f4206e2025c797037101263c581b8808b1e240dc403b8ec206e201ac75d037100ce36a81b880631ecc0dc40258d8606e200dc18d03ed005e18f81f68027100c0fb400d8742081a004c25704b203e2002c3cd07a2099a000c00d000a00bc0d881c50196048c09a809900120b1c0dc82bf00020b0429384cd003600c4012827303ee004c00b9049059200ea00bc00b010a1de4059401381f21c2c0dc80350d8a00cc164825f002e004c1e781bc806700cc0c2403580760b2401a8184807703e4385825f1212005c00983cf0166027407180e1019a01fa01ace791d8a3bb47b680a3046a0a82019c77900b5009600280990196006c07c870b0062003401781b1038a04d400482c703720afc00082c10a4e0b3412f890904e60b440fb801f002e0f3c009401b801a001401781b1038a0264065813500120b1c00082c10a4e006c08881b904e60094168800b0169009608882730016007a00dc0050196048c15f82c70e161b94433801b0856001416382c1026a041c117800d005e06c40e286270196048c04c800903720afc0008527099a002c0948403043a00942e5821900660e045989253165d00ce06e838f043d009600584030066009406e838f03c100ce6c483d303d900963f980250e8601aa012ce8f09e60b5c35e80610cca016402f401b800a00340d881c50582149c24e800b000a0b1c16081bc802f006c3628b41002e2f1200fc0a501bd00360e28627000a032c09a809900120b1c00082c1099a045c00680f90062138c3638273003e097c4758077050d007e1398099019600bc0e28103024604d40dc801f059a0094362826d027100960fb83e1006a043c05b82150321007e0fb83e1038a040c48482e5006a09fc087864d22be02e42ba860f01aa0664049816100a603242c4887700aa1662006c3e1000a00bc0658123003e00cc16e828f001a51f4002802f07c2032c091803305ba0a3c006804d003e09cc59c81f704ea0b9404c8117038a040c09a8009057e0b1c328876d036e22240124033800a032c04c803b02221a44019403b800a032c00482c705820a3c166826d060d00ce00280cb0132045c1f0810302460b1c15f82c1085609b43264025821e064200fc0050196026408b83e1038a040c09181f103de007c105820f041a04f414382810b2e0c3c2c48077017e044200fc005019604d41318009800a0b1c00082d500121a2c00f824b024600941f0831505c90096004801f0496071407582d5022e001416082bf058e149c0d88123004a002c0de4025893a09cc8ca82e0803f002434582d5000a00bc163800108760c0c09186ad05c20a3c6f1800c802f0fe463a401384aa007c13d4009838a03ac16a81030d76001416381b905820afc000852701f200c4385868504e607dc009801705ce06c409182e507c2006c2b68008803f53e411d400987c210ec32e81f70372002413d822504de08fc9e9921b01e500260fb83cf0012041c41d85ef0325006e00d8c7504d22e946b882e90ba6236200dc95f0f0e23fc866801b27a6545c109401b96820ba4120401785aa001407580f90d0a0b1c0008017264e1ab412d4017826a0012009c0eb05aa03e43428005058e) (ReplayFast.packedGroup 5 0x1e005811101f2003c2418a19000e00c476490590d16007482d82d3005200ac77784850a12028c01e859a800f03e40078a190906044400580071d9e007c00e8ecd1da21a2c353802b00760912015c6a70e0a0b44015400781f2003c50c8483006e13640208123026a3bcc242859b00ae21dc44e886d000e41c4057824300f1001e3458007005e3eb2003c22926fa07ec00390768083136407c800f143205ec2418111026a1214021841f0081010e07c800f143204d424284d9022241c418380af059a46bc7d640418d16092c11e8fad06921a6c83c90770f860d6a01ec05708c9001e05a8006807702c4003400180020284003403585ea001a019c099000d00c61628006805f021c003402d897a001a015c065000d009e9178006804b001c000805a8047000402a8006804347cc003401f8efe001a00ec775000d00663898006802f14e40034015835e001a008c00104c100360008b8c80130024112400b808e040a004c001017e09e2003c001001207140d884670032011c003802f05d60074005804f005a05ec149838f06d5002e004800b038a06c42338019008e001c01782eb001a048c0da8237022209dc008802d002e0b2405b80ad01a100460008019008e08dc0888009038a06c42338007005e0bac00681230a4e00541f082c9002e0f340088293051a1744a7387e90e1e089200bc30702ce02cc049809500fa4b64114809c802b00541e68167083a007a00ac00100220a4ca738209073e0e0412a91c9043d0036025802d0291001e00c8047001208dc09d8015001a003c1518006802b08dc0048047027600540228298802b08dc0048019008e04ec23381c5000e005c00a82cf02220076016809e802f06c412680d0802b002400c8007046e011c09d810501de119c00581b5002e119c0d881c5005a005404f80bb0186025c0e18002802f001c11b83d1013e034c08880f903ae09dc34580b6802b005400b8794803306c4005801b046e011c1888111004a01cc142400b8362002a00bc0010a6a14bc6ad401584d20904109815d04d5002e233800b00d20024188804723c6075c00a834900ea0174060806c802b3a447e680c11da5002e00582150509002e23381c5005a00d40048007002a02a4006814900160a1200ac03301a10036004812302660f441e680c48017002400380a9046e0b941f0840f008e04ec293804d00160254049816704520562004c009001a0072008c22d017207ca006c00d004a01440048237024e040c08d8011008a190c00a82e305ca09d410a80610586022c2c585e506460dda00ac001001a049c00880450012078c99d840f00320004006811b046e)) (q (ReplayFast.packedGroup 3 0xca000c001002a062a000c001038a0022000c003000200b4480914100090006a73800080070004a738003002a001c0ff80530402201c00c8b9b0059001e0018001002e031c18982008007006401689012282001c1e9837f050a000c40f84fb0046556a003c01505aa004c1e9810a8003071430e801700163c2c4809141000200fc01040018c3a005c0058f0b11fe454c003801b008e0c4418982d5000208448f08070800f011c00d800b002a0c4416a80e9000e1a440d8802500e6517a005c017002a18740e281b1045a2cb4013831106260b542e78047003630dc0038001100e24c4012865300e62f5a002c0050041) (q (ReplayFast.packedGroup 1 0x2e92001c38f0009000623380010005001623381c5000600040aa4003800600441c7800303620032001c0bd07a6119c00183130069000e23380bd079e) (ReplayFast.packedGroup 0 0x119c001800103620012000c1b1038a000401c40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32850 : (runProg 6 (evenMask 217) (s32850,get4 s32850 0) p32850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u28 Z3067 28),Z7697,(R u1 Z3 1)⟩,⟨(R Z957 u23 23),Z4556,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1607 87),Z5278,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z173,Z3388,Z173,Z173⟩,⟨Z1093,(R Z4776 u8 8),Z1093,Z1093⟩,⟨Z1850,(R Z5474 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6869,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3759,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1233 87),(R (R Z4887 u8 8) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1992,(R (R Z5750 u124 124) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2718 113),Z7198,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4020 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5026 u124 124),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2195,(R Z5864 u126 126),Z2195,Z2195⟩,⟨Z2856,Z7486,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3181 u64 64),Z7772,(R u65 Z30 65)⟩,⟨(R u28 Z991 28),(R Z4616 u126 126),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5299,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6682,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z194,Z3506,Z194,Z194⟩,⟨Z1138,(R Z4795 u8 8),Z1138,Z1138⟩,⟨Z1876,Z5658,Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6939,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3810,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1293,Z4927,Z1293,Z1293⟩,⟨Z2046,Z5770,Z2046,Z2046⟩,⟨Z2763,Z7259,Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4084,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1466,Z5047,Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6034,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,(R Z7545 u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3260,Z7792,(R u65 Z63 65)⟩,⟨(R u28 Z1007 28),(R Z4698 u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1753,Z5356,Z1753,Z1753⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6763 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3599,Z247,Z247⟩,⟨(R u87 Z1181 87),(R Z4849 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1918 109),(R Z5699 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,Z7005,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1316 26),(R Z4950 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2079,(R (R Z5786 u124 124) u126 126),Z2079,Z2079⟩,⟨Z2793,Z7403,Z2793,Z2793⟩⟩,⟨⟨Z776,Z4210,Z776,Z776⟩,⟨Z1514,Z5203,Z1514,Z1514⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u113 Z2924 113),(R Z7611 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,Z7834,(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),(R Z4741 u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1784,Z5389,Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6824,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3677,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1197 87),(R Z4868 u8 8),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1970,(R Z5722 u124 124),Z1970,Z1970⟩,⟨(R Z2675 u124 124),(R Z7117 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3885,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1367 28),Z5007,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨Z2097,(R Z5825 u124 124),Z2097,Z2097⟩,⟨(R u87 Z2822 87),Z7453,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4338 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨(R Z2294 u124 124),Z6434,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7660,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u45 Z3115 45),Z7708,(R u1 Z11 1)⟩,⟨(R Z962 u23 23),Z4572,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1612 87),Z5285,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2325 109),Z6594,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z179,Z3464,Z179,Z179⟩,⟨Z1125,(R Z4780 u8 8),Z1125,Z1125⟩,⟨Z1856,(R Z5481 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6873 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3763,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1238,(R Z4894 u8 8),Z1238,Z1238⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,⟨Z2731,Z7216,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4039 u8 8) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u28 Z1422 28),Z5032,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2202,(R Z5868 u126 126),Z2202,Z2202⟩,⟨Z2867,Z7504,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7777,Z35⟩,⟨Z995,(R Z4644 u126 126),Z995,Z995⟩,⟨Z1678,(R Z5304 u124 124),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6698 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3524,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1142,(R (R Z4804 u8 8) u22 22),Z1142,Z1142⟩,⟨Z1880,Z5666,Z1880,Z1880⟩,⟨(R u113 Z2603 113),Z6950,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3817,Z391,Z391⟩,⟨(R Z1302 u90 90),Z4932,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,Z5774,Z2050,Z2050⟩,⟨Z2773,(R Z7271 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4092,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1477,(R Z5051 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R Z6097 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,(R Z7560 u64 64),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3298,Z7798,(R u65 Z67 65)⟩,⟨Z1018,(R Z4716 u126 126),Z1018,Z1018⟩,⟨Z1768,(R Z5370 u124 124),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6787,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3619,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1185 87),(R Z4855 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1931 109),(R (R Z5705 u124 124) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R Z7021 u64 64),Z2650,Z2650⟩⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z4960 u22 22),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨(R Z2809 u23 23),Z7417,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4228,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1518,(R (R Z5219 u22 22) u124 124),Z1518,Z1518⟩,⟨(R u43 Z2246 43),Z6332,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2937 113),(R Z7626 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R Z7841 u64 64),(R u65 Z126 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4745 u8 8),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u107 Z1815 107),Z5398,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6848,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨Z1219,(R Z4872 u8 8),Z1219,Z1219⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,⟨(R Z2679 u124 124),Z7142,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3975 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5012,Z1397,Z1397⟩,⟨Z2101,Z5831,Z2101,Z2101⟩,⟨(R u87 Z2832 87),(R Z7460 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4368 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R Z5266 u126 126),Z1578,Z1578⟩,⟨(R u45 Z2307 45),Z6466,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3005 43),Z7673,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3145 109),Z7718,(R u65 Z21 65)⟩,⟨Z970,(R Z4579 u124 124),Z970,Z970⟩,⟨(R u87 Z1616 87),(R Z5290 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2329,(R Z6600 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z186,Z3489,Z186,Z186⟩,⟨Z1129,(R (R Z4784 u8 8) u22 22),Z1129,Z1129⟩,⟨Z1862,(R Z5489 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z6883 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z348,Z3769,Z348,Z348⟩,⟨Z1243,(R (R Z4898 u8 8) u124 124),Z1243,Z1243⟩,⟨Z2020,Z5761,Z2020,Z2020⟩,⟨Z2745,Z7232,Z2745,Z2745⟩⟩,⟨⟨(R u109 Z659 109),(R Z4048 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5037,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u43 Z2212 43),(R (R Z5872 u124 124) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2871,(R Z7511 u64 64),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3235 u64 64),Z7782,(R u1 Z39 1)⟩,⟨Z999,Z4676,Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5308 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3547,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1146,(R (R Z4809 u8 8) u22 22),Z1146,Z1146⟩,⟨Z1885,Z5671,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z6981 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,Z3826,Z395,Z395⟩,⟨(R u28 (R u26 Z1308 26) 28),Z4936,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2055,Z5778,Z2055,Z2055⟩,⟨(R Z2782 u126 126),Z7281,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z722 78),Z4100,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1493,(R Z5055 u124 124),Z1493,Z1493⟩,⟨(R u107 Z2233 107),Z6182,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,(R Z7577 u64 64),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3313 u124 124) u126 126),(R Z7817 u64 64),(R u65 Z71 65)⟩,⟨Z1025,(R Z4728 u124 124),Z1025,Z1025⟩,⟨Z1772,Z5376,Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨(R u87 Z1189 87),(R Z4860 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1950,Z5710,Z1950,Z1950⟩,⟨Z2654,(R Z7035 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u78 Z492 78),Z3876,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1324 26),Z4992,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2087,Z5802,Z2087,Z2087⟩,⟨(R Z2813 u23 23),Z7428,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4242 u124 124),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u26 Z1526 26),Z5251,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u43 Z2250 43),Z6366,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2956 26),Z7637,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨Z141,Z3359,(R Z7845 u64 64),Z141⟩,⟨(R Z1068 u23 23),(R (R Z4749 u8 8) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1828 107),(R Z5405 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6852,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z4878 u8 8),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z1983,Z5737,Z1983,Z1983⟩,⟨(R u49 Z2688 49),(R Z7162 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,(R Z3984 u8 8),Z559,Z559⟩,⟨Z1404,Z5016,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5845 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R Z7467 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z922,(R Z4504 u124 124),Z922,Z922⟩,⟨Z1585,Z5270,Z1585,Z1585⟩,⟨(R u45 Z2312 45),(R Z6492 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z7677 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3153 u126 126),(R Z7729 u64 64),(R u65 Z25 65)⟩,⟨Z982,Z4588,Z982,Z982⟩,⟨Z1625,Z5294,Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6646,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z190,Z3498,Z190,Z190⟩,⟨Z1133,(R Z4791 u8 8),Z1133,Z1133⟩,⟨Z1869,(R (R Z5501 u22 22) u126 126),Z1869,Z1869⟩,⟨Z2574,Z6910,Z2574,Z2574⟩⟩,⟨⟨Z383,Z3794,Z383,Z383⟩,⟨Z1254,(R (R Z4902 u8 8) u124 124),Z1254,Z1254⟩,⟨Z2032,(R Z5766 u126 126),Z2032,Z2032⟩,⟨(R Z2757 u22 22),Z7242,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4077,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u28 Z1430 28),Z5043,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2218 43),Z5984,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2876,Z7535,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3239,Z7787,(R u1 Z43 1)⟩,⟨(R u28 Z1003 28),(R Z4688 u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1744,(R Z5312 u126 126),Z1744,Z1744⟩,⟨Z2435,Z6742,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1177 87),(R Z4841 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1889,Z5693,Z1889,Z1889⟩,⟨Z2626,(R Z6991 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u80 Z399 80),Z3833,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u26 Z1312 26),Z4944,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2063,Z5782,Z2063,Z2063⟩,⟨(R Z2786 u126 126),(R Z7289 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4112 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,Z5198,Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6214,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2893,(R Z7587 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R Z7829 u64 64),(R u1 Z91 1)⟩,⟨Z1034,(R Z4735 u8 8),Z1034,Z1034⟩,⟨Z1779,Z5381,Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3654,Z283,Z283⟩,⟨(R u87 Z1193 87),(R Z4864 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1962,(R Z5714 u124 124),Z1962,Z1962⟩,⟨Z2666,Z7076,Z2666,Z2666⟩⟩,⟨⟨(R Z509 u90 90),Z3881,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1360,(R Z5000 u126 126),Z1360,Z1360⟩,⟨Z2092,Z5819,Z2092,Z2092⟩,⟨Z2818,Z7436,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z822 80),Z4250,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u78 Z1548 78),(R Z5256 u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u26 Z2965 26),Z7655,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3378,(R Z7851 u64 64),(R Z164 u8 8)⟩,⟨Z1076,(R Z4772 u8 8),Z1076,Z1076⟩,⟨Z1840,(R Z5416 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3737,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1229 87),(R Z4882 u8 8),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1988,Z5746,Z1988,Z1988⟩,⟨(R u113 Z2708 113),Z7191,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4008 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1410 u92 92),Z5020,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2155,(R Z5857 u124 124),Z2155,Z2155⟩,⟨Z2847,Z7477,Z2847,Z2847⟩⟩,⟨⟨Z932,Z4540,Z932,Z932⟩,⟨(R u87 Z1600 87),(R Z5274 u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2316 109),(R Z6532 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),Z7682,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3073 u64 64),Z7701,(R u1 Z4 1)⟩,⟨(R Z958 u23 23),Z4560,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1609 87),Z5280,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2322 109),Z6587,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3434,Z174,Z174⟩,⟨Z1122,(R Z4777 u8 8),Z1122,Z1122⟩,⟨Z1851,(R Z5476 u22 22),Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6870,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z335,Z3760,Z335,Z335⟩,⟨(R u87 Z1234 87),(R Z4888 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1993,(R Z5751 u124 124),Z1993,Z1993⟩,⟨(R u113 Z2719 113),Z7199,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4031 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5027 u126 126),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨Z2196,Z5865,Z2196,Z2196⟩,⟨Z2859,(R Z7488 u64 64),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3182 u64 64),Z7774,(R u65 Z31 65)⟩,⟨Z992,Z4620,Z992,Z992⟩,⟨(R u80 Z1667 80),(R Z5300 u124 124),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u109 Z2360 109),(R Z6686 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3517,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R (R Z4796 u8 8) u124 124),Z1139,Z1139⟩,⟨Z1877,(R Z5660 u124 124),Z1877,Z1877⟩,⟨(R u49 Z2590 49),Z6940,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3811,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1296,Z4928,Z1296,Z1296⟩,⟨Z2047,(R Z5771 u124 124),Z2047,Z2047⟩,⟨Z2764,Z7261,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4088,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1467,(R Z5048 u124 124),Z1467,Z1467⟩,⟨(R u43 Z2225 43),Z6050,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,(R Z7551 u64 64),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3261,(R Z7793 u64 64),(R u65 Z64 65)⟩,⟨Z1008,(R Z4700 u124 124),Z1008,Z1008⟩,⟨Z1754,Z5358,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3613,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1182 87),(R Z4851 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1924 109),(R Z5700 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R Z7008 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1317 26),(R Z4954 u22 22),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2080,(R Z5787 u124 124),Z2080,Z2080⟩,⟨Z2795,Z7405,Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4214,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1515,(R Z5205 u124 124),Z1515,Z1515⟩,⟨(R u43 Z2243 43),Z6304,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),(R Z7617 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R Z7836 u64 64),(R u65 Z116 65)⟩,⟨(R Z1040 u92 92),(R Z4742 u8 8),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u43 Z1789 43),Z5392,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z6828 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3680,Z289,Z289⟩,⟨(R u87 Z1198 87),(R Z4869 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨(R Z2676 u124 124),Z7138,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z3886,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1368 28),(R Z5009 u124 124),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2098,Z5828,Z2098,Z2098⟩,⟨(R u87 Z2823 87),Z7457,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4340 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,Z5263,Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z6438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7662,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3117 45),Z7710,(R u1 Z18 1)⟩,⟨(R u87 Z967 87),Z4576,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1613 87),Z5286,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2326 109),(R Z6597 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3465,Z180,Z180⟩,⟨Z1126,(R (R Z4781 u8 8) u124 124),Z1126,Z1126⟩,⟨Z1857,(R Z5483 u22 22),Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R Z6877 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3764,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1239,(R (R Z4895 u8 8) u124 124),Z1239,Z1239⟩,⟨Z2006,Z5757,Z2006,Z2006⟩,⟨Z2734,Z7225,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4040 u8 8) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u28 Z1423 28),(R Z5033 u124 124),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2203,(R (R Z5869 u124 124) u126 126),Z2203,Z2203⟩,⟨Z2868,Z7506,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3222,Z7778,(R u1 Z36 1)⟩,⟨Z996,Z4648,Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5305 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6700 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3525,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1143,(R (R Z4805 u8 8) u22 22),Z1143,Z1143⟩,⟨Z1882,Z5667,Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z6958 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3818,Z392,Z392⟩,⟨(R Z1304 u90 90),Z4933,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,Z5775,Z2051,Z2051⟩,⟨Z2776,Z7275,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4096,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1480,(R Z5052 u126 126),Z1480,Z1480⟩,⟨(R u107 Z2229 107),(R Z6099 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2886,Z7562,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3299,(R Z7807 u64 64),(R u65 Z68 65)⟩,⟨Z1019,(R (R Z4722 u124 124) u126 126),Z1019,Z1019⟩,⟨Z1769,Z5372,Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3620,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1186 87),(R (R Z4856 u8 8) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1939,(R Z5706 u124 124),Z1939,Z1939⟩,⟨Z2651,(R Z7026 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u26 Z475 26),Z3873,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z4962 u22 22),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2084,(R Z5793 u124 124),Z2084,Z2084⟩,⟨(R Z2810 u23 23),(R Z7422 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u80 Z810 80),Z4232,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1519,(R (R Z5220 u22 22) u126 126),Z1519,Z1519⟩,⟨(R u43 Z2247 43),(R Z6348 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R Z7629 u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,(R Z7842 u64 64),(R u65 Z128 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4746 u8 8),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u107 Z1818 107),Z5399,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),Z6849,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3712,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z4873 u8 8) u124 124),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z1979,Z5731,Z1979,Z1979⟩,⟨(R Z2680 u124 124),(R Z7144 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z3976 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1398,Z5013,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5834,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),Z7462,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4480,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,Z5267,Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6476,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3009 43),Z7674,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3147 109),Z7721,(R u65 Z22 65)⟩,⟨(R u87 Z979 87),(R Z4580 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1617,Z5291,Z1617,Z1617⟩,⟨(R u45 Z2330 45),(R Z6626 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z187,Z3491,Z187,Z187⟩,⟨Z1130,(R Z4787 u8 8),Z1130,Z1130⟩,⟨Z1864,(R Z5490 u22 22),Z1864,Z1864⟩,⟨(R u113 Z2556 113),Z6892,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z3773,Z380,Z380⟩,⟨Z1245,(R (R Z4899 u8 8) u126 126),Z1245,Z1245⟩,⟨Z2021,Z5763,Z2021,Z2021⟩,⟨Z2748,Z7236,Z2748,Z2748⟩⟩,⟨⟨(R u109 Z660 109),Z4056,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5039 u124 124),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2213 43),Z5972,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,Z7532,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3236 u64 64),Z7783,(R u1 Z40 1)⟩,⟨(R u28 Z1000 28),Z4680,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1731,Z5309,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6722,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,(R (R (R Z4810 u8 8) u22 22) u124 124),Z1147,Z1147⟩,⟨Z1886,(R Z5677 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6985,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3828,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z4941,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2057,Z5779,Z2057,Z2057⟩,⟨Z2783,(R Z7282 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨Z1494,(R Z5056 u126 126),Z1494,Z1494⟩,⟨(R u107 Z2234 107),Z6186,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2890,Z7581,Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z87,(R Z3314 u126 126),Z7821,Z87⟩,⟨Z1027,(R Z4730 u126 126),Z1027,Z1027⟩,⟨Z1774,Z5377,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3639,Z277,Z277⟩,⟨(R u87 Z1190 87),(R Z4861 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1955,Z5711,Z1955,Z1955⟩,⟨Z2660,(R Z7036 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z496 78),Z3878,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1325 26),Z4997,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2088,(R Z5808 u124 124),Z2088,Z2088⟩,⟨Z2815,Z7429,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4244 u124 124),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u26 Z1532 26),Z5253,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u43 Z2251 43),Z6386,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2958,Z7641,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z161,Z3372,(R Z7847 u64 64),Z161⟩,⟨(R u87 Z1070 87),(R Z4750 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1830 107),(R Z5409 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6853,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z318,Z3721,Z318,Z318⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4879 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1984,Z5743,Z1984,Z1984⟩,⟨(R u49 Z2694 49),(R Z7169 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,(R Z3988 u8 8),Z565,Z565⟩,⟨(R Z1407 u92 92),Z5017,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5846,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,Z7472,Z2843,Z2843⟩⟩,⟨⟨Z925,Z4512,Z925,Z925⟩,⟨Z1588,Z5271,Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6506,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),Z7678,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3176,(R Z7732 u64 64),(R u65 Z27 65)⟩,⟨Z986,Z4604,Z986,Z986⟩,⟨(R u28 Z1626 28),(R Z5296 u126 126),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u45 Z2335 45),(R Z6672 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z191,Z3500,Z191,Z191⟩,⟨Z1134,(R Z4792 u8 8),Z1134,Z1134⟩,⟨Z1870,(R (R Z5503 u22 22) u124 124),Z1870,Z1870⟩,⟨Z2575,Z6911,Z2575,Z2575⟩⟩,⟨⟨(R u80 Z384 80),Z3795,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u26 Z1255 26),(R (R Z4903 u8 8) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2038,Z5767,Z2038,Z2038⟩,⟨(R Z2758 u22 22),Z7244,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4078,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u28 Z1431 28),(R Z5044 u124 124),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2221 43),Z6006,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2877,Z7536,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3241,Z7788,(R u1 Z44 1)⟩,⟨(R u28 Z1004 28),Z4690,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1745,(R Z5317 u22 22),Z1745,Z1745⟩,⟨(R Z2456 u64 64),(R Z6747 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1178 87),(R Z4844 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1890,(R Z5695 u124 124),Z1890,Z1890⟩,⟨Z2628,Z7002,Z2628,Z2628⟩⟩,⟨⟨Z402,Z3840,Z402,Z402⟩,⟨(R u26 Z1313 26),Z4946,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2066,(R Z5783 u124 124),Z2066,Z2066⟩,⟨Z2787,(R Z7292 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z749 u16 16),(R Z4114 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,Z5200,Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6218,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2902 49),Z7601,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R Z7831 u64 64),(R u1 Z100 1)⟩,⟨(R Z1036 u92 92),(R (R Z4736 u8 8) u22 22),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1780,Z5384,Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6820,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3656,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1194 87),(R (R Z4865 u8 8) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1964,(R Z5715 u126 126),Z1964,Z1964⟩,⟨Z2667,(R Z7081 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨(R u28 Z1362 28),Z5002,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2093,(R Z5821 u126 126),Z2093,Z2093⟩,⟨Z2819,Z7438,Z2819,Z2819⟩⟩,⟨⟨(R u80 Z828 80),(R Z4304 u124 124),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u78 Z1553 78),Z5257,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2272 107),Z6414,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7656,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3380,(R Z7852 u64 64),Z165⟩,⟨Z1077,(R Z4773 u8 8),Z1077,Z1077⟩,⟨Z1841,(R (R Z5451 u22 22) u124 124),Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6860,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3739,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1230 87),(R Z4884 u8 8),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1989,(R Z5747 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2712 113),Z7193,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4011 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1411 u92 92),Z5021,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2175,(R (R Z5860 u124 124) u126 126),Z2175,Z2175⟩,⟨Z2850,(R Z7478 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z933 u90 90),(R Z4542 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1602,(R Z5275 u126 126),Z1602,Z1602⟩,⟨(R u109 Z2317 109),Z6574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R Z7684 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,Z7703,(R u1 Z8 1)⟩,⟨(R Z959 u23 23),Z4568,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1610,Z5281,Z1610,Z1610⟩,⟨(R u109 Z2323 109),Z6588,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3460,Z176,Z176⟩,⟨Z1123,(R Z4778 u8 8),Z1123,Z1123⟩,⟨Z1852,(R Z5477 u22 22),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6871,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3761,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1236 87),(R Z4889 u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1994,(R Z5752 u126 126),Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z7200,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4032 u8 8),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u28 Z1419 28),Z5028,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2197,(R (R Z5866 u124 124) u126 126),Z2197,Z2197⟩,⟨(R Z2861 u64 64),(R Z7500 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3183,(R Z7775 u64 64),(R u65 Z32 65)⟩,⟨Z993,Z4632,Z993,Z993⟩,⟨(R u80 Z1671 80),(R Z5301 u126 126),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6688 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3519,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,(R (R Z4797 u8 8) u126 126),Z1140,Z1140⟩,⟨Z1878,Z5662,Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z6944,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3813,Z389,Z389⟩,⟨Z1299,Z4929,Z1299,Z1299⟩,⟨Z2048,(R Z5772 u126 126),Z2048,Z2048⟩,⟨Z2770,Z7263,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4089,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1468,(R Z5049 u126 126),Z1468,Z1468⟩,⟨(R u107 Z2226 107),Z6058,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2883,Z7552,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3262,(R Z7795 u64 64),(R u65 Z65 65)⟩,⟨(R u28 Z1009 28),(R Z4704 u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1755,(R Z5360 u124 124),Z1755,Z1755⟩,⟨(R u80 Z2481 80),Z6781,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3614,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1183 87),(R Z4852 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1925 109),Z5701,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,Z7011,Z2647,Z2647⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z4955 u22 22),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2081,(R Z5788 u126 126),Z2081,Z2081⟩,⟨Z2801,Z7406,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4216,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1516,(R Z5206 u126 126),Z1516,Z1516⟩,⟨(R u43 Z2244 43),Z6314,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2930 113),Z7618,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z7837,(R u65 Z117 65)⟩,⟨(R Z1041 u92 92),(R Z4743 u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z1801 43),Z5393,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2516 113),Z6833,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3684,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1199 87),(R Z4870 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1973,Z5725,Z1973,Z1973⟩,⟨Z2677,Z7140,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z548 107),(R Z3962 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1369 28),(R Z5010 u126 126),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2099,(R Z5829 u124 124),Z2099,Z2099⟩,⟨(R u87 Z2828 87),Z7458,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4356 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,Z5264,Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z6442,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7666 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3121 45),(R Z7711 u64 64),(R u65 Z19 65)⟩,⟨(R u87 Z968 87),(R Z4577 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1614,Z5287,Z1614,Z1614⟩,⟨(R u109 Z2327 109),(R Z6598 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z184,Z3467,Z184,Z184⟩,⟨Z1127,(R (R Z4782 u8 8) u126 126),Z1127,Z1127⟩,⟨Z1858,(R Z5484 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z6880 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3765,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1240,(R (R Z4896 u8 8) u126 126),Z1240,Z1240⟩,⟨Z2017,(R Z5758 u124 124),Z2017,Z2017⟩,⟨Z2736,(R Z7226 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4042 u8 8) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5034 u126 126),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨Z2204,(R Z5870 u124 124),Z2204,Z2204⟩,⟨Z2869,Z7507,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3232 u64 64),Z7779,(R u1 Z37 1)⟩,⟨(R u28 Z997 28),Z4656,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5306,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6708 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3545,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1144,(R (R Z4806 u8 8) u22 22),Z1144,Z1144⟩,⟨Z1883,(R Z5669 u124 124),Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R Z6970 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3821,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1305 u90 90),(R Z4934 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2052,(R Z5776 u124 124),Z2052,Z2052⟩,⟨Z2779,(R Z7277 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z714 78),Z4097,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1489,Z5053,Z1489,Z1489⟩,⟨(R u107 Z2230 107),(R Z6100 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2887,(R Z7563 u64 64),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3311 u124 124) u126 126),(R Z7811 u64 64),(R u65 Z69 65)⟩,⟨Z1021,(R (R Z4724 u124 124) u126 126),Z1021,Z1021⟩,⟨Z1770,Z5373,Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6792 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3632,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1187 87),(R Z4858 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨Z2652,(R Z7030 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u26 Z479 26),Z3874,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z4963 u22 22) u124 124),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2085,(R Z5794 u126 126),Z2085,Z2085⟩,⟨(R Z2811 u23 23),Z7425,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4236,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R u26 Z1520 26),Z5247,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2248 43),Z6350,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R Z7632 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z7843,(R u65 Z130 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4747 u8 8),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u107 Z1819 107),(R Z5400 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3713,Z296,Z296⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4874 u8 8) u126 126),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1981,Z5733,Z1981,Z1981⟩,⟨Z2681,Z7147,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),(R Z3981 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1401,Z5014,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5836 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2834,Z7463,Z2834,Z2834⟩⟩,⟨⟨(R Z906 u22 22),Z4484,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R u45 Z2310 45),Z6486,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3011 43),Z7675,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3150 109),(R Z7722 u64 64),(R u65 Z23 65)⟩,⟨(R u87 Z980 87),(R Z4584 u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1618 87),Z5292,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),Z6637,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z1131,(R Z4789 u8 8),Z1131,Z1131⟩,⟨Z1866,(R Z5499 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6902,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3774,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1246,(R Z4900 u8 8),Z1246,Z1246⟩,⟨Z2022,Z5764,Z2022,Z2022⟩,⟨Z2751,(R Z7237 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u109 Z663 109),(R Z4062 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5040 u126 126),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u43 Z2214 43),Z5976,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,Z7533,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3237,Z7784,(R u1 Z41 1)⟩,⟨Z1001,(R Z4682 u124 124),Z1001,Z1001⟩,⟨Z1742,(R (R Z5310 u124 124) u126 126),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6725,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3551,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1175 87),(R (R (R Z4811 u8 8) u22 22) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1887,Z5682,Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z6986,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3830,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z4942,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2060,(R Z5780 u124 124),Z2060,Z2060⟩,⟨(R Z2784 u126 126),(R Z7286 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4108,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,Z5196,Z1497,Z1497⟩,⟨(R u107 Z2235 107),Z6198,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2891,Z7584,Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z88,(R Z3315 u124 124),(R Z7822 u64 64),Z88⟩,⟨Z1028,(R Z4732 u126 126),Z1028,Z1028⟩,⟨Z1775,(R Z5379 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6801,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3641,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1191 87),(R Z4862 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨Z2661,Z7051,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z498 78),Z3879,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1326 26),Z4998,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2090,(R (R Z5814 u124 124) u126 126),Z2090,Z2090⟩,⟨Z2816,(R Z7433 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4246 u126 126),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R (R Z1543 u14 14) u22 22),Z5254,(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u43 Z2252 43),Z6394,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u26 Z2959 26),Z7653,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3373,(R Z7848 u64 64),(R Z162 u8 8)⟩,⟨(R u87 Z1071 87),(R Z4768 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,(R Z5410 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z6855 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3733,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4880 u8 8) u124 124),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1985,(R Z5744 u124 124),Z1985,Z1985⟩,⟨(R u49 Z2699 49),(R Z7172 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z3992 u8 8) u22 22),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1408 u92 92),(R Z5018 u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5854 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,Z7474,Z2844,Z2844⟩⟩,⟨⟨(R Z930 u90 90),Z4520,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1591,Z5272,Z1591,Z1591⟩,⟨(R u109 Z2314 109),Z6518,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),Z7679,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3179 u64 64),Z7769,(R u65 Z28 65)⟩,⟨Z989,Z4608,Z989,Z989⟩,⟨(R u28 Z1630 28),Z5297,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 Z2337 45),Z6674,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z192,Z3501,Z192,Z192⟩,⟨Z1136,(R Z4793 u8 8),Z1136,Z1136⟩,⟨Z1873,(R (R (R Z5506 u22 22) u124 124) u126 126),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z6915,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z385,Z3799,Z385,Z385⟩,⟨Z1280,Z4925,Z1280,Z1280⟩,⟨Z2043,Z5768,Z2043,Z2043⟩,⟨(R Z2759 u22 22),Z7246,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4079,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u28 Z1432 28),(R Z5045 u126 126),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2222 43),Z6008,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,(R Z7538 u64 64),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3252,(R Z7790 u64 64),(R u1 Z45 1)⟩,⟨Z1005,Z4692,Z1005,Z1005⟩,⟨Z1746,(R Z5319 u22 22),Z1746,Z1746⟩,⟨(R Z2457 u16 16),Z6755,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1179 87),(R Z4845 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1892 45),(R Z5696 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2634,Z7003,Z2634,Z2634⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u26 Z1314 26),Z4948,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2076,(R Z5784 u126 126),Z2076,Z2076⟩,⟨Z2789,Z7399,Z2789,Z2789⟩⟩,⟨⟨Z750,(R Z4116 u126 126),Z750,Z750⟩,⟨Z1510,Z5201,Z1510,Z1510⟩,⟨(R u107 Z2240 107),(R Z6232 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2916,(R Z7604 u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3320,(R Z7832 u64 64),(R u1 Z102 1)⟩,⟨(R Z1037 u92 92),(R Z4739 u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1781,Z5386,Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6821,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3658,Z285,Z285⟩,⟨(R u87 Z1195 87),(R (R Z4866 u8 8) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1965,Z5716,Z1965,Z1965⟩,⟨Z2670,Z7086,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z519 43),Z3883,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1365 28),Z5003,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2094,Z5822,Z2094,Z2094⟩,⟨(R u87 Z2820 87),Z7442,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4310,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1559 78),Z5258,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2273 107),Z6422,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7657,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3382,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1082 87),(R Z4774 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1847,(R (R Z5470 u22 22) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6863,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3756,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1231 87),(R Z4885 u8 8),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1990,(R Z5748 u126 126),Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7195,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4012 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1412,Z5023,Z1412,Z1412⟩,⟨Z2176,(R Z5861 u124 124),Z2176,Z2176⟩,⟨Z2852,(R Z7482 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z934 u90 90),(R Z4544 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1603 87),Z5276,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),(R Z7686 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3108 45),(R Z7704 u64 64),(R u1 Z9 1)⟩,⟨Z960,Z4570,Z960,Z960⟩,⟨Z1611,(R Z5282 u124 124),Z1611,Z1611⟩,⟨(R u109 Z2324 109),Z6590,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z177,Z3462,Z177,Z177⟩,⟨Z1124,(R Z4779 u8 8),Z1124,Z1124⟩,⟨Z1853,(R (R Z5478 u22 22) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6872,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3762,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1237 87),(R (R Z4891 u8 8) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z1995,Z5754,Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R Z7201 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4038 u8 8) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u28 Z1420 28),Z5031,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2201,(R Z5867 u124 124),Z2201,Z2201⟩,⟨(R Z2866 u64 64),Z7503,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3184 u64 64),Z7776,(R u65 Z34 65)⟩,⟨(R u28 Z994 28),(R Z4640 u124 124),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1673 u92 92),Z5303,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6694,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R (R Z4803 u8 8) u22 22),Z1141,Z1141⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6945 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3816,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1301 u90 90),Z4930,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,Z5773,Z2049,Z2049⟩,⟨Z2772,(R Z7264 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4091,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1471,Z5050,Z1471,Z1471⟩,⟨(R u107 Z2227 107),Z6094,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2884,(R Z7556 u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3263,(R Z7796 u64 64),(R u65 Z66 65)⟩,⟨Z1016,(R Z4712 u124 124),Z1016,Z1016⟩,⟨Z1756,Z5363,Z1756,Z1756⟩,⟨Z2482,Z6784,Z2482,Z2482⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3618,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1184 87),(R Z4854 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1930 109),(R Z5702 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,(R Z7015 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z4956 u22 22),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2082,Z5789,Z2082,Z2082⟩,⟨Z2804,(R Z7410 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4224,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1517,Z5207,Z1517,Z1517⟩,⟨(R u43 Z2245 43),Z6328,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2934 113),(R Z7622 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,(R Z7839 u64 64),(R u65 Z118 65)⟩,⟨Z1042,(R Z4744 u8 8),Z1042,Z1042⟩,⟨(R u43 Z1802 43),(R Z5394 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),(R Z6838 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3708,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1201,(R Z4871 u8 8),Z1201,Z1201⟩,⟨Z1975,Z5727,Z1975,Z1975⟩,⟨(R Z2678 u124 124),Z7141,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3974 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1377,Z5011,Z1377,Z1377⟩,⟨Z2100,(R Z5830 u126 126),Z2100,Z2100⟩,⟨(R u87 Z2831 87),Z7459,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4360 u22 22) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1576,(R Z5265 u124 124),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z6458,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z7672 u64 64),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3143 109),Z7715,(R u65 Z20 65)⟩,⟨(R u87 Z969 87),(R Z4578 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1615 87),(R Z5289 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2328 109),(R Z6599 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z185,Z3488,Z185,Z185⟩,⟨Z1128,(R Z4783 u8 8),Z1128,Z1128⟩,⟨Z1859,(R (R Z5485 u22 22) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z6882 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3767,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1242,(R Z4897 u8 8),Z1242,Z1242⟩,⟨Z2018,(R Z5759 u126 126),Z2018,Z2018⟩,⟨Z2742,Z7227,Z2742,Z2742⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4044 u8 8) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5036,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨Z2206,(R Z5871 u126 126),Z2206,Z2206⟩,⟨Z2870,Z7510,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3234 u64 64),(R Z7781 u64 64),(R u1 Z38 1)⟩,⟨(R u28 Z998 28),(R Z4664 u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5307 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6710 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R (R Z4808 u8 8) u22 22),Z1145,Z1145⟩,⟨Z1884,(R Z5670 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2612 113),Z6973,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3825,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1306,(R Z4935 u126 126),Z1306,Z1306⟩,⟨Z2054,(R Z5777 u126 126),Z2054,Z2054⟩,⟨(R Z2781 u126 126),Z7278,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z716 78),Z4099,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1490,(R (R Z5054 u124 124) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2232 107),Z6102,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2888,(R Z7565 u64 64),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3312 u124 124) u126 126),(R Z7814 u64 64),(R u65 Z70 65)⟩,⟨Z1022,(R Z4726 u124 124),Z1022,Z1022⟩,⟨Z1771,Z5375,Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3633,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1188 87),(R Z4859 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1949,Z5709,Z1949,Z1949⟩,⟨Z2653,(R Z7033 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u78 Z486 78),Z3875,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z4991,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2086,Z5798,Z2086,Z2086⟩,⟨(R Z2812 u23 23),Z7426,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4240,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1523,Z5248,Z1523,Z1523⟩,⟨(R u43 Z2249 43),Z6356,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u26 Z2953 26),Z7636,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z7844,Z139⟩,⟨(R Z1067 u22 22),(R (R Z4748 u8 8) u124 124),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1827 107),Z5402,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6851,Z2522,Z2522⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z4876 u8 8),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1982,Z5734,Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R Z7157 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3983 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,Z5015,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5844 u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,Z7466,Z2840,Z2840⟩⟩,⟨⟨Z921,Z4492,Z921,Z921⟩,⟨Z1584,Z5269,Z1584,Z1584⟩,⟨(R u45 Z2311 45),(R Z6490 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3015 43),Z7676,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3151 109),Z7728,(R u65 Z24 65)⟩,⟨(R u87 Z981 87),Z4586,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1621,Z5293,Z1621,Z1621⟩,⟨(R u45 Z2332 45),Z6638,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z189,Z3496,Z189,Z189⟩,⟨Z1132,(R Z4790 u8 8),Z1132,Z1132⟩,⟨Z1867,(R (R Z5500 u22 22) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6906,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3793,Z382,Z382⟩,⟨Z1253,(R (R (R Z4901 u8 8) u124 124) u126 126),Z1253,Z1253⟩,⟨Z2025,(R Z5765 u124 124),Z2025,Z2025⟩,⟨(R Z2756 u22 22),Z7239,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4064 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5042,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2216 43),Z5978,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2874,Z7534,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3238,(R Z7786 u64 64),(R u1 Z42 1)⟩,⟨Z1002,(R Z4684 u124 124),Z1002,Z1002⟩,⟨Z1743,(R Z5311 u124 124),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6730 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3557,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1176 87),(R Z4839 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1888,(R Z5685 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6990,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z3831,Z398,Z398⟩,⟨(R u28 (R u26 Z1311 26) 28),Z4943,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2061,(R Z5781 u126 126),Z2061,Z2061⟩,⟨(R Z2785 u126 126),Z7288,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4110 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,Z5197,Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6206,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2892,Z7586,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3316 u124 124) u126 126),(R Z7826 u64 64),(R u1 Z89 1)⟩,⟨Z1031,(R Z4734 u8 8),Z1031,Z1031⟩,⟨Z1778,(R Z5380 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z6805 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3652,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1192 87),(R Z4863 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1959,Z5713,Z1959,Z1959⟩,⟨Z2664,Z7073,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z503 78),Z3880,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1327 26),(R Z4999 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2091,(R Z5815 u124 124),Z2091,Z2091⟩,⟨(R u87 Z2817 87),Z7435,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4248 u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1547,(R Z5255 u124 124),Z1547,Z1547⟩,⟨(R u107 Z2269 107),Z6402,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u26 Z2962 26),Z7654,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3375,(R Z7850 u64 64),(R Z163 u8 8)⟩,⟨(R u87 Z1072 87),(R (R Z4769 u8 8) u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,(R (R Z5415 u124 124) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3735,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1228 87),(R (R Z4881 u8 8) u126 126),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1986,(R Z5745 u126 126),Z1986,Z1986⟩,⟨(R u49 Z2700 49),Z7190,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4006 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R Z5019 u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5855 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,Z7476,Z2846,Z2846⟩⟩,⟨⟨(R Z931 u90 90),Z4532,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1599,Z5273,Z1599,Z1599⟩,⟨(R u109 Z2315 109),(R Z6530 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R Z7681 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3180 u64 64),Z7771,(R u65 Z29 65)⟩,⟨Z990,(R Z4612 u124 124),Z990,Z990⟩,⟨(R u28 Z1636 28),Z5298,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z193,Z3505,Z193,Z193⟩,⟨Z1137,(R Z4794 u8 8),Z1137,Z1137⟩,⟨Z1875,Z5653,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R Z6916 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,Z3800,Z386,Z386⟩,⟨Z1292,Z4926,Z1292,Z1292⟩,⟨Z2044,Z5769,Z2044,Z2044⟩,⟨(R Z2760 u22 22),(R Z7247 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u78 Z703 78),Z4082,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u28 Z1433 28),Z5046,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2223 43),(R Z6028 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,Z7541,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3258,Z7791,(R u65 Z62 65)⟩,⟨(R u28 Z1006 28),Z4696,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1748,(R (R Z5324 u22 22) u124 124),Z1748,Z1748⟩,⟨(R (R Z2458 u16 16) u64 64),Z6758,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3596,Z244,Z244⟩,⟨(R u87 Z1180 87),(R (R Z4846 u8 8) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1899 45),Z5698,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2636,Z7004,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1315 26),(R Z4949 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2078,Z5785,Z2078,Z2078⟩,⟨Z2790,Z7402,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z758 80),Z4118,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1513,Z5202,Z1513,Z1513⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2921 113),Z7608,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,Z7833,(R u1 Z104 1)⟩,⟨Z1038,(R Z4740 u8 8),Z1038,Z1038⟩,⟨Z1782,(R Z5387 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6823,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3672,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1196 87),(R Z4867 u8 8),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1967,Z5717,Z1967,Z1967⟩,⟨Z2673,Z7109,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z531 43),Z3884,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1366 28),Z5006,(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨Z2096,Z5823,Z2096,Z2096⟩,⟨Z2821,(R Z7443 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4337 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5260,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2277 107),Z6430,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7659 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3384,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1083 87),(R Z4775 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1849,(R Z5473 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z6868 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3758,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1232 87),(R (R Z4886 u8 8) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1991,Z5749,Z1991,Z1991⟩,⟨(R u113 Z2714 113),Z7196,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4016 u8 8),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5024,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨Z2178,(R Z5863 u124 124),Z2178,Z2178⟩,⟨Z2853,Z7484,Z2853,Z2853⟩⟩,⟨⟨Z936,Z4550,Z936,Z936⟩,⟨Z1605,Z5277,Z1605,Z1605⟩,⟨(R u109 Z2320 109),Z6585,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u124 124),(R Z7687 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32850 ok32850)
